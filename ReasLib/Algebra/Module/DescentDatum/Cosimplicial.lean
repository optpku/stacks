module

public import ReasLib.Algebra.Amitsur.CosimplicialModule
public import ReasLib.Algebra.Module.DescentDatum

/-!
# Cosimplicial modules from module descent data

A module descent datum determines a module over the Amitsur cosimplicial ring.
Its degreewise modules are scalar extensions along the last vertex, and its
structure maps combine reindexing with the transition induced by descent.
-/

@[expose] public section

noncomputable section

open CategoryTheory ModuleCat Opposite
open scoped ChangeOfRings TensorProduct TensorProduct.Right

universe u

namespace Module.DescentDatum

variable {R A N N' : Type u}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup N] [Module R N] [Module A N]
variable [IsScalarTower R A N] [SMulCommClass R A N]
variable [AddCommGroup N'] [Module R N'] [Module A N']
variable [IsScalarTower R A N'] [SMulCommClass R A N']

/-- The degree-`Δ` module obtained by extending `N` along the vertex `i`. -/
noncomputable def termAt (D : Module.DescentDatum R A N)
    (Δ : SimplexCategory) (i : Fin (Δ.len + 1)) :
    ModuleCat.{u} ((Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) :=
  (ModuleCat.extendScalars (Algebra.Amitsur.vertex R A Δ i)).obj
    (ModuleCat.of A N)

private theorem vertex_base_eq (Δ : SimplexCategory) (i j : Fin (Δ.len + 1))
    (r : R) :
    Algebra.Amitsur.vertex R A Δ i (algebraMap R A r) =
      Algebra.Amitsur.vertex R A Δ j (algebraMap R A r) := by
  exact (Arrow.cechConerve.ι
    (Arrow.mk (CommAlgCat.ofHom (Algebra.ofId R A))) Δ i).hom.commutes r |>.trans
      ((Arrow.cechConerve.ι
        (Arrow.mk (CommAlgCat.ofHom (Algebra.ofId R A))) Δ j).hom.commutes r).symm

private theorem termAt_tmul_smul (_D : Module.DescentDatum R A N)
    (Δ : SimplexCategory) (j : Fin (Δ.len + 1))
    (b : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) (a : A) (n : N) :
    b ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ j] (a • n) =
      (Algebra.Amitsur.vertex R A Δ j a * b) ⊗ₜ[A,
        Algebra.Amitsur.vertex R A Δ j] n := by
  letI := Module.compHom ((Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
    (Algebra.Amitsur.vertex R A Δ j)
  exact TensorProduct.tmul_smul a b n

set_option backward.isDefEq.respectTransparency false in
/-- The generator map used to move scalar extension from vertex `i` to vertex `j`. -/
noncomputable def transitionGenerator (D : Module.DescentDatum R A N)
    (Δ : SimplexCategory) (i j : Fin (Δ.len + 1)) :
    ModuleCat.of A N ⟶
      (ModuleCat.restrictScalars (Algebra.Amitsur.vertex R A Δ i)).obj
        (termAt D Δ j) :=
  let q : A ⊗[R] N →ₗ[R]
      (ModuleCat.restrictScalars (algebraMap R A)).obj
        ((ModuleCat.restrictScalars (Algebra.Amitsur.vertex R A Δ j)).obj
          (termAt D Δ j)) :=
    TensorProduct.lift
      { toFun := fun a ↦
          { toFun := fun n ↦
              (ModuleCat.smul (termAt D Δ j) (Algebra.Amitsur.vertex R A Δ i a)).hom
                ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) ⊗ₜ[A,
                  Algebra.Amitsur.vertex R A Δ j] n)
            map_add' := by
              intro n m
              letI := Module.compHom ((Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
                (Algebra.Amitsur.vertex R A Δ j)
              change (Algebra.Amitsur.vertex R A Δ i a * 1) ⊗ₜ[A,
                  Algebra.Amitsur.vertex R A Δ j] (n + m) = _
              exact TensorProduct.tmul_add _ n m
            map_smul' := by
              intro r n
              change (Algebra.Amitsur.vertex R A Δ i a * 1) ⊗ₜ[A,
                  Algebra.Amitsur.vertex R A Δ j] (r • n) =
                (Algebra.Amitsur.vertex R A Δ j (algebraMap R A r) *
                  (Algebra.Amitsur.vertex R A Δ i a * 1)) ⊗ₜ[A,
                    Algebra.Amitsur.vertex R A Δ j] n
              rw [← IsScalarTower.algebraMap_smul A r n, termAt_tmul_smul D] }
        map_add' := by
          intro a b
          letI := Module.compHom ((Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
            (Algebra.Amitsur.vertex R A Δ j)
          apply LinearMap.ext
          intro n
          change (Algebra.Amitsur.vertex R A Δ i (a + b) * 1) ⊗ₜ[A,
              Algebra.Amitsur.vertex R A Δ j] n =
            (Algebra.Amitsur.vertex R A Δ i a * 1) ⊗ₜ[A,
                Algebra.Amitsur.vertex R A Δ j] n +
              (Algebra.Amitsur.vertex R A Δ i b * 1) ⊗ₜ[A,
                Algebra.Amitsur.vertex R A Δ j] n
          rw [map_add, add_mul, TensorProduct.add_tmul]
        map_smul' := by
          intro r a
          apply LinearMap.ext
          intro n
          change (Algebra.Amitsur.vertex R A Δ i (r • a) * 1) ⊗ₜ[A,
              Algebra.Amitsur.vertex R A Δ j] n =
            (Algebra.Amitsur.vertex R A Δ j (algebraMap R A r) *
              (Algebra.Amitsur.vertex R A Δ i a * 1)) ⊗ₜ[A,
                Algebra.Amitsur.vertex R A Δ j] n
          rw [Algebra.smul_def, map_mul, vertex_base_eq Δ i j r, mul_assoc] }
  ModuleCat.ofHom (X := ModuleCat.of A N)
    (Y := (ModuleCat.restrictScalars
      (Algebra.Amitsur.vertex R A Δ i)).obj (termAt D Δ j))
    { toFun := fun n ↦ q (D.equiv (n ⊗ₜ[R] (1 : A)))
      map_add' := by
        intro n m
        simp only [TensorProduct.add_tmul, map_add]
      map_smul' := by
        intro a n
        have hq (x : A ⊗[R] N) :
            q ((a ⊗ₜ[R] (1 : A) : A ⊗[R] A) • x) =
              (ModuleCat.smul (termAt D Δ j) (Algebra.Amitsur.vertex R A Δ i a)).hom
                (q x) := by
          induction x using TensorProduct.induction_on with
          | zero => simp [ModuleCat.smul]
          | add x y hx hy =>
            simp only [smul_add, map_add, hx, hy]
          | tmul b m =>
            rw [TensorProduct.Right.algebraModule_tmul_smul, one_smul]
            simp only [q, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
            change (Algebra.Amitsur.vertex R A Δ i (a * b) * 1) ⊗ₜ[A,
                Algebra.Amitsur.vertex R A Δ j] m =
              (Algebra.Amitsur.vertex R A Δ i a *
                (Algebra.Amitsur.vertex R A Δ i b * 1)) ⊗ₜ[A,
                  Algebra.Amitsur.vertex R A Δ j] m
            rw [map_mul, mul_assoc]
        have he := D.equiv.map_smul
          (a ⊗ₜ[R] (1 : A) : A ⊗[R] A) (n ⊗ₜ[R] (1 : A))
        simp only [TensorProduct.Right.algebraModule_tmul_smul, one_smul] at he
        change q (D.equiv ((a • n) ⊗ₜ[R] (1 : A))) =
          (ModuleCat.smul (termAt D Δ j) (Algebra.Amitsur.vertex R A Δ i a)).hom
            (q (D.equiv (n ⊗ₜ[R] (1 : A))))
        rw [he, hq] }

set_option backward.isDefEq.respectTransparency false in
/-- The inverse generator map used to move scalar extension from vertex `j` to vertex `i`. -/
noncomputable def transitionGeneratorInv (D : Module.DescentDatum R A N)
    (Δ : SimplexCategory) (i j : Fin (Δ.len + 1)) :
    ModuleCat.of A N ⟶
      (ModuleCat.restrictScalars (Algebra.Amitsur.vertex R A Δ j)).obj
        (termAt D Δ i) :=
  let q : N ⊗[R] A →ₗ[R]
      (ModuleCat.restrictScalars (algebraMap R A)).obj
        ((ModuleCat.restrictScalars (Algebra.Amitsur.vertex R A Δ i)).obj
          (termAt D Δ i)) :=
    TensorProduct.lift
      { toFun := fun n ↦
          { toFun := fun a ↦
              (ModuleCat.smul (termAt D Δ i) (Algebra.Amitsur.vertex R A Δ j a)).hom
                ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) ⊗ₜ[A,
                  Algebra.Amitsur.vertex R A Δ i] n)
            map_add' := by
              intro a b
              letI := Module.compHom ((Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
                (Algebra.Amitsur.vertex R A Δ i)
              change (Algebra.Amitsur.vertex R A Δ j (a + b) * 1) ⊗ₜ[A,
                  Algebra.Amitsur.vertex R A Δ i] n =
                (Algebra.Amitsur.vertex R A Δ j a * 1) ⊗ₜ[A,
                    Algebra.Amitsur.vertex R A Δ i] n +
                  (Algebra.Amitsur.vertex R A Δ j b * 1) ⊗ₜ[A,
                    Algebra.Amitsur.vertex R A Δ i] n
              rw [map_add, add_mul, TensorProduct.add_tmul]
            map_smul' := by
              intro r a
              change (Algebra.Amitsur.vertex R A Δ j (r • a) * 1) ⊗ₜ[A,
                  Algebra.Amitsur.vertex R A Δ i] n =
                (Algebra.Amitsur.vertex R A Δ i (algebraMap R A r) *
                  (Algebra.Amitsur.vertex R A Δ j a * 1)) ⊗ₜ[A,
                    Algebra.Amitsur.vertex R A Δ i] n
              rw [Algebra.smul_def, map_mul, vertex_base_eq Δ j i r, mul_assoc] }
        map_add' := by
          intro n m
          letI := Module.compHom ((Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
            (Algebra.Amitsur.vertex R A Δ i)
          apply LinearMap.ext
          intro a
          change (Algebra.Amitsur.vertex R A Δ j a * 1) ⊗ₜ[A,
              Algebra.Amitsur.vertex R A Δ i] (n + m) = _
          exact TensorProduct.tmul_add _ n m
        map_smul' := by
          intro r n
          apply LinearMap.ext
          intro a
          change (Algebra.Amitsur.vertex R A Δ j a * 1) ⊗ₜ[A,
              Algebra.Amitsur.vertex R A Δ i] (r • n) =
            (Algebra.Amitsur.vertex R A Δ i (algebraMap R A r) *
              (Algebra.Amitsur.vertex R A Δ j a * 1)) ⊗ₜ[A,
                Algebra.Amitsur.vertex R A Δ i] n
          rw [← IsScalarTower.algebraMap_smul A r n, termAt_tmul_smul D] }
  ModuleCat.ofHom (X := ModuleCat.of A N)
    (Y := (ModuleCat.restrictScalars
      (Algebra.Amitsur.vertex R A Δ j)).obj (termAt D Δ i))
    { toFun := fun n ↦ q (D.equiv.symm ((1 : A) ⊗ₜ[R] n))
      map_add' := by
        intro n m
        simp only [TensorProduct.tmul_add, map_add]
      map_smul' := by
        intro a n
        have hq (x : N ⊗[R] A) :
            q (((1 : A) ⊗ₜ[R] a : A ⊗[R] A) • x) =
              (ModuleCat.smul (termAt D Δ i) (Algebra.Amitsur.vertex R A Δ j a)).hom
                (q x) := by
          induction x using TensorProduct.induction_on with
          | zero => simp [ModuleCat.smul]
          | add x y hx hy =>
            simp only [smul_add, map_add, hx, hy]
          | tmul m b =>
            rw [TensorProduct.Right.algebraModule_tmul_smul, one_smul]
            simp only [q, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
            change (Algebra.Amitsur.vertex R A Δ j (a * b) * 1) ⊗ₜ[A,
                Algebra.Amitsur.vertex R A Δ i] m =
              (Algebra.Amitsur.vertex R A Δ j a *
                (Algebra.Amitsur.vertex R A Δ j b * 1)) ⊗ₜ[A,
                  Algebra.Amitsur.vertex R A Δ i] m
            rw [map_mul, mul_assoc]
        have he := D.equiv.symm.map_smul
          ((1 : A) ⊗ₜ[R] a : A ⊗[R] A) ((1 : A) ⊗ₜ[R] n)
        simp only [TensorProduct.Right.algebraModule_tmul_smul, one_smul] at he
        change q (D.equiv.symm ((1 : A) ⊗ₜ[R] (a • n))) =
          (ModuleCat.smul (termAt D Δ i) (Algebra.Amitsur.vertex R A Δ j a)).hom
            (q (D.equiv.symm ((1 : A) ⊗ₜ[R] n)))
        rw [he, hq] }

set_option backward.isDefEq.respectTransparency false in
/-- Reindex the last-vertex module along a simplex morphism. -/
noncomputable def reindexLast (D : Module.DescentDatum R A N)
    {Δ Γ : SimplexCategory} (β : Δ ⟶ Γ) :
    termAt D Δ (Fin.last Δ.len) ⟶
      (ModuleCat.restrictScalars
        ((Algebra.Amitsur.cosimplicialCommRing R A).map β).hom).obj
          (termAt D Γ (β.toOrderHom (Fin.last Δ.len))) :=
  let target :=
    (ModuleCat.restrictScalars
      ((Algebra.Amitsur.cosimplicialCommRing R A).map β).hom).obj
        (termAt D Γ (β.toOrderHom (Fin.last Δ.len)))
  let generator : ModuleCat.of A N ⟶
      (ModuleCat.restrictScalars
        (Algebra.Amitsur.vertex R A Δ (Fin.last Δ.len))).obj target :=
    ModuleCat.ofHom (X := ModuleCat.of A N)
      (Y := (ModuleCat.restrictScalars
        (Algebra.Amitsur.vertex R A Δ (Fin.last Δ.len))).obj target)
      { toFun := fun n ↦
          (1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Γ) ⊗ₜ[A,
            Algebra.Amitsur.vertex R A Γ
              (β.toOrderHom (Fin.last Δ.len))] n
        map_add' := by
          intro n m
          exact TensorProduct.tmul_add _ n m
        map_smul' := by
          intro a n
          change (1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Γ) ⊗ₜ[A,
              Algebra.Amitsur.vertex R A Γ (β.toOrderHom (Fin.last Δ.len))] (a • n) =
            (((Algebra.Amitsur.cosimplicialCommRing R A).map β).hom
              (Algebra.Amitsur.vertex R A Δ (Fin.last Δ.len) a) * 1) ⊗ₜ[A,
                Algebra.Amitsur.vertex R A Γ (β.toOrderHom (Fin.last Δ.len))] n
          rw [termAt_tmul_smul D]
          exact congrArg (fun b ↦ (b * 1) ⊗ₜ[A,
            Algebra.Amitsur.vertex R A Γ (β.toOrderHom (Fin.last Δ.len))] n)
              (DFunLike.congr_fun (Algebra.Amitsur.vertex_map β (Fin.last Δ.len)) a) }
  ((ModuleCat.extendRestrictScalarsAdj
    (Algebra.Amitsur.vertex R A Δ (Fin.last Δ.len))).homEquiv _ _).symm generator

set_option backward.isDefEq.respectTransparency false in
private theorem extend_homEquiv_symm_tmul {S T : Type u} [CommRing S] [CommRing T] (f : S →+* T)
    (M : ModuleCat.{u} S) (P : ModuleCat.{u} T)
    (g : M ⟶ (ModuleCat.restrictScalars f).obj P) (t : T) (m : M) :
    ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm g
        (t ⊗ₜ[S,f] m) = (t • (g m : P) : P) := by
  have hg : ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm g
      ((1 : T) ⊗ₜ[S,f] m) = g m := by
    rw [← ModuleCat.extendRestrictScalarsAdj_homEquiv_apply,
      Equiv.apply_symm_apply]
  calc
    _ = ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm g
        (t • ((1 : T) ⊗ₜ[S,f] m)) := by
      rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
    _ = _ := by rw [map_smul, hg]

set_option backward.isDefEq.respectTransparency false in
private theorem transitionGenerator_lift (D : Module.DescentDatum R A N)
    (Δ : SimplexCategory) (i j : Fin (Δ.len + 1)) :
    ∃ q : A ⊗[R] N →ₗ[R]
        (ModuleCat.restrictScalars (algebraMap R A)).obj
          ((ModuleCat.restrictScalars (Algebra.Amitsur.vertex R A Δ j)).obj
            (termAt D Δ j)),
      (∀ a n, q (a ⊗ₜ[R] n) =
        (Algebra.Amitsur.vertex R A Δ i a) ⊗ₜ[A,
          Algebra.Amitsur.vertex R A Δ j] n) ∧
      (∀ n, transitionGenerator D Δ i j n = q (D.equiv (n ⊗ₜ[R] (1 : A)))) := by
  unfold transitionGenerator
  extract_lets q
  refine ⟨q, ?_, ?_⟩
  · intro a n
    simp only [q, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
    change (Algebra.Amitsur.vertex R A Δ i a * 1) ⊗ₜ[A,
      Algebra.Amitsur.vertex R A Δ j] n = _
    rw [mul_one]
  · intro n
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem transitionGeneratorInv_lift (D : Module.DescentDatum R A N)
    (Δ : SimplexCategory) (i j : Fin (Δ.len + 1)) :
    ∃ q : N ⊗[R] A →ₗ[R]
        (ModuleCat.restrictScalars (algebraMap R A)).obj
          ((ModuleCat.restrictScalars (Algebra.Amitsur.vertex R A Δ i)).obj
            (termAt D Δ i)),
      (∀ n a, q (n ⊗ₜ[R] a) =
        (Algebra.Amitsur.vertex R A Δ j a) ⊗ₜ[A,
          Algebra.Amitsur.vertex R A Δ i] n) ∧
      (∀ n, transitionGeneratorInv D Δ i j n = q (D.equiv.symm ((1 : A) ⊗ₜ[R] n))) := by
  unfold transitionGeneratorInv
  extract_lets q
  refine ⟨q, ?_, ?_⟩
  · intro n a
    simp only [q, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
    change (Algebra.Amitsur.vertex R A Δ j a * 1) ⊗ₜ[A,
      Algebra.Amitsur.vertex R A Δ i] n = _
    rw [mul_one]
  · intro n
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem transitionTensor_smul (D : Module.DescentDatum R A N)
    (Δ : SimplexCategory) (i j : Fin (Δ.len + 1))
    (q : A ⊗[R] N →ₗ[R]
      (ModuleCat.restrictScalars (algebraMap R A)).obj
        ((ModuleCat.restrictScalars (Algebra.Amitsur.vertex R A Δ j)).obj
          (termAt D Δ j)))
    (hq : ∀ a n, q (a ⊗ₜ[R] n) = Algebra.Amitsur.vertex R A Δ i a ⊗ₜ[A,
      Algebra.Amitsur.vertex R A Δ j] n)
    (a b : A) (x : A ⊗[R] N) :
    q ((a ⊗ₜ[R] b : A ⊗[R] A) • x) =
      (ModuleCat.smul (termAt D Δ j)
        (Algebra.Amitsur.vertex R A Δ i a * Algebra.Amitsur.vertex R A Δ j b)).hom
          (q x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [ModuleCat.smul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul c n =>
    rw [TensorProduct.Right.algebraModule_tmul_smul, hq, termAt_tmul_smul D, hq]
    change (Algebra.Amitsur.vertex R A Δ j b *
        Algebra.Amitsur.vertex R A Δ i (a * c)) ⊗ₜ[A,
          Algebra.Amitsur.vertex R A Δ j] n =
      ((Algebra.Amitsur.vertex R A Δ i a * Algebra.Amitsur.vertex R A Δ j b) *
        Algebra.Amitsur.vertex R A Δ i c) ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ j] n
    rw [map_mul]
    congr 1
    ac_rfl

set_option backward.isDefEq.respectTransparency false in
private theorem transitionTensorInv_smul (D : Module.DescentDatum R A N)
    (Δ : SimplexCategory) (i j : Fin (Δ.len + 1))
    (q : N ⊗[R] A →ₗ[R]
      (ModuleCat.restrictScalars (algebraMap R A)).obj
        ((ModuleCat.restrictScalars (Algebra.Amitsur.vertex R A Δ i)).obj
          (termAt D Δ i)))
    (hq : ∀ n a, q (n ⊗ₜ[R] a) = Algebra.Amitsur.vertex R A Δ j a ⊗ₜ[A,
      Algebra.Amitsur.vertex R A Δ i] n)
    (a b : A) (x : N ⊗[R] A) :
    q ((a ⊗ₜ[R] b : A ⊗[R] A) • x) =
      (ModuleCat.smul (termAt D Δ i)
        (Algebra.Amitsur.vertex R A Δ i a * Algebra.Amitsur.vertex R A Δ j b)).hom
          (q x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [ModuleCat.smul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul n c =>
    rw [TensorProduct.Right.algebraModule_tmul_smul, hq, termAt_tmul_smul D, hq]
    change (Algebra.Amitsur.vertex R A Δ i a *
        Algebra.Amitsur.vertex R A Δ j (b * c)) ⊗ₜ[A,
          Algebra.Amitsur.vertex R A Δ i] n =
      ((Algebra.Amitsur.vertex R A Δ i a * Algebra.Amitsur.vertex R A Δ j b) *
        Algebra.Amitsur.vertex R A Δ j c) ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ i] n
    rw [map_mul, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem transition_inverse (D : Module.DescentDatum R A N)
    (Δ : SimplexCategory) (i j : Fin (Δ.len + 1)) :
    let h := ((ModuleCat.extendRestrictScalarsAdj
      (Algebra.Amitsur.vertex R A Δ i)).homEquiv _ _).symm
        (transitionGenerator D Δ i j)
    let k := ((ModuleCat.extendRestrictScalarsAdj
      (Algebra.Amitsur.vertex R A Δ j)).homEquiv _ _).symm
        (transitionGeneratorInv D Δ i j)
    h ≫ k = 𝟙 _ ∧ k ≫ h = 𝟙 _ := by
  let h := ((ModuleCat.extendRestrictScalarsAdj
    (Algebra.Amitsur.vertex R A Δ i)).homEquiv _ _).symm
      (transitionGenerator D Δ i j)
  let k := ((ModuleCat.extendRestrictScalarsAdj
    (Algebra.Amitsur.vertex R A Δ j)).homEquiv _ _).symm
      (transitionGeneratorInv D Δ i j)
  change h ≫ k = 𝟙 _ ∧ k ≫ h = 𝟙 _
  obtain ⟨q, hq, hgen⟩ := transitionGenerator_lift D Δ i j
  obtain ⟨r, hr, hgeninv⟩ := transitionGeneratorInv_lift D Δ i j
  have hh (n : N) : h ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
      ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ i] n) = q (D.equiv (n ⊗ₜ[R] (1 : A))) := by
    rw [← hgen n]
    simpa only [one_smul] using extend_homEquiv_symm_tmul
      (Algebra.Amitsur.vertex R A Δ i) (ModuleCat.of A N) (termAt D Δ j)
      (transitionGenerator D Δ i j) (1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) n
  have hk (n : N) : k ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
      ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ j] n) = r (D.equiv.symm ((1 : A) ⊗ₜ[R] n)) := by
    rw [← hgeninv n]
    simpa only [one_smul] using extend_homEquiv_symm_tmul
      (Algebra.Amitsur.vertex R A Δ j) (ModuleCat.of A N) (termAt D Δ i)
      (transitionGeneratorInv D Δ i j) (1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) n
  have h_r (x : N ⊗[R] A) : h (r x) = q (D.equiv x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul n a =>
      have he : D.equiv (n ⊗ₜ[R] a) =
          ((1 : A) ⊗ₜ[R] a : A ⊗[R] A) • D.equiv (n ⊗ₜ[R] (1 : A)) := by
        simpa only [TensorProduct.Right.algebraModule_tmul_smul,
          one_smul, smul_eq_mul, mul_one] using
            D.equiv.map_smul ((1 : A) ⊗ₜ[R] a : A ⊗[R] A) (n ⊗ₜ[R] (1 : A))
      rw [hr, he, transitionTensor_smul D Δ i j q hq]
      simp only [map_one, one_mul]
      have hl := h.hom.map_smul (Algebra.Amitsur.vertex R A Δ j a)
        ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) ⊗ₜ[A,
          Algebra.Amitsur.vertex R A Δ i] n)
      change h ((Algebra.Amitsur.vertex R A Δ j a * 1) ⊗ₜ[A,
          Algebra.Amitsur.vertex R A Δ i] n) =
        (ModuleCat.smul (termAt D Δ j) (Algebra.Amitsur.vertex R A Δ j a)).hom
          (h ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) ⊗ₜ[A,
            Algebra.Amitsur.vertex R A Δ i] n)) at hl
      simpa only [mul_one, hh] using hl
  have k_q (x : A ⊗[R] N) : k (q x) = r (D.equiv.symm x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a n =>
      have he : D.equiv.symm (a ⊗ₜ[R] n) =
          (a ⊗ₜ[R] (1 : A) : A ⊗[R] A) • D.equiv.symm ((1 : A) ⊗ₜ[R] n) := by
        simpa only [TensorProduct.Right.algebraModule_tmul_smul,
          one_smul, smul_eq_mul, mul_one] using
            D.equiv.symm.map_smul (a ⊗ₜ[R] (1 : A) : A ⊗[R] A) ((1 : A) ⊗ₜ[R] n)
      rw [hq, he, transitionTensorInv_smul D Δ i j r hr]
      simp only [map_one, mul_one]
      have hl := k.hom.map_smul (Algebra.Amitsur.vertex R A Δ i a)
        ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) ⊗ₜ[A,
          Algebra.Amitsur.vertex R A Δ j] n)
      change k ((Algebra.Amitsur.vertex R A Δ i a * 1) ⊗ₜ[A,
          Algebra.Amitsur.vertex R A Δ j] n) =
        (ModuleCat.smul (termAt D Δ i) (Algebra.Amitsur.vertex R A Δ i a)).hom
          (k ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) ⊗ₜ[A,
            Algebra.Amitsur.vertex R A Δ j] n)) at hl
      simpa only [mul_one, hk] using hl
  constructor
  · apply ExtendScalars.hom_ext
    intro n
    change k (h ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) ⊗ₜ[A,
      Algebra.Amitsur.vertex R A Δ i] n)) = _
    rw [hh, k_q, D.equiv.symm_apply_apply, hr, map_one]
    rfl
  · apply ExtendScalars.hom_ext
    intro n
    change h (k ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) ⊗ₜ[A,
      Algebra.Amitsur.vertex R A Δ j] n)) = _
    rw [hk, h_r, D.equiv.apply_symm_apply, hq, map_one]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem transition_comp (D : Module.DescentDatum R A N)
    (Δ : SimplexCategory) (i j k : Fin (Δ.len + 1))
    (h : termAt D Δ i ⟶ termAt D Δ j)
    (h' : termAt D Δ j ⟶ termAt D Δ k)
    (h'' : termAt D Δ i ⟶ termAt D Δ k)
    (hh : ∀ n, h ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
      ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ i] n) = transitionGenerator D Δ i j n)
    (hh' : ∀ n, h' ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
      ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ j] n) = transitionGenerator D Δ j k n)
    (hh'' : ∀ n, h'' ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
      ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ i] n) = transitionGenerator D Δ i k n) :
    h ≫ h' = h'' := by
  obtain ⟨qij, hqij, hgenij⟩ := transitionGenerator_lift D Δ i j
  obtain ⟨qjk, hqjk, hgenjk⟩ := transitionGenerator_lift D Δ j k
  obtain ⟨qik, hqik, hgenik⟩ := transitionGenerator_lift D Δ i k
  let T := (ModuleCat.restrictScalars (algebraMap R A)).obj
    ((ModuleCat.restrictScalars (Algebra.Amitsur.vertex R A Δ k)).obj (termAt D Δ k))
  letI : Module ((Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) T :=
    (termAt D Δ k).isModule
  let act : A →ₗ[R] T →ₗ[R] T :=
    { toFun := fun a ↦
        { toFun := fun x ↦
            (ModuleCat.smul (termAt D Δ k) (Algebra.Amitsur.vertex R A Δ i a)).hom x
          map_add' := by
            intro x y
            exact smul_add _ _ _
          map_smul' := by
            intro r x
            change (Algebra.Amitsur.vertex R A Δ i a •
                (Algebra.Amitsur.vertex R A Δ k (algebraMap R A r) • x) : T) =
              Algebra.Amitsur.vertex R A Δ k (algebraMap R A r) •
                (Algebra.Amitsur.vertex R A Δ i a • x)
            exact smul_comm _ _ _ }
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro x
        change (Algebra.Amitsur.vertex R A Δ i (a + b) • x : T) =
          Algebra.Amitsur.vertex R A Δ i a • x + Algebra.Amitsur.vertex R A Δ i b • x
        rw [map_add, add_smul]
      map_smul' := by
        intro r a
        apply LinearMap.ext
        intro x
        change (Algebra.Amitsur.vertex R A Δ i (r • a) • x : T) =
          Algebra.Amitsur.vertex R A Δ k (algebraMap R A r) •
            (Algebra.Amitsur.vertex R A Δ i a • x)
        rw [Algebra.smul_def, map_mul, vertex_base_eq Δ i k r, mul_smul] }
  let t := (TensorProduct.lift (act.compl₂ qjk)).comp
    (TensorProduct.assoc R A A N).toLinearMap
  have hz (a : A) (z : A ⊗[R] N) :
      t ((TensorProduct.assoc R A A N).symm (a ⊗ₜ[R] z)) =
        (ModuleCat.smul (termAt D Δ k) (Algebra.Amitsur.vertex R A Δ i a)).hom
          (qjk z) := by
    change TensorProduct.lift (act.compl₂ qjk)
      ((TensorProduct.assoc R A A N) ((TensorProduct.assoc R A A N).symm (a ⊗ₜ[R] z))) = _
    rw [LinearEquiv.apply_symm_apply, TensorProduct.lift.tmul]
    rfl
  have ht (a b : A) (n : N) :
      t ((a ⊗ₜ[R] b) ⊗ₜ[R] n) =
        (Algebra.Amitsur.vertex R A Δ i a * Algebra.Amitsur.vertex R A Δ j b)
          ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ k] n := by
    rw [← TensorProduct.assoc_symm_tmul, hz, hqjk]
    rfl
  have hleft (x : A ⊗[R] N) :
      t (extend12 D.equiv (x ⊗ₜ[R] (1 : A))) = h' (qij x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul a n =>
      rw [extend12_tmul, hz, hqij]
      have hl := h'.hom.map_smul (Algebra.Amitsur.vertex R A Δ i a)
        ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) ⊗ₜ[A,
          Algebra.Amitsur.vertex R A Δ j] n)
      change h' ((Algebra.Amitsur.vertex R A Δ i a * 1) ⊗ₜ[A,
          Algebra.Amitsur.vertex R A Δ j] n) =
        (ModuleCat.smul (termAt D Δ k) (Algebra.Amitsur.vertex R A Δ i a)).hom
          (h' ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) ⊗ₜ[A,
            Algebra.Amitsur.vertex R A Δ j] n)) at hl
      simpa only [mul_one, hh', hgenjk] using hl.symm
  have hright (x : A ⊗[R] N) :
      t ((TensorProduct.assoc R A A N).symm
        (TensorProduct.map (LinearMap.id : A →ₗ[R] A)
          (TensorProduct.comm R N A).toLinearMap
          ((TensorProduct.assoc R A N A) (x ⊗ₜ[R] (1 : A))))) = qik x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul a n => simp [ht, hqik]
  apply ExtendScalars.hom_ext
  intro n
  change h' (h ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) ⊗ₜ[A,
    Algebra.Amitsur.vertex R A Δ i] n)) = h'' _
  rw [hh, hh'', hgenij, hgenik]
  have hc := congrArg t (D.cocycle_apply ((n ⊗ₜ[R] (1 : A)) ⊗ₜ[R] (1 : A)))
  rw [extend01_tmul, extend02_tmul, hleft, hright] at hc
  exact hc

/-- The descent equivalence transported to one degree moves a vertex module to the last one. -/
noncomputable def transitionToLast (D : Module.DescentDatum R A N)
    (Γ : SimplexCategory) (i : Fin (Γ.len + 1)) :
    termAt D Γ i ≅ termAt D Γ (Fin.last Γ.len) where
  hom := ((ModuleCat.extendRestrictScalarsAdj
    (Algebra.Amitsur.vertex R A Γ i)).homEquiv _ _).symm
      (transitionGenerator D Γ i (Fin.last Γ.len))
  inv := ((ModuleCat.extendRestrictScalarsAdj
    (Algebra.Amitsur.vertex R A Γ (Fin.last Γ.len))).homEquiv _ _).symm
      (transitionGeneratorInv D Γ i (Fin.last Γ.len))
  hom_inv_id := by exact (transition_inverse D Γ i (Fin.last Γ.len)).1
  inv_hom_id := by exact (transition_inverse D Γ i (Fin.last Γ.len)).2

set_option backward.isDefEq.respectTransparency false in
private theorem transitionToLast_one_tmul (D : Module.DescentDatum R A N)
    (Δ : SimplexCategory) (i : Fin (Δ.len + 1)) (n : N) :
    (transitionToLast D Δ i).hom
      ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
        ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ i] n) =
      transitionGenerator D Δ i (Fin.last Δ.len) n := by
  dsimp only [transitionToLast]
  have ht := extend_homEquiv_symm_tmul
    (Algebra.Amitsur.vertex R A Δ i) (ModuleCat.of A N) (termAt D Δ (Fin.last Δ.len))
    (transitionGenerator D Δ i (Fin.last Δ.len))
    (1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) n
  rw [one_smul] at ht
  exact ht

set_option backward.isDefEq.respectTransparency false in
private theorem transitionGenerator_last (D : Module.DescentDatum R A N)
    (Δ : SimplexCategory) (n : N) :
    transitionGenerator D Δ (Fin.last Δ.len) (Fin.last Δ.len) n =
      (1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
        ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ (Fin.last Δ.len)] n := by
  let I := transitionToLast D Δ (Fin.last Δ.len)
  have hp : I.hom ≫ I.hom = I.hom :=
    transition_comp D Δ _ _ _ I.hom I.hom I.hom
      (transitionToLast_one_tmul D Δ _) (transitionToLast_one_tmul D Δ _)
      (transitionToLast_one_tmul D Δ _)
  have hid : I.hom = 𝟙 _ := by
    have hc := congrArg (fun f ↦ I.inv ≫ f) hp
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using hc
  have hn := congrArg (fun f ↦ f
    ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) ⊗ₜ[A,
      Algebra.Amitsur.vertex R A Δ (Fin.last Δ.len)] n)) hid
  change I.hom ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) ⊗ₜ[A,
    Algebra.Amitsur.vertex R A Δ (Fin.last Δ.len)] n) = _ at hn
  rw [transitionToLast_one_tmul] at hn
  exact hn

/-- A simplex morphism acts by reindexing and then moving to the last vertex. -/
noncomputable def structureMap (D : Module.DescentDatum R A N)
    {Δ Γ : SimplexCategory} (β : Δ ⟶ Γ) :
    termAt D Δ (Fin.last Δ.len) ⟶
      (ModuleCat.restrictScalars
        ((Algebra.Amitsur.cosimplicialCommRing R A).map β).hom).obj
          (termAt D Γ (Fin.last Γ.len)) :=
  reindexLast D β ≫
    (ModuleCat.restrictScalars
      ((Algebra.Amitsur.cosimplicialCommRing R A).map β).hom).map
        (transitionToLast D Γ (β.toOrderHom (Fin.last Δ.len))).hom

set_option backward.isDefEq.respectTransparency false in
private theorem reindexLast_one_tmul (D : Module.DescentDatum R A N)
    {Δ Γ : SimplexCategory} (β : Δ ⟶ Γ) (n : N) :
    reindexLast D β ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
      ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ (Fin.last Δ.len)] n) =
        (1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Γ) ⊗ₜ[A,
          Algebra.Amitsur.vertex R A Γ (β.toOrderHom (Fin.last Δ.len))] n := by
  unfold reindexLast
  extract_lets target generator
  have ht := extend_homEquiv_symm_tmul
    (Algebra.Amitsur.vertex R A Δ (Fin.last Δ.len)) (ModuleCat.of A N)
    target generator (1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) n
  rw [one_smul] at ht
  convert ht using 1 <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem structureMap_one_tmul (D : Module.DescentDatum R A N)
    {Δ Γ : SimplexCategory} (β : Δ ⟶ Γ) (n : N) :
    structureMap D β ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
      ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ (Fin.last Δ.len)] n) =
        transitionGenerator D Γ (β.toOrderHom (Fin.last Δ.len)) (Fin.last Γ.len) n := by
  change (transitionToLast D Γ (β.toOrderHom (Fin.last Δ.len))).hom
    (reindexLast D β ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
      ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ (Fin.last Δ.len)] n)) = _
  rw [reindexLast_one_tmul]
  exact transitionToLast_one_tmul D Γ (β.toOrderHom (Fin.last Δ.len)) n

set_option backward.isDefEq.respectTransparency false in
private theorem structureMap_tmul (D : Module.DescentDatum R A N)
    {Δ Γ : SimplexCategory} (β : Δ ⟶ Γ)
    (b : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ) (n : N) :
    structureMap D β (b ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ (Fin.last Δ.len)] n) =
      (ModuleCat.smul (termAt D Γ (Fin.last Γ.len))
        (((Algebra.Amitsur.cosimplicialCommRing R A).map β).hom b)).hom
          (transitionGenerator D Γ (β.toOrderHom (Fin.last Δ.len)) (Fin.last Γ.len) n) := by
  have hl := (structureMap D β).hom.map_smul b
    ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
      ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ (Fin.last Δ.len)] n)
  change structureMap D β ((b * 1) ⊗ₜ[A,
      Algebra.Amitsur.vertex R A Δ (Fin.last Δ.len)] n) =
    (ModuleCat.smul (termAt D Γ (Fin.last Γ.len))
      (((Algebra.Amitsur.cosimplicialCommRing R A).map β).hom b)).hom
        (structureMap D β ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
          ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ (Fin.last Δ.len)] n)) at hl
  rw [mul_one, structureMap_one_tmul D β n] at hl
  exact hl

set_option backward.isDefEq.respectTransparency false in
private theorem structureMap_comp (D : Module.DescentDatum R A N)
    {Δ Γ Ω : SimplexCategory} (β : Δ ⟶ Γ) (γ : Γ ⟶ Ω) (n : N) :
    structureMap D (β ≫ γ)
        ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
          ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ (Fin.last Δ.len)] n) =
      structureMap D γ (structureMap D β
        ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Δ)
          ⊗ₜ[A, Algebra.Amitsur.vertex R A Δ (Fin.last Δ.len)] n)) := by
  let i := β.toOrderHom (Fin.last Δ.len)
  let ii := γ.toOrderHom i
  let jj := γ.toOrderHom (Fin.last Γ.len)
  let H := ((ModuleCat.extendRestrictScalarsAdj
    (Algebra.Amitsur.vertex R A Ω ii)).homEquiv _ _).symm
      (transitionGenerator D Ω ii jj)
  have hH (m : N) : H
      ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Ω)
        ⊗ₜ[A, Algebra.Amitsur.vertex R A Ω ii] m) =
      transitionGenerator D Ω ii jj m := by
    simpa only [one_smul] using extend_homEquiv_symm_tmul
      (Algebra.Amitsur.vertex R A Ω ii) (ModuleCat.of A N) (termAt D Ω jj)
      (transitionGenerator D Ω ii jj)
      (1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Ω) m
  have hc : H ≫ (transitionToLast D Ω jj).hom = (transitionToLast D Ω ii).hom :=
    transition_comp D Ω ii jj (Fin.last Ω.len) H _ _ hH
      (transitionToLast_one_tmul D Ω jj) (transitionToLast_one_tmul D Ω ii)
  obtain ⟨q, hq, hgen⟩ := transitionGenerator_lift D Γ i (Fin.last Γ.len)
  obtain ⟨q', hq', hgen'⟩ := transitionGenerator_lift D Ω ii jj
  have hqmap (x : A ⊗[R] N) :
      structureMap D γ (q x) = (transitionToLast D Ω jj).hom (q' x) := by
    induction x using TensorProduct.induction_on with
    | zero =>
      simp
      exact (structureMap D γ).hom.map_zero
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a m =>
      rw [hq, structureMap_tmul, hq']
      have hv : ((Algebra.Amitsur.cosimplicialCommRing R A).map γ).hom
          (Algebra.Amitsur.vertex R A Γ i a) = Algebra.Amitsur.vertex R A Ω ii a :=
        (DFunLike.congr_fun (Algebra.Amitsur.vertex_map γ i) a).symm
      rw [hv]
      have hl := (transitionToLast D Ω jj).hom.hom.map_smul
        (Algebra.Amitsur.vertex R A Ω ii a)
        ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Ω)
          ⊗ₜ[A, Algebra.Amitsur.vertex R A Ω jj] m)
      change (transitionToLast D Ω jj).hom
          ((Algebra.Amitsur.vertex R A Ω ii a * 1)
            ⊗ₜ[A, Algebra.Amitsur.vertex R A Ω jj] m) =
        (ModuleCat.smul (termAt D Ω (Fin.last Ω.len))
          (Algebra.Amitsur.vertex R A Ω ii a)).hom
            ((transitionToLast D Ω jj).hom
              ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Ω)
                ⊗ₜ[A, Algebra.Amitsur.vertex R A Ω jj] m)) at hl
      rw [mul_one, transitionToLast_one_tmul D Ω jj m] at hl
      exact hl.symm
  rw [structureMap_one_tmul, structureMap_one_tmul]
  change transitionGenerator D Ω ii (Fin.last Ω.len) n =
    structureMap D γ (transitionGenerator D Γ i (Fin.last Γ.len) n)
  rw [hgen, hqmap, ← hgen' n, ← hH n, ← transitionToLast_one_tmul D Ω ii n]
  exact (congrArg (fun f ↦ f
    ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj Ω)
      ⊗ₜ[A, Algebra.Amitsur.vertex R A Ω ii] n)) hc).symm

set_option backward.isDefEq.respectTransparency false in
private theorem transitionGenerator_naturality
    {D : Module.DescentDatum R A N} {D' : Module.DescentDatum R A N'} (f : Hom D D')
    (Δ : SimplexCategory) (i j : Fin (Δ.len + 1)) (n : N) :
    (ModuleCat.extendScalars (Algebra.Amitsur.vertex R A Δ j)).map
        (ModuleCat.ofHom f.hom) (transitionGenerator D Δ i j n) =
      transitionGenerator D' Δ i j (f.hom n) := by
  obtain ⟨q, hq, hgen⟩ := transitionGenerator_lift D Δ i j
  obtain ⟨q', hq', hgen'⟩ := transitionGenerator_lift D' Δ i j
  have hqq (x : A ⊗[R] N) :
      (ModuleCat.extendScalars (Algebra.Amitsur.vertex R A Δ j)).map
          (ModuleCat.ofHom f.hom) (q x) = q' (mapSecond f.hom x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a n =>
      rw [hq, mapSecond_tmul, hq']
      rfl
  have hf := DFunLike.congr_fun f.comm (n ⊗ₜ[R] (1 : A))
  change D'.equiv (mapFirst f.hom (n ⊗ₜ[R] (1 : A))) =
    mapSecond f.hom (D.equiv (n ⊗ₜ[R] (1 : A))) at hf
  rw [mapFirst_tmul] at hf
  rw [hgen, hgen', hqq, ← hf]

set_option backward.isDefEq.respectTransparency false in
/-- The module over the Amitsur cosimplicial ring determined by a descent datum. -/
noncomputable def cosimplicial (D : Module.DescentDatum R A N) :
    Algebra.Amitsur.CosimplicialModule R A where
  obj X := termAt D (unop (unop X)) (Fin.last (unop (unop X)).len)
  map f := structureMap D f.unop.unop
  map_id := by
    intro X
    apply ExtendScalars.hom_ext
    intro n
    change structureMap D (𝟙 (unop (unop X)))
      ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj (unop (unop X)))
        ⊗ₜ[A, Algebra.Amitsur.vertex R A (unop (unop X))
          (Fin.last (unop (unop X)).len)] n) = _
    rw [structureMap_one_tmul]
    change transitionGenerator D (unop (unop X))
      (Fin.last (unop (unop X)).len) (Fin.last (unop (unop X)).len) n = _
    rw [transitionGenerator_last]
    rfl
  map_comp := by
    intro X Y Z β γ
    apply ExtendScalars.hom_ext
    intro n
    change structureMap D (β.unop.unop ≫ γ.unop.unop)
        ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj (unop (unop X)))
          ⊗ₜ[A, Algebra.Amitsur.vertex R A (unop (unop X))
            (Fin.last (unop (unop X)).len)] n) =
      structureMap D γ.unop.unop (structureMap D β.unop.unop
        ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj (unop (unop X)))
          ⊗ₜ[A, Algebra.Amitsur.vertex R A (unop (unop X))
            (Fin.last (unop (unop X)).len)] n))
    exact structureMap_comp D β.unop.unop γ.unop.unop n

/-- Evaluation of the associated cosimplicial module is the last-vertex term `N_{n,n}`. -/
theorem cosimplicial_obj (D : Module.DescentDatum R A N)
    (Δ : SimplexCategory) :
    Algebra.Amitsur.CosimplicialModule.eval R A (cosimplicial D) Δ =
      termAt D Δ (Fin.last Δ.len) := rfl

/-- The structure map is the descent transition after the canonical reindexing map. -/
theorem cosimplicial_map (D : Module.DescentDatum R A N)
    {Δ Γ : SimplexCategory} (β : Δ ⟶ Γ) :
    Algebra.Amitsur.CosimplicialModule.map R A (cosimplicial D) β =
      structureMap D β := rfl

namespace Hom

variable {D : Module.DescentDatum R A N} {D' : Module.DescentDatum R A N'}

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of descent data induces a morphism of the associated cosimplicial modules. -/
noncomputable def cosimplicial (f : Hom D D') :
    D.cosimplicial ⟶ D'.cosimplicial where
  app X := (ModuleCat.extendScalars
    (Algebra.Amitsur.vertex R A (unop (unop X))
      (Fin.last (unop (unop X)).len))).map (ModuleCat.ofHom f.hom)
  naturality := by
    intro X Y β
    apply ExtendScalars.hom_ext
    intro n
    change (ModuleCat.extendScalars
        (Algebra.Amitsur.vertex R A (unop (unop Y)) (Fin.last (unop (unop Y)).len))).map
          (ModuleCat.ofHom f.hom)
          (structureMap D β.unop.unop
            ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj (unop (unop X)))
              ⊗ₜ[A, Algebra.Amitsur.vertex R A (unop (unop X))
                (Fin.last (unop (unop X)).len)] n)) =
      structureMap D' β.unop.unop
        ((ModuleCat.extendScalars
          (Algebra.Amitsur.vertex R A (unop (unop X)) (Fin.last (unop (unop X)).len))).map
            (ModuleCat.ofHom f.hom)
            ((1 : (Algebra.Amitsur.cosimplicialCommRing R A).obj (unop (unop X)))
              ⊗ₜ[A, Algebra.Amitsur.vertex R A (unop (unop X))
                (Fin.last (unop (unop X)).len)] n))
    rw [structureMap_one_tmul, ExtendScalars.map_tmul, structureMap_one_tmul]
    exact transitionGenerator_naturality f _ _ _ n

/-- The induced morphism is degreewise scalar extension of the underlying descent map. -/
theorem cosimplicial_app (f : Hom D D') (Δ : SimplexCategory) :
    Algebra.Amitsur.CosimplicialModule.app R A f.cosimplicial Δ =
      (ModuleCat.extendScalars
        (Algebra.Amitsur.vertex R A Δ (Fin.last Δ.len))).map
          (ModuleCat.ofHom f.hom) := rfl

/-- The identity descent morphism induces the identity cosimplicial-module morphism. -/
theorem cosimplicial_id (D : Module.DescentDatum R A N) :
    (Hom.id D).cosimplicial = 𝟙 D.cosimplicial := by
  ext X
  simp [Hom.cosimplicial, Hom.id]
  rfl

/-- The construction on descent morphisms preserves composition. -/
theorem cosimplicial_comp
    {N'' : Type u} [AddCommGroup N''] [Module R N''] [Module A N'']
    [IsScalarTower R A N''] [SMulCommClass R A N'']
    {D'' : Module.DescentDatum R A N''} (f : Hom D D') (g : Hom D' D'') :
    (Hom.comp f g).cosimplicial = f.cosimplicial ≫ g.cosimplicial := by
  apply PresheafOfModules.hom_ext
  intro X
  let F := ModuleCat.extendScalars
    (Algebra.Amitsur.vertex R A (unop (unop X)) (Fin.last (unop (unop X)).len))
  change F.map (ModuleCat.ofHom (g.hom.comp f.hom)) =
    F.map (ModuleCat.ofHom f.hom) ≫ F.map (ModuleCat.ofHom g.hom)
  rw [← F.map_comp]
  rfl
end Hom

end Module.DescentDatum
