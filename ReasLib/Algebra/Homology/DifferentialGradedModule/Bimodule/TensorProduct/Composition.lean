module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor.CompositionHomotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Endomorphism
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy
import all ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct

/-!
# Composition of Differential Graded Bimodules

This leaf constructs the relative tensor product of composable differential graded bimodules.
The right module is the existing explicit relative tensor quotient.  Its left action is induced
by functoriality in the first tensor factor, and the two parenthesizations of a triple relative
tensor product are compared by explicit quotient maps.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open ComplexShape
open DifferentialGradedCategory
open HomologicalComplex
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedBimodule.Tensor

variable {R : Type u} [CommRing R]
variable {A B C : CochainDGAlgebra.{u, v} R}

/-- The left action of `A` on `N tensor_B N'`, obtained by tensoring the left action on `N`
with the identity of `N'`. -/
@[stacks 0BZ8 "left action underlying relative tensor composition"]
def composedLeftMulValue (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) (i p : ℤ) (a : A.X i) :
    (obj N.toRightModule N').X p →ₗ[R] (obj N.toRightModule N').X (i + p) :=
  ModuleCat.castLinearMap (congrArg (obj N.toRightModule N').X (add_comm p i))
    ((map N' ((LeftAction.ofBimodule N).toGradedHomValue i a)) p)

private theorem apply_cast_local {I : Type*} {F : I → Type v} {G : I → Type v}
    (f : ∀ i, F i → G i) {i j : I} (h : i = j) (x : F i) :
    f j (cast (congrArg F h) x) = cast (congrArg G h) (f i x) := by
  subst j
  rfl

private theorem cast_map_add_local {M : ModuleCat.{v} R} (F : ℤ → ModuleCat.{v} R)
    {i j : ℤ} (h : i = j) (f : M →ₗ[R] F i) (x y : M) :
    cast (congrArg (fun k ↦ (F k : Type v)) h) (f (x + y)) =
      cast (congrArg (fun k ↦ (F k : Type v)) h) (f x) +
        cast (congrArg (fun k ↦ (F k : Type v)) h) (f y) := by
  subst j
  exact map_add f x y

private theorem cast_map_smul_local {M : ModuleCat.{v} R} (F : ℤ → ModuleCat.{v} R)
    {i j : ℤ} (h : i = j) (f : M →ₗ[R] F i) (t : R) (x : M) :
    cast (congrArg (fun k ↦ (F k : Type v)) h) (f (t • x)) =
      t • cast (congrArg (fun k ↦ (F k : Type v)) h) (f x) := by
  subst j
  exact map_smul f t x

private theorem castLinearMap_add_local {M N N' : ModuleCat.{v} R} (h : N = N')
    (f g : M →ₗ[R] N) :
    ModuleCat.castLinearMap h (f + g) =
      ModuleCat.castLinearMap h f + ModuleCat.castLinearMap h g := by
  cases h
  rfl

private theorem castLinearMap_smul_local {M N N' : ModuleCat.{v} R} (h : N = N')
    (r : R) (f : M →ₗ[R] N) :
    ModuleCat.castLinearMap h (r • f) = r • ModuleCat.castLinearMap h f := by
  cases h
  rfl

private theorem cast_add_local (F : ℤ → ModuleCat.{v} R)
    {i j : ℤ} (h : i = j) (e : (F i : Type v) = (F j : Type v)) (x y : F i) :
    cast e (x + y) = cast e x + cast e y := by
  subst j
  rfl

private theorem cast_smul_local (F : ℤ → ModuleCat.{v} R)
    {i j : ℤ} (h : i = j) (e : (F i : Type v) = (F j : Type v)) (t : R) (x : F i) :
    cast e (t • x) = t • cast e x := by
  subst j
  rfl

private theorem cast_add_smul_local (F : ℤ → ModuleCat.{v} R)
    {i j : ℤ} (h : i = j) (e : (F i : Type v) = (F j : Type v))
    (t : R) (x y : F i) :
    cast e (x + t • y) = cast e x + t • cast e y := by
  subst j
  rfl

private theorem tmul_add_left_local (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B) {p q : ℤ}
    (m m' : M.X p) (x : N.X q) :
    tmul M N (m + m') x = tmul M N m x + tmul M N m' x :=
  map_add (tmulLeft M N x) m m'

private theorem tmul_smul_left_local (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B) {p q : ℤ}
    (t : R) (m : M.X p) (x : N.X q) :
    tmul M N (t • m) x = t • tmul M N m x :=
  map_smul (tmulLeft M N x) t m

private theorem tmul_add_right_local (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B) {p q : ℤ}
    (m : M.X p) (x x' : N.X q) :
    tmul M N m (x + x') = tmul M N m x + tmul M N m x' :=
  map_add (tmulRight M N m) x x'

private theorem tmul_smul_right_local (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B) {p q : ℤ}
    (t : R) (m : M.X p) (x : N.X q) :
    tmul M N m (t • x) = t • tmul M N m x :=
  map_smul (tmulRight M N m) t x

private theorem obj_d_tmul_local (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (p q : ℤ) (m : M.X p) (x : N.X q) :
    (obj M N).d (p + q) (tmul M N m x) =
      cast (congrArg (fun n ↦ (family M N n : Type v))
        (DifferentialGradedModule.TensorProduct.differentialLeftDegree p q))
        (tmul M N (M.d p m) x) +
      (p.negOnePow : R) •
        cast (congrArg (fun n ↦ (family M N n : Type v))
          (DifferentialGradedModule.TensorProduct.differentialRightDegree p q))
          (tmul M N m (N.toLeftModule.d q x)) := by
  have h := DifferentialGradedModule.TensorProduct.d_tmul M N.toLeftModule p q m x
  rw [DifferentialGradedModule.TensorProduct.complex_d] at h
  change differential M N (p + q) (tmul M N m x) = _ at h
  exact h

private theorem rawMap_ι_tmul_local (N : DifferentialGradedBimodule.{u,v,v,v} B C)
    {M M' : DifferentialGradedModule.{u,v} B} {j : ℤ}
    (g : DifferentialGradedModule.GradedHom B M M' j)
    (n p q : ℤ) (h : p + q = n) (m : M.X p) (x : N.X q) :
    rawMap N g n
        ((ιMapBifunctor (leftComplex M) (rightComplex N)
          (DifferentialGradedModule.TensorProduct.baseBifunctor (R := R))
          (up ℤ) p q n h).hom (m ⊗ₜ[R] x)) = rawMapPure N g n p q h m x := by
  exact congrArg
    (fun f : DifferentialGradedModule.TensorProduct.baseTensor (R := R) (M.X p) (N.X q) ⟶
      rawTerm M' N (n + j) ↦ f (m ⊗ₜ[R] x))
    (ι_mapBifunctorDesc (K₁ := leftComplex M) (K₂ := rightComplex N)
      (F := DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (c := up ℤ)
      (fun p q h ↦ rawMapComponent N g n p q h) p q h)

private theorem mapLinear_add_local (N : DifferentialGradedBimodule.{u,v,v,v} B C)
    {M M' : DifferentialGradedModule.{u,v} B} {j : ℤ}
    (g h : DifferentialGradedModule.GradedHom B M M' j) (n : ℤ) :
    mapLinear N (g+h) n = mapLinear N g n + mapLinear N h n := by
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on _ z ?_
  intro z
  change mk M' N (n+j) (rawMap N (g+h) n z) = _
  rw [LinearMap.add_apply]
  change mk M' N (n+j) (rawMap N (g+h) n z) =
    mk M' N (n+j) (rawMap N g n z) + mk M' N (n+j) (rawMap N h n z)
  have hr : ModuleCat.ofHom (rawMap N (g+h) n) =
      ModuleCat.ofHom (rawMap N g n + rawMap N h n) := by
    apply mapBifunctor.hom_ext
    intro p q hpq
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro m x
    change rawMap N (g+h) n _ = rawMap N g n _ + rawMap N h n _
    have h₁ := rawMap_ι_tmul_local N (g + h) n p q hpq m x
    have h₂ := rawMap_ι_tmul_local N g n p q hpq m x
    have h₃ := rawMap_ι_tmul_local N h n p q hpq m x
    calc
      rawMap N (g + h) n
          ((ιMapBifunctor (leftComplex M) (rightComplex N)
            (DifferentialGradedModule.TensorProduct.baseBifunctor (R := R))
            (up ℤ) p q n hpq).hom (m ⊗ₜ[R] x)) =
          rawMapPure N (g + h) n p q hpq m x := by simpa using h₁
      _ = rawMapPure N g n p q hpq m x + rawMapPure N h n p q hpq m x := by
        dsimp only [rawMapPure]
        exact map_add
          (((ιMapBifunctor (leftComplex M') (rightComplex N)
            (DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (up ℤ)
            (p + j) q (n + j)
            (DifferentialGradedModule.TensorProduct.mapDegree p q n j hpq)).hom).comp
            ((TensorProduct.mk R (M'.X (p + j)) (N.X q)).flip x)) (g p m) (h p m)
      _ = rawMap N g n
          ((ιMapBifunctor (leftComplex M) (rightComplex N)
            (DifferentialGradedModule.TensorProduct.baseBifunctor (R := R))
            (up ℤ) p q n hpq).hom (m ⊗ₜ[R] x)) +
          rawMap N h n
          ((ιMapBifunctor (leftComplex M) (rightComplex N)
            (DifferentialGradedModule.TensorProduct.baseBifunctor (R := R))
            (up ℤ) p q n hpq).hom (m ⊗ₜ[R] x)) := by
        have e₂ : rawMap N g n
            ((ιMapBifunctor (leftComplex M) (rightComplex N)
              (DifferentialGradedModule.TensorProduct.baseBifunctor (R := R))
              (up ℤ) p q n hpq).hom (m ⊗ₜ[R] x)) =
            rawMapPure N g n p q hpq m x := by simpa using h₂
        have e₃ : rawMap N h n
            ((ιMapBifunctor (leftComplex M) (rightComplex N)
              (DifferentialGradedModule.TensorProduct.baseBifunctor (R := R))
              (up ℤ) p q n hpq).hom (m ⊗ₜ[R] x)) =
            rawMapPure N h n p q hpq m x := by simpa using h₃
        exact congrArg₂ (fun u v => u + v) e₂.symm e₃.symm
  change mk M' N (n+j) (rawMap N (g+h) n z) =
    mk M' N (n+j) ((rawMap N g n + rawMap N h n) z)
  exact congrArg (fun f : rawTerm M N n ⟶ rawTerm M' N (n+j) => mk M' N (n+j) (f.hom z)) hr


private theorem mapLinear_smul_local (N : DifferentialGradedBimodule.{u, v, v, v} B C)
    {M M' : DifferentialGradedModule.{u, v} B} {j : ℤ}
    (r : R) (g : DifferentialGradedModule.GradedHom B M M' j) (n : ℤ) :
    mapLinear N (r • g) n = r • mapLinear N g n := by
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on _ z ?_
  intro z
  change mk M' N (n+j) (rawMap N (r • g) n z) = _
  rw [LinearMap.smul_apply]
  change mk M' N (n+j) (rawMap N (r • g) n z) =
    r • mk M' N (n+j) (rawMap N g n z)
  have hr : ModuleCat.ofHom (rawMap N (r • g) n) =
      ModuleCat.ofHom (r • rawMap N g n) := by
    apply mapBifunctor.hom_ext
    intro p q hpq
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro m x
    change rawMap N (r • g) n _ = r • rawMap N g n _
    have h₁ := rawMap_ι_tmul_local N (r • g) n p q hpq m x
    have h₂ := rawMap_ι_tmul_local N g n p q hpq m x
    calc
      rawMap N (r • g) n
          ((ιMapBifunctor (leftComplex M) (rightComplex N)
            (DifferentialGradedModule.TensorProduct.baseBifunctor (R := R))
            (up ℤ) p q n hpq).hom (m ⊗ₜ[R] x)) =
          rawMapPure N (r • g) n p q hpq m x := by simpa using h₁
      _ = r • rawMapPure N g n p q hpq m x := by
        dsimp only [rawMapPure]
        exact map_smul
          (((ιMapBifunctor (leftComplex M') (rightComplex N)
            (DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (up ℤ)
            (p + j) q (n + j)
            (DifferentialGradedModule.TensorProduct.mapDegree p q n j hpq)).hom).comp
            ((TensorProduct.mk R (M'.X (p + j)) (N.X q)).flip x)) r (g p m)
      _ = r • rawMap N g n
          ((ιMapBifunctor (leftComplex M) (rightComplex N)
            (DifferentialGradedModule.TensorProduct.baseBifunctor (R := R))
            (up ℤ) p q n hpq).hom (m ⊗ₜ[R] x)) := by
        have e₂ : rawMap N g n
            ((ιMapBifunctor (leftComplex M) (rightComplex N)
              (DifferentialGradedModule.TensorProduct.baseBifunctor (R := R))
              (up ℤ) p q n hpq).hom (m ⊗ₜ[R] x)) =
            rawMapPure N g n p q hpq m x := by simpa using h₂
        rw [e₂]
  change mk M' N (n+j) (rawMap N (r • g) n z) =
    mk M' N (n+j) ((r • rawMap N g n) z)
  exact congrArg (fun f : rawTerm M N n ⟶ rawTerm M' N (n+j) => mk M' N (n+j) (f.hom z)) hr


/-- The homogeneous left `A`-action on the relative tensor product of two bimodules. -/
@[stacks 0BZ8 "homogeneous left action on relative tensor composition"]
def composedLeftMul (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) (i p : ℤ) :
    A.X i →ₗ[R] (obj N.toRightModule N').X p →ₗ[R]
      (obj N.toRightModule N').X (i + p) where
  toFun := composedLeftMulValue N N' i p
  map_add' := by
    intro a b
    have ha : (LeftAction.ofBimodule N).toGradedHomValue i (a + b) =
        (LeftAction.ofBimodule N).toGradedHomValue i a +
          (LeftAction.ofBimodule N).toGradedHomValue i b := by
      apply Subtype.ext
      funext q
      apply LinearMap.ext
      intro x
      dsimp [LeftAction.toGradedHomValue]
      rw [map_add, ModuleCat.castLinearMap_apply, LinearMap.add_apply]
      have hc := map_add
        (ModuleCat.castLinearMap (congrArg N.toRightModule.X (add_comm i q))
          (LinearMap.id))
        (((LeftAction.ofBimodule N).leftMul i q) a x)
        (((LeftAction.ofBimodule N).leftMul i q) b x)
      simpa only [ModuleCat.castLinearMap_apply, LinearMap.id_apply] using hc
    change ModuleCat.castLinearMap _
        (mapLinear N' ((LeftAction.ofBimodule N).toGradedHomValue i (a + b)) p) =
      ModuleCat.castLinearMap _
        (mapLinear N' ((LeftAction.ofBimodule N).toGradedHomValue i a) p) +
      ModuleCat.castLinearMap _
        (mapLinear N' ((LeftAction.ofBimodule N).toGradedHomValue i b) p)
    rw [ha, mapLinear_add_local]
    apply castLinearMap_add_local
  map_smul' := by
    intro r a
    have ha : (LeftAction.ofBimodule N).toGradedHomValue i (r • a) =
        r • (LeftAction.ofBimodule N).toGradedHomValue i a := by
      apply Subtype.ext
      funext q
      apply LinearMap.ext
      intro x
      dsimp [LeftAction.toGradedHomValue]
      rw [map_smul, ModuleCat.castLinearMap_apply, LinearMap.smul_apply]
      have hc := map_smul
        (ModuleCat.castLinearMap (congrArg N.toRightModule.X (add_comm i q))
          (LinearMap.id)) r (((LeftAction.ofBimodule N).leftMul i q) a x)
      simpa only [ModuleCat.castLinearMap_apply, LinearMap.id_apply] using hc
    change ModuleCat.castLinearMap _
        (mapLinear N' ((LeftAction.ofBimodule N).toGradedHomValue i (r • a)) p) =
      r • ModuleCat.castLinearMap _
        (mapLinear N' ((LeftAction.ofBimodule N).toGradedHomValue i a) p)
    rw [ha, mapLinear_smul_local]
    apply castLinearMap_smul_local

private theorem family_ext_local (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B) (n : ℤ)
    {P : ModuleCat.{v} R} {f g : family M N n →ₗ[R] P}
    (h : ∀ (p q : ℤ) (hpq : p + q = n) (m : M.X p) (x : N.X q),
      f (cast (congrArg (fun k ↦ (family M N k : Type v)) hpq) (tmul M N m x)) =
        g (cast (congrArg (fun k ↦ (family M N k : Type v)) hpq) (tmul M N m x))) :
    f = g := by
  apply Submodule.linearMap_qext
  have he : ModuleCat.ofHom (f.comp (mk M N n)) =
      ModuleCat.ofHom (g.comp (mk M N n)) := by
    apply mapBifunctor.hom_ext
    intro p q hpq
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro m x
    subst n
    exact h p q rfl m x
  exact congrArg ModuleCat.Hom.hom he

private theorem composedLeftMul_tmul_local
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (i p q : ℤ) (a : A.X i) (x : N.X p) (y : N'.X q) :
    composedLeftMul N N' i (p + q) a (tmul N.toRightModule N' x y) =
      cast (congrArg (fun n ↦ (family N.toRightModule N' n : Type v)) (add_assoc i p q))
        (tmul N.toRightModule N' (N.leftMul i p a x) y) := by
  change ModuleCat.castLinearMap _
    (mapLinear N' ((LeftAction.ofBimodule N).toGradedHomValue i a) (p + q)) _ = _
  erw [ModuleCat.castLinearMap_apply, DifferentialGradedModule.TensorProduct.mapLinear_tmul]
  change cast _ (cast _ (tmul N.toRightModule N'
    (ModuleCat.castLinearMap _ (N.leftMul i p a) x) y)) = _
  erw [ModuleCat.castLinearMap_apply,
    apply_cast_local (fun p x ↦ tmul N.toRightModule N' (p := p) x y) (add_comm i p),
    cast_cast, cast_cast]
  rfl

set_option maxHeartbeats 800000 in
/-- The compatible left `A`-action on the right `C`-module `N tensor_B N'`. -/
@[stacks 0BZ8 "left action on relative tensor composition"]
def composedLeftAction (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) :
    LeftAction A (obj N.toRightModule N') where
  leftMul := composedLeftMul N N'
  left_assoc := by
    intro i j n a b z
    have he : composedLeftMul N N' (i + j) n (A.mul i j a b) =
        ModuleCat.castLinearMap (congrArg (family N.toRightModule N') (add_assoc i j n).symm)
          ((composedLeftMul N N' i (j + n) a).comp (composedLeftMul N N' j n b)) := by
      apply family_ext_local N.toRightModule N' n
      intro p q hpq x y
      subst n
      change composedLeftMul N N' (i + j) (p + q) (A.mul i j a b)
        (tmul N.toRightModule N' x y) = ModuleCat.castLinearMap _ _ (tmul N.toRightModule N' x y)
      conv_rhs => rw [ModuleCat.castLinearMap_apply]
      change composedLeftMul N N' (i + j) (p + q) (A.mul i j a b)
        (tmul N.toRightModule N' x y) = cast _
          (composedLeftMul N N' i (j + (p + q)) a
            (composedLeftMul N N' j (p + q) b (tmul N.toRightModule N' x y)))
      rw [composedLeftMul_tmul_local N N' (i + j) p q (A.mul i j a b) x y,
        composedLeftMul_tmul_local N N' j p q b x y]
      erw [apply_cast_local (fun n z ↦ composedLeftMul N N' i n a z) (add_assoc j p q)]
      rw [composedLeftMul_tmul_local N N' i (j + p) q a (N.leftMul j p b x) y]
      erw [(LeftAction.ofBimodule N).left_assoc i j p a b x]
      erw [apply_cast_local (fun p x ↦ tmul N.toRightModule N' (p := p) x y)
        (add_assoc i j p).symm]
      simp only [cast_cast]
      erw [cast_cast] <;> rfl
    exact (congrArg (fun f ↦ f z) he).trans
      (ModuleCat.castLinearMap_apply _ _ z)
  one_left := by
    intro n z
    have he : composedLeftMul N N' 0 n A.one =
        ModuleCat.castLinearMap (congrArg (family N.toRightModule N') (zero_add n).symm)
          LinearMap.id := by
      apply family_ext_local N.toRightModule N' n
      intro p q hpq x y
      subst n
      change composedLeftMul N N' 0 (p + q) A.one (tmul N.toRightModule N' x y) =
        ModuleCat.castLinearMap _ LinearMap.id (tmul N.toRightModule N' x y)
      conv_rhs => rw [ModuleCat.castLinearMap_apply]
      change composedLeftMul N N' 0 (p + q) A.one (tmul N.toRightModule N' x y) =
        cast _ (tmul N.toRightModule N' x y)
      rw [composedLeftMul_tmul_local N N' 0 p q A.one x y]
      erw [(LeftAction.ofBimodule N).one_left p x]
      erw [apply_cast_local (fun p x ↦ tmul N.toRightModule N' (p := p) x y)
        (zero_add p).symm]
      simp only [cast_cast] <;> rfl
    exact (congrArg (fun f ↦ f z) he).trans
      (ModuleCat.castLinearMap_apply _ _ z)
  comm_right := by
    intro i p j a x b
    have h := (map N' ((LeftAction.ofBimodule N).toGradedHomValue i a)).2 p j x b
    change cast _ ((obj N.toRightModule N').smul (i + p) j
      (ModuleCat.castLinearMap _ _ x) b) = ModuleCat.castLinearMap _ _ _
    erw [ModuleCat.castLinearMap_apply, ModuleCat.castLinearMap_apply,
      apply_cast_local (fun p x ↦ (obj N.toRightModule N').smul p j x b) (add_comm p i),
      h, cast_cast, cast_cast]
  d_leftMul := by
    intro i n a z
    have he : ((obj N.toRightModule N').d (i + n)).comp
        (composedLeftMul N N' i n a) =
        ModuleCat.castLinearMap
          (congrArg (family N.toRightModule N') (CochainDGAlgebra.leftLeibnizIndex i n))
          (composedLeftMul N N' (i + 1) n (A.d i a)) +
        (i.negOnePow : R) • ModuleCat.castLinearMap
          (congrArg (family N.toRightModule N') (CochainDGAlgebra.rightLeibnizIndex i n))
          ((composedLeftMul N N' i (n + 1) a).comp ((obj N.toRightModule N').d n)) := by
      apply family_ext_local N.toRightModule N' n
      intro p q hpq x y
      subst n
      change (obj N.toRightModule N').d (i + (p + q))
        (composedLeftMul N N' i (p + q) a (tmul N.toRightModule N' x y)) =
        ModuleCat.castLinearMap _ _ (tmul N.toRightModule N' x y) +
          (i.negOnePow : R) • ModuleCat.castLinearMap _ _ (tmul N.toRightModule N' x y)
      rw [composedLeftMul_tmul_local]
      erw [apply_cast_local (fun n z ↦ (obj N.toRightModule N').d n z) (add_assoc i p q)]
      rw [obj_d_tmul_local N.toRightModule N' (i + p) q (N.leftMul i p a x) y]
      erw [(LeftAction.ofBimodule N).d_leftMul i p a x]
      erw [ModuleCat.castLinearMap_apply
          (congrArg (family N.toRightModule N')
            (CochainDGAlgebra.leftLeibnizIndex i (p + q)))
          (composedLeftMul N N' (i + 1) (p + q) (A.d i a)) (tmul N.toRightModule N' x y),
        ModuleCat.castLinearMap_apply
          (congrArg (family N.toRightModule N')
            (CochainDGAlgebra.rightLeibnizIndex i (p + q)))
          ((composedLeftMul N N' i ((p + q) + 1) a).comp
            ((obj N.toRightModule N').d (p + q))) (tmul N.toRightModule N' x y)]
      change _ = cast (congrArg (fun k ↦ (family N.toRightModule N' k : Type v))
          (CochainDGAlgebra.leftLeibnizIndex i (p + q)))
          (composedLeftMul N N' (i + 1) (p + q) (A.d i a) (tmul N.toRightModule N' x y)) +
        (i.negOnePow : R) • cast
          (congrArg (fun k ↦ (family N.toRightModule N' k : Type v))
            (CochainDGAlgebra.rightLeibnizIndex i (p + q)))
          (composedLeftMul N N' i ((p + q) + 1) a
            ((obj N.toRightModule N').d (p + q) (tmul N.toRightModule N' x y)))
      erw [obj_d_tmul_local N.toRightModule N' p q x y]
      erw [tmul_add_left_local N.toRightModule N', tmul_smul_left_local N.toRightModule N',
        map_add (composedLeftMul N N' i ((p + q) + 1) a),
        map_smul (composedLeftMul N N' i ((p + q) + 1) a)]
      erw [apply_cast_local (fun p x ↦ tmul N.toRightModule N' (p := p) x y)
          (CochainDGAlgebra.leftLeibnizIndex i p),
        apply_cast_local (fun p x ↦ tmul N.toRightModule N' (p := p) x y)
          (CochainDGAlgebra.rightLeibnizIndex i p),
        apply_cast_local (fun n z ↦ composedLeftMul N N' i n a z)
          (DifferentialGradedModule.TensorProduct.differentialLeftDegree p q),
        apply_cast_local (fun n z ↦ composedLeftMul N N' i n a z)
          (DifferentialGradedModule.TensorProduct.differentialRightDegree p q)]
      rw [composedLeftMul_tmul_local, composedLeftMul_tmul_local, composedLeftMul_tmul_local]
      dsimp only [obj, LeftAction.ofBimodule]
      simp (disch := omega) only [cast_add_local (family N.toRightModule N'),
        cast_smul_local (family N.toRightModule N')]
      simp only [cast_cast, smul_add, smul_smul, Int.negOnePow_add, Units.val_mul,
        Int.cast_mul, add_assoc]
      conv_rhs =>
        arg 2
        arg 2
        erw [cast_add_smul_local (family N.toRightModule N')
          (CochainDGAlgebra.rightLeibnizIndex i (p + q))]
      simp only [cast_cast, smul_add, smul_smul, add_assoc] <;> rfl
    exact (congrArg (fun f ↦ f z) he).trans
      (congrArg₂ (fun x y : family N.toRightModule N' ((i + n) + 1) ↦
          x + (i.negOnePow : R) • y)
        (ModuleCat.castLinearMap_apply
          (congrArg (family N.toRightModule N') (CochainDGAlgebra.leftLeibnizIndex i n))
          (composedLeftMul N N' (i + 1) n (A.d i a)) z)
        (ModuleCat.castLinearMap_apply
          (congrArg (family N.toRightModule N') (CochainDGAlgebra.rightLeibnizIndex i n))
          ((composedLeftMul N N' i (n + 1) a).comp ((obj N.toRightModule N').d n)) z))

/-- The relative tensor product of composable differential graded bimodules, with underlying
right module exactly the explicit relative tensor quotient. -/
@[stacks 0BZ8 "relative tensor product of differential graded bimodules"]
def bimodule (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) :
    DifferentialGradedBimodule.{u, v, v, v} A C :=
  (composedLeftAction N N').toBimodule

/-- Restricting the composite bimodule to the right recovers the explicit relative tensor
right module. -/
@[stacks 0BZ8 "right-module carrier of the relative tensor bimodule", simp]
theorem bimodule_toRightModule (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) :
    (bimodule N N').toRightModule = obj N.toRightModule N' := by
  exact DifferentialGradedBimodule.LeftAction.toBimodule_toRightModule
    (composedLeftAction N N')

/-- Degree `n` of the composite bimodule is the balancing quotient defining `N tensor_B N'`. -/
@[stacks 0BZ8 "graded component of the relative tensor bimodule", simp]
theorem bimodule_X (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) (n : ℤ) :
    (bimodule N N').X n = family N.toRightModule N' n := by
  rfl

/-- The canonical object-level identification between the explicit balancing quotient and the
corresponding graded component of the composite bimodule.  This avoids exposing a carrier-level
type equality to downstream constructions. -/
@[stacks 0BZ8 "object-level carrier identification for the relative tensor bimodule"]
noncomputable def bimoduleXIso (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) (n : ℤ) :
    family N.toRightModule N' n ≅ (bimodule N N').X n :=
  eqToIso (by rfl)

/-- The forward carrier identification is definitionally the identity on elements. -/
@[stacks 0BZ8 "forward carrier identification for the relative tensor bimodule", simp]
theorem bimoduleXIso_hom_apply (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) (n : ℤ)
    (x : family N.toRightModule N' n) :
    ModuleCat.Hom.hom (bimoduleXIso N N' n).hom x = x := by
  rfl

/-- The inverse carrier identification is definitionally the identity on elements. -/
@[stacks 0BZ8 "inverse carrier identification for the relative tensor bimodule", simp]
theorem bimoduleXIso_inv_apply (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) (n : ℤ)
    (x : (bimodule N N').X n) :
    ModuleCat.Hom.hom (bimoduleXIso N N' n).inv x = x := by
  rfl

private theorem rightModule_smul_heq_local
    {M M' : DifferentialGradedModule.{u, v} C} (h : M = M') : HEq M.smul M'.smul := by
  cases h
  rfl

private theorem leftModule_smul_heq_local
    {L L' : LeftDifferentialGradedModule.{u, v} A} (h : L = L') : HEq L.smul L'.smul := by
  cases h
  rfl

/-- The left action on a pure tensor is induced by the left action on its first factor. -/
@[stacks 0BZ8 "left action on pure tensors in a relative tensor bimodule"]
theorem bimodule_leftMul_tmul (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (i p q : ℤ) (a : A.X i) (x : N.X p) (y : N'.X q) :
    (bimodule N N').leftMul i (p + q) a
        (tmul N.toRightModule N' (p := p) (q := q) x y) =
      ModuleCat.Hom.hom (bimoduleXIso N N' (i + (p + q))).hom
        (cast
          (congrArg (fun n : ℤ ↦ (family N.toRightModule N' n : Type v))
            (add_assoc i p q))
          (tmul N.toRightModule N' (p := i + p) (q := q)
            (N.leftMul i p a x) y)) := by
  have he : (bimodule N N').leftMul = (composedLeftAction N N').leftMul :=
    eq_of_heq (leftModule_smul_heq_local
      (LeftAction.toBimodule_toLeftModule (composedLeftAction N N')))
  rw [he, bimoduleXIso_hom_apply]
  exact composedLeftMul_tmul_local N N' i p q a x y

/-- The iterated relative tensor product `(M tensor_A N) tensor_B N'`. -/
@[stacks 0BZ8 "iterated relative tensor product"]
abbrev iterated (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) :
    DifferentialGradedModule.{u, v} C :=
  obj (obj M N) N'

/-- The relative tensor product `M tensor_A (N tensor_B N')`. -/
@[stacks 0BZ8 "associated relative tensor product"]
abbrev associated (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) :
    DifferentialGradedModule.{u, v} C :=
  obj M (bimodule N N')


namespace Associator

/-- Degree reassociation for the forward relative-tensor associator. -/
theorem forwardDegree (r s p q n : ℤ)
    (hrs : r + s = p) (hpq : p + q = n) : r + (s + q) = n := by
  omega

/-- The forward associator on one homogeneous summand of the inner raw tensor product. -/
def forwardInnerComponent (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (n p q : ℤ) (hpq : p + q = n) (y : N'.X q)
    (r s : ℤ) (hrs : r + s = p) :
    DifferentialGradedModule.TensorProduct.baseTensor (R := R) (M.X r) (N.X s) ⟶
      family M (bimodule N N') n :=
  ModuleCat.TensorProduct.liftOfBilinear R
    (fun m x ↦
      cast
        (congrArg (fun k : ℤ ↦ (family M (bimodule N N') k : Type v))
          (forwardDegree r s p q n hrs hpq))
        (tmul M (bimodule N N') m (tmul N.toRightModule N' x y)))
    (by
      intro m₁ m₂ x
      exact cast_map_add_local (family M (bimodule N N'))
        (forwardDegree r s p q n hrs hpq) (tmulLeft M (bimodule N N') (tmul N.toRightModule N' x y)) m₁ m₂)
    (by
      intro t m x
      exact cast_map_smul_local (family M (bimodule N N'))
        (forwardDegree r s p q n hrs hpq) (tmulLeft M (bimodule N N') (tmul N.toRightModule N' x y)) t m)
    (by
      intro m x₁ x₂
      exact cast_map_add_local (family M (bimodule N N'))
        (forwardDegree r s p q n hrs hpq) ((tmulRight M (bimodule N N') m).comp (tmulLeft N.toRightModule N' y)) x₁ x₂)
    (by
      intro t m x
      exact cast_map_smul_local (family M (bimodule N N'))
        (forwardDegree r s p q n hrs hpq) ((tmulRight M (bimodule N N') m).comp (tmulLeft N.toRightModule N' y)) t x)

/-- The forward associator on the inner unbalanced total tensor term. -/
def forwardInnerRaw (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (n p q : ℤ) (hpq : p + q = n) (y : N'.X q) :
    rawTerm M N p →ₗ[R] family M (bimodule N N') n :=
  (mapBifunctorDesc (K₁ := leftComplex M) (K₂ := rightComplex N)
    (F := DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (c := up ℤ)
    (fun r s hrs ↦ forwardInnerComponent M N N' n p q hpq y r s hrs)).hom

private theorem forwardInnerRaw_tmul_local (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (n p q : ℤ) (hpq : p + q = n) (y : N'.X q)
    (r s : ℤ) (hrs : r + s = p) (m : M.X r) (x : N.X s) :
    forwardInnerRaw M N N' n p q hpq y
      ((ιMapBifunctor (leftComplex M) (rightComplex N)
        (DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (up ℤ)
        r s p hrs).hom (m ⊗ₜ[R] x)) =
      cast (congrArg (fun k ↦ (family M (bimodule N N') k : Type v))
        (forwardDegree r s p q n hrs hpq))
        (tmul M (bimodule N N') m (tmul N.toRightModule N' x y)) := by
  exact congrArg
    (fun f : DifferentialGradedModule.TensorProduct.baseTensor (R := R)
      (M.X r) (N.X s) ⟶ family M (bimodule N N') n ↦ f (m ⊗ₜ[R] x))
    (ι_mapBifunctorDesc (K₁ := leftComplex M) (K₂ := rightComplex N)
      (F := DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (c := up ℤ)
      (fun r s hrs ↦ forwardInnerComponent M N N' n p q hpq y r s hrs) r s hrs)

/-- The inner `A`-balancing relations are killed by the forward associator. -/
theorem forwardInner_relations (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (n p q : ℤ) (hpq : p + q = n) (y : N'.X q) :
    relations M N p ≤
      LinearMap.ker (forwardInnerRaw M N N' n p q hpq y) := by
  apply Submodule.span_le.mpr
  rintro z ⟨r, i, s, h, m, a, x, rfl⟩
  change forwardInnerRaw M N N' n p q hpq y
    (DifferentialGradedModule.TensorProduct.balanceGenerator M N.toLeftModule r i s p h m a x) = 0
  rw [DifferentialGradedModule.TensorProduct.balanceGenerator, map_sub,
    forwardInnerRaw_tmul_local, forwardInnerRaw_tmul_local, sub_eq_zero]
  change N.X s at x
  rw [tmul_smul, bimodule_leftMul_tmul, bimoduleXIso_hom_apply]
  erw [apply_cast_local (fun k z ↦ tmul M (bimodule N N') (q := k) m z) (add_assoc i s q)]
  simp only [cast_cast]
  rfl

/-- The forward associator after imposing the inner `A`-balancing relations. -/
def forwardInner (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (n p q : ℤ) (hpq : p + q = n) (y : N'.X q) :
    family M N p →ₗ[R] family M (bimodule N N') n :=
  (relations M N p).liftQ (forwardInnerRaw M N N' n p q hpq y)
    (forwardInner_relations M N N' n p q hpq y)

/-- The forward associator on one homogeneous summand of the outer raw tensor product. -/
def forwardComponent (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (n p q : ℤ) (hpq : p + q = n) :
    DifferentialGradedModule.TensorProduct.baseTensor (R := R) ((obj M N).X p) (N'.X q) ⟶
      family M (bimodule N N') n :=
  ModuleCat.TensorProduct.liftOfBilinear R
    (fun x y ↦ forwardInner M N N' n p q hpq y x)
    (by intro x₁ x₂ y; exact map_add (forwardInner M N N' n p q hpq y) x₁ x₂)
    (by intro t x y; exact map_smul (forwardInner M N N' n p q hpq y) t x)
    (by
      intro z y₁ y₂
      have he : forwardInner M N N' n p q hpq (y₁ + y₂) =
          forwardInner M N N' n p q hpq y₁ + forwardInner M N N' n p q hpq y₂ := by
        apply family_ext_local M N p
        intro r s hrs m x
        subst p
        change forwardInnerRaw M N N' n (r + s) q hpq (y₁ + y₂) _ =
          forwardInnerRaw M N N' n (r + s) q hpq y₁ _ +
            forwardInnerRaw M N N' n (r + s) q hpq y₂ _
        erw [forwardInnerRaw_tmul_local, forwardInnerRaw_tmul_local, forwardInnerRaw_tmul_local]
        exact cast_map_add_local (family M (bimodule N N'))
          (forwardDegree r s (r + s) q n rfl hpq)
          ((tmulRight M (bimodule N N') m).comp (tmulRight N.toRightModule N' x)) y₁ y₂
      exact congrArg (fun f ↦ f z) he)
    (by
      intro t z y
      have he : forwardInner M N N' n p q hpq (t • y) =
          t • forwardInner M N N' n p q hpq y := by
        apply family_ext_local M N p
        intro r s hrs m x
        subst p
        change forwardInnerRaw M N N' n (r + s) q hpq (t • y) _ =
          t • forwardInnerRaw M N N' n (r + s) q hpq y _
        erw [forwardInnerRaw_tmul_local, forwardInnerRaw_tmul_local]
        exact cast_map_smul_local (family M (bimodule N N'))
          (forwardDegree r s (r + s) q n rfl hpq)
          ((tmulRight M (bimodule N N') m).comp (tmulRight N.toRightModule N' x)) t y
      exact congrArg (fun f ↦ f z) he)

/-- The forward associator on the outer unbalanced total tensor term. -/
def forwardRaw (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) (n : ℤ) :
    rawTerm (obj M N) N' n →ₗ[R] family M (bimodule N N') n :=
  (mapBifunctorDesc (K₁ := leftComplex (obj M N)) (K₂ := rightComplex N')
    (F := DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (c := up ℤ)
    (fun p q hpq ↦ forwardComponent M N N' n p q hpq)).hom

private theorem forwardInner_cast_local (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (n p p' q : ℤ) (h : p = p') (hpq : p + q = n) (hpq' : p' + q = n)
    (y : N'.X q) (z : family M N p) :
    forwardInner M N N' n p' q hpq' y
        (cast (congrArg (fun k ↦ (family M N k : Type v)) h) z) =
      forwardInner M N N' n p q hpq y z := by
  subst p'
  rfl

private theorem forwardRaw_ι_tmul_local (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (n p q : ℤ) (hpq : p + q = n) (z : (obj M N).X p) (y : N'.X q) :
    forwardRaw M N N' n
      ((ιMapBifunctor (leftComplex (obj M N)) (rightComplex N')
        (DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (up ℤ)
        p q n hpq).hom (z ⊗ₜ[R] y)) = forwardInner M N N' n p q hpq y z := by
  exact congrArg
    (fun f : DifferentialGradedModule.TensorProduct.baseTensor (R := R)
      ((obj M N).X p) (N'.X q) ⟶ family M (bimodule N N') n ↦ f (z ⊗ₜ[R] y))
    (ι_mapBifunctorDesc (K₁ := leftComplex (obj M N)) (K₂ := rightComplex N')
      (F := DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (c := up ℤ)
      (fun p q hpq ↦ forwardComponent M N N' n p q hpq) p q hpq)

/-- The outer `B`-balancing relations are killed by the forward associator. -/
theorem forward_relations (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) (n : ℤ) :
    relations (obj M N) N' n ≤
      LinearMap.ker (forwardRaw M N N' n) := by
  apply Submodule.span_le.mpr
  rintro z ⟨p, i, q, h, w, b, y, rfl⟩
  change forwardRaw M N N' n
    (DifferentialGradedModule.TensorProduct.balanceGenerator (obj M N) N'.toLeftModule
      p i q n h w b y) = 0
  rw [DifferentialGradedModule.TensorProduct.balanceGenerator, map_sub,
    forwardRaw_ι_tmul_local, forwardRaw_ι_tmul_local, sub_eq_zero]
  have he : (forwardInner M N N' n (p + i) q h y).comp
      ((rightMul M N p i).flip b) =
        forwardInner M N N' n p (i + q) (balanceRightDegree p i q n h)
          (N'.leftMul i q b y) := by
    apply family_ext_local M N p
    intro r s hrs m x
    subst p
    change forwardInner M N N' n ((r + s) + i) q h y
      (rightMul M N (r + s) i (tmul M N m x) b) =
        forwardInner M N N' n (r + s) (i + q) _ (N'.leftMul i q b y) (tmul M N m x)
    rw [rightMul_tmul,
      forwardInner_cast_local M N N' n (r + (s + i)) ((r + s) + i) q
        (rightDegree r s (r + s) i rfl) (by omega) h y]
    change forwardInnerRaw M N N' n (r + (s + i)) q _ y _ =
      forwardInnerRaw M N N' n (r + s) (i + q) _ (N'.leftMul i q b y) _
    rw [forwardInnerRaw_tmul_local, forwardInnerRaw_tmul_local]
    erw [tmul_smul N.toRightModule N' s i q x b y]
    erw [apply_cast_local (fun k z ↦ tmul M (bimodule N N') (q := k) m z) (add_assoc s i q).symm]
    simp only [cast_cast] <;> rfl
  exact congrArg (fun f ↦ f w) he

/-- The degreewise forward relative-tensor associator. -/
def forward (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) (n : ℤ) :
    (iterated M N N').X n →ₗ[R] (associated M N N').X n :=
  (relations (obj M N) N' n).liftQ (forwardRaw M N N' n)
    (forward_relations M N N' n)

/-- Degree reassociation for the inverse relative-tensor associator. -/
theorem backwardDegree (p q r s n : ℤ)
    (hpq : p + q = n) (hrs : r + s = q) : (p + r) + s = n := by
  omega

/-- The inverse associator on one homogeneous summand of the inner raw tensor product. -/
def backwardInnerComponent (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (n p q : ℤ) (hpq : p + q = n) (m : M.X p)
    (r s : ℤ) (hrs : r + s = q) :
    DifferentialGradedModule.TensorProduct.baseTensor (R := R) (N.X r) (N'.X s) ⟶
      family (obj M N) N' n :=
  ModuleCat.TensorProduct.liftOfBilinear R
    (fun x y ↦
      cast
        (congrArg (fun k : ℤ ↦ (family (obj M N) N' k : Type v))
          (backwardDegree p q r s n hpq hrs))
        (tmul (obj M N) N' (tmul M N m x) y))
    (by
      intro x₁ x₂ y
      exact cast_map_add_local (family (obj M N) N')
        (backwardDegree p q r s n hpq hrs) ((tmulLeft (obj M N) N' y).comp (tmulRight M N m)) x₁ x₂)
    (by
      intro t x y
      exact cast_map_smul_local (family (obj M N) N')
        (backwardDegree p q r s n hpq hrs) ((tmulLeft (obj M N) N' y).comp (tmulRight M N m)) t x)
    (by
      intro x y₁ y₂
      exact cast_map_add_local (family (obj M N) N')
        (backwardDegree p q r s n hpq hrs) (tmulRight (obj M N) N' (tmul M N m x)) y₁ y₂)
    (by
      intro t x y
      exact cast_map_smul_local (family (obj M N) N')
        (backwardDegree p q r s n hpq hrs) (tmulRight (obj M N) N' (tmul M N m x)) t y)

/-- The inverse associator on the inner unbalanced tensor term. -/
def backwardInnerRaw (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (n p q : ℤ) (hpq : p + q = n) (m : M.X p) :
    rawTerm N.toRightModule N' q →ₗ[R] family (obj M N) N' n :=
  (mapBifunctorDesc (K₁ := leftComplex N.toRightModule) (K₂ := rightComplex N')
    (F := DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (c := up ℤ)
    (fun r s hrs ↦ backwardInnerComponent M N N' n p q hpq m r s hrs)).hom

private theorem backwardInnerRaw_tmul_local (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (n p q : ℤ) (hpq : p + q = n) (m : M.X p)
    (r s : ℤ) (hrs : r + s = q) (x : N.X r) (y : N'.X s) :
    backwardInnerRaw M N N' n p q hpq m
      ((ιMapBifunctor (leftComplex N.toRightModule) (rightComplex N')
        (DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (up ℤ)
        r s q hrs).hom (x ⊗ₜ[R] y)) =
      cast (congrArg (fun k ↦ (family (obj M N) N' k : Type v))
        (backwardDegree p q r s n hpq hrs))
        (tmul (obj M N) N' (tmul M N m x) y) := by
  exact congrArg
    (fun f : DifferentialGradedModule.TensorProduct.baseTensor (R := R)
      (N.X r) (N'.X s) ⟶ family (obj M N) N' n ↦ f (x ⊗ₜ[R] y))
    (ι_mapBifunctorDesc (K₁ := leftComplex N.toRightModule) (K₂ := rightComplex N')
      (F := DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (c := up ℤ)
      (fun r s hrs ↦ backwardInnerComponent M N N' n p q hpq m r s hrs) r s hrs)

/-- The inner `B`-balancing relations are killed by the inverse associator. -/
theorem backwardInner_relations (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (n p q : ℤ) (hpq : p + q = n) (m : M.X p) :
    relations N.toRightModule N' q ≤
      LinearMap.ker (backwardInnerRaw M N N' n p q hpq m) := by
  apply Submodule.span_le.mpr
  rintro z ⟨r, i, s, h, x, b, y, rfl⟩
  change backwardInnerRaw M N N' n p q hpq m
    (DifferentialGradedModule.TensorProduct.balanceGenerator N.toRightModule N'.toLeftModule
      r i s q h x b y) = 0
  rw [DifferentialGradedModule.TensorProduct.balanceGenerator, map_sub,
    backwardInnerRaw_tmul_local, backwardInnerRaw_tmul_local, sub_eq_zero]
  have hb := tmul_smul (obj M N) N' (p + r) i s (tmul M N m x) b y
  change tmul (obj M N) N' (rightMul M N (p + r) i (tmul M N m x) b) y = _ at hb
  rw [rightMul_tmul] at hb
  erw [apply_cast_local (fun k z ↦ tmul (obj M N) N' (p := k) z y)
    (rightDegree p r (p + r) i rfl)] at hb
  have hn : ((p + r) + i) + s = n := by omega
  have he := congrArg
    (fun z ↦ cast (congrArg (fun k ↦ (family (obj M N) N' k : Type v)) hn) z) hb
  simp only [cast_cast] at he
  convert he using 1 <;> rfl

/-- The inverse associator after imposing the inner `B`-balancing relations. -/
def backwardInner (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (n p q : ℤ) (hpq : p + q = n) (m : M.X p) :
    family N.toRightModule N' q →ₗ[R] family (obj M N) N' n :=
  (relations N.toRightModule N' q).liftQ
    (backwardInnerRaw M N N' n p q hpq m)
    (backwardInner_relations M N N' n p q hpq m)

/-- The inverse associator on one homogeneous summand of the outer raw tensor product. -/
def backwardComponent (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (n p q : ℤ) (hpq : p + q = n) :
    DifferentialGradedModule.TensorProduct.baseTensor (R := R)
      (M.X p) ((bimodule N N').X q) ⟶ family (obj M N) N' n :=
  ModuleCat.TensorProduct.liftOfBilinear R
    (fun m z ↦ backwardInner M N N' n p q hpq m z)
    (by
      intro m₁ m₂ z
      have he : backwardInner M N N' n p q hpq (m₁ + m₂) =
          backwardInner M N N' n p q hpq m₁ + backwardInner M N N' n p q hpq m₂ := by
        apply family_ext_local N.toRightModule N' q
        intro r s hrs x y
        subst q
        change backwardInnerRaw M N N' n p (r + s) hpq (m₁ + m₂) _ =
          backwardInnerRaw M N N' n p (r + s) hpq m₁ _ +
            backwardInnerRaw M N N' n p (r + s) hpq m₂ _
        erw [backwardInnerRaw_tmul_local, backwardInnerRaw_tmul_local, backwardInnerRaw_tmul_local]
        exact cast_map_add_local (family (obj M N) N')
          (backwardDegree p (r + s) r s n hpq rfl)
          ((tmulLeft (obj M N) N' y).comp (tmulLeft M N x)) m₁ m₂
      exact congrArg (fun f ↦ f z) he)
    (by
      intro t m z
      have he : backwardInner M N N' n p q hpq (t • m) =
          t • backwardInner M N N' n p q hpq m := by
        apply family_ext_local N.toRightModule N' q
        intro r s hrs x y
        subst q
        change backwardInnerRaw M N N' n p (r + s) hpq (t • m) _ =
          t • backwardInnerRaw M N N' n p (r + s) hpq m _
        erw [backwardInnerRaw_tmul_local, backwardInnerRaw_tmul_local]
        exact cast_map_smul_local (family (obj M N) N')
          (backwardDegree p (r + s) r s n hpq rfl)
          ((tmulLeft (obj M N) N' y).comp (tmulLeft M N x)) t m
      exact congrArg (fun f ↦ f z) he)
    (by intro m z₁ z₂; exact map_add (backwardInner M N N' n p q hpq m) z₁ z₂)
    (by intro t m z; exact map_smul (backwardInner M N N' n p q hpq m) t z)

/-- The inverse associator on the outer unbalanced total tensor term. -/
def backwardRaw (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) (n : ℤ) :
    rawTerm M (bimodule N N') n →ₗ[R] family (obj M N) N' n :=
  (mapBifunctorDesc (K₁ := leftComplex M) (K₂ := rightComplex (bimodule N N'))
    (F := DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (c := up ℤ)
    (fun p q hpq ↦ backwardComponent M N N' n p q hpq)).hom

private theorem backwardInner_cast_local (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (n p q q' : ℤ) (h : q = q') (hpq : p + q = n) (hpq' : p + q' = n)
    (m : M.X p) (z : family N.toRightModule N' q) :
    backwardInner M N N' n p q' hpq' m
        (cast (congrArg (fun k ↦ (family N.toRightModule N' k : Type v)) h) z) =
      backwardInner M N N' n p q hpq m z := by
  subst q'
  rfl

private theorem backwardRaw_ι_tmul_local (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (n p q : ℤ) (hpq : p + q = n) (m : M.X p) (z : (bimodule N N').X q) :
    backwardRaw M N N' n
      ((ιMapBifunctor (leftComplex M) (rightComplex (bimodule N N'))
        (DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (up ℤ)
        p q n hpq).hom (m ⊗ₜ[R] z)) = backwardInner M N N' n p q hpq m z := by
  exact congrArg
    (fun f : DifferentialGradedModule.TensorProduct.baseTensor (R := R)
      (M.X p) ((bimodule N N').X q) ⟶ family (obj M N) N' n ↦ f (m ⊗ₜ[R] z))
    (ι_mapBifunctorDesc (K₁ := leftComplex M) (K₂ := rightComplex (bimodule N N'))
      (F := DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (c := up ℤ)
      (fun p q hpq ↦ backwardComponent M N N' n p q hpq) p q hpq)

/-- The outer `A`-balancing relations are killed by the inverse associator. -/
theorem backward_relations (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) (n : ℤ) :
    relations M (bimodule N N') n ≤
      LinearMap.ker (backwardRaw M N N' n) := by
  apply Submodule.span_le.mpr
  rintro z ⟨p, i, q, h, m, a, w, rfl⟩
  change backwardRaw M N N' n
    (DifferentialGradedModule.TensorProduct.balanceGenerator M (bimodule N N').toLeftModule
      p i q n h m a w) = 0
  rw [DifferentialGradedModule.TensorProduct.balanceGenerator, map_sub,
    backwardRaw_ι_tmul_local, backwardRaw_ι_tmul_local, sub_eq_zero]
  have he : backwardInner M N N' n (p + i) q h (M.smul p i m a) =
      (backwardInner M N N' n p (i + q) (balanceRightDegree p i q n h) m).comp
        ((bimodule N N').leftMul i q a) := by
    apply family_ext_local N.toRightModule N' q
    intro r s hrs x y
    subst q
    change backwardInnerRaw M N N' n (p + i) (r + s) h (M.smul p i m a) _ =
      backwardInner M N N' n p (i + (r + s)) _ m
        ((bimodule N N').leftMul i (r + s) a (tmul N.toRightModule N' x y))
    rw [backwardInnerRaw_tmul_local, bimodule_leftMul_tmul, bimoduleXIso_hom_apply]
    erw [backwardInner_cast_local M N N' n p ((i + r) + s) (i + (r + s))
      (add_assoc i r s) (by omega) (by omega) m]
    change _ = backwardInnerRaw M N N' n p ((i + r) + s) _ m _
    rw [backwardInnerRaw_tmul_local, tmul_smul M N p i r m a x]
    erw [apply_cast_local (fun k z ↦ tmul (obj M N) N' (p := k) z y)
      (add_assoc p i r).symm]
    simp only [cast_cast] <;> rfl
  exact congrArg (fun f ↦ f w) he

/-- The degreewise inverse relative-tensor associator. -/
def backward (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) (n : ℤ) :
    (associated M N N').X n →ₗ[R] (iterated M N N').X n :=
  (relations M (bimodule N N') n).liftQ (backwardRaw M N N' n)
    (backward_relations M N N' n)

private theorem forward_tmul_tmul_local (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (p q r : ℤ) (m : M.X p) (x : N.X q) (y : N'.X r) :
    forward M N N' ((p + q) + r) (tmul (obj M N) N' (tmul M N m x) y) =
      cast (congrArg (fun n ↦ ((associated M N N').X n : Type v))
        (add_assoc p q r).symm)
        (tmul M (bimodule N N') m (tmul N.toRightModule N' x y)) := by
  change forwardRaw M N N' ((p + q) + r)
    ((ιMapBifunctor (leftComplex (obj M N)) (rightComplex N')
      (DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (up ℤ)
      (p + q) r ((p + q) + r) rfl).hom ((tmul M N m x) ⊗ₜ[R] y)) = _
  have h := congrArg
    (fun f : DifferentialGradedModule.TensorProduct.baseTensor (R := R)
      ((obj M N).X (p + q)) (N'.X r) ⟶ family M (bimodule N N') ((p + q) + r) ↦
        f ((tmul M N m x) ⊗ₜ[R] y))
    (ι_mapBifunctorDesc (K₁ := leftComplex (obj M N)) (K₂ := rightComplex N')
      (F := DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (c := up ℤ)
      (fun a b hab ↦ forwardComponent M N N' ((p + q) + r) a b hab)
      (p + q) r rfl)
  change forwardRaw M N N' ((p + q) + r) _ =
    forwardInner M N N' ((p + q) + r) (p + q) r rfl y (tmul M N m x) at h
  exact h.trans (forwardInnerRaw_tmul_local M N N' _ _ _ rfl y p q rfl m x)

private theorem backward_tmul_tmul_local (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (p q r : ℤ) (m : M.X p) (x : N.X q) (y : N'.X r) :
    backward M N N' (p + (q + r))
      (tmul M (bimodule N N') m (tmul N.toRightModule N' x y)) =
      cast (congrArg (fun n ↦ ((iterated M N N').X n : Type v)) (add_assoc p q r))
        (tmul (obj M N) N' (tmul M N m x) y) := by
  change backwardRaw M N N' (p + (q + r))
    ((ιMapBifunctor (leftComplex M) (rightComplex (bimodule N N'))
      (DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (up ℤ)
      p (q + r) (p + (q + r)) rfl).hom (m ⊗ₜ[R] (tmul N.toRightModule N' x y))) = _
  have h := congrArg
    (fun f : DifferentialGradedModule.TensorProduct.baseTensor (R := R)
      (M.X p) ((bimodule N N').X (q + r)) ⟶ family (obj M N) N' (p + (q + r)) ↦
        f (m ⊗ₜ[R] (tmul N.toRightModule N' x y)))
    (ι_mapBifunctorDesc (K₁ := leftComplex M) (K₂ := rightComplex (bimodule N N'))
      (F := DifferentialGradedModule.TensorProduct.baseBifunctor (R := R)) (c := up ℤ)
      (fun a b hab ↦ backwardComponent M N N' (p + (q + r)) a b hab) p (q + r) rfl)
  change backwardRaw M N N' (p + (q + r)) _ =
    backwardInner M N N' (p + (q + r)) p (q + r) rfl m (tmul N.toRightModule N' x y) at h
  exact h.trans (backwardInnerRaw_tmul_local M N N' _ _ _ rfl m q r rfl x y)

private theorem backward_forward_local (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) (n : ℤ) :
    (backward M N N' n).comp (forward M N N' n) = LinearMap.id := by
  apply family_ext_local (obj M N) N' n
  intro p q hpq z y
  subst n
  change backward M N N' (p + q)
    (forward M N N' (p + q) (tmul (obj M N) N' z y)) = tmul (obj M N) N' z y
  have he : (backward M N N' (p + q)).comp
      ((forward M N N' (p + q)).comp (tmulLeft (obj M N) N' y)) =
        tmulLeft (obj M N) N' y := by
    apply family_ext_local M N p
    intro r s hrs m x
    subst p
    change backward M N N' ((r + s) + q)
      (forward M N N' ((r + s) + q) (tmul (obj M N) N' (tmul M N m x) y)) =
        tmul (obj M N) N' (tmul M N m x) y
    rw [forward_tmul_tmul_local,
      apply_cast_local (fun n z ↦ backward M N N' n z) (add_assoc r s q).symm,
      backward_tmul_tmul_local]
    simp only [cast_cast, cast_eq]
  exact congrArg (fun f ↦ f z) he

private theorem forward_backward_local (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) (n : ℤ) :
    (forward M N N' n).comp (backward M N N' n) = LinearMap.id := by
  apply family_ext_local M (bimodule N N') n
  intro p q hpq m z
  subst n
  change forward M N N' (p + q)
    (backward M N N' (p + q) (tmul M (bimodule N N') m z)) =
      tmul M (bimodule N N') m z
  have he : (forward M N N' (p + q)).comp
      ((backward M N N' (p + q)).comp (tmulRight M (bimodule N N') m)) =
        tmulRight M (bimodule N N') m := by
    apply family_ext_local N.toRightModule N' q
    intro r s hrs x y
    subst q
    change forward M N N' (p + (r + s))
      (backward M N N' (p + (r + s))
        (tmul M (bimodule N N') m (tmul N.toRightModule N' x y))) =
          tmul M (bimodule N N') m (tmul N.toRightModule N' x y)
    rw [backward_tmul_tmul_local,
      apply_cast_local (fun n z ↦ forward M N N' n z) (add_assoc p r s),
      forward_tmul_tmul_local]
    simp only [cast_cast, cast_eq]
  exact congrArg (fun f ↦ f z) he

set_option maxHeartbeats 800000 in
private theorem forward_map_local (M M' : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    {j : ℤ} (g : DifferentialGradedModule.GradedHom A M M' j) (n : ℤ) :
    (forward M' N N' (n + j)).comp (mapLinear N' (map N g) n) =
      (mapLinear (bimodule N N') g n).comp (forward M N N' n) := by
  apply family_ext_local (obj M N) N' n
  intro p q hpq w y
  subst n
  have he : (forward M' N N' ((p + q) + j)).comp
      ((mapLinear N' (map N g) (p + q)).comp (tmulLeft (obj M N) N' y)) =
      (mapLinear (bimodule N N') g (p + q)).comp
        ((forward M N N' (p + q)).comp (tmulLeft (obj M N) N' y)) := by
    apply family_ext_local M N p
    intro r s hrs m x
    subst p
    change forward M' N N' (((r + s) + q) + j)
      (map N' (map N g) ((r + s) + q) (tmul (obj M N) N' (tmul M N m x) y)) =
        map (bimodule N N') g ((r + s) + q)
          (forward M N N' ((r + s) + q) (tmul (obj M N) N' (tmul M N m x) y))
    rw [map_tmul, map_tmul, forward_tmul_tmul_local]
    erw [apply_cast_local (fun k z ↦ forward M' N N' k z)
        (mapDegree (r + s) q ((r + s) + q) j rfl),
      apply_cast_local (fun k z ↦ tmul (obj M' N) N' (p := k) z y)
        (mapDegree r s (r + s) j rfl),
      apply_cast_local (fun k z ↦ forward M' N N' k z)
        (congrArg (fun k ↦ k + q) (mapDegree r s (r + s) j rfl)),
      map_cast (bimodule N N') g (add_assoc r s q).symm]
    rw [forward_tmul_tmul_local, map_tmul]
    simp only [cast_cast]
    rfl
  exact congrArg (fun f ↦ f w) he

set_option maxHeartbeats 1600000 in
/-- The forward associator as a morphism of right differential graded `C`-modules. -/
@[stacks 0BZ8 "forward morphism of the relative tensor associator"]
def hom (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) :
    iterated M N N' ⟶ associated M N N' where
  hom := forward M N N'
  comm_d := by
    intro n z
    have he : (forward M N N' (n + 1)).comp ((iterated M N N').d n) =
        ((associated M N N').d n).comp (forward M N N' n) := by
      apply family_ext_local (obj M N) N' n
      intro p q hpq w y
      subst n
      have hi : (forward M N N' ((p + q) + 1)).comp
          (((iterated M N N').d (p + q)).comp (tmulLeft (obj M N) N' y)) =
          ((associated M N N').d (p + q)).comp
            ((forward M N N' (p + q)).comp (tmulLeft (obj M N) N' y)) := by
        apply family_ext_local M N p
        intro r s hrs m x
        subst p
        change forward M N N' (((r + s) + q) + 1)
          ((obj (obj M N) N').d ((r + s) + q)
            (tmul (obj M N) N' (tmul M N m x) y)) =
          (associated M N N').d ((r + s) + q)
            (forward M N N' ((r + s) + q)
              (tmul (obj M N) N' (tmul M N m x) y))
        rw [obj_d_tmul_local (obj M N) N' (r + s) q (tmul M N m x) y,
          forward_tmul_tmul_local]
        erw [map_add, map_smul]
        erw [apply_cast_local (fun k z ↦ forward M N N' k z)
            (DifferentialGradedModule.TensorProduct.differentialLeftDegree (r + s) q),
          apply_cast_local (fun k z ↦ forward M N N' k z)
            (DifferentialGradedModule.TensorProduct.differentialRightDegree (r + s) q),
          apply_cast_local (fun k z ↦ (associated M N N').d k z) (add_assoc r s q).symm]
        erw [obj_d_tmul_local M N r s m x,
          obj_d_tmul_local M (bimodule N N') r (s + q) m (tmul N.toRightModule N' x y)]
        erw [tmul_add_left_local, tmul_smul_left_local, map_add, map_smul]
        erw [apply_cast_local (fun k z ↦ tmul (obj M N) N' (p := k) z y)
            (DifferentialGradedModule.TensorProduct.differentialLeftDegree r s),
          apply_cast_local (fun k z ↦ tmul (obj M N) N' (p := k) z y)
            (DifferentialGradedModule.TensorProduct.differentialRightDegree r s),
          apply_cast_local (fun k z ↦ forward M N N' k z)
            (congrArg (fun k ↦ k + q)
              (DifferentialGradedModule.TensorProduct.differentialLeftDegree r s)),
          apply_cast_local (fun k z ↦ forward M N N' k z)
            (congrArg (fun k ↦ k + q)
              (DifferentialGradedModule.TensorProduct.differentialRightDegree r s))]
        rw [forward_tmul_tmul_local, forward_tmul_tmul_local, forward_tmul_tmul_local]
        change _ = cast _ (cast _ (tmul M (bimodule N N') (M.d r m)
            (tmul N.toRightModule N' x y)) + (r.negOnePow : R) • cast _
            (tmul M (bimodule N N') m
              ((obj N.toRightModule N').d (s + q) (tmul N.toRightModule N' x y))))
        rw [obj_d_tmul_local N.toRightModule N' s q x y]
        erw [tmul_add_right_local M (bimodule N N') m
            (cast (congrArg (fun k ↦ (family N.toRightModule N' k : Type v))
              (DifferentialGradedModule.TensorProduct.differentialLeftDegree s q))
              (tmul N.toRightModule N' (N.toRightModule.d s x) y))
            ((s.negOnePow : R) • cast
              (congrArg (fun k ↦ (family N.toRightModule N' k : Type v))
                (DifferentialGradedModule.TensorProduct.differentialRightDegree s q))
              (tmul N.toRightModule N' x (N'.toLeftModule.d q y))),
          tmul_smul_right_local M (bimodule N N') (s.negOnePow : R) m
            (cast (congrArg (fun k ↦ (family N.toRightModule N' k : Type v))
              (DifferentialGradedModule.TensorProduct.differentialRightDegree s q))
              (tmul N.toRightModule N' x (N'.toLeftModule.d q y)))]
        erw [apply_cast_local (fun k z ↦ tmul M (bimodule N N') (q := k) m z)
            (DifferentialGradedModule.TensorProduct.differentialLeftDegree s q),
          apply_cast_local (fun k z ↦ tmul M (bimodule N N') (q := k) m z)
            (DifferentialGradedModule.TensorProduct.differentialRightDegree s q)]
        dsimp only [associated, iterated, obj]
        simp (disch := omega) only [cast_add_local (family M (bimodule N N')),
          cast_smul_local (family M (bimodule N N'))]
        simp only [cast_cast, smul_add, smul_smul, Int.negOnePow_add, Units.val_mul,
          Int.cast_mul, add_assoc]
        conv_lhs =>
          arg 1
          erw [cast_add_smul_local (family M (bimodule N N'))
            (DifferentialGradedModule.TensorProduct.differentialLeftDegree (r + s) q)]
        simp only [cast_cast]
        exact add_assoc _ _ _
      exact congrArg (fun f ↦ f w) hi
    exact congrArg (fun f ↦ f z) he
  comm_smul := by
    intro n i z a
    have hr : (bimodule N N').rightMul = (obj N.toRightModule N').smul :=
      eq_of_heq (rightModule_smul_heq_local (bimodule_toRightModule N N'))
    have he : (forward M N N' (n + i)).comp
        ((rightMul (obj M N) N' n i).flip a) =
        ((rightMul M (bimodule N N') n i).flip a).comp
          (forward M N N' n) := by
      apply family_ext_local (obj M N) N' n
      intro p q hpq w y
      subst n
      have hi : (forward M N N' ((p + q) + i)).comp
          (((rightMul (obj M N) N' (p + q) i).flip a).comp
            (tmulLeft (obj M N) N' y)) =
          ((rightMul M (bimodule N N') (p + q) i).flip a).comp
            ((forward M N N' (p + q)).comp (tmulLeft (obj M N) N' y)) := by
        apply family_ext_local M N p
        intro r s hrs m x
        subst p
        change forward M N N' (((r + s) + q) + i)
          (rightMul (obj M N) N' ((r + s) + q) i
            (tmul (obj M N) N' (tmul M N m x) y) a) =
          rightMul M (bimodule N N') ((r + s) + q) i
            (forward M N N' ((r + s) + q)
              (tmul (obj M N) N' (tmul M N m x) y)) a
        rw [rightMul_tmul, forward_tmul_tmul_local]
        erw [apply_cast_local (fun n z ↦ forward M N N' n z)
            (rightDegree (r + s) q ((r + s) + q) i rfl),
          rightMul_cast M (bimodule N N') (add_assoc r s q).symm]
        rw [forward_tmul_tmul_local, rightMul_tmul]
        rw [hr]
        change cast _ (cast _ (tmul M (bimodule N N') m
            (tmul N.toRightModule N' x (N'.rightMul q i y a)))) =
          cast _ (cast _ (tmul M (bimodule N N') m
            (rightMul N.toRightModule N' (s + q) i
              (tmul N.toRightModule N' x y) a)))
        rw [rightMul_tmul]
        erw [tmul_cast_right M (bimodule N N') (rightDegree s q (s + q) i rfl) m
          (tmul N.toRightModule N' x (N'.rightMul q i y a))]
        dsimp only [associated, iterated, obj]
        simp only [cast_cast]
      exact congrArg (fun f ↦ f w) hi
    exact congrArg (fun f ↦ f z) he

/-- The inverse associator as a morphism of right differential graded `C`-modules. -/
@[stacks 0BZ8 "inverse morphism of the relative tensor associator"]
def inv (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) :
    associated M N N' ⟶ iterated M N N' where
  hom := backward M N N'
  comm_d := by
    intro n z
    have hbf (k : ℤ) (x : (iterated M N N').X k) :
        backward M N N' k (forward M N N' k x) = x :=
      congrArg (fun f ↦ f x) (backward_forward_local M N N' k)
    have hfb (k : ℤ) (x : (associated M N N').X k) :
        forward M N N' k (backward M N N' k x) = x :=
      congrArg (fun f ↦ f x) (forward_backward_local M N N' k)
    have h := (hom M N N').comm_d n (backward M N N' n z)
    change forward M N N' (n + 1) _ =
      (associated M N N').d n (forward M N N' n (backward M N N' n z)) at h
    rw [hfb] at h
    have h' := congrArg (backward M N N' (n + 1)) h
    rw [hbf] at h'
    exact h'.symm
  comm_smul := by
    intro p i z a
    have hbf (k : ℤ) (x : (iterated M N N').X k) :
        backward M N N' k (forward M N N' k x) = x :=
      congrArg (fun f ↦ f x) (backward_forward_local M N N' k)
    have hfb (k : ℤ) (x : (associated M N N').X k) :
        forward M N N' k (backward M N N' k x) = x :=
      congrArg (fun f ↦ f x) (forward_backward_local M N N' k)
    have h := (hom M N N').comm_smul p i (backward M N N' p z) a
    change forward M N N' (p + i) _ =
      (associated M N N').smul p i (forward M N N' p (backward M N N' p z)) a at h
    rw [hfb] at h
    have h' := congrArg (backward M N N' (p + i)) h
    rw [hbf] at h'
    exact h'.symm

end Associator

/-- Relative tensor products of differential graded modules and composable bimodules are
canonically associative. -/
@[stacks 0BZ8 "associativity of relative tensor products of differential graded bimodules"]
def associator (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) :
    iterated M N N' ≅ associated M N N' where
  hom := Associator.hom M N N'
  inv := Associator.inv M N N'
  hom_inv_id := by
    apply DifferentialGradedModule.hom_ext
    intro n z
    exact congrArg (fun f ↦ f z) (Associator.backward_forward_local M N N' n)
  inv_hom_id := by
    apply DifferentialGradedModule.hom_ext
    intro n z
    exact congrArg (fun f ↦ f z) (Associator.forward_backward_local M N N' n)

/-- The forward associator sends a nested pure tensor to the associated pure tensor. -/
@[stacks 0BZ8 "forward relative tensor associator on pure tensors"]
theorem associatorHom_tmul_tmul (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (p q r : ℤ) (m : M.X p) (x : N.X q) (y : N'.X r) :
    (associator M N N').hom.hom ((p + q) + r)
        (tmul (obj M N) N' (tmul M N m x) y) =
      cast
        (congrArg (fun n : ℤ ↦ ((associated M N N').X n : Type v))
          (add_assoc p q r).symm)
        (tmul M (bimodule N N') m (tmul N.toRightModule N' x y)) := by
  exact Associator.forward_tmul_tmul_local M N N' p q r m x y

/-- The inverse associator sends an associated pure tensor to the nested pure tensor. -/
@[stacks 0BZ8 "inverse relative tensor associator on pure tensors"]
theorem associatorInv_tmul_tmul (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (p q r : ℤ) (m : M.X p) (x : N.X q) (y : N'.X r) :
    (associator M N N').inv.hom (p + (q + r))
        (tmul M (bimodule N N') m (tmul N.toRightModule N' x y)) =
      cast
        (congrArg (fun n : ℤ ↦ ((iterated M N N').X n : Type v))
          (add_assoc p q r))
        (tmul (obj M N) N' (tmul M N m x) y) := by
  exact Associator.backward_tmul_tmul_local M N N' p q r m x y

namespace Associator

/-- The component of tensor associativity on closed degree-zero categories. -/
@[stacks 0BZ8 "component of tensor associativity on closed categories"]
def compApp (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (M : Comp R (DifferentialGradedModule.{u, v} A)) :
    ((dgFunctor N).mapComp ⋙ (dgFunctor N').mapComp).obj M ≅
      (dgFunctor (bimodule N N')).mapComp.obj M where
  hom := DifferentialGradedModule.homToCompHom (Associator.hom M.obj N N')
  inv := DifferentialGradedModule.homToCompHom (Associator.inv M.obj N N')
  hom_inv_id := by
    change DifferentialGradedCategory.CompHom.comp
        (DifferentialGradedModule.homToCompHom (Associator.hom M.obj N N'))
        (DifferentialGradedModule.homToCompHom (Associator.inv M.obj N N')) =
      DifferentialGradedCategory.CompHom.id (iterated M.obj N N')
    have h := (DifferentialGradedModule.toComp C).map_comp
      (Associator.hom M.obj N N') (Associator.inv M.obj N N')
    change DifferentialGradedModule.homToCompHom
        (Associator.hom M.obj N N' ≫ Associator.inv M.obj N N') =
      DifferentialGradedCategory.CompHom.comp
        (DifferentialGradedModule.homToCompHom (Associator.hom M.obj N N'))
        (DifferentialGradedModule.homToCompHom (Associator.inv M.obj N N')) at h
    have hi := congrArg DifferentialGradedModule.homToCompHom
      (associator M.obj N N').hom_inv_id
    have hid := (DifferentialGradedModule.toComp C).map_id (iterated M.obj N N')
    change DifferentialGradedModule.homToCompHom (𝟙 (iterated M.obj N N')) =
      DifferentialGradedCategory.CompHom.id (iterated M.obj N N') at hid
    exact h.symm.trans (hi.trans hid)
  inv_hom_id := by
    change DifferentialGradedCategory.CompHom.comp
        (DifferentialGradedModule.homToCompHom (Associator.inv M.obj N N'))
        (DifferentialGradedModule.homToCompHom (Associator.hom M.obj N N')) =
      DifferentialGradedCategory.CompHom.id (associated M.obj N N')
    have h := (DifferentialGradedModule.toComp C).map_comp
      (Associator.inv M.obj N N') (Associator.hom M.obj N N')
    change DifferentialGradedModule.homToCompHom
        (Associator.inv M.obj N N' ≫ Associator.hom M.obj N N') =
      DifferentialGradedCategory.CompHom.comp
        (DifferentialGradedModule.homToCompHom (Associator.inv M.obj N N'))
        (DifferentialGradedModule.homToCompHom (Associator.hom M.obj N N')) at h
    have hi := congrArg DifferentialGradedModule.homToCompHom
      (associator M.obj N N').inv_hom_id
    have hid := (DifferentialGradedModule.toComp C).map_id (associated M.obj N N')
    change DifferentialGradedModule.homToCompHom (𝟙 (associated M.obj N N')) =
      DifferentialGradedCategory.CompHom.id (associated M.obj N N') at hid
    exact h.symm.trans (hi.trans hid)

end Associator

/-- Tensor associativity as a natural isomorphism on closed degree-zero categories. -/
@[stacks 0BZ8 "tensor associativity on closed categories"]
def mapCompAssociator (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) :
    (dgFunctor N).mapComp ⋙ (dgFunctor N').mapComp ≅
      (dgFunctor (bimodule N N')).mapComp :=
  NatIso.ofComponents (Associator.compApp N N') (by
    intro X Y f
    apply Subtype.ext
    apply Subtype.ext
    funext n
    apply LinearMap.ext
    intro z
    change DifferentialGradedModule.gradedHomComp
        (DifferentialGradedModule.homToCompHom (Associator.hom Y.obj N N')).val
        (map N' (map N f.val)) n z =
      DifferentialGradedModule.gradedHomComp (map (bimodule N N') f.val)
        (DifferentialGradedModule.homToCompHom (Associator.hom X.obj N N')).val n z
    rw [gradedHomComp_value, gradedHomComp_value]
    change cast _
        (ModuleCat.castLinearMap _ (Associator.forward Y.obj N N' (n + 0))
          (map N' (map N f.val) n z)) =
      cast _ (map (bimodule N N') f.val (n + 0)
        (ModuleCat.castLinearMap _ (Associator.forward X.obj N N' n) z))
    erw [ModuleCat.castLinearMap_apply, ModuleCat.castLinearMap_apply,
      map_cast (bimodule N N') f.val (add_zero n).symm]
    have h := congrArg (fun f ↦ f z)
      (Associator.forward_map_local X.obj Y.obj N N' f.val n)
    change Associator.forward Y.obj N N' (n + 0) _ = _ at h
    erw [h]
    simp only [cast_cast]
    apply eq_of_heq
    exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm)

/-- The forward component of the closed tensor associator is the explicit `compApp`. -/
@[simp, stacks 0BZ8 "forward component of closed tensor associativity"]
theorem mapCompAssociator_hom_app
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (M : Comp R (DifferentialGradedModule.{u, v} A)) :
    (mapCompAssociator N N').hom.app M = (Associator.compApp N N' M).hom := by
  rfl

/-- The inverse component of the closed tensor associator is the inverse of `compApp`. -/
@[simp, stacks 0BZ8 "inverse component of closed tensor associativity"]
theorem mapCompAssociator_inv_app
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (M : Comp R (DifferentialGradedModule.{u, v} A)) :
    (mapCompAssociator N N').inv.app M = (Associator.compApp N N' M).inv := by
  rfl

namespace Associator

/-- The component of tensor associativity on differential graded homotopy categories.  It is kept
under `Associator` because it is implementation data for `mapKAssociator`. -/
@[stacks 0BZ8 "component of tensor associativity on homotopy categories"]
def kApp (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (M : K R (DifferentialGradedModule.{u, v} A)) :
    ((dgFunctor N).mapK ⋙ (dgFunctor N').mapK).obj M ≅
      (dgFunctor (bimodule N N')).mapK.obj M where
  hom := (DifferentialGradedModule.homToCompHom
    (Associator.hom M.obj N N')).toHomotopyClass
  inv := (DifferentialGradedModule.homToCompHom
    (Associator.inv M.obj N N')).toHomotopyClass
  hom_inv_id := by
    change (DifferentialGradedCategory.CompHom.comp
      (compApp N N' M.inComp).hom (compApp N N' M.inComp).inv).toHomotopyClass =
        (DifferentialGradedCategory.CompHom.id (iterated M.obj N N')).toHomotopyClass
    exact congrArg DifferentialGradedCategory.CompHom.toHomotopyClass
      (compApp N N' M.inComp).hom_inv_id
  inv_hom_id := by
    change (DifferentialGradedCategory.CompHom.comp
      (compApp N N' M.inComp).inv (compApp N N' M.inComp).hom).toHomotopyClass =
        (DifferentialGradedCategory.CompHom.id (associated M.obj N N')).toHomotopyClass
    exact congrArg DifferentialGradedCategory.CompHom.toHomotopyClass
      (compApp N N' M.inComp).inv_hom_id

end Associator

/-- Tensoring successively with two composable bimodules is naturally isomorphic on homotopy
categories to tensoring with their relative tensor product. -/
@[stacks 0BZ8 "tensor DG functor composition"]
def mapKAssociator (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C) :
    (dgFunctor N).mapK ⋙ (dgFunctor N').mapK ≅
      (dgFunctor (bimodule N N')).mapK :=
  NatIso.ofComponents (Associator.kApp N N') (by
    intro X Y f
    refine Quotient.inductionOn f ?_
    intro g
    change (DifferentialGradedCategory.CompHom.comp
      (DgFunctor.mapCompHom (dgFunctor N') (DgFunctor.mapCompHom (dgFunctor N) g))
      (Associator.compApp N N' Y.inComp).hom).toHomotopyClass =
        (DifferentialGradedCategory.CompHom.comp (Associator.compApp N N' X.inComp).hom
          (DgFunctor.mapCompHom (dgFunctor (bimodule N N')) g)).toHomotopyClass
    exact congrArg DifferentialGradedCategory.CompHom.toHomotopyClass
      ((mapCompAssociator N N').hom.naturality (X := X.inComp) (Y := Y.inComp) g))

/-- The forward component of the homotopy tensor associator is the explicit `kApp`. -/
@[simp, stacks 0BZ8 "forward component of homotopy tensor associativity"]
theorem mapKAssociator_hom_app
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (M : K R (DifferentialGradedModule.{u, v} A)) :
    (mapKAssociator N N').hom.app M = (Associator.kApp N N' M).hom := by
  rfl

/-- The inverse component of the homotopy tensor associator is the inverse of `kApp`. -/
@[simp, stacks 0BZ8 "inverse component of homotopy tensor associativity"]
theorem mapKAssociator_inv_app
    (N : DifferentialGradedBimodule.{u, v, v, v} A B)
    (N' : DifferentialGradedBimodule.{u, v, v, v} B C)
    (M : K R (DifferentialGradedModule.{u, v} A)) :
    (mapKAssociator N N').inv.app M = (Associator.kApp N N' M).inv := by
  rfl

end DifferentialGradedBimodule.Tensor
