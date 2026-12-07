module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import ReasLib.LinearAlgebra.TensorProduct.RightModule

/-!
# Descent Data for Modules

This file owns the fixed-carrier descent datum for modules along a map of
commutative rings. The three maps on a triple tensor product are constructed
from the supplied equivalence by tensor functoriality, associativity, and
symmetry.
-/

@[expose] public section

open scoped TensorProduct TensorProduct.Right

noncomputable section

namespace Module

universe u v w x y z

namespace DescentDatum

variable {R : Type u} {A : Type v} {N : Type w} {N' : Type x}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup N] [Module R N] [Module A N]
variable [IsScalarTower R A N] [SMulCommClass R A N]
variable [AddCommGroup N'] [Module R N'] [Module A N']
variable [IsScalarTower R A N'] [SMulCommClass R A N']

/-- Extend a descent equivalence over tensor positions `0` and `1`, leaving
the final copy of `A` fixed. -/
noncomputable def extend01
    (e : N ⊗[R] A ≃ₗ[A ⊗[R] A] A ⊗[R] N) :
    (N ⊗[R] A) ⊗[R] A →ₗ[(A ⊗[R] A) ⊗[R] A]
      (A ⊗[R] N) ⊗[R] A :=
  let f : (N ⊗[R] A) ⊗[R] A →ₗ[R] (A ⊗[R] N) ⊗[R] A :=
    TensorProduct.map (e.toLinearMap.restrictScalars R)
      (LinearMap.id : A →ₗ[R] A)
  { toFun := f
    map_add' := f.map_add
    map_smul' := by
      intro s x
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [add_smul, map_add, hs, ht]
      | tmul s c =>
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [smul_add, map_add, hx, hy]
        | tmul z d =>
          change e (s • z) ⊗ₜ[R] (c * d) = (s • e z) ⊗ₜ[R] (c * d)
          rw [e.map_smul] }

/-- The `01` extension applies the descent equivalence to the first outer
tensor factor. -/
theorem extend01_tmul (e : N ⊗[R] A ≃ₗ[A ⊗[R] A] A ⊗[R] N)
    (n : N) (a b : A) :
    extend01 e ((n ⊗ₜ[R] a) ⊗ₜ[R] b) = e (n ⊗ₜ[R] a) ⊗ₜ[R] b := by
  simp [extend01]

private theorem extend12_assoc_smul (a b c d : A) (z : A ⊗[R] N) :
    (TensorProduct.assoc R A A N).symm
        ((a * d) ⊗ₜ[R] ((b ⊗ₜ[R] c : A ⊗[R] A) • z)) =
      (((a ⊗ₜ[R] b) ⊗ₜ[R] c : (A ⊗[R] A) ⊗[R] A) •
        (TensorProduct.assoc R A A N).symm (d ⊗ₜ[R] z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, TensorProduct.tmul_add, map_add, hx, hy]
  | tmul x n =>
      simp [TensorProduct.Right.algebraModule_tmul_smul,
        Algebra.TensorProduct.tmul_mul_tmul,
        smul_eq_mul]

/-- Extend a descent equivalence over tensor positions `1` and `2`, using
the tensor-product associator to leave the first copy of `A` fixed. -/
noncomputable def extend12
    (e : N ⊗[R] A ≃ₗ[A ⊗[R] A] A ⊗[R] N) :
    (A ⊗[R] N) ⊗[R] A →ₗ[(A ⊗[R] A) ⊗[R] A]
      (A ⊗[R] A) ⊗[R] N :=
  let middle : A ⊗[R] (N ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] N) :=
    TensorProduct.map (LinearMap.id : A →ₗ[R] A)
      (e.toLinearMap.restrictScalars R)
  let f : (A ⊗[R] N) ⊗[R] A →ₗ[R] (A ⊗[R] A) ⊗[R] N :=
    (TensorProduct.assoc R A A N).symm.toLinearMap.comp <|
      middle.comp (TensorProduct.assoc R A N A).toLinearMap
  { toFun := f
    map_add' := f.map_add
    map_smul' := by
      intro s x
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [add_smul, map_add, hs, ht]
      | tmul s c =>
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add s t hs ht =>
          simp only [TensorProduct.add_tmul, add_smul, map_add, hs, ht]
        | tmul a b =>
          induction x using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [smul_add, map_add, hx, hy]
          | tmul z t =>
            induction z using TensorProduct.induction_on with
            | zero => simp
            | add x y hx hy =>
              simp only [TensorProduct.add_tmul, smul_add, map_add, hx, hy]
            | tmul d n =>
              change (TensorProduct.assoc R A A N).symm
                  ((a * d) ⊗ₜ[R] e ((b • n) ⊗ₜ[R] (c * t))) = _
              have he := e.map_smul (b ⊗ₜ[R] c : A ⊗[R] A) (n ⊗ₜ[R] t)
              change e ((b • n) ⊗ₜ[R] (c * t)) = _ at he
              rw [he]
              exact extend12_assoc_smul a b c d (e (n ⊗ₜ[R] t)) }

/-- On a pure triple tensor, the `12` extension applies the descent
equivalence to the final two factors. -/
theorem extend12_tmul (e : N ⊗[R] A ≃ₗ[A ⊗[R] A] A ⊗[R] N)
    (a b : A) (n : N) :
    extend12 e ((a ⊗ₜ[R] n) ⊗ₜ[R] b) =
      (TensorProduct.assoc R A A N).symm (a ⊗ₜ[R] e (n ⊗ₜ[R] b)) := by
  simp [extend12]

private theorem extend02_swap_smul (a b c d : A) (z : A ⊗[R] N) :
    let h : (A ⊗[R] N) ⊗[R] A →ₗ[R] (A ⊗[R] A) ⊗[R] N :=
      (TensorProduct.assoc R A A N).symm.toLinearMap.comp <|
        (TensorProduct.map (LinearMap.id : A →ₗ[R] A)
          (TensorProduct.comm R N A).toLinearMap).comp
          (TensorProduct.assoc R A N A).toLinearMap
    h (((a ⊗ₜ[R] c : A ⊗[R] A) • z) ⊗ₜ[R] (b * d)) =
      (((a ⊗ₜ[R] b) ⊗ₜ[R] c : (A ⊗[R] A) ⊗[R] A) • h (z ⊗ₜ[R] d)) := by
  dsimp only
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, TensorProduct.add_tmul, map_add, hx, hy]
  | tmul x n =>
      simp [TensorProduct.Right.algebraModule_tmul_smul,
        Algebra.TensorProduct.tmul_mul_tmul,
        smul_eq_mul]

/-- Extend a descent equivalence over tensor positions `0` and `2`. The
middle and final scalar factors are exchanged before applying the supplied
equivalence, and exchanged back afterwards. -/
noncomputable def extend02
    (e : N ⊗[R] A ≃ₗ[A ⊗[R] A] A ⊗[R] N) :
    (N ⊗[R] A) ⊗[R] A →ₗ[(A ⊗[R] A) ⊗[R] A]
      (A ⊗[R] A) ⊗[R] N :=
  let swapScalars : N ⊗[R] (A ⊗[R] A) →ₗ[R] N ⊗[R] (A ⊗[R] A) :=
    TensorProduct.map (LinearMap.id : N →ₗ[R] N)
      (TensorProduct.comm R A A).toLinearMap
  let applyEquiv : (N ⊗[R] A) ⊗[R] A →ₗ[R] (A ⊗[R] N) ⊗[R] A :=
    TensorProduct.map (e.toLinearMap.restrictScalars R)
      (LinearMap.id : A →ₗ[R] A)
  let swapModule : A ⊗[R] (N ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] N) :=
    TensorProduct.map (LinearMap.id : A →ₗ[R] A)
      (TensorProduct.comm R N A).toLinearMap
  let f : (N ⊗[R] A) ⊗[R] A →ₗ[R] (A ⊗[R] A) ⊗[R] N :=
    (TensorProduct.assoc R A A N).symm.toLinearMap.comp <|
      swapModule.comp <| (TensorProduct.assoc R A N A).toLinearMap.comp <|
        applyEquiv.comp <| (TensorProduct.assoc R N A A).symm.toLinearMap.comp <|
          swapScalars.comp (TensorProduct.assoc R N A A).toLinearMap
  { toFun := f
    map_add' := f.map_add
    map_smul' := by
      intro s x
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [add_smul, map_add, hs, ht]
      | tmul s c =>
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add s t hs ht =>
          simp only [TensorProduct.add_tmul, add_smul, map_add, hs, ht]
        | tmul a b =>
          induction x using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [smul_add, map_add, hx, hy]
          | tmul z t =>
            induction z using TensorProduct.induction_on with
            | zero => simp
            | add x y hx hy =>
              simp only [TensorProduct.add_tmul, smul_add, map_add, hx, hy]
            | tmul n d =>
              have he := e.map_smul (a ⊗ₜ[R] c : A ⊗[R] A) (n ⊗ₜ[R] t)
              change e ((a • n) ⊗ₜ[R] (c * t)) = _ at he
              change (TensorProduct.assoc R A A N).symm
                (TensorProduct.map (LinearMap.id : A →ₗ[R] A)
                  (TensorProduct.comm R N A).toLinearMap
                  ((TensorProduct.assoc R A N A)
                    (e ((a • n) ⊗ₜ[R] (c * t)) ⊗ₜ[R] (b * d)))) = _
              rw [he]
              exact extend02_swap_smul a b c d (e (n ⊗ₜ[R] t)) }

/-- On a pure triple tensor, the `02` extension applies the descent
equivalence after transposing the two scalar factors. -/
theorem extend02_tmul (e : N ⊗[R] A ≃ₗ[A ⊗[R] A] A ⊗[R] N)
    (n : N) (a b : A) :
    extend02 e ((n ⊗ₜ[R] a) ⊗ₜ[R] b) =
      (TensorProduct.assoc R A A N).symm
        (TensorProduct.map (LinearMap.id : A →ₗ[R] A)
          (TensorProduct.comm R N A).toLinearMap
          ((TensorProduct.assoc R A N A) (e (n ⊗ₜ[R] b) ⊗ₜ[R] a))) := by
  simp [extend02]

/-- The cocycle condition for a module descent equivalence: its consecutive
`01` and `12` extensions agree with its `02` extension. -/
def CocycleCondition
    (e : N ⊗[R] A ≃ₗ[A ⊗[R] A] A ⊗[R] N) : Prop :=
  (extend12 e).comp (extend01 e) = extend02 e

/-- The named cocycle condition is exactly equality of the two canonical
maps on the triple tensor product. -/
theorem cocycleCondition_iff
    (e : N ⊗[R] A ≃ₗ[A ⊗[R] A] A ⊗[R] N) :
    CocycleCondition e ↔ (extend12 e).comp (extend01 e) = extend02 e := Iff.rfl

end DescentDatum

/-- An `A`-module descent datum along `R → A`: an `A ⊗[R] A`-linear
equivalence together with its cocycle law on the triple tensor product. -/
structure DescentDatum (R : Type u) (A : Type v) (N : Type w)
    [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup N] [Module R N] [Module A N]
    [IsScalarTower R A N] [SMulCommClass R A N] where
  /-- The comparison between extension on the right and extension on the left. -/
  equiv : N ⊗[R] A ≃ₗ[A ⊗[R] A] A ⊗[R] N
  /-- Compatibility of the three pullbacks to the triple tensor product. -/
  cocycle : DescentDatum.CocycleCondition equiv

namespace DescentDatum

variable {R : Type u} {A : Type v} {N : Type w} {N' : Type x}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup N] [Module R N] [Module A N]
variable [IsScalarTower R A N] [SMulCommClass R A N]
variable [AddCommGroup N'] [Module R N'] [Module A N']
variable [IsScalarTower R A N'] [SMulCommClass R A N']

/-- Construct a module descent datum from its explicit equivalence and
cocycle proof. -/
def ofEquiv (e : N ⊗[R] A ≃ₗ[A ⊗[R] A] A ⊗[R] N)
    (h : CocycleCondition e) : DescentDatum R A N :=
  { equiv := e
    cocycle := h }

/-- Reading the equivalence from `ofEquiv` returns the supplied equivalence. -/
theorem ofEquiv_equiv (e : N ⊗[R] A ≃ₗ[A ⊗[R] A] A ⊗[R] N)
    (h : CocycleCondition e) : (ofEquiv e h).equiv = e := rfl

/-- The cocycle of a descent datum evaluated at an element of the triple
tensor product. -/
theorem cocycle_apply (D : DescentDatum R A N) (x : (N ⊗[R] A) ⊗[R] A) :
    extend12 D.equiv (extend01 D.equiv x) = extend02 D.equiv x := D.cocycle ▸ rfl

/-- Tensor an `A`-linear map with the identity on the right, as an
`A ⊗[R] A`-linear map. -/
def mapFirst (f : N →ₗ[A] N') :
    N ⊗[R] A →ₗ[A ⊗[R] A] N' ⊗[R] A :=
  let g : N ⊗[R] A →ₗ[R] N' ⊗[R] A :=
    TensorProduct.map (f.restrictScalars R) (LinearMap.id : A →ₗ[R] A)
  { toFun := g
    map_add' := g.map_add
    map_smul' := by
      intro s x
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp [add_smul, hs, ht]
      | tmul a b =>
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp [smul_add, hx, hy]
        | tmul n c =>
          simp [g, TensorProduct.Right.algebraModule_tmul_smul, map_smul] }

/-- `mapFirst` acts on pure tensors by applying the map to the first factor. -/
theorem mapFirst_tmul (f : N →ₗ[A] N') (n : N) (a : A) :
    mapFirst f (n ⊗ₜ[R] a) = f n ⊗ₜ[R] a := by simp [mapFirst]

/-- Tensor an `A`-linear map with the identity on the left, as an
`A ⊗[R] A`-linear map. -/
def mapSecond (f : N →ₗ[A] N') :
    A ⊗[R] N →ₗ[A ⊗[R] A] A ⊗[R] N' :=
  let g : A ⊗[R] N →ₗ[R] A ⊗[R] N' :=
    TensorProduct.map (LinearMap.id : A →ₗ[R] A) (f.restrictScalars R)
  { toFun := g
    map_add' := g.map_add
    map_smul' := by
      intro s x
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp [add_smul, hs, ht]
      | tmul a b =>
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp [smul_add, hx, hy]
        | tmul n c =>
          simp [g, TensorProduct.Right.algebraModule_tmul_smul, map_smul] }

/-- `mapSecond` acts on pure tensors by applying the map to the second factor. -/
theorem mapSecond_tmul (f : N →ₗ[A] N') (a : A) (n : N) :
    mapSecond f (a ⊗ₜ[R] n) = a ⊗ₜ[R] f n := by simp [mapSecond]

/-- A morphism of module descent data is an `A`-linear map commuting with
the two descent equivalences. -/
structure Hom (D : DescentDatum R A N) (D' : DescentDatum R A N') where
  /-- The underlying map of `A`-modules. -/
  hom : N →ₗ[A] N'
  /-- Compatibility with the descent equivalences. -/
  comm : D'.equiv.toLinearMap.comp (mapFirst hom) =
    (mapSecond hom).comp D.equiv.toLinearMap

namespace Hom

variable {D : DescentDatum R A N} {D' : DescentDatum R A N'}

/-- Construct a morphism of descent data from an `A`-linear map and its
compatibility proof. -/
def ofLinearMap (f : N →ₗ[A] N')
    (h : D'.equiv.toLinearMap.comp (mapFirst f) =
      (mapSecond f).comp D.equiv.toLinearMap) : Hom D D' :=
  { hom := f
    comm := h }

/-- Two morphisms of descent data are equal when their underlying linear
maps are equal. -/
theorem ext {f g : Hom D D'} (h : f.hom = g.hom) : f = g := by cases f; cases g; cases h; rfl

/-- The identity morphism of a module descent datum. -/
def id (D : DescentDatum R A N) : Hom D D where
  hom := LinearMap.id
  comm := by
    ext x
    simp [mapFirst, mapSecond]

/-- The underlying linear map of an identity morphism is the identity. -/
theorem id_hom (D : DescentDatum R A N) : (id D).hom = LinearMap.id := rfl

/-- Compose two morphisms of module descent data. -/
def comp {N'' : Type y} [AddCommGroup N''] [Module R N''] [Module A N'']
    [IsScalarTower R A N''] [SMulCommClass R A N'']
    {D'' : DescentDatum R A N''} (f : Hom D D') (g : Hom D' D'') : Hom D D'' where
  hom := g.hom.comp f.hom
  comm := by
    have hfirst : mapFirst (R := R) (g.hom.comp f.hom) =
        (mapFirst (R := R) g.hom).comp (mapFirst (R := R) f.hom) := by
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul n a => rfl
    have hsecond : mapSecond (R := R) (g.hom.comp f.hom) =
        (mapSecond (R := R) g.hom).comp (mapSecond (R := R) f.hom) := by
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a n => rfl
    rw [hfirst, hsecond, ← LinearMap.comp_assoc, g.comm,
      LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc]

/-- The underlying linear map of a composite is the composite of the
underlying linear maps. -/
theorem comp_hom {N'' : Type y} [AddCommGroup N''] [Module R N''] [Module A N'']
    [IsScalarTower R A N''] [SMulCommClass R A N'']
    {D'' : DescentDatum R A N''} (f : Hom D D') (g : Hom D' D'') :
    (comp f g).hom = g.hom.comp f.hom := rfl

/-- Left identity for morphisms of module descent data. -/
theorem id_comp (f : Hom D D') : comp (id D) f = f := by
  apply Hom.ext
  ext x
  rfl

/-- Right identity for morphisms of module descent data. -/
theorem comp_id (f : Hom D D') : comp f (id D') = f := by
  apply Hom.ext
  ext x
  rfl

/-- Associativity of composition for morphisms of module descent data. -/
theorem assoc {N'' : Type y} {N''' : Type z}
    [AddCommGroup N''] [Module R N''] [Module A N'']
    [IsScalarTower R A N''] [SMulCommClass R A N'']
    [AddCommGroup N'''] [Module R N'''] [Module A N''']
    [IsScalarTower R A N'''] [SMulCommClass R A N''']
    {D'' : DescentDatum R A N''} {D''' : DescentDatum R A N'''}
    (f : Hom D D') (g : Hom D' D'') (h : Hom D'' D''') :
    comp (comp f g) h = comp f (comp g h) := by
  apply Hom.ext
  ext x
  rfl

end Hom

end DescentDatum

end Module
