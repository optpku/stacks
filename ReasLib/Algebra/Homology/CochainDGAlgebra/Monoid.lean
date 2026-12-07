module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Component
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cochain differential graded algebras from monoid objects

A monoid object in cochain complexes carries exactly the unit, homogeneous multiplication, and
coherence needed for a cochain differential graded algebra.  This file exposes that recovery as a
functor, so constructions performed in the monoidal category of complexes can feed the elementary
`CochainDGAlgebra` API directly.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

/-- The degree-zero unit extracted from a monoid object in cochain complexes. -/
@[stacks 0FRF "unit extracted from a cochain-complex monoid"]
noncomputable def ofMonOne
    (A : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) : A.X.X 0 :=
  (HomologicalComplex.Monoidal.unitHomComponent A.mon.one).hom (1 : R)

/-- The homogeneous multiplication extracted from a monoid object in cochain complexes. -/
@[stacks 0FRF "multiplication extracted from a cochain-complex monoid"]
noncomputable def ofMonMul
    (A : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) (n m : ℤ) :
    A.X.X n →ₗ[R] A.X.X m →ₗ[R] A.X.X (n + m) :=
  _root_.TensorProduct.curry
    (HomologicalComplex.Monoidal.tensorHomComponent A.mon.mul n m).hom

/-- Evaluate a homogeneous product in any equal target degree. -/
private theorem ofMonMul_cast
    (A : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) (i j l : ℤ) (h : i + j = l)
    (a : A.X.X i) (b : A.X.X j) :
    cast (congrArg (fun n : ℤ ↦ (A.X.X n : Type u)) h) (ofMonMul A i j a b) =
      (HomologicalComplex.ιTensorObj A.X A.X i j l h ≫ A.mon.mul.f l)
        (TensorProduct.tmul R a b) := by
  subst l
  rfl

/-- The multiplication extracted from a cochain-complex monoid is associative. -/
theorem ofMon_mul_assoc
    (A : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) (i j k : ℤ)
    (a : A.X.X i) (b : A.X.X j) (c : A.X.X k) :
    cast (congrArg (fun n : ℤ ↦ (A.X.X n : Type u)) (add_assoc i j k))
        (ofMonMul A (i + j) k (ofMonMul A i j a b) c) =
      ofMonMul A i (j + k) a (ofMonMul A j k b c) := by
  let l := i + (j + k)
  let ι := HomologicalComplex.mapBifunctor₁₂.ι
    (curriedTensor (ModuleCat.{u} R)) (curriedTensor (ModuleCat.{u} R))
    A.X A.X A.X (ComplexShape.up ℤ) (ComplexShape.up ℤ) i j k l (add_assoc i j k)
  have h := congrArg
    (fun f : (A.X ⊗ A.X) ⊗ A.X ⟶ A.X ↦ ι ≫ f.f l) (MonObj.mul_assoc A.X)
  have ha := HomologicalComplex.ι_mapBifunctorAssociatorX_hom
    (curriedAssociatorNatIso (ModuleCat.{u} R)) A.X A.X A.X
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    i j k l (add_assoc i j k)
  rw [HomologicalComplex.mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ i j k (i+j) l rfl (add_assoc i j k),
    HomologicalComplex.mapBifunctor₂₃.ι_eq _ _ _ _ _ _ _ _ i j k (j+k) l rfl rfl] at ha
  change ι ≫ (HomologicalComplex.tensorHom A.mon.mul (𝟙 A.X)).f l ≫ A.mon.mul.f l =
    ι ≫ (HomologicalComplex.associator A.X A.X A.X).hom.f l ≫
      (HomologicalComplex.tensorHom (𝟙 A.X) A.mon.mul).f l ≫ A.mon.mul.f l at h
  change ι ≫ (HomologicalComplex.associator A.X A.X A.X).hom.f l = _ at ha
  rw [← Category.assoc ι ((HomologicalComplex.associator A.X A.X A.X).hom.f l)
    ((HomologicalComplex.tensorHom (𝟙 A.X) A.mon.mul).f l ≫ A.mon.mul.f l), ha] at h
  dsimp [ι] at h
  rw [HomologicalComplex.mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ i j k (i+j) l rfl (add_assoc i j k)] at h
  set_option backward.isDefEq.respectTransparency false in
    simp only [HomologicalComplex.tensorHom, HomologicalComplex.ιTensorObj,
      Category.assoc, HomologicalComplex.ι_mapBifunctorMap_assoc] at h
  have hv := congrArg (fun f ↦ (ModuleCat.Hom.hom f)
    (TensorProduct.tmul R (TensorProduct.tmul R a b) c)) h
  change (HomologicalComplex.ιTensorObj A.X A.X (i+j) k l (add_assoc i j k) ≫
      A.mon.mul.f l).hom (ofMonMul A i j a b ⊗ₜ[R] c) =
    ofMonMul A i (j+k) a (ofMonMul A j k b c) at hv
  rw [ofMonMul_cast]
  exact hv

/-- The unit extracted from a cochain-complex monoid acts on the left. -/
theorem ofMon_one_mul
    (A : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) (n : ℤ) (a : A.X.X n) :
    cast (congrArg (fun i : ℤ ↦ (A.X.X i : Type u)) (zero_add n))
        (ofMonMul A 0 n (ofMonOne A) a) = a := by
  have h : (λ_ A.X).inv ≫ (A.mon.one ▷ A.X) ≫ A.mon.mul = 𝟙 A.X := by simp
  have hn := congrArg (fun f : A.X ⟶ A.X ↦ f.f n) h
  change (HomologicalComplex.leftUnitor' A.X).inv n ≫
      (HomologicalComplex.tensorHom A.mon.one (𝟙 A.X)).f n ≫ A.mon.mul.f n = 𝟙 (A.X.X n) at hn
  rw [HomologicalComplex.leftUnitor'_inv] at hn
  have hι := HomologicalComplex.ι_mapBifunctorMap
    (F := curriedTensor (ModuleCat.{u} R)) (c := ComplexShape.up ℤ)
    A.mon.one (𝟙 A.X) 0 n n (zero_add n)
  change HomologicalComplex.ιTensorObj (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ)) A.X 0 n n (zero_add n) ≫
      (HomologicalComplex.tensorHom A.mon.one (𝟙 A.X)).f n =
    (A.mon.one.f 0 ▷ A.X.X n) ≫ (A.X.X 0 ◁ (𝟙 (A.X.X n))) ≫ HomologicalComplex.ιTensorObj A.X A.X 0 n n (zero_add n) at hι
  simp only [Category.assoc] at hn
  rw [← Category.assoc
    (HomologicalComplex.ιTensorObj (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ)) A.X 0 n n (zero_add n))
    ((HomologicalComplex.tensorHom A.mon.one (𝟙 A.X)).f n) (A.mon.mul.f n)] at hn
  set_option backward.isDefEq.respectTransparency false in
    rw [hι] at hn
  have hv := congrArg (fun f ↦ f a) hn
  rw [ofMonMul_cast]
  simpa [ofMonMul, ofMonOne, HomologicalComplex.Monoidal.tensorHomComponent,
    HomologicalComplex.Monoidal.unitHomComponent, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply] using hv

/-- The unit extracted from a cochain-complex monoid acts on the right. -/
theorem ofMon_mul_one
    (A : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) (n : ℤ) (a : A.X.X n) :
    cast (congrArg (fun i : ℤ ↦ (A.X.X i : Type u)) (add_zero n))
        (ofMonMul A n 0 a (ofMonOne A)) = a := by
  have h : (ρ_ A.X).inv ≫ (A.X ◁ A.mon.one) ≫ A.mon.mul = 𝟙 A.X := by simp
  have hn := congrArg (fun f : A.X ⟶ A.X ↦ f.f n) h
  change (HomologicalComplex.rightUnitor' A.X).inv n ≫
      (HomologicalComplex.tensorHom (𝟙 A.X) A.mon.one).f n ≫ A.mon.mul.f n = 𝟙 (A.X.X n) at hn
  rw [HomologicalComplex.rightUnitor'_inv] at hn
  have hι := HomologicalComplex.ι_mapBifunctorMap
    (F := curriedTensor (ModuleCat.{u} R)) (c := ComplexShape.up ℤ)
    (𝟙 A.X) A.mon.one n 0 n (add_zero n)
  change HomologicalComplex.ιTensorObj A.X (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ)) n 0 n (add_zero n) ≫
      (HomologicalComplex.tensorHom (𝟙 A.X) A.mon.one).f n =
    ((𝟙 (A.X.X n)) ▷ (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ)).X 0) ≫ (A.X.X n ◁ A.mon.one.f 0) ≫ HomologicalComplex.ιTensorObj A.X A.X n 0 n (add_zero n) at hι
  simp only [Category.assoc] at hn
  rw [← Category.assoc
    (HomologicalComplex.ιTensorObj A.X (HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ)) n 0 n (add_zero n))
    ((HomologicalComplex.tensorHom (𝟙 A.X) A.mon.one).f n) (A.mon.mul.f n)] at hn
  set_option backward.isDefEq.respectTransparency false in
    rw [hι] at hn
  have hv := congrArg (fun f ↦ f a) hn
  rw [ofMonMul_cast]
  simpa [ofMonMul, ofMonOne, HomologicalComplex.Monoidal.tensorHomComponent,
    HomologicalComplex.Monoidal.unitHomComponent, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.rightUnitor_inv_apply] using hv

/-- The homogeneous multiplication extracted from a monoid morphism of complexes satisfies the
cochain Leibniz rule. -/
theorem ofMon_leibniz
    (A : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) (n m : ℤ)
    (a : A.X.X n) (b : A.X.X m) :
    A.X.d (n + m) (n + m + 1) (ofMonMul A n m a b) =
      cast (congrArg (fun i : ℤ ↦ (A.X.X i : Type u))
          (CochainDGAlgebra.leftLeibnizIndex n m))
          (ofMonMul A (n + 1) m (A.X.d n (n + 1) a) b) +
        n.negOnePow •
          cast (congrArg (fun i : ℤ ↦ (A.X.X i : Type u))
            (CochainDGAlgebra.rightLeibnizIndex n m))
            (ofMonMul A n (m + 1) a (A.X.d m (m + 1) b)) := by
  have h := A.mon.mul.comm (n + m) (n + m + 1)
  have hi := congrArg
    (fun f ↦ HomologicalComplex.ιTensorObj A.X A.X n m (n + m) rfl ≫ f) h
  change HomologicalComplex.ιTensorObj A.X A.X n m (n+m) rfl ≫
      (A.mon.mul.f (n+m) ≫ A.X.d (n+m) (n+m+1)) =
    HomologicalComplex.ιTensorObj A.X A.X n m (n+m) rfl ≫
      ((HomologicalComplex.tensorObj A.X A.X).d (n+m) (n+m+1) ≫ A.mon.mul.f (n+m+1)) at hi
  set_option backward.isDefEq.respectTransparency false in
    simp only [← Category.assoc, HomologicalComplex.mapBifunctor.d_eq,
    Preadditive.comp_add, HomologicalComplex.mapBifunctor.ι_D₁,
    HomologicalComplex.mapBifunctor.ι_D₂] at hi
  rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel n (n+1) from rfl) _ _ (by dsimp; omega),
    HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ _ (show (ComplexShape.up ℤ).Rel m (m+1) from rfl) _ (by dsimp; omega)] at hi
  have hε₁ : ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (n, m) = 1 := rfl
  have hε₂ : ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (n, m) = n.negOnePow := rfl
  rw [hε₁, hε₂, one_smul] at hi
  have hv := congrArg (fun f ↦ (ModuleCat.Hom.hom f) (TensorProduct.tmul R a b)) hi
  change (A.X.d (n+m) (n+m+1)).hom
      ((A.mon.mul.f (n+m)).hom
        ((HomologicalComplex.ιTensorObj A.X A.X n m (n+m) rfl).hom (a ⊗ₜ[R] b))) =
    (A.mon.mul.f (n+m+1)).hom
      ((HomologicalComplex.ιTensorObj A.X A.X (n+1) m (n+m+1)
          (CochainDGAlgebra.leftLeibnizIndex n m)).hom
          ((A.X.d n (n+1)).hom a ⊗ₜ[R] b) +
        n.negOnePow •
          (HomologicalComplex.ιTensorObj A.X A.X n (m+1) (n+m+1)
            (CochainDGAlgebra.rightLeibnizIndex n m)).hom
            (a ⊗ₜ[R] (A.X.d m (m+1)).hom b)) at hv
  rw [ofMonMul_cast, ofMonMul_cast]
  simpa only [ofMonMul, HomologicalComplex.Monoidal.tensorHomComponent,
    TensorProduct.curry_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    map_add, map_zsmul_unit] using hv

/-- Recover a cochain differential graded algebra from a monoid object in cochain complexes. -/
@[stacks 0FRF "cochain DGA recovered from a monoid object",
  stacks 0GZJ "cochain DGA underlying a powered Koszul monoid"]
noncomputable def ofMon
    (A : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) : CochainDGAlgebra R where
  toCochainComplex := A.X
  mul := ofMonMul A
  one := ofMonOne A
  mul_assoc := ofMon_mul_assoc A
  one_mul := ofMon_one_mul A
  mul_one := ofMon_mul_one A
  leibniz := ofMon_leibniz A

/-- A monoid morphism preserves the extracted degree-zero unit. -/
theorem ofMonMap_one
    {A B : Mon (CochainComplex (ModuleCat.{u} R) ℤ)} (f : A ⟶ B) :
    f.hom.f 0 (ofMonOne A) = ofMonOne B := by
  have h := congrArg
    (fun g : HomologicalComplex.tensorUnit (ModuleCat.{u} R) (ComplexShape.up ℤ) ⟶ B.X ↦
      HomologicalComplex.Monoidal.unitHomComponent g)
    (IsMonHom.one_hom f.hom)
  have hcomp :
      HomologicalComplex.Monoidal.unitHomComponent A.mon.one ≫ f.hom.f 0 =
        HomologicalComplex.Monoidal.unitHomComponent B.mon.one := by
    simpa only [HomologicalComplex.Monoidal.unitHomComponent,
      HomologicalComplex.comp_f, Category.assoc] using h
  simpa [ofMonOne, ModuleCat.comp_apply] using congrArg (fun g ↦ g (1 : R)) hcomp

/-- A monoid morphism preserves the extracted homogeneous multiplication. -/
theorem ofMonMap_mul
    {A B : Mon (CochainComplex (ModuleCat.{u} R) ℤ)} (f : A ⟶ B)
    (n m : ℤ) (a : A.X.X n) (b : A.X.X m) :
    f.hom.f (n + m) (ofMonMul A n m a b) =
      ofMonMul B n m (f.hom.f n a) (f.hom.f m b) := by
  have h := congrArg (fun g : A.X ⊗ A.X ⟶ B.X ↦ g.f (n + m))
    (IsMonHom.mul_hom f.hom)
  change A.mon.mul.f (n + m) ≫ f.hom.f (n + m) =
    (HomologicalComplex.tensorHom f.hom f.hom).f (n + m) ≫ B.mon.mul.f (n + m) at h
  have hι := HomologicalComplex.ι_mapBifunctorMap
    (F := curriedTensor (ModuleCat.{u} R)) (c := ComplexShape.up ℤ)
    f.hom f.hom n m (n + m) rfl
  change HomologicalComplex.ιTensorObj A.X A.X n m (n + m) rfl ≫
      (HomologicalComplex.tensorHom f.hom f.hom).f (n + m) =
    (f.hom.f n ▷ A.X.X m) ≫ (B.X.X n ◁ f.hom.f m) ≫
      HomologicalComplex.ιTensorObj B.X B.X n m (n + m) rfl at hι
  have h' := congrArg
    (fun g ↦ HomologicalComplex.ιTensorObj A.X A.X n m (n + m) rfl ≫ g) h
  have hι' := congrArg (fun g ↦ g ≫ B.mon.mul.f (n + m)) hι
  have hh : HomologicalComplex.ιTensorObj A.X A.X n m (n + m) rfl ≫
      (A.mon.mul.f (n + m) ≫ f.hom.f (n + m)) =
      (HomologicalComplex.ιTensorObj A.X A.X n m (n + m) rfl ≫
        (HomologicalComplex.tensorHom f.hom f.hom).f (n + m)) ≫ B.mon.mul.f (n + m) :=
    h'.trans (Category.assoc _ _ _).symm
  have hfinal := hh.trans hι'
  have hv := congrArg (fun g ↦ g (TensorProduct.tmul R a b))
    (congrArg ModuleCat.Hom.hom hfinal)
  simpa [ofMonMul, HomologicalComplex.Monoidal.tensorHomComponent,
    Category.assoc] using hv

/-- A monoid morphism of cochain complexes as a morphism of the recovered cochain DGAs. -/
@[stacks 0FRF "cochain DGA map recovered from a monoid morphism"]
noncomputable def ofMonMap
    {A B : Mon (CochainComplex (ModuleCat.{u} R) ℤ)} (f : A ⟶ B) :
    ofMon A ⟶ ofMon B where
  map n := (f.hom.f n).hom
  comm_d := by
    intro i j hij
    exact congrArg ModuleCat.Hom.hom (f.hom.comm' i j hij)
  map_one := ofMonMap_one f
  map_mul := ofMonMap_mul f

/-- Recovery from cochain-complex monoids preserves identity morphisms. -/
@[simp]
theorem ofMonMap_id (A : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) :
    ofMonMap (R := R) (𝟙 A) = 𝟙 (ofMon A) := by
  change (ofMonMap (R := R) (𝟙 A) : CochainDGAlgebra.Hom (ofMon A) (ofMon A)) = _
  apply CochainDGAlgebra.Hom.ext_map
  intro n
  rfl

/-- Recovery from cochain-complex monoids preserves composition. -/
@[simp]
theorem ofMonMap_comp
    {A B C : Mon (CochainComplex (ModuleCat.{u} R) ℤ)}
    (f : A ⟶ B) (g : B ⟶ C) :
    ofMonMap (f ≫ g) = ofMonMap f ≫ ofMonMap g := by
  change (ofMonMap (f ≫ g) : CochainDGAlgebra.Hom (ofMon A) (ofMon C)) = _
  apply CochainDGAlgebra.Hom.ext_map
  intro n
  rfl

/-- The functor recovering cochain differential graded algebras from monoid objects in cochain
complexes. -/
@[stacks 0FRF "cochain DGA recovery functor",
  stacks 0GZJ "cochain DGA functor for powered Koszul monoids"]
noncomputable def ofMonFunctor (R : Type u) [CommRing R] :
    Mon (CochainComplex (ModuleCat.{u} R) ℤ) ⥤ CochainDGAlgebra R where
  obj := ofMon
  map := ofMonMap
  map_id := ofMonMap_id
  map_comp := ofMonMap_comp

/-- The underlying cochain complex of a recovered DGA is the carrier of the monoid object. -/
@[simp]
theorem ofMon_toCochainComplex
    (A : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) :
    (ofMon A).toCochainComplex = A.X := rfl

/-- The underlying cochain map of a recovered DGA morphism is the monoid morphism carrier. -/
@[simp]
theorem ofMonMap_toCochainMap
    {A B : Mon (CochainComplex (ModuleCat.{u} R) ℤ)} (f : A ⟶ B) :
    (ofMonMap f).toCochainMap = f.hom := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

/-- The recovery functor acts on objects by `ofMon`. -/
@[simp]
theorem ofMonFunctor_obj
    (A : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) :
    (ofMonFunctor R).obj A = ofMon A := rfl

/-- The recovery functor acts on morphisms by `ofMonMap`. -/
@[simp]
theorem ofMonFunctor_map
    {A B : Mon (CochainComplex (ModuleCat.{u} R) ℤ)} (f : A ⟶ B) :
    (ofMonFunctor R).map f = ofMonMap f := rfl

-- The non-Prop carrier, unit, and multiplication are explicit; `sorryAx` is confined to the
-- monoid-law, chain-map, and functoriality fields.

end CochainDGAlgebra
