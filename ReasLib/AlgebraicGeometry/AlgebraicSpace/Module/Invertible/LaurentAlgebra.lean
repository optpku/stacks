module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.UniverseLift.Comparison
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSiteTensorUnit
public import ReasLib.CategoryTheory.Monoidal.InvertiblePower
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.DirectSum.Ring

/-! # Laurent tensor algebras of invertible modules -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.ConcreteCategory CategoryTheory.Functor
open CategoryTheory.MonoidalCategory.InvertiblePower
open Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.IdealSubobject
open SheafOfModules.RingedSite SheafOfModules.RingedSite.ModuleSheafification
open RingedSite.ToposHom IsLocalRing TopologicalSpace
open scoped DirectSum TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

section

/-- Homogeneous sections of the integral tensor power of an invertible module. -/
abbrev tensorPowerSection (L : X.Modules) [isInvertibleObject L]
    (U : (smallEtaleSite X)ᵒᵖ) (n : ℤ) : Type u :=
  (InvertiblePower.obj L n).val.obj U

/-- The image of a structure-sheaf section in the monoidal unit of `X.Modules`. -/
noncomputable def tensorUnitSection (U : (smallEtaleSite X)ᵒᵖ)
    (r : (commStructureSheaf X).obj.obj U) :
    (𝟙_ X.Modules).val.obj U :=
  (((ofCommModules X).map
      (unitIsoTensorUnit (J := smallEtaleTopology X)
        (𝒪 := commStructureSheaf X)).hom).val.app U).hom r

/-- The sheaf-tensor section associated to a pair of homogeneous sections. -/
noncomputable def tensorPairSection (L : X.Modules) [isInvertibleObject L]
    (U : (smallEtaleSite X)ᵒᵖ) (m n : ℤ)
    (x : tensorPowerSection L U m) (y : tensorPowerSection L U n) :
    ((InvertiblePower.obj L m) ⊗ InvertiblePower.obj L n).val.obj U :=
  (RelativeProj.commTensorComparison (InvertiblePower.obj L m) (InvertiblePower.obj L n)).val.app U
    ((moduleSheafificationUnitToVal.{u + 1, u, u, u} (commStructureSheaf X)
        (PresheafOfModules.Monoidal.tensorObj
          ((toCommModules X).obj (InvertiblePower.obj L m)).val
          ((toCommModules X).obj (InvertiblePower.obj L n)).val)).app U
      (x ⊗ₜ y))

/-- Multiplication of homogeneous sections induced by `InvertiblePower.addIso`. -/
noncomputable def mulSection (L : X.Modules) [isInvertibleObject L]
    (U : (smallEtaleSite X)ᵒᵖ) (m n : ℤ)
    (x : tensorPowerSection L U m) (y : tensorPowerSection L U n) :
    tensorPowerSection L U (m + n) :=
  ((InvertiblePower.addIso L m n).hom.val.app U).hom (tensorPairSection L U m n x y)

/-- The canonical unit section of the zeroth integral tensor power. -/
noncomputable def oneSection (L : X.Modules) [isInvertibleObject L]
    (U : (smallEtaleSite X)ᵒᵖ) : tensorPowerSection L U 0 :=
  ((InvertiblePower.zeroIso L).inv.val.app U).hom (tensorUnitSection U 1)

variable (L : X.Modules) [isInvertibleObject L]
variable (U : (smallEtaleSite X)ᵒᵖ)

/-- Homogeneous multiplication on integral tensor-power sections. -/
instance instGMul : GradedMonoid.GMul (tensorPowerSection L U) where
  mul := fun {m n} => mulSection L U m n

/-- The degree-zero unit section. -/
instance instGOne : GradedMonoid.GOne (tensorPowerSection L U) where
  one := oneSection L U

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The zero-degree addition comparison, after reindexing, is the right unitor. -/
theorem laurentAddIso_add_zero_hom (L : X.Modules) [isInvertibleObject L] (n : ℤ) :
    (InvertiblePower.addIso L n 0).hom ≫
      (InvertiblePower.indexIso L (Int.add_zero n)).hom =
      (ρ_ (InvertiblePower.obj L n)).hom := by
  simp only [InvertiblePower.addIso, Iso.trans_hom, Iso.symm_hom]
  have h := InvertiblePower.evalAddIso_add_zero_hom L (𝟙_ X.Modules) n
  have hi := (InvertiblePower.evalAddIso L (𝟙_ X.Modules) n 0).inv_hom_id
  rw [h] at hi
  change (InvertiblePower.evalAddIso L (𝟙_ X.Modules) n 0).inv ≫
    (InvertiblePower.indexIso L (Int.add_zero n)).hom ≫ 𝟙 _ = 𝟙 _ at hi
  rw [Category.comp_id] at hi
  rw [Category.assoc, hi, Category.comp_id]
  rfl

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The transported right unitor evaluates a tensor with the unit section. -/
theorem laurentTensorPairSection_rightUnitor (L : X.Modules) [isInvertibleObject L]
    (U : (smallEtaleSite X)ᵒᵖ) (n : ℤ) (x : tensorPowerSection L U n) :
    (ρ_ (InvertiblePower.obj L n)).hom.val.app U
      (tensorPairSection L U n 0 x (oneSection L U)) = x := by
  let M := InvertiblePower.obj L n
  let F := toCommModules X
  letI : F.Monoidal :=
    inferInstanceAs (Monoidal.equivalenceTransported (commModulesEquivalence X)).inverse.Monoidal
  have hc : RelativeProj.commTensorComparison M (𝟙_ X.Modules) =
      (ModuleSheafification.tensorObjIso (commStructureSheaf X)
        (F.obj M) (F.obj (𝟙_ X.Modules))).inv ≫
        Functor.LaxMonoidal.μ F M (𝟙_ X.Modules) := by
    simp only [RelativeProj.commTensorComparison, ModuleSheafification.tensorObjIso,
      Iso.trans_inv, tensorIso_inv, Iso.symm_inv, Category.assoc]
    rfl
  let z := (unitIsoTensorUnit (J := smallEtaleTopology X)
    (𝒪 := commStructureSheaf X)).hom.val.app U
      (1 : (commStructureSheaf X).obj.obj U)
  have hn := tensorSection_naturality (commStructureSheaf X)
    (𝟙 (F.obj M)) (Functor.LaxMonoidal.ε F) U x z
  have hu := congrArg (fun k ↦ k.val.app U
      (tensorSection (commStructureSheaf X) U x z))
    (Functor.LaxMonoidal.right_unitality F M)
  rw [← id_tensorHom] at hu
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
    ModuleCat.comp_apply] at hu
  rw [hn] at hu
  have hz : (Functor.LaxMonoidal.ε F).val.app U z = oneSection L U := by rfl
  rw [hz] at hu
  change (ρ_ (F.obj M)).hom.val.app U
      (tensorSection (commStructureSheaf X) U x z) =
    (F.map (ρ_ M).hom).val.app U
      ((Functor.LaxMonoidal.μ F M (𝟙_ X.Modules)).val.app U
        (tensorSection (commStructureSheaf X) U x (oneSection L U))) at hu
  have hr := tensorSection_rightUnitor (commStructureSheaf X) U x
    (1 : (commStructureSheaf X).obj.obj U)
  rw [one_smul] at hr
  change (ρ_ (F.obj M)).hom.val.app U
    (tensorSection (commStructureSheaf X) U x z) = x at hr
  rw [hr] at hu
  change (F.map (ρ_ M).hom).val.app U
    ((RelativeProj.commTensorComparison M (𝟙_ X.Modules)).val.app U
      ((moduleSheafificationUnitToVal (commStructureSheaf X)
        (PresheafOfModules.Monoidal.tensorObj (F.obj M).val
          (F.obj (𝟙_ X.Modules)).val)).app U (x ⊗ₜ oneSection L U))) = x
  rw [hc]
  exact hu.symm

/-- Reindexing a homogeneous section preserves its element in the graded disjoint union. -/
theorem laurentSection_index_heq {m n : ℤ} (h : m = n)
    (x : tensorPowerSection L U m) :
    HEq x ((InvertiblePower.indexIso L h).hom.val.app U x) := by
  cases h
  rfl

/-- Multiplying a homogeneous section on the right by the unit preserves its graded element. -/
theorem laurentSection_mul_one (n : ℤ) (x : tensorPowerSection L U n) :
    GradedMonoid.mk (n + 0) (mulSection L U n 0 x (oneSection L U)) =
      GradedMonoid.mk n x := by
  change GradedMonoid.mk (n + 0) (mulSection L U n 0 x (oneSection L U)) =
    GradedMonoid.mk n x
  have h := congrArg (fun f ↦ f.val.app U
      (tensorPairSection L U n 0 x (oneSection L U)))
    (laurentAddIso_add_zero_hom L n)
  have ht : (InvertiblePower.indexIso L (Int.add_zero n)).hom.val.app U
      (mulSection L U n 0 x (oneSection L U)) = x :=
    h.trans (laurentTensorPairSection_rightUnitor L U n x)
  exact Sigma.ext (Int.add_zero n)
    ((laurentSection_index_heq L U (Int.add_zero n) _).trans (heq_of_eq ht))

/-- Graded monoid laws for integral tensor-power sections. -/
instance instGMonoid : GradedMonoid.GMonoid (tensorPowerSection L U) where
  one_mul := sorry
  mul_one := by
    rintro ⟨n, x⟩
    exact laurentSection_mul_one L U n x
  mul_assoc := sorry

/-- Homogeneous sections of integral tensor powers commute. -/
instance instGCommMonoid : GradedMonoid.GCommMonoid (tensorPowerSection L U) where
  mul_comm := sorry

/-- Bilinear vanishing laws for homogeneous multiplication. -/
instance instGNonUnitalNonAssocSemiring :
    DirectSum.GNonUnitalNonAssocSemiring (tensorPowerSection L U) where
  mul_zero := by
    intro m n x
    change mulSection L U m n x 0 = 0
    dsimp only [mulSection, tensorPairSection]
    rw (config := { transparency := .all })
      [TensorProduct.tmul_zero, _root_.map_zero, _root_.map_zero, _root_.map_zero]
  zero_mul := by
    intro m n y
    change mulSection L U m n 0 y = 0
    dsimp only [mulSection, tensorPairSection]
    rw (config := { transparency := .all })
      [TensorProduct.zero_tmul, _root_.map_zero, _root_.map_zero, _root_.map_zero]
  mul_add := by
    intro m n x y z
    change mulSection L U m n x (y + z) =
      mulSection L U m n x y + mulSection L U m n x z
    dsimp only [mulSection, tensorPairSection]
    rw (config := { transparency := .all })
      [TensorProduct.tmul_add, _root_.map_add, _root_.map_add, _root_.map_add]
  add_mul := by
    intro m n x y z
    change mulSection L U m n (x + y) z =
      mulSection L U m n x z + mulSection L U m n y z
    dsimp only [mulSection, tensorPairSection]
    rw (config := { transparency := .all })
      [TensorProduct.add_tmul, _root_.map_add, _root_.map_add, _root_.map_add]

/-- Graded semiring structure on integral tensor-power sections. -/
instance instGSemiring : DirectSum.GSemiring (tensorPowerSection L U) where
  natCast n := n • GradedMonoid.GOne.one
  natCast_zero := by simp
  natCast_succ := by intro n; simp [add_nsmul]

/-- Graded commutative semiring structure on integral tensor-power sections. -/
instance instGCommSemiring : DirectSum.GCommSemiring (tensorPowerSection L U) where

/-- Graded ring structure on integral tensor-power sections. -/
instance instGRing : DirectSum.GRing (tensorPowerSection L U) where
  intCast z := z • GradedMonoid.GOne.one
  intCast_ofNat := by intro n; exact natCast_zsmul _ _
  intCast_negSucc_ofNat := by intro n; exact negSucc_zsmul _ n

/-- Graded commutative ring structure on integral tensor-power sections. -/
instance instGCommRing : DirectSum.GCommRing (tensorPowerSection L U) where

set_option backward.isDefEq.respectTransparency false in
/-- Homogeneous multiplication respects scalar multiplication in its left argument. -/
theorem laurentMulSection_smul_left (m n : ℤ)
    (r : (commStructureSheaf X).obj.obj U)
    (x : tensorPowerSection L U m) (y : tensorPowerSection L U n) :
    mulSection L U m n (r • x) y = r • mulSection L U m n x y := by
  let f : TensorProduct ((commStructureSheaf X).obj.obj U)
      (tensorPowerSection L U m) (tensorPowerSection L U n) →ₗ[(commStructureSheaf X).obj.obj U]
        tensorPowerSection L U (m + n) :=
    ((InvertiblePower.addIso L m n).hom.val.app U).hom.comp
      (((RelativeProj.commTensorComparison
        (InvertiblePower.obj L m) (InvertiblePower.obj L n)).val.app U).hom.comp
        ((moduleSheafificationUnitToVal (commStructureSheaf X)
          (PresheafOfModules.Monoidal.tensorObj
            ((toCommModules X).obj (InvertiblePower.obj L m)).val
            ((toCommModules X).obj (InvertiblePower.obj L n)).val)).app U).hom)
  change f ((r • x) ⊗ₜ[(commStructureSheaf X).obj.obj U] y) =
    r • f (x ⊗ₜ[(commStructureSheaf X).obj.obj U] y)
  rw [← TensorProduct.smul_tmul', _root_.map_smul]

/-- Normalized degree-zero sections are scalar multiples of the unit. -/
theorem laurentZeroSection_eq_smul (r : (commStructureSheaf X).obj.obj U) :
    ((InvertiblePower.zeroIso L).inv.val.app U).hom (tensorUnitSection U r) =
      r • oneSection L U := by
  let f : (commStructureSheaf X).obj.obj U →ₗ[(commStructureSheaf X).obj.obj U]
      tensorPowerSection L U 0 :=
    ((InvertiblePower.zeroIso L).inv.val.app U).hom.comp
      (((ofCommModules X).map
        (unitIsoTensorUnit (J := smallEtaleTopology X)
          (𝒪 := commStructureSheaf X)).hom).val.app U).hom
  change f r = r • f 1
  calc
    f r = f (r • (1 : (commStructureSheaf X).obj.obj U)) := by
      rw [smul_eq_mul, mul_one]
    _ = r • f 1 := f.map_smul r 1

/-- Multiplication by a normalized degree-zero section is coefficient scalar action. -/
theorem laurentZeroSection_mul_section (n : ℤ)
    (r : (commStructureSheaf X).obj.obj U) (x : tensorPowerSection L U n) :
    DirectSum.of (tensorPowerSection L U) 0
        (((InvertiblePower.zeroIso L).inv.val.app U).hom (tensorUnitSection U r)) *
      DirectSum.of (tensorPowerSection L U) n x =
        DirectSum.of (tensorPowerSection L U) n (r • x) := by
  have hunit : DirectSum.of (tensorPowerSection L U) (0 + n)
      (mulSection L U 0 n (oneSection L U) x) =
        DirectSum.of (tensorPowerSection L U) n x :=
    DirectSum.of_eq_of_gradedMonoid_eq (GradedMonoid.GMonoid.one_mul
      (GradedMonoid.mk n x))
  rw [DirectSum.of_mul_of]
  change DirectSum.of (tensorPowerSection L U) (0 + n)
      (mulSection L U 0 n
        (((InvertiblePower.zeroIso L).inv.val.app U).hom (tensorUnitSection U r)) x) = _
  rw [laurentZeroSection_eq_smul, laurentMulSection_smul_left,
    DirectSum.of_smul, hunit, DirectSum.of_smul]

/-- Restriction of a homogeneous tensor-power section along an étale morphism. -/
noncomputable def tensorPowerRestrict {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) (n : ℤ) :
    tensorPowerSection L U n →+ tensorPowerSection L V n :=
  ((InvertiblePower.obj L n).val.map i).hom.toAddMonoidHom

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Homogeneous pure tensors commute with restriction. -/
theorem laurentTensorPairSection_restrict {U V : (smallEtaleSite X)ᵒᵖ}
    (i : U ⟶ V) (m n : ℤ) (x : tensorPowerSection L U m)
    (y : tensorPowerSection L U n) :
    (((InvertiblePower.obj L m) ⊗ InvertiblePower.obj L n).val.map i).hom
        (tensorPairSection L U m n x y) =
      tensorPairSection L V m n
        (tensorPowerRestrict L i m x) (tensorPowerRestrict L i n y) := by
  let a := moduleSheafificationUnitToVal (commStructureSheaf X)
    (PresheafOfModules.Monoidal.tensorObj
      ((toCommModules X).obj (InvertiblePower.obj L m)).val
      ((toCommModules X).obj (InvertiblePower.obj L n)).val)
  let b := (RelativeProj.commTensorComparison
    (InvertiblePower.obj L m) (InvertiblePower.obj L n)).val
  have hb := (PresheafOfModules.naturality_apply b i (a.app U (x ⊗ₜ y))).symm
  have ha := (PresheafOfModules.naturality_apply a i (x ⊗ₜ y)).symm
  have ht := PresheafOfModules.Monoidal.tensorObj_map_tmul
    (M₁ := ((toCommModules X).obj (InvertiblePower.obj L m)).val)
    (M₂ := ((toCommModules X).obj (InvertiblePower.obj L n)).val) i x y
  exact hb.trans ((congrArg (fun t ↦ b.app V t) ha).trans
    (congrArg (fun t ↦ b.app V (a.app V t)) ht))

/-- Homogeneous multiplication commutes with restriction. -/
theorem laurentMulSection_restrict {U V : (smallEtaleSite X)ᵒᵖ}
    (i : U ⟶ V) (m n : ℤ) (x : tensorPowerSection L U m)
    (y : tensorPowerSection L U n) :
    tensorPowerRestrict L i (m + n) (mulSection L U m n x y) =
      mulSection L V m n
        (tensorPowerRestrict L i m x) (tensorPowerRestrict L i n y) := by
  exact (PresheafOfModules.naturality_apply
      (InvertiblePower.addIso L m n).hom.val i _).symm.trans
    (congrArg (fun t ↦ ((InvertiblePower.addIso L m n).hom.val.app V).hom t)
      (laurentTensorPairSection_restrict L i m n x y))

/-- Normalized tensor-unit sections commute with restriction. -/
theorem laurentTensorUnitSection_restrict {U V : (smallEtaleSite X)ᵒᵖ}
    (i : U ⟶ V) (r : (commStructureSheaf X).obj.obj U) :
    ((𝟙_ X.Modules).val.map i).hom (tensorUnitSection U r) =
      tensorUnitSection V (((commStructureSheaf X).obj.map i).hom r) := by
  exact (PresheafOfModules.naturality_apply
    ((ofCommModules X).map
      (unitIsoTensorUnit (J := smallEtaleTopology X)
        (𝒪 := commStructureSheaf X)).hom).val i r).symm

/-- The degree-zero unit section commutes with restriction. -/
theorem laurentOneSection_restrict {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) :
    tensorPowerRestrict L i 0 (oneSection L U) = oneSection L V := by
  change ((InvertiblePower.obj L 0).val.map i).hom
    (((InvertiblePower.zeroIso L).inv.val.app U).hom (tensorUnitSection U 1)) = _
  rw [← PresheafOfModules.naturality_apply]
  rw [laurentTensorUnitSection_restrict, map_one]
  rfl

/-- Additive restriction of the integer-graded tensor-power DirectSum. -/
noncomputable def invertibleLaurentRestrict {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) :
    DirectSum ℤ (tensorPowerSection L U) →+ DirectSum ℤ (tensorPowerSection L V) :=
  DirectSum.map fun n => tensorPowerRestrict (L := L) (U := U) i n

/-- Ring restriction of the integer-graded tensor-power DirectSum. -/
noncomputable def invertibleLaurentRestrictRingHom {U V : (smallEtaleSite X)ᵒᵖ}
    (i : U ⟶ V) :
    DirectSum ℤ (tensorPowerSection L U) →+* DirectSum ℤ (tensorPowerSection L V) :=
  { invertibleLaurentRestrict (L := L) (U := U) i with
    map_one' := by
      change DirectSum.map (fun n ↦ tensorPowerRestrict L i n)
        (DirectSum.of (tensorPowerSection L U) 0 (oneSection L U)) =
          DirectSum.of (tensorPowerSection L V) 0 (oneSection L V)
      rw [DirectSum.map_of, laurentOneSection_restrict]
    map_mul' := by
      change ∀ x y, invertibleLaurentRestrict L i (x * y) =
        invertibleLaurentRestrict L i x * invertibleLaurentRestrict L i y
      rw (config := { transparency := .all }) [(invertibleLaurentRestrict L i).map_mul_iff]
      refine DirectSum.addHom_ext' (fun m ↦ AddMonoidHom.ext (fun x ↦ ?_))
      refine DirectSum.addHom_ext' (fun n ↦ AddMonoidHom.ext (fun y ↦ ?_))
      change DirectSum.map (fun k ↦ tensorPowerRestrict L i k)
          (DirectSum.of (tensorPowerSection L U) m x *
            DirectSum.of (tensorPowerSection L U) n y) =
        DirectSum.map (fun k ↦ tensorPowerRestrict L i k)
            (DirectSum.of (tensorPowerSection L U) m x) *
          DirectSum.map (fun k ↦ tensorPowerRestrict L i k)
            (DirectSum.of (tensorPowerSection L U) n y)
      simp only [DirectSum.of_mul_of, DirectSum.map_of]
      exact congrArg (DirectSum.of (tensorPowerSection L V) (m + n))
        (laurentMulSection_restrict L i m n x y) }

end

section

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The presheaf of integer-graded tensor-power algebras of an invertible module. -/
noncomputable def invertibleLaurentPresheaf (L : X.Modules) [isInvertibleObject L] :
    (smallEtaleSite X)ᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of (DirectSum ℤ (tensorPowerSection L U))
  map i := CommRingCat.ofHom (invertibleLaurentRestrictRingHom (L := L) i)
  map_id := by
    intro U
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply DirectSum.ext
    intro n
    change ((InvertiblePower.obj L n).val.map (𝟙 U)).hom (x n) = x n
    simp
  map_comp := by
    intro U V W i j
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply DirectSum.ext
    intro n
    change ((InvertiblePower.obj L n).val.map (i ≫ j)).hom (x n) =
      ((InvertiblePower.obj L n).val.map j).hom
        (((InvertiblePower.obj L n).val.map i).hom (x n))
    exact PresheafOfModules.map_comp_apply _ i j _

/-- The sheafification of the integer-graded tensor-power algebra of an invertible module. -/
noncomputable def invertibleLaurentSheaf (L : X.Modules) [isInvertibleObject L] :
    Sheaf (smallEtaleTopology X) CommRingCat.{u} :=
  (presheafToSheaf (smallEtaleTopology X) CommRingCat.{u}).obj
    (invertibleLaurentPresheaf L)

/-- The presheaf structure map from `𝒪_X` into the tensor-power DirectSum. -/
noncomputable def invertibleLaurentUnit (L : X.Modules) [isInvertibleObject L] :
    (commStructureSheaf X).obj ⟶ invertibleLaurentPresheaf L where
  app U :=
    CommRingCat.ofHom
      { toFun := fun r =>
          DirectSum.of (tensorPowerSection L U) 0
            (((InvertiblePower.zeroIso L).inv.val.app U).hom
              (tensorUnitSection U r))
        map_one' := by rfl
        map_mul' := by
          intro r s
          change DirectSum.of (tensorPowerSection L U) 0
              (((InvertiblePower.zeroIso L).inv.val.app U).hom (tensorUnitSection U (r * s))) =
            DirectSum.of (tensorPowerSection L U) 0
                (((InvertiblePower.zeroIso L).inv.val.app U).hom (tensorUnitSection U r)) *
              DirectSum.of (tensorPowerSection L U) 0
                (((InvertiblePower.zeroIso L).inv.val.app U).hom (tensorUnitSection U s))
          rw [laurentZeroSection_mul_section]
          apply congrArg (DirectSum.of (tensorPowerSection L U) 0)
          rw [laurentZeroSection_eq_smul, laurentZeroSection_eq_smul, smul_smul]
          rfl
        map_zero' := by
          dsimp only [tensorUnitSection]
          rw (config := { transparency := .all })
            [_root_.map_zero, _root_.map_zero]
        map_add' := by
          intro r s
          dsimp only [tensorUnitSection]
          rw (config := { transparency := .all })
            [_root_.map_add, _root_.map_add]
          rfl }
  naturality := by
    intro U V i
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    symm
    change DirectSum.map (fun n ↦ tensorPowerRestrict L i n)
        (DirectSum.of (tensorPowerSection L U) 0
          (((InvertiblePower.zeroIso L).inv.val.app U).hom (tensorUnitSection U r))) =
      DirectSum.of (tensorPowerSection L V) 0
        (((InvertiblePower.zeroIso L).inv.val.app V).hom
          (tensorUnitSection V (((commStructureSheaf X).obj.map i).hom r)))
    rw [DirectSum.map_of]
    apply congrArg (DirectSum.of (tensorPowerSection L V) 0)
    exact (PresheafOfModules.naturality_apply
        (InvertiblePower.zeroIso L).inv.val i _).symm.trans
      (congrArg (fun t ↦ ((InvertiblePower.zeroIso L).inv.val.app V).hom t)
        (laurentTensorUnitSection_restrict i r))

/-- The canonical structure map from `𝒪_X` to the sheafified tensor-power algebra. -/
noncomputable def invertibleLaurentStructureMap (L : X.Modules) [isInvertibleObject L] :
    commStructureSheaf X ⟶ invertibleLaurentSheaf L :=
  CategoryTheory.Sheaf.homEquiv.symm
    (invertibleLaurentUnit L ≫
      toSheafify (smallEtaleTopology X) (invertibleLaurentPresheaf L))

/-- The tensor-power algebra of an invertible module, as an algebra under `𝒪_X`. -/
noncomputable def invertibleLaurentUnder (L : X.Modules) [isInvertibleObject L] :
    Under (commStructureSheaf X) :=
  Under.mk (invertibleLaurentStructureMap L)

/-- The underlying module of the tensor-power algebra is quasi-coherent. -/
theorem invertibleLaurent_isQuasicoherent (L : X.Modules) [isInvertibleObject L] :
    ((restrictionAlong (invertibleLaurentUnder L).hom).obj
      (unitModule (smallEtaleTopology X)
        (invertibleLaurentUnder L).right)).IsQuasicoherent :=
  sorry

/-- The quasi-coherent `𝒪_X`-algebra `⨁_{n ∈ ℤ} L^{⊗ n}`. -/
noncomputable def invertibleLaurentAlgebra (L : X.Modules) [isInvertibleObject L] :
    X.QcAlgebraUnder where
  obj := invertibleLaurentUnder L
  property := invertibleLaurent_isQuasicoherent L

/-- The underlying `𝒪_X`-module of the tensor-power algebra. -/
noncomputable def invertibleLaurentModule (L : X.Modules) [isInvertibleObject L] :
    X.Modules :=
  ofComm
    ((restrictionAlong (invertibleLaurentUnder L).hom).obj
      (unitModule (smallEtaleTopology X) (invertibleLaurentUnder L).right))

set_option backward.isDefEq.respectTransparency false in
/-- Component of degree-`n` insertion at an étale object, as a morphism of
`𝒪_X`-modules. -/
noncomputable def degreeIncludeApp (L : X.Modules) [isInvertibleObject L] (n : ℤ)
    (U : (smallEtaleSite X)ᵒᵖ) :
    (InvertiblePower.obj L n).val.obj U ⟶ (invertibleLaurentModule L).val.obj U :=
  @ModuleCat.ofHom ((structureSheaf X).obj.obj U) _
    ((InvertiblePower.obj L n).val.obj U)
    ((invertibleLaurentModule L).val.obj U)
    ((InvertiblePower.obj L n).val.obj U).isAddCommGroup
    ((InvertiblePower.obj L n).val.obj U).isModule
    ((invertibleLaurentModule L).val.obj U).isAddCommGroup
    ((invertibleLaurentModule L).val.obj U).isModule
    { toFun := fun x =>
        ((toSheafify (smallEtaleTopology X) (invertibleLaurentPresheaf L)).app U).hom
          (DirectSum.of (tensorPowerSection L U) n x)
      map_add' := by
        intro x y
        rw (config := { transparency := .all }) [_root_.map_add, _root_.map_add]
      map_smul' := by
        intro r x
        change ((toSheafify (smallEtaleTopology X) (invertibleLaurentPresheaf L)).app U).hom
            (DirectSum.of (tensorPowerSection L U) n (r • x)) =
          ((toSheafify (smallEtaleTopology X) (invertibleLaurentPresheaf L)).app U).hom
              (DirectSum.of (tensorPowerSection L U) 0
                (((InvertiblePower.zeroIso L).inv.val.app U).hom (tensorUnitSection U r))) *
            ((toSheafify (smallEtaleTopology X) (invertibleLaurentPresheaf L)).app U).hom
              (DirectSum.of (tensorPowerSection L U) n x)
        rw [← _root_.map_mul, laurentZeroSection_mul_section] }

set_option backward.isDefEq.respectTransparency false in
/-- Degree-`n` insertion of an invertible module into the tensor-power algebra. -/
noncomputable def degreeInclude (L : X.Modules) [isInvertibleObject L] (n : ℤ) :
    InvertiblePower.obj L n ⟶ invertibleLaurentModule L where
  val :=
    { app := fun U => degreeIncludeApp L n U
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have h := congrArg (fun f ↦ f.hom (DirectSum.of (tensorPowerSection L U) n x))
          ((toSheafify (smallEtaleTopology X)
            (invertibleLaurentPresheaf L)).naturality i)
        change ((toSheafify (smallEtaleTopology X) (invertibleLaurentPresheaf L)).app V).hom
            (DirectSum.map (fun k ↦ tensorPowerRestrict L i k)
              (DirectSum.of (tensorPowerSection L U) n x)) = _ at h
        rw [DirectSum.map_of] at h
        exact h }

/-- Degree-one insertion of `L` into the tensor-power algebra. -/
noncomputable def degreeIncludeOne (L : X.Modules) [isInvertibleObject L] :
    L ⟶ invertibleLaurentModule L :=
  (InvertiblePower.oneIso L).inv ≫ degreeInclude L 1

end

end AlgebraicGeometry.AlgebraicSpace.Modules
