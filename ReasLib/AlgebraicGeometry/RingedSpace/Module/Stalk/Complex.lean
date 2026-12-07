module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalks of complexes of modules on a ringed space

Taking stalks is functorial in a module sheaf.  This file exposes the induced functor and its
evaluation on homological complexes without fixing an indexing type or complex shape.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}} {ι : Type v}

/-- Taking stalks preserves zero morphisms.  This instance lets homological-complex mapping be
inferred without rebuilding a proof at each use site. -/
@[stacks 0GT6 "stalks preserve zero morphisms", instance]
instance stalkModuleFunctor_preservesZeroMorphisms (x : X) :
    (stalkModuleFunctor x).PreservesZeroMorphisms := by
  letI : (stalkModuleFunctor x).Additive :=
    SheafOfModules.stalkFunctorOfCommRing_additive X.sheaf x
  infer_instance

/-- The functor taking a complex of module sheaves to its complex of stalk modules at `x`. -/
@[stacks 0GT6 "stalk functor on complexes"]
abbrev stalkComplexFunctor (c : ComplexShape ι) (x : X) :
    HomologicalComplex X.Modules c ⥤
      HomologicalComplex (ModuleCat (X.presheaf.stalk x)) c :=
  (stalkModuleFunctor x).mapHomologicalComplex c

/-- The complex of stalk modules of `K` at `x`. -/
@[stacks 0GT6 "stalk complex"]
abbrev stalkComplex (K : HomologicalComplex X.Modules c) (x : X) :
    HomologicalComplex (ModuleCat (X.presheaf.stalk x)) c :=
  (stalkComplexFunctor c x).obj K

/-- The stalk-complex construction is evaluation of the mapped homological-complex functor. -/
@[simp]
theorem stalkComplex_eq_mapHomologicalComplex_obj
    (K : HomologicalComplex X.Modules c) (x : X) :
    stalkComplex K x = ((stalkModuleFunctor x).mapHomologicalComplex c).obj K := rfl

/-- The differential of the stalk complex is the stalk of the differential. -/
@[simp]
theorem stalkComplex_d (K : HomologicalComplex X.Modules c) (x : X) (i j : ι) :
    (stalkComplex K x).d i j = (stalkModuleFunctor x).map (K.d i j) := rfl

/-- Taking stalks preserves acyclicity, using the finite-limit and finite-colimit
certificates of the module stalk functor. -/
theorem stalkComplex_acyclic (K : HomologicalComplex X.Modules c) (x : X)
    (hK : K.Acyclic) : (stalkComplex K x).Acyclic := by
  rw [HomologicalComplex.acyclic_iff] at hK ⊢
  intro i
  exact moduleStalkShortComplex_exact (K.sc i) x (hK i)

namespace ClosedSubset.Inclusion

open CategoryTheory.Limits
open TopologicalSpace

variable (X : RingedSpace.{u}) (Z : Closeds X)
variable [(Opens.grothendieckTopology (TopCat.of Z)).PreservesSheafification
  (forget₂ CommRingCat RingCat.{u})]

/-- The specified linear stalk comparison is invertible: its underlying additive
map is the inducing-map stalk comparison. -/
theorem pushforwardStalkLinearComparison_isIso
    (F : (ringedSpace X Z).Modules) (z : ringedSpace X Z) :
    IsIso (pushforwardStalkLinearComparison X Z F z) := by
  let U := forget₂ (ModuleCat (X.presheaf.stalk z.1)) AddCommGrpCat
  haveI : IsIso (U.map (pushforwardStalkLinearComparison X Z F z)) := by
    change IsIso (pushforwardStalkComparison X Z F z)
    exact pushforwardStalkComparison_isIso X Z F z
  exact isIso_of_reflects_iso (pushforwardStalkLinearComparison X Z F z) U

/-- The natural linear comparison, with scalars restricted along the canonical
identification of the two coefficient stalks. -/
def pushforwardStalkLinearNatIso (z : ringedSpace X Z) :
    RingedSpace.Hom.pushforward (inclusionHom X Z) ⋙ stalkModuleFunctor z.1 ≅
      stalkModuleFunctor z ⋙
        ModuleCat.restrictScalars (stalkRingIso X Z z).hom.hom :=
  NatIso.ofComponents (fun F =>
    @asIso _ _ _ _ (pushforwardStalkLinearComparison X Z F z)
      (pushforwardStalkLinearComparison_isIso X Z F z)) (by
      intro F G φ
      ext m
      exact pushforwardStalkComparison_naturality X Z φ z m)

/-- The closed-subspace pushforward comparison on actual complexes, degree by
 degree; no choice of an unrelated complex isomorphism is involved. -/
def pushforwardStalkComplexIso (c : ComplexShape ι)
    (K : HomologicalComplex (ringedSpace X Z).Modules c) (z : ringedSpace X Z) :
    stalkComplex
      (((RingedSpace.Hom.pushforward (inclusionHom X Z)).mapHomologicalComplex c).obj K)
      z.1 ≅
    ((ModuleCat.restrictScalars (stalkRingIso X Z z).hom.hom).mapHomologicalComplex c).obj
      (stalkComplex K z) :=
  (NatIso.mapHomologicalComplex (pushforwardStalkLinearNatIso X Z z) c).app K

/-- In each degree, the complex comparison is the prescribed linear stalk map. -/
@[simp]
theorem pushforwardStalkComplexIso_hom_f (c : ComplexShape ι)
    (K : HomologicalComplex (ringedSpace X Z).Modules c) (z : ringedSpace X Z) (i : ι) :
    (pushforwardStalkComplexIso X Z c K z).hom.f i =
      pushforwardStalkLinearComparison X Z (K.X i) z := rfl

end ClosedSubset.Inclusion

open CategoryTheory.Limits ComplexShape

/-- Apply the stalk functor to both directions of a bicomplex. -/
abbrev stalkBicomplex (B : HomologicalComplex₂ X.Modules (up ℤ) (up ℤ)) (x : X) :
    HomologicalComplex₂ (ModuleCat (X.presheaf.stalk x)) (up ℤ) (up ℤ) :=
  (((stalkModuleFunctor x).mapHomologicalComplex (up ℤ)).mapHomologicalComplex
    (up ℤ)).obj B

section Total

variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective
  AddCommGrpCat.{u}]
variable (B : HomologicalComplex₂ X.Modules (up ℤ) (up ℤ)) (x : X)
variable [B.HasTotal (up ℤ)] [(stalkBicomplex B x).HasTotal (up ℤ)]

/-- The degreewise coproduct comparison for an unbounded total complex. The
index is the entire fibre of `(p,q) ↦ p+q`, not a finite truncation. Its colimit
certificate is `stalkModuleFunctor_preservesColimits`. -/
def stalkTotalIsoX (n : ℤ) :
    stalkModuleCat ((B.total (up ℤ)).X n) x ≅
      ((stalkBicomplex B x).total (up ℤ)).X n := by
  letI : PreservesColimits (stalkModuleFunctor x) :=
    stalkModuleFunctor_preservesColimits x
  letI := preservesSmallestColimits_of_preservesColimits (stalkModuleFunctor x)
  exact PreservesCoproduct.iso (stalkModuleFunctor x)
    (B.toGradedObject.mapObjFun (ComplexShape.π (up ℤ) (up ℤ) (up ℤ)) n)

/-- On each summand, the inverse total comparison is the stalk of the
original coproduct inclusion. -/
@[reassoc (attr := simp)]
theorem ιTotal_stalkTotalIsoX_inv (p q n : ℤ)
    (h : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (p, q) = n) :
    (stalkBicomplex B x).ιTotal (up ℤ) p q n h ≫ (stalkTotalIsoX B x n).inv =
      (stalkModuleFunctor x).map (B.ιTotal (up ℤ) p q n h) := by
  change _ ≫ sigmaComparison (stalkModuleFunctor x)
    (B.toGradedObject.mapObjFun (ComplexShape.π (up ℤ) (up ℤ) (up ℤ)) n) = _
  exact ι_comp_sigmaComparison (stalkModuleFunctor x)
    (B.toGradedObject.mapObjFun (ComplexShape.π (up ℤ) (up ℤ) (up ℤ)) n) ⟨(p, q), h⟩

/-- The same computation for the zero-extended summand inclusions. -/
@[reassoc (attr := simp)]
theorem ιTotalOrZero_stalkTotalIsoX_inv (p q n : ℤ) :
    (stalkBicomplex B x).ιTotalOrZero (up ℤ) p q n ≫ (stalkTotalIsoX B x n).inv =
      (stalkModuleFunctor x).map (B.ιTotalOrZero (up ℤ) p q n) := by
  by_cases h : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (p, q) = n
  · simp only [HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ h,
      ιTotal_stalkTotalIsoX_inv]
  · simp only [HomologicalComplex₂.ιTotalOrZero_eq_zero _ _ _ _ _ h,
      zero_comp, Functor.map_zero]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the infinite-coproduct comparison with the signed total
 differential. -/
theorem stalkTotalIsoX_comm (n m : ℤ) (h : (up ℤ).Rel n m) :
    (stalkTotalIsoX B x n).hom ≫ ((stalkBicomplex B x).total (up ℤ)).d n m =
      (stalkModuleFunctor x).map ((B.total (up ℤ)).d n m) ≫
        (stalkTotalIsoX B x m).hom := by
  letI : (stalkModuleFunctor x).Additive :=
    SheafOfModules.stalkFunctorOfCommRing_additive X.sheaf x
  apply (cancel_epi (stalkTotalIsoX B x n).inv).mp
  apply (cancel_mono (stalkTotalIsoX B x m).inv).mp
  simp only [Iso.inv_hom_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  symm
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  simp only [ιTotal_stalkTotalIsoX_inv_assoc,
    ← Functor.map_comp, HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc, Functor.map_add,
    Preadditive.add_comp]
  simp only [HomologicalComplex₂.d₁, HomologicalComplex₂.d₂,
    Linear.units_smul_comp, Category.assoc, Functor.map_units_smul, Functor.map_comp]
  have h₁ := ιTotalOrZero_stalkTotalIsoX_inv B x ((up ℤ).next p) q m
  have h₂ := ιTotalOrZero_stalkTotalIsoX_inv B x p ((up ℤ).next q) m
  dsimp only [HomologicalComplex₂.ιTotalOrZero] at h₁ h₂
  rw [h₁, h₂]
  rfl

/-- Stalks commute with the direct-sum totalization of an arbitrary integer
bicomplex, including unbounded bicomplexes. -/
def stalkTotalIso :
    stalkComplex (B.total (up ℤ)) x ≅ (stalkBicomplex B x).total (up ℤ) :=
  HomologicalComplex.Hom.isoOfComponents (stalkTotalIsoX B x)
    (stalkTotalIsoX_comm B x)

/-- The total comparison in degree `n` is the coproduct comparison. -/
@[simp]
theorem stalkTotalIso_hom_f (n : ℤ) :
    (stalkTotalIso B x).hom.f n = (stalkTotalIsoX B x n).hom := rfl

end Total

end AlgebraicGeometry.RingedSpace
