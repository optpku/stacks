module

public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Functor
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

noncomputable section

namespace CategoryTheory.DerivedCategory.DerivedTensor.Presentation

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  [HasDerivedCategory.{w₁} C] [MonoidalCategory C]
  [MonoidalPreadditive C]
  [∀ A B : GradedObject ℤ C, GradedObject.HasTensor A B]
  [∀ A B D : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor A B D]
variable [∀ A B D : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ A B D]
  [∀ A B D E : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt A B D E]
  [DerivedCategory.DerivedTensor.Bifunctor.Has (C := C)]
  [MonoidalCategory (DerivedCategory C)]

/- The two-variable derived tensor is owned by `Bifunctor`.  These aliases expose its
  canonical counit without asking a caller to provide a comparison with a separately chosen
  monoidal presentation. -/
@[stacks 064M "canonical two-variable derived-tensor counit on complexes"]
noncomputable abbrev canonicalCounit (K L : CochainComplex C ℤ) :
    DerivedCategory.DerivedTensor.Bifunctor.obj (DerivedCategory.Q.obj K)
        (DerivedCategory.Q.obj L) ⟶ DerivedCategory.Q.obj (K ⊗ L) :=
  DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ K L

/- The natural-transformation owner carries naturality in both variables, so clients need not
  restate it for each choice of complex representatives. -/
@[stacks 064M "canonical two-variable counit natural transformation"]
noncomputable abbrev canonicalCounitNatTrans :
    DerivedCategory.DerivedTensor.Bifunctor.localization (C := C) ⋙
        DerivedCategory.DerivedTensor.Bifunctor.functor (C := C) ⟶
      DerivedCategory.DerivedTensor.Bifunctor.sourceFunctor (C := C) :=
  DerivedCategory.DerivedTensor.Bifunctor.counit (C := C)

@[simp, reassoc (attr := simp), stacks 064M "canonical counit factorization"]
theorem canonicalCounit_fac (K L : CochainComplex C ℤ) :
    canonicalCounit K L =
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ K L := rfl

section CanonicalModel

/- `modelIso` is the unique comparison supplied by the left-derived universal property.  Keeping
  this wrapper in the presentation namespace gives clients a representative-independent API. -/
@[stacks 064M "canonical comparison of a two-variable derived-tensor model"]
noncomputable abbrev canonicalModelIso
    (T : DerivedCategory C × DerivedCategory C ⥤ DerivedCategory C)
    (ε : (DerivedCategory.DerivedTensor.Bifunctor.localization (C := C)) ⋙ T ⟶
      DerivedCategory.DerivedTensor.Bifunctor.sourceFunctor (C := C))
    [T.IsLeftDerivedFunctor ε (DerivedCategory.DerivedTensor.Bifunctor.qis (C := C))] :
    DerivedCategory.DerivedTensor.Bifunctor.functor (C := C) ≅ T :=
  DerivedCategory.DerivedTensor.Bifunctor.modelIso T ε

end CanonicalModel

section Transport

variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [HasDerivedCategory.{w₂} D]

/- Transporting the canonical model along an equivalence is a construction, rather than an
  additional comparison datum.  This is the reusable layer-side model used by the indiscrete
  sheaf specialization. -/
@[stacks 064M "transported two-variable derived-tensor model"]
noncomputable def transportedFunctor
    (E : DerivedCategory C ≌ DerivedCategory D) :
    DerivedCategory D × DerivedCategory D ⥤ DerivedCategory D :=
  Functor.prod E.inverse E.inverse ⋙
    DerivedCategory.DerivedTensor.Bifunctor.functor (C := C) ⋙ E.functor

/-- Remove the two inverse/forward pairs using the specified equivalence unit. This
works for every bifunctor, in particular for the canonical and the cell tensor models. -/
noncomputable def transportedModelInputIso
    (E : DerivedCategory C ≌ DerivedCategory D)
    (T : DerivedCategory C × DerivedCategory C ⥤ DerivedCategory C)
    (A B : DerivedCategory C) :
    (Functor.prod E.inverse E.inverse ⋙ T ⋙ E.functor).obj
        (E.functor.obj A, E.functor.obj B) ≅ E.functor.obj (T.obj (A, B)) :=
  E.functor.mapIso (T.mapIso ((E.unitIso.app A).symm.prod (E.unitIso.app B).symm))

/-- At arbitrary target objects, the equivalence counit identifies the model evaluated on
forward images of their inverse images with the model evaluated on the objects themselves. -/
noncomputable def transportedModelCounitIso
    (E : DerivedCategory C ≌ DerivedCategory D)
    (T : DerivedCategory D × DerivedCategory D ⥤ DerivedCategory D)
    (G H : DerivedCategory D) :
    T.obj (E.functor.obj (E.inverse.obj G), E.functor.obj (E.inverse.obj H)) ≅
      T.obj (G, H) :=
  T.mapIso ((E.counitIso.app G).prod (E.counitIso.app H))

omit [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ A B : GradedObject ℤ C, GradedObject.HasTensor A B]
  [∀ A B D : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor A B D]
  [∀ A B D : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ A B D]
  [∀ A B D E : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt A B D E]
  [DerivedCategory.DerivedTensor.Bifunctor.Has (C := C)]
  [MonoidalCategory (DerivedCategory C)] in
/-- The target-object counit comparison is natural in both derived variables. -/
theorem transportedModelCounitIso_naturality
    (E : DerivedCategory C ≌ DerivedCategory D)
    (T : DerivedCategory D × DerivedCategory D ⥤ DerivedCategory D)
    {G G' H H' : DerivedCategory D} (f : G ⟶ G') (g : H ⟶ H') :
    T.map (Prod.mkHom (E.functor.map (E.inverse.map f))
        (E.functor.map (E.inverse.map g))) ≫
        (transportedModelCounitIso E T G' H').hom =
      (transportedModelCounitIso E T G H).hom ≫ T.map (Prod.mkHom f g) := by
  change T.map (Prod.mkHom (E.functor.map (E.inverse.map f))
      (E.functor.map (E.inverse.map g))) ≫
      T.map (Prod.mkHom (E.counitIso.hom.app G') (E.counitIso.hom.app H')) =
    T.map (Prod.mkHom (E.counitIso.hom.app G) (E.counitIso.hom.app H)) ≫
      T.map (Prod.mkHom f g)
  rw [← T.map_comp, ← T.map_comp]
  exact congrArg (fun a ↦ T.map a)
    (Prod.ext (E.counitIso.hom.naturality f) (E.counitIso.hom.naturality g))

@[stacks 064M "transported canonical derived-tensor counit"]
noncomputable def transportedCounit
    (E : DerivedCategory C ≌ DerivedCategory D)
    (K L : CochainComplex C ℤ) :
    (transportedFunctor (C := C) E).obj
        (E.functor.obj (DerivedCategory.Q.obj K), E.functor.obj (DerivedCategory.Q.obj L)) ⟶
      E.functor.obj (DerivedCategory.Q.obj (K ⊗ L)) :=
  E.functor.map
    (DerivedCategory.DerivedTensor.Bifunctor.functor.map
      (Prod.mkHom (E.unitIso.inv.app (DerivedCategory.Q.obj K))
        (E.unitIso.inv.app (DerivedCategory.Q.obj L)))) ≫
    E.functor.map (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ K L)

/- The equation is deliberately stated on arbitrary chain-map representatives.  Its proof is a
  property of the canonical counit natural transformation, not a choice of an auxiliary model. -/
omit [MonoidalCategory (DerivedCategory C)] in
@[stacks 064M "transported counit representative independence"]
theorem transportedCounit_naturality
    (E : DerivedCategory C ≌ DerivedCategory D)
    {K K' L L' : CochainComplex C ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    (transportedFunctor (C := C) E).map
          (Prod.mkHom (E.functor.map (DerivedCategory.Q.map f))
            (E.functor.map (DerivedCategory.Q.map g))) ≫
        transportedCounit E K' L' =
      transportedCounit E K L ≫
        E.functor.map (DerivedCategory.Q.map (f ⊗ₘ g)) := by
  sorry

end Transport

-- Concrete sheaf/cochain tensor specializations require definitional comparison of canonical
-- totalized and localized tensor presentations.
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The comparison with ordinary totalized tensor, transported from the actual derived tensor
bifunctor, rather than from an unrelated monoidal structure. -/
def counit
    (T : tensor (DerivedCategory C) ≅ DerivedCategory.DerivedTensor.Bifunctor.functor)
    (K L : CochainComplex C ℤ) :
    DerivedCategory.Q.obj K ⊗ DerivedCategory.Q.obj L ⟶
      DerivedCategory.Q.obj (K ⊗ L) :=
  T.hom.app (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
    DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ K L

variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [HasDerivedCategory.{w₂} D] [MonoidalCategory D]
  [MonoidalPreadditive D]
  [∀ A B : GradedObject ℤ D, GradedObject.HasTensor A B]
  [∀ A B E : GradedObject ℤ D, GradedObject.HasGoodTensor₁₂Tensor A B E]
variable [∀ A B E : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ A B E]
  [∀ A B E G : GradedObject ℤ D, GradedObject.HasTensor₄ObjExt A B E G]
  [DerivedCategory.DerivedTensor.Bifunctor.Has (C := D)]
  [MonoidalCategory (DerivedCategory D)]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable [F.Monoidal] [Functor.Cochain.HasMappedTensorTotals F]
  [F.mapDerivedCategory.Monoidal]
  [∀ K L : CochainComplex C ℤ, IsIso (Functor.Cochain.tensorComparison F K L)]

-- Concrete sheaf/cochain tensor specializations require definitional comparison of canonical
-- totalized and localized tensor presentations.
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Compatibility of inverse-image tensor maps with their canonical sheaf-level map and its
termwise derived construction. This excludes rescaling the tensorator independently of the
specified derived tensor presentations. -/
def Pullback
    (TC : tensor (DerivedCategory C) ≅ DerivedCategory.DerivedTensor.Bifunctor.functor)
    (TD : tensor (DerivedCategory D) ≅ DerivedCategory.DerivedTensor.Bifunctor.functor)
    (sheafTensor : ∀ A B : C, F.obj (A ⊗ B) ⟶ F.obj A ⊗ F.obj B) : Prop :=
  (∀ A B : C, OplaxMonoidal.δ F A B = sheafTensor A B) ∧
  (∀ K L : CochainComplex C ℤ,
    F.mapDerivedCategory.map (counit TC K L) ≫
        F.mapDerivedCategoryFactors.hom.app (K ⊗ L) ≫
        DerivedCategory.Q.map (inv (Functor.Cochain.tensorComparison F K L)) =
      OplaxMonoidal.δ F.mapDerivedCategory
          (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) ≫
        (F.mapDerivedCategoryFactors.hom.app K ⊗ₘ F.mapDerivedCategoryFactors.hom.app L) ≫
        counit TD
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L))

variable {F}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- A tensor-compatible inverse-image functor has the specified base-category tensor map. -/
theorem Pullback.sheaf_map
    {TC : tensor (DerivedCategory C) ≅ DerivedCategory.DerivedTensor.Bifunctor.functor}
    {TD : tensor (DerivedCategory D) ≅ DerivedCategory.DerivedTensor.Bifunctor.functor}
    {sheafTensor : ∀ A B : C, F.obj (A ⊗ B) ⟶ F.obj A ⊗ F.obj B}
    (h : Pullback F TC TD sheafTensor) (A B : C) :
    OplaxMonoidal.δ F A B = sheafTensor A B :=
  h.1 A B

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The derived tensor map of a tensor-compatible inverse-image functor descends its ordinary
totalized tensor map. -/
theorem Pullback.derived_map
    {TC : tensor (DerivedCategory C) ≅ DerivedCategory.DerivedTensor.Bifunctor.functor}
    {TD : tensor (DerivedCategory D) ≅ DerivedCategory.DerivedTensor.Bifunctor.functor}
    {sheafTensor : ∀ A B : C, F.obj (A ⊗ B) ⟶ F.obj A ⊗ F.obj B}
    (h : Pullback F TC TD sheafTensor) (K L : CochainComplex C ℤ) :
    F.mapDerivedCategory.map (counit TC K L) ≫
        F.mapDerivedCategoryFactors.hom.app (K ⊗ L) ≫
        DerivedCategory.Q.map (inv (Functor.Cochain.tensorComparison F K L)) =
      OplaxMonoidal.δ F.mapDerivedCategory
          (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) ≫
        (F.mapDerivedCategoryFactors.hom.app K ⊗ₘ F.mapDerivedCategoryFactors.hom.app L) ≫
        counit TD
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) :=
  h.2 K L

variable (F)

-- Concrete sheaf/cochain tensor specializations require definitional comparison of canonical
-- totalized and localized tensor presentations.
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Assemble the two normalization laws for a tensor-compatible inverse-image functor. -/
def Pullback.ofComparisons
    (TC : tensor (DerivedCategory C) ≅ DerivedCategory.DerivedTensor.Bifunctor.functor)
    (TD : tensor (DerivedCategory D) ≅ DerivedCategory.DerivedTensor.Bifunctor.functor)
    (sheafTensor : ∀ A B : C, F.obj (A ⊗ B) ⟶ F.obj A ⊗ F.obj B)
    (hs : ∀ A B : C, OplaxMonoidal.δ F A B = sheafTensor A B)
    (hd : ∀ K L : CochainComplex C ℤ,
      F.mapDerivedCategory.map (counit TC K L) ≫
          F.mapDerivedCategoryFactors.hom.app (K ⊗ L) ≫
          DerivedCategory.Q.map (inv (Functor.Cochain.tensorComparison F K L)) =
        OplaxMonoidal.δ F.mapDerivedCategory
            (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) ≫
          (F.mapDerivedCategoryFactors.hom.app K ⊗ₘ F.mapDerivedCategoryFactors.hom.app L) ≫
          counit TD
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)) :
    Pullback F TC TD sheafTensor := ⟨hs, hd⟩


end CategoryTheory.DerivedCategory.DerivedTensor.Presentation

end
