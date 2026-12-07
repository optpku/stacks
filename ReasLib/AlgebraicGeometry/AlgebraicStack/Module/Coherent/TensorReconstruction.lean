module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.Monoidal
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.TensorExtension
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.Abelian
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.TensorReconstruction
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-! # Reconstruction of absolute morphisms from coherent tensor functors

Tensor-compatible realizations are compared over arbitrary bases. Existence
for right exact symmetric tensor functors is stated over the absolute integer base.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.ObjectProperty
open FiberedCategoryOver.Groupoids GroupoidsOver
open scoped Bicategory TensorProduct MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Coh

/-- Monoidal naturality expressed using any specified model of the unit.
The tensor comparison of the source is inverted; no inverse tensorator of the
lax target is required. -/
theorem isMonoidal_iff_tensor_unit
    {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]
    (F G : C ⥤ D) [F.Monoidal] [G.LaxMonoidal]
    (t : F ≅ G) (O : C) (i : O ≅ 𝟙_ C) (e : G.obj O ≅ 𝟙_ D)
    (hε : Functor.LaxMonoidal.ε G = e.inv ≫ G.map i.hom) :
    NatTrans.IsMonoidal t.hom ↔
      (∀ A B : C, (Functor.Monoidal.μIso F A B).inv ≫
        (t.hom.app A ⊗ₘ t.hom.app B) ≫ Functor.LaxMonoidal.μ G A B =
          t.hom.app (A ⊗ B)) ∧
      t.hom.app O ≫ e.hom =
        (F.mapIso i ≪≫ (Functor.Monoidal.εIso F).symm).hom := by
  let b := F.mapIso i ≪≫ (Functor.Monoidal.εIso F).symm
  have hn : b.inv ≫ t.hom.app O ≫ G.map i.hom =
      Functor.LaxMonoidal.ε F ≫ t.hom.app (𝟙_ C) := by
    simp only [b, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
      Functor.Monoidal.εIso_hom, Category.assoc]
    rw [← t.hom.naturality i.hom]
    simp only [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
  have hu : (Functor.LaxMonoidal.ε F ≫ t.hom.app (𝟙_ C) =
      Functor.LaxMonoidal.ε G) ↔ t.hom.app O ≫ e.hom = b.hom := by
    rw [hε, ← hn, ← Category.assoc, cancel_mono]
    constructor
    · intro h
      apply (cancel_epi b.inv).1
      rw [← Category.assoc, h]
      simp only [Iso.inv_hom_id, Iso.inv_hom_id]
    · intro h
      apply (cancel_mono e.hom).1
      simp [Category.assoc, h]
  constructor
  · intro h
    refine ⟨?_, hu.mp h.unit⟩
    intro A B
    rw [← h.tensor A B]
    simp only [Functor.Monoidal.μIso_inv, Functor.Monoidal.δ_μ_assoc]
  · rintro ⟨ht, he⟩
    refine ⟨hu.mpr he, ?_⟩
    intro A B
    rw [← ht A B]
    simp only [Functor.Monoidal.μIso_inv, Functor.Monoidal.μ_δ_assoc]

/-- The standard inclusion tensorator is the existing coherent tensor comparison. -/
theorem toQCoh_μ {X : GroupoidsOver S} [AlgebraicStack X]
    [IsLocallyNoetherian X] (A B : Coh X) :
    Functor.LaxMonoidal.μ toQCoh A B = (tensor_toQCohIso A B).inv := rfl

/-- The standard inclusion unit map uses the existing structure-module comparisons. -/
theorem toQCoh_ε {X : GroupoidsOver S} [AlgebraicStack X]
    [IsLocallyNoetherian X] :
    Functor.LaxMonoidal.ε (toQCoh : Coh X ⥤ QCoh X) =
      (QCoh.structureSheafIsoTensorUnit X).inv ≫
        (structureSheaf_toQCohIso X).inv ≫
        toQCoh.map (structureSheafIsoTensorUnit X).hom := by
  apply (quasiCoherentModuleProperty X).ι.map_injective
  change 𝟙 _ = (QCoh.structureSheafIsoTensorUnit X).inv.hom ≫
    𝟙 _ ≫ (QCoh.structureSheafIsoTensorUnit X).hom.hom
  simpa using congrArg (fun k ↦ k.hom)
    (QCoh.structureSheafIsoTensorUnit X).inv_hom_id.symm


/-- Compatibility of an isomorphism
`t : F ⋙ forget₂ ≅ toQCoh ⋙ tensorPullback f` with the tensor and unit
constraints of `F` and of `f*`. -/
def IsTensorPullbackCohIso {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] [IsLocallyNoetherian X] {U : Over S} [IsAffine U.left]
    (F : Coh X ⥤ FGModuleCat.{u} Γ(U.left, ⊤))
    [F.Monoidal]
    {f : GroupoidsOver.slice U ⟶ X}
    (t : F ⋙ forget₂ (FGModuleCat.{u} Γ(U.left, ⊤)) (ModuleCat.{u} Γ(U.left, ⊤)) ≅
      toQCoh ⋙ QCoh.tensorPullback f) : Prop :=
  (∀ A B : Coh X,
      ((forget₂ (FGModuleCat.{u} Γ(U.left, ⊤))
          (ModuleCat.{u} Γ(U.left, ⊤))).mapIso (Functor.Monoidal.μIso F A B).symm).hom ≫
        ModuleCat.ofHom
            (TensorProduct.map (t.hom.app A).hom (t.hom.app B).hom) ≫
          QCoh.tensorPullback_tensorInv f (toQCoh.obj A) (toQCoh.obj B) ≫
            (QCoh.tensorPullback f).map (tensor_toQCohIso A B).inv =
        t.hom.app (tensor A B)) ∧
    t.hom.app (structureSheaf X) ≫
        (QCoh.tensorPullback f).map (structureSheaf_toQCohIso X).hom ≫
          (QCoh.tensorPullback_unit f).hom =
      ((forget₂ (FGModuleCat.{u} Γ(U.left, ⊤))
          (ModuleCat.{u} Γ(U.left, ⊤))).mapIso
            (F.mapIso (structureSheafIsoTensorUnit X) ≪≫
              (Functor.Monoidal.εIso F).symm)).hom

/-- Tensor-pullback compatibility is exactly the tensor equation and the structure-module unit equation. -/
theorem IsTensorPullbackCohIso.iff {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] [IsLocallyNoetherian X] {U : Over S} [IsAffine U.left]
    (F : Coh X ⥤ FGModuleCat.{u} Γ(U.left, ⊤))
    [F.Monoidal]
    {f : GroupoidsOver.slice U ⟶ X}
    (t : F ⋙ forget₂ (FGModuleCat.{u} Γ(U.left, ⊤)) (ModuleCat.{u} Γ(U.left, ⊤)) ≅
      toQCoh ⋙ QCoh.tensorPullback f) :
    IsTensorPullbackCohIso F t ↔
      (∀ A B : Coh X,
          ((forget₂ (FGModuleCat.{u} Γ(U.left, ⊤))
              (ModuleCat.{u} Γ(U.left, ⊤))).mapIso (Functor.Monoidal.μIso F A B).symm).hom ≫
            ModuleCat.ofHom
                (TensorProduct.map (t.hom.app A).hom (t.hom.app B).hom) ≫
              QCoh.tensorPullback_tensorInv f (toQCoh.obj A) (toQCoh.obj B) ≫
                (QCoh.tensorPullback f).map (tensor_toQCohIso A B).inv =
            t.hom.app (tensor A B)) ∧
        t.hom.app (structureSheaf X) ≫
            (QCoh.tensorPullback f).map (structureSheaf_toQCohIso X).hom ≫
              (QCoh.tensorPullback_unit f).hom =
          ((forget₂ (FGModuleCat.{u} Γ(U.left, ⊤))
              (ModuleCat.{u} Γ(U.left, ⊤))).mapIso
                (F.mapIso (structureSheafIsoTensorUnit X) ≪≫
                  (Functor.Monoidal.εIso F).symm)).hom :=
  Iff.rfl

/-- The coherent compatibility predicate is the standard monoidal naturality
predicate after forgetting finite modules and including into `QCoh`. -/
theorem IsTensorPullbackCohIso.iff_isMonoidal
    {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    [IsLocallyNoetherian X] {U : Over S} [IsAffine U.left]
    (F : Coh X ⥤ FGModuleCat.{u} Γ(U.left, ⊤)) [F.Monoidal]
    {f : GroupoidsOver.slice U ⟶ X}
    (t : F ⋙ forget₂ (FGModuleCat.{u} Γ(U.left, ⊤))
      (ModuleCat.{u} Γ(U.left, ⊤)) ≅
      toQCoh ⋙ QCoh.tensorPullback f) :
    IsTensorPullbackCohIso F t ↔ NatTrans.IsMonoidal t.hom := by
  let G := F ⋙ forget₂ (FGModuleCat.{u} Γ(U.left, ⊤))
    (ModuleCat.{u} Γ(U.left, ⊤))
  let T := toQCoh ⋙ QCoh.tensorPullback f
  let O := structureSheaf X
  let i : O ≅ 𝟙_ (Coh X) := structureSheafIsoTensorUnit X
  let e : T.obj O ≅ 𝟙_ (ModuleCat.{u} Γ(U.left, ⊤)) :=
    (QCoh.tensorPullback f).mapIso (structureSheaf_toQCohIso X) ≪≫
      QCoh.tensorPullback_unit f
  let εT := e.inv ≫ T.map i.hom
  have hε : Functor.LaxMonoidal.ε T = εT := by
    change QCoh.tensorPullback_ε f ≫ (QCoh.tensorPullback f).map
      (Functor.LaxMonoidal.ε toQCoh) = εT
    rw [toQCoh_ε]
    simp only [εT, e, T, i, QCoh.tensorPullback_ε, Functor.map_comp,
      Iso.trans_inv, Functor.mapIso_inv, Functor.comp_map, Category.assoc]
    rw [← (QCoh.tensorPullback f).map_comp_assoc,
      Iso.hom_inv_id]
    simp only [CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  have hpred : IsTensorPullbackCohIso F t ↔
      (∀ A B : Coh X, (Functor.Monoidal.μIso G A B).inv ≫
        (t.hom.app A ⊗ₘ t.hom.app B) ≫ Functor.LaxMonoidal.μ T A B =
          t.hom.app (A ⊗ B)) ∧
      t.hom.app O ≫ e.hom =
        (G.mapIso i ≪≫ (Functor.Monoidal.εIso G).symm).hom := by
    change IsTensorPullbackCohIso F t ↔
      (∀ A B : Coh X,
        ((forget₂ (FGModuleCat.{u} Γ(U.left, ⊤))
          (ModuleCat.{u} Γ(U.left, ⊤))).map (Functor.OplaxMonoidal.δ F A B) ≫
          𝟙 _) ≫ (t.hom.app A ⊗ₘ t.hom.app B) ≫
          (QCoh.tensorPullback_μ f (toQCoh.obj A) (toQCoh.obj B) ≫
            (QCoh.tensorPullback f).map (Functor.LaxMonoidal.μ toQCoh A B)) =
          t.hom.app (A ⊗ B)) ∧
      t.hom.app O ≫ e.hom =
        (G.map i.hom ≫
          ((forget₂ (FGModuleCat.{u} Γ(U.left, ⊤))
            (ModuleCat.{u} Γ(U.left, ⊤))).map (Functor.OplaxMonoidal.η F) ≫ 𝟙 _))
    simp only [IsTensorPullbackCohIso, toQCoh_μ, Category.comp_id,
      Category.assoc, Functor.Monoidal.μIso_inv, Functor.Monoidal.εIso_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom, Iso.trans_hom]
    rfl
  exact hpred.trans (isMonoidal_iff_tensor_unit G T t O i e hε).symm

/-- Convert coherent tensor-pullback compatibility to the standard monoidal
natural-transformation class. -/
theorem IsTensorPullbackCohIso.to_isMonoidal
    {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    [IsLocallyNoetherian X] {U : Over S} [IsAffine U.left]
    (F : Coh X ⥤ FGModuleCat.{u} Γ(U.left, ⊤)) [F.Monoidal]
    {f : GroupoidsOver.slice U ⟶ X}
    (t : F ⋙ forget₂ (FGModuleCat.{u} Γ(U.left, ⊤))
      (ModuleCat.{u} Γ(U.left, ⊤)) ≅
      toQCoh ⋙ QCoh.tensorPullback f)
    (h : IsTensorPullbackCohIso F t) : NatTrans.IsMonoidal t.hom :=
  (IsTensorPullbackCohIso.iff_isMonoidal F t).mp h

/-- Recover coherent tensor-pullback compatibility from a standard monoidal
natural-transformation proof. -/
theorem IsTensorPullbackCohIso.of_isMonoidal
    {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    [IsLocallyNoetherian X] {U : Over S} [IsAffine U.left]
    (F : Coh X ⥤ FGModuleCat.{u} Γ(U.left, ⊤)) [F.Monoidal]
    {f : GroupoidsOver.slice U ⟶ X}
    (t : F ⋙ forget₂ (FGModuleCat.{u} Γ(U.left, ⊤))
      (ModuleCat.{u} Γ(U.left, ⊤)) ≅
      toQCoh ⋙ QCoh.tensorPullback f)
    (h : NatTrans.IsMonoidal t.hom) : IsTensorPullbackCohIso F t :=
  (IsTensorPullbackCohIso.iff_isMonoidal F t).mpr h

/-- A coherent realization can be followed by a tensor-compatible affine
comparison, using the standard composition and whiskering rules. -/
theorem IsTensorPullbackCohIso.trans
    {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    [IsLocallyNoetherian X] {U : Over S} [IsAffine U.left]
    (F : Coh X ⥤ FGModuleCat.{u} Γ(U.left, ⊤)) [F.Monoidal]
    {f g : GroupoidsOver.slice U ⟶ X}
    (t : F ⋙ forget₂ (FGModuleCat.{u} Γ(U.left, ⊤))
      (ModuleCat.{u} Γ(U.left, ⊤)) ≅ toQCoh ⋙ QCoh.tensorPullback f)
    (s : QCoh.tensorPullback f ≅ QCoh.tensorPullback g)
    (ht : IsTensorPullbackCohIso F t) (hs : QCoh.IsTensorNatIso s) :
    IsTensorPullbackCohIso F (t ≪≫ isoWhiskerLeft toQCoh s) := by
  letI := IsTensorPullbackCohIso.to_isMonoidal F t ht
  letI := QCoh.IsTensorNatIso.to_isMonoidal s hs
  apply IsTensorPullbackCohIso.of_isMonoidal
  change NatTrans.IsMonoidal (t.hom ≫ Functor.whiskerLeft toQCoh s.hom)
  infer_instance

/-- Two tensor-compatible realizations of a monoidal functor on coherent modules
are related by a 2-arrow inducing their prescribed comparison. -/
theorem existsUnique_hom_of_rightExactTensor_spec
    {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    [IsNoetherian X]
    [Groupoids.Hom.Affine (diagonal.{u + 1, u, u + 1} X)]
    {U : Over S} [IsAffine U.left]
    (F : Coh X ⥤ FGModuleCat.{u} Γ(U.left, ⊤))
    [F.Monoidal]
    {f f' : GroupoidsOver.slice U ⟶ X}
    (t : F ⋙ forget₂ (FGModuleCat.{u} Γ(U.left, ⊤)) (ModuleCat.{u} Γ(U.left, ⊤)) ≅
      toQCoh ⋙ QCoh.tensorPullback f)
    (t' : F ⋙ forget₂ (FGModuleCat.{u} Γ(U.left, ⊤)) (ModuleCat.{u} Γ(U.left, ⊤)) ≅
      toQCoh ⋙ QCoh.tensorPullback f')
    (ht : IsTensorPullbackCohIso F t)
    (ht' : IsTensorPullbackCohIso F t') :
    ∃ α : f ⟶ f',
      t ≪≫ isoWhiskerLeft toQCoh (QCoh.tensorPullbackIso α) = t' :=
  sorry

/-- A right exact symmetric tensor functor from coherent modules on a Noetherian
algebraic stack with affine diagonal to finite modules over a Noetherian affine
scheme is induced by an essentially unique absolute morphism. -/
theorem existsUnique_hom_of_rightExactTensor
    {X : GroupoidsOver (Spec (.of (ULift.{u} ℤ)))} [AlgebraicStack X]
    [IsNoetherian X]
    [Groupoids.Hom.Affine (diagonal.{u + 1, u, u + 1} X)]
    {U : Over (Spec (.of (ULift.{u} ℤ)))} [IsAffine U.left] [AlgebraicGeometry.IsNoetherian U.left]
    (F : Coh X ⥤ FGModuleCat.{u} Γ(U.left, ⊤))
    [F.Braided] [PreservesFiniteColimits F] :
    ∃ (f : GroupoidsOver.slice U ⟶ X)
      (t : F ⋙ forget₂ (FGModuleCat.{u} Γ(U.left, ⊤))
            (ModuleCat.{u} Γ(U.left, ⊤)) ≅
          toQCoh ⋙ QCoh.tensorPullback f),
      IsTensorPullbackCohIso F t ∧
        ∀ (f' : GroupoidsOver.slice U ⟶ X)
          (t' : F ⋙ forget₂ (FGModuleCat.{u} Γ(U.left, ⊤))
              (ModuleCat.{u} Γ(U.left, ⊤)) ≅
            toQCoh ⋙ QCoh.tensorPullback f'),
          IsTensorPullbackCohIso F t' →
            ∃ α : f ⟶ f',
              t ≪≫ isoWhiskerLeft toQCoh (QCoh.tensorPullbackIso α) = t' :=
  sorry
end AlgebraicGeometry.AlgebraicStack.Coh
