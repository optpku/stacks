module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.SingleFunctor.Comparison
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Triangulated
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Inverted
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

@[expose] public section

/-!
# Local short-exact computation

The arguments here use only computation at the specified objects, without a total
right-derived functor. A short exact sequence is represented by its canonical cone map.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ComplexShape

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

/-- A denominator between computing objects is inverted by the original functor. -/
theorem RightDerived.ComputesAt.map_isIso_of_mem_local
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (G : C ⥤ D) (W : MorphismProperty C) [W.ContainsIdentities]
    {X Y : C} (s : X ⟶ Y) (hs : W s)
    (hX : RightDerived.ComputesAt G W X) (hY : RightDerived.ComputesAt G W Y) :
    IsIso (G.map s) := by
  letI := hX
  letI := hY
  letI := RightDerived.Value.map_isIso_of_mem G W s hs
  have h := RightDerived.Value.ι_map_of_square G W s (𝟙 X) (𝟙 Y)
    (W.id_mem X) (W.id_mem Y) s ⟨by simp⟩
  haveI : IsIso (G.map s ≫ RightDerived.Value.ι G W (𝟙 Y) (W.id_mem Y)) := by
    rw [← h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (RightDerived.Value.ι G W (𝟙 Y) (W.id_mem Y))

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B] [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} B]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- If all three degree-zero objects compute, the image of a short exact sequence
is the first two arrows of a distinguished triangle. -/
theorem RightDerived.ComputesAt.boundedBelow_triangle_of_shortExact
    (F : A ⥤ B) [F.Additive] {S : ShortComplex A} (hS : S.ShortExact)
    (h₁ : RightDerived.ComputesAt F.toBoundedBelowDerived
      (HomotopyCategory.Plus.quasiIso A) ((HomotopyCategory.Plus.singleFunctor A 0).obj S.X₁))
    (h₂ : RightDerived.ComputesAt F.toBoundedBelowDerived
      (HomotopyCategory.Plus.quasiIso A) ((HomotopyCategory.Plus.singleFunctor A 0).obj S.X₂))
    (h₃ : RightDerived.ComputesAt F.toBoundedBelowDerived
      (HomotopyCategory.Plus.quasiIso A) ((HomotopyCategory.Plus.singleFunctor A 0).obj S.X₃)) :
    ∃ δ : (DerivedCategory.singleFunctor B 0).obj (F.obj S.X₃) ⟶
        ((DerivedCategory.singleFunctor B 0).obj (F.obj S.X₁))⟦(1 : ℤ)⟧,
      Triangle.mk ((DerivedCategory.singleFunctor B 0).map (F.map S.f))
        ((DerivedCategory.singleFunctor B 0).map (F.map S.g)) δ ∈ distTriang _ := by
  let q := HomotopyCategory.quotient A (up ℤ)
  let I := HomotopyCategory.Plus.ι A
  let X := (HomotopyCategory.Plus.singleFunctor A 0).obj S.X₁
  let Y := (HomotopyCategory.Plus.singleFunctor A 0).obj S.X₂
  let Z := (HomotopyCategory.Plus.singleFunctor A 0).obj S.X₃
  let S' := S.map (CochainComplex.singleFunctor A 0)
  have hS' : S'.ShortExact := by
    change (S.map (HomologicalComplex.single A (up ℤ) 0)).ShortExact
    exact hS.map_of_exact (HomologicalComplex.single A (up ℤ) 0)
  let T' := CochainComplex.mappingCone.triangleh S'.f
  have hT' : T' ∈ distTriang _ :=
    HomotopyCategory.mappingCone_triangleh_distinguished S'.f
  have hC : HomotopyCategory.plus A T'.obj₃ := by
    change HomotopyCategory.plus A (q.obj (CochainComplex.mappingCone S'.f))
    rw [HomotopyCategory.plus_quotient_obj_iff]
    letI : S'.X₁.IsStrictlyGE 0 := by
      change ((CochainComplex.singleFunctor A 0).obj S.X₁).IsStrictlyGE 0
      infer_instance
    letI : S'.X₂.IsStrictlyGE 0 := by
      change ((CochainComplex.singleFunctor A 0).obj S.X₂).IsStrictlyGE 0
      infer_instance
    exact ⟨-1, CochainComplex.isStrictlyGE_mappingCone S'.f 0 0 (-1) (by decide) (by decide)⟩
  let C : HomotopyCategory.Plus A := ⟨T'.obj₃, hC⟩
  let T : Triangle (HomotopyCategory.Plus A) :=
    Triangle.mk ((HomotopyCategory.Plus.singleFunctor A 0).map S.f)
      (ObjectProperty.homMk T'.mor₂ : Y ⟶ C)
      (ObjectProperty.homMk (T'.mor₃ ≫ (I.commShiftIso (1 : ℤ)).inv.app X))
  have hT : T ∈ distTriang _ := by
    change I.mapTriangle.obj T ∈ distTriang _
    apply isomorphic_distinguished _ hT' _
      (Triangle.isoMk (I.mapTriangle.obj T) T' (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    · change q.map S'.f ≫ 𝟙 _ = 𝟙 _ ≫ q.map S'.f
      simp only [Category.comp_id, Category.id_comp]
    · change T'.mor₂ ≫ 𝟙 _ = 𝟙 _ ≫ T'.mor₂
      simp only [Category.comp_id, Category.id_comp]
    · change ((T'.mor₃ ≫ (I.commShiftIso (1 : ℤ)).inv.app X) ≫
        (I.commShiftIso (1 : ℤ)).hom.app X) ≫
          (shiftFunctor (HomotopyCategory A (up ℤ)) (1 : ℤ)).map (𝟙 X.obj) =
            𝟙 _ ≫ T'.mor₃
      calc
        _ = (T'.mor₃ ≫ (I.commShiftIso (1 : ℤ)).inv.app X) ≫
            (I.commShiftIso (1 : ℤ)).hom.app X :=
          (congrArg (fun f => ((T'.mor₃ ≫ (I.commShiftIso (1 : ℤ)).inv.app X) ≫
              (I.commShiftIso (1 : ℤ)).hom.app X) ≫ f)
            ((shiftFunctor (HomotopyCategory A (up ℤ)) (1 : ℤ)).map_id X.obj)).trans
              (Category.comp_id _)
        _ = T'.mor₃ :=
          (Category.assoc _ _ _).trans
            ((congrArg (fun f => T'.mor₃ ≫ f)
              ((I.commShiftIso (1 : ℤ)).inv_hom_id_app X)).trans (Category.comp_id _))
        _ = _ := (Category.id_comp _).symm
  have hComputeC : RightDerived.ComputesAt F.toBoundedBelowDerived
      (HomotopyCategory.Plus.quasiIso A) C :=
    RightDerived.ComputesAt.obj₃_of_triangle T hT h₁ h₂
  let c : C ⟶ Z := ObjectProperty.homMk
    (q.map (CochainComplex.mappingCone.descShortComplex S'))
  have hc : HomotopyCategory.Plus.quasiIso A c := by
    change HomotopyCategory.quasiIso A (up ℤ)
      (q.map (CochainComplex.mappingCone.descShortComplex S'))
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2
      (CochainComplex.mappingCone.quasiIso_descShortComplex hS')
  let G := F.toBoundedBelowDerived ⋙ (DerivedCategory.Plus.ι :
    DerivedCategory.Plus B ⥤ DerivedCategory B)
  letI : IsIso (F.toBoundedBelowDerived.map c) :=
    RightDerived.ComputesAt.map_isIso_of_mem_local _ _ c hc hComputeC h₃
  letI : IsIso (G.map c) := by
    change IsIso ((DerivedCategory.Plus.ι : DerivedCategory.Plus B ⥤ DerivedCategory B).map
      (F.toBoundedBelowDerived.map c))
    infer_instance
  let e := toBoundedBelowDerived.singleIso F 0
  let e₃ : G.obj C ≅ (DerivedCategory.singleFunctor B 0).obj (F.obj S.X₃) :=
    asIso (G.map c) ≪≫ e.app S.X₃
  let δ := e₃.inv ≫ (G.mapTriangle.obj T).mor₃ ≫
    (shiftFunctor (DerivedCategory B) (1 : ℤ)).map (e.app S.X₁).hom
  refine ⟨δ, isomorphic_distinguished _ (G.map_distinguished T hT) _ ?_⟩
  refine (Triangle.isoMk _ _ (e.app S.X₁) (e.app S.X₂) e₃ ?_ ?_ ?_).symm
  · exact e.hom.naturality S.f
  · change G.map T.mor₂ ≫ (G.map c ≫ (e.app S.X₃).hom) =
      (e.app S.X₂).hom ≫ (DerivedCategory.singleFunctor B 0).map (F.map S.g)
    rw [← Category.assoc, ← G.map_comp]
    have hinr : T.mor₂ ≫ c = (HomotopyCategory.Plus.singleFunctor A 0).map S.g := by
      apply ObjectProperty.hom_ext
      change q.map (CochainComplex.mappingCone.inr S'.f) ≫
        q.map (CochainComplex.mappingCone.descShortComplex S') = q.map S'.g
      rw [← q.map_comp, CochainComplex.mappingCone.inr_descShortComplex]
    rw [hinr]
    exact e.hom.naturality S.g
  · change (G.mapTriangle.obj T).mor₃ ≫
        (shiftFunctor (DerivedCategory B) (1 : ℤ)).map (e.app S.X₁).hom =
      e₃.hom ≫ (e₃.inv ≫ (G.mapTriangle.obj T).mor₃ ≫
        (shiftFunctor (DerivedCategory B) (1 : ℤ)).map (e.app S.X₁).hom)
    exact (e₃.hom_inv_id_assoc _).symm

/-- A distinguished triangle of degree-zero objects yields a short exact sequence. -/
theorem RightDerived.ComputesAt.shortExact_of_single_triangle
    (S : ShortComplex B)
    (δ : (DerivedCategory.singleFunctor B 0).obj S.X₃ ⟶
      ((DerivedCategory.singleFunctor B 0).obj S.X₁)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk ((DerivedCategory.singleFunctor B 0).map S.f)
      ((DerivedCategory.singleFunctor B 0).map S.g) δ ∈ distTriang _) :
    S.ShortExact := by
  let T := Triangle.mk ((DerivedCategory.singleFunctor B 0).map S.f)
    ((DerivedCategory.singleFunctor B 0).map S.g) δ
  have hm : Mono ((DerivedCategory.homologyFunctor B 0).map T.mor₁) := by
    apply (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (-1) 0).2
    exact ((DerivedCategory.isGE_iff _ 0).1 (show ((DerivedCategory.singleFunctor B 0).obj S.X₃).IsGE 0 from
        inferInstance)
      (-1) (by decide)).eq_zero_of_src _
  have he : Epi ((DerivedCategory.homologyFunctor B 0).map T.mor₂) := by
    apply (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT 0 1).2
    exact ((DerivedCategory.isLE_iff _ 0).1 (show ((DerivedCategory.singleFunctor B 0).obj S.X₁).IsLE 0 from
        inferInstance)
      1 (by decide)).eq_zero_of_tgt _
  have hS : ((S.map (DerivedCategory.singleFunctor B 0)).map
      (DerivedCategory.homologyFunctor B 0)).ShortExact :=
    { exact := DerivedCategory.HomologySequence.exact₂ T hT 0
      mono_f := hm
      epi_g := he }
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.mapNatIso S (DerivedCategory.singleFunctorCompHomologyFunctorIso B 0))
    hS

end CategoryTheory.Functor
