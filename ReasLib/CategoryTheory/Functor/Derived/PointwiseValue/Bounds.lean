module

public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Homology
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Model.Left
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Triangulated
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cohomological Bounds for Pointwise Derived Values

These statements retain source-definedness of the localization-indexed presentations. The
objectwise bounds apply before a total derived functor has been assembled.
-/

open CategoryTheory ComplexShape

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.Value

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive]

set_option backward.isDefEq.respectTransparency false in
/-- Stacks 05TC (1): a pointwise right-derived value preserves a lower cohomological bound. -/
@[stacks 05TC]
theorem isGE
    (K : CochainComplex A ℤ) (a : ℤ) (hK : K.IsGE a)
    [Functor.RightDerived.DefinedAt (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ))
      ((HomotopyCategory.quotient A (up ℤ)).obj K)] :
    (CategoryTheory.Functor.RightDerived.Value.obj (Functor.Homotopy.toDerived F) (HomotopyCategory.quasiIso A (up ℤ))
      ((HomotopyCategory.quotient A (up ℤ)).obj K)).IsGE a := by
  classical
  letI := hK
  let G := Functor.Homotopy.toDerived F
  let S := HomotopyCategory.quasiIso A (up ℤ)
  let q := HomotopyCategory.quotient A (up ℤ)
  let M := CostructuredArrow.proj S.Q (S.Q.obj (q.obj K)) ⋙ G
  -- Advance the split stage to a denominator and then to its lower truncation.
  obtain ⟨c, j, σ, hσ⟩ :=
    (Functor.RightDerived.DefinedAt.isEssentiallyConstant
      (F := G) (S := S) (X := q.obj K))
  obtain ⟨z, hz⟩ := Localization.exists_leftFraction S.Q S j.hom
  obtain ⟨L, eL⟩ : ∃ L : CochainComplex A ℤ, q.obj L = z.Y' :=
    HomotopyCategory.quotient_obj_surjective z.Y'
  let s : q.obj K ⟶ q.obj L := z.s ≫ eqToHom eL.symm
  have hs : S s := by
    exact S.comp_mem _ _ z.hs (S.of_isIso _)
  haveI : L.IsGE a := by
    rw [CochainComplex.isGE_iff]
    intro i hi
    haveI : IsIso ((HomotopyCategory.homologyFunctor A (up ℤ) i).map s) := hs i
    have hzero : Limits.IsZero
        ((HomotopyCategory.homologyFunctor A (up ℤ) i).obj (q.obj K)) :=
      (K.isZero_of_isGE a i hi).of_iso
        ((HomotopyCategory.homologyFunctorFactors A (up ℤ) i).app K)
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      ((hzero.of_iso (asIso
        ((HomotopyCategory.homologyFunctor A (up ℤ) i).map s)).symm).of_iso
          ((HomotopyCategory.homologyFunctorFactors A (up ℤ) i).app L).symm)
  let p := q.map (L.πTruncGE a)
  have hp : S p := by
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2
      (show QuasiIso (L.πTruncGE a) from inferInstance)
  let j₁ : CostructuredArrow S.Q (S.Q.obj (q.obj K)) :=
    CostructuredArrow.mk ((Localization.isoOfHom S.Q S z.s z.hs).inv)
  let u₁ : j ⟶ j₁ := CostructuredArrow.homMk z.f hz.symm
  let r : z.Y' ⟶ q.obj (L.truncGE a) := eqToHom eL.symm ≫ p
  have hr : S r := S.comp_mem _ _ (S.of_isIso _) hp
  let j₂ : CostructuredArrow S.Q (S.Q.obj (q.obj K)) :=
    CostructuredArrow.mk ((Localization.isoOfHom S.Q S r hr).inv ≫ j₁.hom)
  let u₂ : j₁ ⟶ j₂ := CostructuredArrow.homMk r (by
    dsimp [j₂, j₁]
    rw [← Category.assoc, Localization.isoOfHom_hom_inv_id, Category.id_comp])
  have hsplit : (σ.section_ ≫ M.map (u₁ ≫ u₂)) ≫ c.ι.app j₂ = 𝟙 c.pt := by
    rw [Category.assoc, c.w, σ.id]
    rfl
  have hbound : (G.obj (q.obj (L.truncGE a))).IsGE a := by
    change (DerivedCategory.Qh.obj
      ((F.mapHomotopyCategory (up ℤ)).obj (q.obj (L.truncGE a)))).IsGE a
    have h := (F.mapHomotopyCategoryFactors (up ℤ)).app (L.truncGE a)
    have e := (DerivedCategory.Qh.mapIso h) ≪≫
      (DerivedCategory.quotientCompQhIso B).app
        ((F.mapHomologicalComplex (up ℤ)).obj (L.truncGE a))
    haveI : (DerivedCategory.Q.obj
        ((F.mapHomologicalComplex (up ℤ)).obj (L.truncGE a))).IsGE a := inferInstance
    exact DerivedCategory.TStructure.t.isGE_of_iso e.symm a
  have hc : c.pt.IsGE a := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    have hzero := (DerivedCategory.isGE_iff _ a).1 hbound i hi
    apply (Limits.IsZero.iff_id_eq_zero _).mpr
    have hid := congrArg (fun f : c.pt ⟶ c.pt =>
      (DerivedCategory.homologyFunctor B i).map f) hsplit
    rw [Functor.map_comp, Functor.map_id] at hid
    rw [← hid, hzero.eq_of_tgt
      ((DerivedCategory.homologyFunctor B i).map (σ.section_ ≫ M.map (u₁ ≫ u₂))) 0,
      Limits.zero_comp]
  let e := (show Limits.IsColimit c from
    Limits.Cocone.IsEssentiallyConstant.isColimit ⟨j, σ, hσ⟩).coconePointUniqueUpToIso
      (Limits.colimit.isColimit M)
  letI := hc
  exact DerivedCategory.TStructure.t.isGE_of_iso e a

namespace TruncLE

/-- Stacks 05TC (2): upper truncation induces an isomorphism on pointwise right-derived
cohomology in every retained degree. -/
@[stacks 05TC]
theorem homologyMap_isIso
    (K : CochainComplex A ℤ) (a i : ℤ) (hi : i ≤ a)
    [Functor.RightDerived.DefinedAt (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ))
      ((HomotopyCategory.quotient A (up ℤ)).obj K)]
    [Functor.RightDerived.DefinedAt (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ))
      ((HomotopyCategory.quotient A (up ℤ)).obj (K.truncLE a))] :
    IsIso
      ((DerivedCategory.homologyFunctor B i).map
        (CategoryTheory.Functor.RightDerived.Value.map (Functor.Homotopy.toDerived F) (HomotopyCategory.quasiIso A (up ℤ))
          ((HomotopyCategory.quotient A (up ℤ)).map (K.ιTruncLE a)))) := sorry

end TruncLE

end CategoryTheory.Functor.RightDerived.Value

namespace CategoryTheory.Functor.LeftDerived.Value

open CategoryTheory.Limits

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive]

set_option backward.isDefEq.respectTransparency false in
/-- A source-defined pointwise left-derived value preserves an upper cohomological bound.
The proof refines the split stage through a denominator and a strict upper truncation. -/
@[stacks 07K8]
theorem isLE
    (K : CochainComplex A ℤ) (a : ℤ) (hK : K.IsLE a)
    [Functor.LeftDerived.DefinedAt (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ))
      ((HomotopyCategory.quotient A (up ℤ)).obj K)] :
    (CategoryTheory.Functor.LeftDerived.Value.obj (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ))
      ((HomotopyCategory.quotient A (up ℤ)).obj K)).IsLE a := by
  classical
  letI := hK
  let G := Functor.Homotopy.toDerived F
  let S := HomotopyCategory.quasiIso A (up ℤ)
  let q := HomotopyCategory.quotient A (up ℤ)
  let M := StructuredArrow.proj (S.Q.obj (q.obj K)) S.Q ⋙ G
  obtain ⟨c, j, σ, hσ⟩ :=
    (Functor.LeftDerived.DefinedAt.isEssentiallyConstant
      (F := G) (S := S) (X := q.obj K))
  obtain ⟨z, hz⟩ := Localization.exists_rightFraction S.Q S j.hom
  obtain ⟨L, eL⟩ : ∃ L : CochainComplex A ℤ, q.obj L = z.X' :=
    HomotopyCategory.quotient_obj_surjective z.X'
  let s : q.obj L ⟶ q.obj K := eqToHom eL ≫ z.s
  have hs : S s := S.comp_mem _ _ (S.of_isIso _) z.hs
  haveI : L.IsLE a := by
    rw [CochainComplex.isLE_iff]
    intro i hi
    haveI : IsIso ((HomotopyCategory.homologyFunctor A (up ℤ) i).map s) := hs i
    have hzero : IsZero
        ((HomotopyCategory.homologyFunctor A (up ℤ) i).obj (q.obj K)) :=
      (K.isZero_of_isLE a i hi).of_iso
        ((HomotopyCategory.homologyFunctorFactors A (up ℤ) i).app K)
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      ((hzero.of_iso (asIso
        ((HomotopyCategory.homologyFunctor A (up ℤ) i).map s))).of_iso
          ((HomotopyCategory.homologyFunctorFactors A (up ℤ) i).app L).symm)
  let p := q.map (L.ιTruncLE a)
  have hp : S p := by
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2
      (show QuasiIso (L.ιTruncLE a) from inferInstance)
  let j₁ : StructuredArrow (S.Q.obj (q.obj K)) S.Q :=
    StructuredArrow.mk ((Localization.isoOfHom S.Q S z.s z.hs).inv)
  let u₁ : j₁ ⟶ j := StructuredArrow.homMk z.f hz.symm
  let r : q.obj (L.truncLE a) ⟶ z.X' := p ≫ eqToHom eL
  have hr : S r := S.comp_mem _ _ hp (S.of_isIso _)
  let j₂ : StructuredArrow (S.Q.obj (q.obj K)) S.Q :=
    StructuredArrow.mk (j₁.hom ≫ (Localization.isoOfHom S.Q S r hr).inv)
  let u₂ : j₂ ⟶ j₁ := StructuredArrow.homMk r (by
    dsimp [j₂, j₁]
    rw [Category.assoc, Localization.isoOfHom_inv_hom_id, Category.comp_id])
  have hsplit : c.π.app j₂ ≫ (M.map (u₂ ≫ u₁) ≫ σ.retraction) = 𝟙 c.pt := by
    rw [← Category.assoc, c.w, σ.id]
    rfl
  have hbound : (G.obj (q.obj (L.truncLE a))).IsLE a := by
    change (DerivedCategory.Qh.obj
      ((F.mapHomotopyCategory (up ℤ)).obj (q.obj (L.truncLE a)))).IsLE a
    have h := (F.mapHomotopyCategoryFactors (up ℤ)).app (L.truncLE a)
    have e := (DerivedCategory.Qh.mapIso h) ≪≫
      (DerivedCategory.quotientCompQhIso B).app
        ((F.mapHomologicalComplex (up ℤ)).obj (L.truncLE a))
    haveI : (DerivedCategory.Q.obj
        ((F.mapHomologicalComplex (up ℤ)).obj (L.truncLE a))).IsLE a := inferInstance
    exact DerivedCategory.TStructure.t.isLE_of_iso e.symm a
  have hc : c.pt.IsLE a := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    have hzero := (DerivedCategory.isLE_iff _ a).1 hbound i hi
    apply (IsZero.iff_id_eq_zero _).mpr
    have hid := congrArg (fun f : c.pt ⟶ c.pt =>
      (DerivedCategory.homologyFunctor B i).map f) hsplit
    rw [Functor.map_comp, Functor.map_id] at hid
    rw [← hid, hzero.eq_of_tgt
      ((DerivedCategory.homologyFunctor B i).map (c.π.app j₂)) 0, zero_comp]
  let e := (show IsLimit c from
    Cone.IsEssentiallyConstant.isLimit ⟨j, σ, hσ⟩).conePointUniqueUpToIso
      (limit.isLimit M)
  letI := hc
  exact DerivedCategory.TStructure.t.isLE_of_iso e a

set_option backward.isDefEq.respectTransparency false in
/-- Transport the pointwise upper bound to a supplied model through localization uniqueness
and the pointwise limit comparison. The source-definedness hypothesis is essential. -/
@[stacks 07K8]
theorem isLE_of_model
    [HasDerivedCategory.{w} A]
    (LF : DerivedCategory A ⥤ DerivedCategory B)
    (ε : (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A) ⋙ LF ⟶
      Functor.Homotopy.toDerived F)
    [LF.IsLeftDerivedFunctor ε (HomotopyCategory.quasiIso A (up ℤ))]
    [Functor.LeftDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ))]
    (K : CochainComplex A ℤ) (a : ℤ) (hK : K.IsLE a) :
    (LF.obj (DerivedCategory.Q.obj K)).IsLE a := by
  let S := HomotopyCategory.quasiIso A (up ℤ)
  let L : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A := DerivedCategory.Qh
  let e := Localization.compUniqFunctor S.Q L S
  let G := (Localization.uniq S.Q L S).functor
  let β : S.Q ⋙ (G ⋙ LF) ⟶ Functor.Homotopy.toDerived F :=
    (Functor.associator S.Q G LF).inv ≫ Functor.whiskerRight e.hom LF ≫ ε
  letI : LF.IsRightKanExtension ε :=
    Functor.IsLeftDerivedFunctor.isRightKanExtension LF ε S
  letI : (G ⋙ LF).IsRightKanExtension β :=
    (Functor.isRightKanExtension_iff_postcomp₁ G e ε).mp inferInstance
  letI : (G ⋙ LF).IsLeftDerivedFunctor β S :=
    (Functor.isLeftDerivedFunctor_iff_isRightKanExtension (G ⋙ LF) β S).mpr inferInstance
  let qK := (HomotopyCategory.quotient A (up ℤ)).obj K
  haveI := isLE F K a hK
  let eK : LF.obj (DerivedCategory.Q.obj K) ≅
      LeftDerived.Value.obj (Functor.Homotopy.toDerived F) S qK :=
    (LF.mapIso ((DerivedCategory.quotientCompQhIso A).app K)).symm ≪≫
      (LF.mapIso (e.app qK)).symm ≪≫
        LeftDerived.Value.modelIso (Functor.Homotopy.toDerived F) S (G ⋙ LF) β qK
  exact DerivedCategory.TStructure.t.isLE_of_iso eK.symm a

namespace TruncGE

set_option backward.isDefEq.respectTransparency false in
/-- Lower truncation induces an isomorphism on source-defined left-derived values in every
retained degree. The source mapping-cone triangle keeps the specified truncation map. -/
@[stacks 07K8]
theorem homologyMap_isIso
    (K : CochainComplex A ℤ) (b i : ℤ) (hi : b ≤ i)
    [Functor.LeftDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ))] :
    IsIso ((DerivedCategory.homologyFunctor B i).map
      (LeftDerived.Value.map (Functor.Homotopy.toDerived F)
        (HomotopyCategory.quasiIso A (up ℤ))
        ((HomotopyCategory.quotient A (up ℤ)).map (K.πTruncGE b)))) := by
  let G := Functor.Homotopy.toDerived F
  let S := HomotopyCategory.quasiIso A (up ℤ)
  let q := HomotopyCategory.quotient A (up ℤ)
  let f := K.ιTruncLE (b - 1)
  let T := CochainComplex.mappingCone.triangleh f
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished f
  have hV := Functor.LeftDerived.DefinedAt.Triangle.valueDistinguished (F := G) (S := S) T hT
  haveI : (LeftDerived.Value.obj G S T.obj₁).IsLE (b - 1) :=
    isLE F (K.truncLE (b - 1)) (b - 1) inferInstance
  have h₀ := DerivedCategory.isZero_of_isLE (LeftDerived.Value.obj G S T.obj₁)
    (b - 1) i (by omega)
  have h₁ := DerivedCategory.isZero_of_isLE (LeftDerived.Value.obj G S T.obj₁)
    (b - 1) (i + 1) (by omega)
  haveI : Mono ((DerivedCategory.homologyFunctor B i).map
      (LeftDerived.Value.map G S T.mor₂)) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff
      (LeftDerived.Value.triangle G S T) hV i).2 (h₀.eq_of_src _ _)
  haveI : Epi ((DerivedCategory.homologyFunctor B i).map
      (LeftDerived.Value.map G S T.mor₂)) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff
      (LeftDerived.Value.triangle G S T) hV i (i + 1)).2 (h₁.eq_of_tgt _ _)
  haveI : IsIso ((DerivedCategory.homologyFunctor B i).map
      (LeftDerived.Value.map G S T.mor₂)) := isIso_of_mono_of_epi _
  let α : CochainComplex.mappingCone f ⟶ K.truncGE b :=
    CochainComplex.mappingCone.descShortComplex (K.shortComplexTruncLE (b - 1)) ≫
      K.shortComplexTruncLEX₃ToTruncGE (b - 1) b (by omega)
  haveI : QuasiIso (CochainComplex.mappingCone.descShortComplex
      (K.shortComplexTruncLE (b - 1))) :=
    CochainComplex.mappingCone.quasiIso_descShortComplex (K.shortComplexTruncLE_shortExact (b - 1))
  haveI : QuasiIso α := by dsimp only [α]; infer_instance
  have hα : S (q.map α) := (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2
    ((HomologicalComplex.mem_quasiIso_iff _).2 inferInstance)
  haveI : IsIso (LeftDerived.Value.map G S (q.map α)) := by
    let P := Functor.LeftDerived.DefinedAt.objects G S
    let X : P.FullSubcategory := ⟨T.obj₃, inferInstance⟩
    let Y : P.FullSubcategory := ⟨q.obj (K.truncGE b), inferInstance⟩
    exact Functor.LeftDerived.DefinedAt.functor.isInvertedBy G S
      (ObjectProperty.homMk (X := X) (Y := Y) (q.map α)) hα
  have heq : T.mor₂ ≫ q.map α = q.map (K.πTruncGE b) := by
    change q.map (CochainComplex.mappingCone.inr f) ≫ q.map α = _
    rw [← q.map_comp]
    congr 1
    dsimp only [α]
    change CochainComplex.mappingCone.inr (K.shortComplexTruncLE (b - 1)).f ≫
      (CochainComplex.mappingCone.descShortComplex (K.shortComplexTruncLE (b - 1)) ≫
        K.shortComplexTruncLEX₃ToTruncGE (b - 1) b (by omega)) = K.πTruncGE b
    rw [← Category.assoc, CochainComplex.mappingCone.inr_descShortComplex]
    exact K.g_shortComplexTruncLEX₃ToTruncGE (b - 1) b (by omega)
  haveI : IsIso ((DerivedCategory.homologyFunctor B i).map
      (LeftDerived.Value.map G S T.mor₂) ≫
        (DerivedCategory.homologyFunctor B i).map (LeftDerived.Value.map G S (q.map α))) :=
    inferInstance
  rw [← Functor.map_comp, ← LeftDerived.Value.map_comp, heq] at this
  exact this

end TruncGE

end CategoryTheory.Functor.LeftDerived.Value
