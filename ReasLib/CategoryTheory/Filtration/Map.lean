module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Filtration.Finite
public import ReasLib.CategoryTheory.Filtration.Category
public import ReasLib.CategoryTheory.Filtration.Functors

@[expose] public section

/-!
# Functoriality of Filtered Objects

This module constructs the filtration obtained by mapping every filtration subobject through a
functor which preserves monomorphisms.  Finiteness needs only preservation of zero morphisms, so
it is deliberately separate from left exactness.  The core APIs are
`IndexedFiltration.map`, `DecreasingFilteredObject.mapFunctor`, and
`DecreasingFilteredObject.Finite.mapFunctor`.
-/

universe v₁ v₂ u₁ u₂ w

namespace CategoryTheory

open Limits

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

namespace IndexedFiltration

section Map

variable (F : C ⥤ D) [F.PreservesMonomorphisms]
variable {I : Type w} [Preorder I]

/-- Stacks 015S: mapping each filtration subobject through a mono-preserving functor preserves
the indexed-filtration order. -/
@[stacks 015S]
theorem map_monotone {A : C} (filtration : IndexedFiltration I A) :
    Monotone (fun i : Iᵒᵈ ↦ Subobject.mk (F.map (filtration i).arrow)) := by
  intro i j hij
  exact Subobject.mk_le_mk_of_comm
    (F.map (Subobject.ofLE _ _ (filtration.monotone hij)))
    (by rw [← F.map_comp, Subobject.ofLE_arrow])

/-- Stacks 015S: the indexed filtration on `F.obj A` obtained by applying `F` to every filtration
subobject of `A`. -/
@[stacks 015S]
noncomputable def map {A : C} (filtration : IndexedFiltration I A) :
    IndexedFiltration I (F.obj A) where
  toFun := fun i ↦ Subobject.mk (F.map (filtration i).arrow)
  monotone' := map_monotone F filtration

/-- The `i`-th stage of a mapped filtration is the image of the original `i`-th stage under
the ambient functor. -/
@[simp]
theorem map_stage {A : C} (filtration : IndexedFiltration I A) (i : I) :
    (map F filtration).stage i = Subobject.mk (F.map (filtration.stage i).arrow) := rfl

end Map

section Top

variable (F : C ⥤ D) [F.PreservesMonomorphisms]
variable {I : Type w} [Preorder I]

/-- A top filtration stage remains top after applying a mono-preserving functor. -/
theorem map_eq_top {A : C} (filtration : IndexedFiltration I A) {i : I}
    (h : filtration.stage i = ⊤) :
    (map F filtration).stage i = ⊤ := sorry

end Top

section Bottom

variable (F : C ⥤ D) [F.PreservesMonomorphisms]
  [HasZeroMorphisms C] [HasZeroMorphisms D]
  [HasZeroObject C] [HasZeroObject D] [F.PreservesZeroMorphisms]
variable {I : Type w} [Preorder I]

/-- A bottom filtration stage remains bottom after applying a zero-preserving functor. -/
theorem map_eq_bot {A : C} (filtration : IndexedFiltration I A) {i : I}
    (h : filtration.stage i = ⊥) :
    (map F filtration).stage i = ⊥ := sorry

end Bottom

end IndexedFiltration

namespace DecreasingFilteredObject

section Map

variable (F : C ⥤ D) [F.PreservesMonomorphisms]

/-- Stacks 015S: applying a mono-preserving functor to the underlying object and every
filtration subobject. -/
@[stacks 015S]
noncomputable def map (A : DecreasingFilteredObject C) : DecreasingFilteredObject D where
  obj := F.obj A.obj
  filtration := IndexedFiltration.map F A.filtration

namespace Hom

/-- Stacks 015S: a filtration-preserving morphism remains filtration-preserving after applying a
mono-preserving functor. -/
@[stacks 015S]
theorem map_preserves {A B : DecreasingFilteredObject C} (f : A ⟶ B) (p : ℤ) :
    ((DecreasingFilteredObject.map F B).filtration p).Factors
      (((DecreasingFilteredObject.map F A).filtration p).arrow ≫ F.map f.hom) := by
  change (Subobject.mk (F.map (B.filtration.stage p).arrow)).Factors
    ((Subobject.mk (F.map (A.filtration.stage p).arrow)).arrow ≫ F.map f.hom)
  rw [Subobject.mk_factors_iff]
  refine ⟨(Subobject.underlyingIso (F.map (A.filtration.stage p).arrow)).hom ≫
    F.map (f.stageMap p), ?_⟩
  change ((Subobject.underlyingIso (F.map (A.filtration.stage p).arrow)).hom ≫
    F.map (f.stageMap p)) ≫ F.map (B.filtration.stage p).arrow =
      (Subobject.mk (F.map (A.filtration.stage p).arrow)).arrow ≫ F.map f.hom
  rw [Category.assoc, ← F.map_comp, Hom.stageMap_arrow, F.map_comp,
    ← Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]

/-- Stacks 015S: the morphism of mapped filtered objects induced by a filtration-preserving
morphism. -/
@[stacks 015S]
noncomputable def map {A B : DecreasingFilteredObject C} (f : A ⟶ B) :
    DecreasingFilteredObject.map F A ⟶ DecreasingFilteredObject.map F B where
  hom := F.map f.hom
  preserves := map_preserves F f

/-- The image of an identity filtered morphism is the identity. -/
@[stacks 015S]
theorem map_id (A : DecreasingFilteredObject C) :
    map F (𝟙 A) = 𝟙 (DecreasingFilteredObject.map F A) := sorry

/-- Mapping filtered morphisms respects composition. -/
@[stacks 015S]
theorem map_comp {A B E : DecreasingFilteredObject C} (f : A ⟶ B) (g : B ⟶ E) :
    map F (f ≫ g) = map F f ≫ map F g := sorry

end Hom

/-- Stacks 015S: the functor induced on filtered objects by a mono-preserving functor. -/
@[stacks 015S]
noncomputable def mapFunctor : DecreasingFilteredObject C ⥤ DecreasingFilteredObject D where
  obj A := DecreasingFilteredObject.map F A
  map f := Hom.map F f
  map_id A := Hom.map_id F A
  map_comp f g := Hom.map_comp F f g

end Map

section ViewComparisons

variable (F : C ⥤ D) [F.PreservesMonomorphisms]

/-- The actual stage of the mapped filtration is canonically the image of the original stage.
This uses the representative isomorphism of `Subobject.mk`, without an exactness assumption. -/
noncomputable def mapStageIso (X : DecreasingFilteredObject C) (p : ℤ) :
    (map F X).stage p ≅ F.obj (X.stage p) :=
  Subobject.underlyingIso (F.map (X.filtration.stage p).arrow)

/-- The stage identification is compatible with the ambient inclusions. -/
@[reassoc (attr := simp)]
theorem mapStageIso_hom_arrow (X : DecreasingFilteredObject C) (p : ℤ) :
    (mapStageIso F X p).hom ≫ F.map (X.filtration.stage p).arrow =
      ((map F X).filtration.stage p).arrow :=
  Subobject.underlyingIso_hom_comp_eq_mk _

/-- Naturality of the representative identification on mapped stages. -/
@[reassoc]
theorem mapStageIso_naturality {X Y : DecreasingFilteredObject C} (f : X ⟶ Y) (p : ℤ) :
    (Hom.map F f).stageMap p ≫ (mapStageIso F Y p).hom =
      (mapStageIso F X p).hom ≫ F.map (f.stageMap p) := by
  apply (cancel_mono (F.map (Y.filtration.stage p).arrow)).1
  simp only [Category.assoc, mapStageIso_hom_arrow, Hom.stageMap_arrow,
    ← F.map_comp]
  erw [Hom.stageMap_arrow]
  simp only [F.map_comp, ← Category.assoc, mapStageIso_hom_arrow]
  rfl

/-- Mapping a filtration commutes with stage evaluation, by the actual subobject identification.
-/
noncomputable def mapStageNatTrans (p : ℤ) :
    mapFunctor F ⋙ Stage.functor p ⟶ Stage.functor p ⋙ F where
  app X := (mapStageIso F X p).hom
  naturality _ _ f := mapStageIso_naturality F f p

variable [HasZeroMorphisms C] [HasZeroMorphisms D]
  [HasCokernels C] [HasCokernels D] [F.PreservesZeroMorphisms]

/-- The mapped successor inclusion corresponds to the image of the original inclusion. -/
@[reassoc]
theorem mapStageIso_succInclusion (X : DecreasingFilteredObject C) (p : ℤ) :
    (map F X).succInclusion p ≫ (mapStageIso F X p).hom =
      (mapStageIso F X (p + 1)).hom ≫ F.map (X.succInclusion p) := by
  apply (cancel_mono (F.map (X.filtration.stage p).arrow)).1
  simp only [Category.assoc, mapStageIso_hom_arrow, ← F.map_comp]
  change (map F X).filtration.succInclusion p ≫
      ((map F X).filtration.stage p).arrow = _
  rw [DecreasingFiltration.succInclusion_arrow]
  erw [DecreasingFiltration.succInclusion_arrow]
  rw [mapStageIso_hom_arrow]

/-- The stage projection into the mapped graded piece kills the next mapped stage. -/
theorem mapGradedPiece_zero (X : DecreasingFilteredObject C) (p : ℤ) :
    (map F X).succInclusion p ≫ (mapStageIso F X p).hom ≫
      F.map (Limits.cokernel.π (X.succInclusion p)) = 0 := by
  rw [← Category.assoc, mapStageIso_succInclusion, Category.assoc,
    ← F.map_comp, Limits.cokernel.condition, F.map_zero, Limits.comp_zero]

/-- The canonical cokernel comparison. It is defined for every zero-preserving functor;
invertibility is a separate issue (for example, it holds for split successor inclusions). -/
noncomputable def mapGradedPiece (X : DecreasingFilteredObject C) (p : ℤ) :
    (map F X).gradedPiece p ⟶ F.obj (X.gradedPiece p) :=
  Limits.cokernel.desc ((map F X).succInclusion p)
    ((mapStageIso F X p).hom ≫ F.map (Limits.cokernel.π (X.succInclusion p)))
    (mapGradedPiece_zero F X p)

/-- The cokernel comparison has the prescribed stage projection. -/
@[reassoc (attr := simp)]
theorem mapGradedPiece_π (X : DecreasingFilteredObject C) (p : ℤ) :
    Limits.cokernel.π ((map F X).succInclusion p) ≫ mapGradedPiece F X p =
      (mapStageIso F X p).hom ≫ F.map (Limits.cokernel.π (X.succInclusion p)) :=
  Limits.cokernel.π_desc _ _ _

/-- Naturality of the actual cokernel comparison. -/
@[reassoc]
theorem mapGradedPiece_naturality {X Y : DecreasingFilteredObject C} (f : X ⟶ Y) (p : ℤ) :
    (Hom.map F f).gradedPieceMap p ≫ mapGradedPiece F Y p =
      mapGradedPiece F X p ≫ F.map (f.gradedPieceMap p) := by
  apply (cancel_epi (Limits.cokernel.π ((map F X).succInclusion p))).1
  simp only [← Category.assoc, Hom.gradedPieceMap, Limits.cokernel.map, Limits.cokernel.π_desc,
    Category.assoc, mapGradedPiece_π, mapGradedPiece_π_assoc,
    mapStageIso_naturality_assoc, ← F.map_comp]
  erw [Limits.cokernel.π_desc_assoc]
  rw [Category.assoc, mapGradedPiece_π, mapStageIso_naturality_assoc, ← F.map_comp]

/-- Mapping a filtration and taking its graded piece are related by the canonical cokernel map.
-/
noncomputable def mapGradedPieceNatTrans (p : ℤ) :
    mapFunctor F ⋙ associatedGradedFunctor ⋙ GradedObject.eval p ⟶
      associatedGradedFunctor ⋙ GradedObject.eval p ⋙ F where
  app X := mapGradedPiece F X p
  naturality _ _ f := mapGradedPiece_naturality F f p

end ViewComparisons

section InjectiveStage

variable (F : C ⥤ D) [Abelian C] [Abelian D] [F.Additive] [F.PreservesMonomorphisms]

set_option backward.isDefEq.respectTransparency false in
/-- On a filtration with injective successor stage, additive evaluation preserves the actual
cokernel. The proof uses the retraction supplied by injectivity, then maps the split sequence. -/
noncomputable def mapGradedPieceIsCokernel (X : DecreasingFilteredObject C) (p : ℤ)
    [Injective (X.stage (p + 1))] :
    IsColimit (CokernelCofork.ofπ
      ((mapStageIso F X p).hom ≫ F.map (cokernel.π (X.succInclusion p)))
      (mapGradedPiece_zero F X p)) := by
  let a := X.succInclusion p
  let r := Injective.factorThru (𝟙 (X.stage (p + 1))) a
  have har : a ≫ r = 𝟙 _ := Injective.comp_factorThru _ _
  let t := cokernel.desc a (𝟙 _ - r ≫ a) (by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, har, Category.id_comp,
      sub_self])
  have hπt : cokernel.π a ≫ t = 𝟙 _ - r ≫ a := cokernel.π_desc _ _ _
  let s : (ShortComplex.mk a (cokernel.π a) (cokernel.condition a)).Splitting :=
    { r := r
      s := t
      f_r := har
      s_g := by
        apply (cancel_epi (cokernel.π a)).1
        rw [← Category.assoc, hπt, Preadditive.sub_comp, Category.id_comp,
          Category.assoc, cokernel.condition, comp_zero, sub_zero, Category.comp_id]
      id := by
        change r ≫ a + cokernel.π a ≫ t = 𝟙 _
        rw [hπt, add_sub_cancel] }
  refine CokernelCofork.isColimitOfIsColimitOfIff (s.map F).gIsCokernel
    ((map F X).succInclusion p) (mapStageIso F X p) ?_
  intro W φ
  change F.map a ≫ φ = 0 ↔ (map F X).succInclusion p ≫ (mapStageIso F X p).hom ≫ φ = 0
  rw [← Category.assoc, mapStageIso_succInclusion, Category.assoc]
  constructor
  · intro h
    rw [h, comp_zero]
  · intro h
    exact (cancel_epi (mapStageIso F X (p + 1)).hom).1 (by simpa using h)

/-- The canonical graded evaluation isomorphism for an injective successor stage.
It is the unique identification of two actual cokernels, with no existence-based selection. -/
noncomputable def mapGradedPieceIso (X : DecreasingFilteredObject C) (p : ℤ)
    [Injective (X.stage (p + 1))] :
    (map F X).gradedPiece p ≅ F.obj (X.gradedPiece p) :=
  (cokernelIsCokernel ((map F X).succInclusion p)).coconePointUniqueUpToIso
    (mapGradedPieceIsCokernel F X p)

/-- The isomorphism uses the previously defined canonical cokernel comparison as its map. -/
@[simp]
theorem mapGradedPieceIso_hom (X : DecreasingFilteredObject C) (p : ℤ)
    [Injective (X.stage (p + 1))] :
    (mapGradedPieceIso F X p).hom = mapGradedPiece F X p := by
  apply (cancel_epi (cokernel.π ((map F X).succInclusion p))).1
  rw [mapGradedPiece_π]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel ((map F X).succInclusion p))
    (mapGradedPieceIsCokernel F X p) WalkingParallelPair.one

end InjectiveStage

section ZeroMorphisms

variable (F : C ⥤ D) [F.PreservesMonomorphisms]
  [HasZeroMorphisms C] [HasZeroMorphisms D]

/-- The functor on filtered objects induced by a zero-preserving mono-preserving
functor preserves zero morphisms. -/
instance mapFunctor_preservesZeroMorphisms [F.PreservesZeroMorphisms] :
    (mapFunctor F).PreservesZeroMorphisms := sorry

end ZeroMorphisms

section Finite

variable (F : C ⥤ D) [F.PreservesMonomorphisms]
  [HasZeroMorphisms C] [HasZeroMorphisms D]
  [HasZeroObject C] [HasZeroObject D] [F.PreservesZeroMorphisms]

namespace Finite

/-- Stacks 015S: a mono- and zero-preserving functor sends finite filtered objects to finite
filtered objects. -/
@[stacks 015S]
theorem map_isFinite {A : DecreasingFilteredObject C} (hA : A.IsFinite) :
    (DecreasingFilteredObject.map F A).IsFinite := sorry

/-- Stacks 015S: the functor induced by `F` on the full subcategories of finite filtered
objects. -/
@[stacks 015S]
noncomputable def mapFunctor :
    DecreasingFilteredObject.Finite.category C ⥤ DecreasingFilteredObject.Finite.category D :=
  ObjectProperty.lift (DecreasingFilteredObject.IsFinite : ObjectProperty (DecreasingFilteredObject D))
    (ObjectProperty.ι (DecreasingFilteredObject.IsFinite : ObjectProperty (DecreasingFilteredObject C)) ⋙
      DecreasingFilteredObject.mapFunctor F)
    (fun A ↦ map_isFinite F A.property)

/-- Objectwise computation for the functor induced on finite filtered objects. -/
@[simp]
theorem mapFunctor_obj (A : DecreasingFilteredObject.Finite.category C) :
    ((mapFunctor F).obj A).obj = DecreasingFilteredObject.map F A.obj := sorry

/-- Morphismwise computation for the functor induced on finite filtered objects. -/
@[simp]
theorem mapFunctor_map {A B : DecreasingFilteredObject.Finite.category C} (f : A ⟶ B) :
    ((mapFunctor F).map f).hom = Hom.map F f.hom := sorry

end Finite
end Finite

end DecreasingFilteredObject
end CategoryTheory
