module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Pseudofunctor.Mapping
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Calculus.Composition

/-!
# Strict pseudofunctors and bicategorical equivalences

The strict specialization of the generic equivalence action. Its preservation
laws are equalities of equivalence data, unlike the mate isomorphisms needed
for arbitrary pseudofunctors.
-/

@[expose] public section

universe w v u w' v' u' w'' v'' u''

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace StrictPseudofunctor

variable {C : Type u'} [Bicategory.{w', v'} C]
variable {x y : B}

/-- A strict pseudofunctor maps a bicategorical equivalence to a bicategorical equivalence.

This specialization mirrors `StrictPseudofunctor.mapAdjunction` while retaining the full
invertible unit and counit API. -/
@[stacks 0040 "map a bicategorical equivalence through a strict pseudofunctor"]
def mapEquivalence (F : StrictPseudofunctor B C) (e : x ≌ y) :
    F.obj x ≌ F.obj y :=
  F.toPseudofunctor.mapEquivalence e

/-- The forward morphism of an equivalence mapped by a strict pseudofunctor. -/
@[simp]
theorem mapEquivalence.hom
    (F : StrictPseudofunctor B C) (e : x ≌ y) :
    (F.mapEquivalence e).hom = F.map e.hom := rfl
/- Proof strategy: unfold the strict specialization and apply
`Pseudofunctor.mapEquivalence.hom`. -/

/-- The inverse morphism of an equivalence mapped by a strict pseudofunctor. -/
@[simp]
theorem mapEquivalence.inv
    (F : StrictPseudofunctor B C) (e : x ≌ y) :
    (F.mapEquivalence e).inv = F.map e.inv := rfl
/- Proof strategy: unfold the strict specialization and apply
`Pseudofunctor.mapEquivalence.inv`. -/

/-- The unit of an equivalence mapped by a strict pseudofunctor is the generic mapped unit. -/
@[simp]
theorem mapEquivalence.unit
    (F : StrictPseudofunctor B C) (e : x ≌ y) :
    (F.mapEquivalence e).unit =
      Pseudofunctor.mapEquivalence.unitIso F.toPseudofunctor e := rfl
/- Proof strategy: unfold the strict specialization and apply
`Pseudofunctor.mapEquivalence.unit`. -/

/-- The counit of an equivalence mapped by a strict pseudofunctor is the generic mapped
counit. -/
@[simp]
theorem mapEquivalence.counit
    (F : StrictPseudofunctor B C) (e : x ≌ y) :
    (F.mapEquivalence e).counit =
      Pseudofunctor.mapEquivalence.counitIso F.toPseudofunctor e := rfl
/- Proof strategy: unfold the strict specialization and apply
`Pseudofunctor.mapEquivalence.counit`. -/

/-- Forgetting invertibility from a strict-pseudofunctor image recovers the strict mapped
adjunction. -/
@[simp]
theorem mapEquivalence.toAdjunction
    (F : StrictPseudofunctor B C) (e : x ≌ y) :
    (F.mapEquivalence e).toAdjunction =
      F.mapAdjunction e.toAdjunction := by
  apply Adjunction.ext <;>
    simp only [mapEquivalence, Pseudofunctor.mapEquivalence,
      Bicategory.Equivalence.toAdjunction, StrictPseudofunctor.mapAdjunction,
      Pseudofunctor.mapAdjunction, Pseudofunctor.mapEquivalence.unitIso,
      Pseudofunctor.mapEquivalence.counitIso, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, PrelaxFunctor.mapFunctor_map]
/- Proof strategy: unfold the strict specialization and use the generic
`Pseudofunctor.mapEquivalence.toAdjunction`. -/

/-- Passing an equivalence mapped by a strict pseudofunctor to `Bicategory.Adj` agrees with
the canonical adjunction action of its underlying pseudofunctor. -/
@[simp]
theorem mapEquivalence.toAdjHom
    (F : StrictPseudofunctor B C) (e : x ≌ y) :
    (F.mapEquivalence e).toAdjHom =
      F.toPseudofunctor.mapAdj.map e.toAdjHom := by
  change Bicategory.Adj.Hom.mk _ = Bicategory.Adj.Hom.mk _
  rw [mapEquivalence.toAdjunction]
  rfl

/-- Isomorphisms with equal endpoints are heterogeneously equal when their forward cells are. -/
private theorem iso_hext {E : Type*} [Category E] {a b a' b' : E}
    (e : a ≅ b) (e' : a' ≅ b') (ha : a = a') (hb : b = b')
    (hh : HEq e.hom e'.hom) : HEq e e' := by
  cases ha
  cases hb
  exact heq_of_eq (Iso.ext (eq_of_heq hh))

/-- A strict pseudofunctor preserves the identity bicategorical equivalence as an equality of
equivalence data. -/
@[simp]
theorem mapEquivalence.id
    (F : StrictPseudofunctor B C) (x : B) :
    F.mapEquivalence (Bicategory.Equivalence.id x) =
      Bicategory.Equivalence.id (F.obj x) := by
  dsimp only [mapEquivalence, Pseudofunctor.mapEquivalence,
    Bicategory.Equivalence.id]
  congr 1
  · exact F.map_id x
  · exact F.map_id x
  · apply iso_hext _ _ rfl (by rw [F.map_id])
    dsimp only [Pseudofunctor.mapEquivalence.unitIso, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, PrelaxFunctor.mapFunctor_map]
    simpa [F.mapId_eq_eqToIso, F.mapComp_eq_eqToIso,
      PrelaxFunctor.map₂_iso_inv, Pseudofunctor.map₂_right_unitor] using
      congr_arg_heq (fun f : F.obj x ⟶ F.obj x ↦ (ρ_ f).inv) (F.map_id x)
  · apply iso_hext _ _ (by rw [F.map_id]) rfl
    dsimp only [Pseudofunctor.mapEquivalence.counitIso, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, PrelaxFunctor.mapFunctor_map]
    simp [F.mapId_eq_eqToIso, F.mapComp_eq_eqToIso,
      Pseudofunctor.map₂_right_unitor, F.map_id]
  · exact proof_irrel_heq _ _

/-- A strict pseudofunctor commutes with reversal of bicategorical equivalences as an equality
of equivalence data. -/
@[simp]
theorem mapEquivalence.symm
    (F : StrictPseudofunctor B C) (e : x ≌ y) :
    F.mapEquivalence e.symm =
      (F.mapEquivalence e).symm := by
  dsimp only [mapEquivalence, Pseudofunctor.mapEquivalence,
    Bicategory.Equivalence.symm]
  congr 1 <;> apply Iso.ext <;>
    simp only [Pseudofunctor.mapEquivalence.unitIso,
      Pseudofunctor.mapEquivalence.counitIso, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv,
      PrelaxFunctor.mapFunctor_map, Category.assoc]

/-- A strict pseudofunctor preserves composition of bicategorical equivalences as an equality
of equivalence data. -/
@[simp]
theorem mapEquivalence.trans
    (F : StrictPseudofunctor B C) {z : B}
    (e : x ≌ y) (e' : y ≌ z) :
    F.mapEquivalence (e.trans e') =
      (F.mapEquivalence e).trans (F.mapEquivalence e') := by
  dsimp only [mapEquivalence, Pseudofunctor.mapEquivalence,
    Bicategory.Equivalence.trans]
  congr 1
  · exact F.map_comp _ _
  · exact F.map_comp _ _
  · apply iso_hext _ _ rfl (by rw [F.map_comp, F.map_comp])
    apply (conj_eqToHom_iff_heq _ _ rfl
      (by rw [F.map_comp, F.map_comp])).mp
    dsimp [Pseudofunctor.mapEquivalence.unitIso, Bicategory.Equivalence.trans.unitIso,
      bicategoricalIsoComp, PrelaxFunctor.mapFunctor, BicategoricalCoherence.refl,
      BicategoricalCoherence.whiskerLeft,
      BicategoricalCoherence.whiskerRight, BicategoricalCoherence.tensorRight,
      BicategoricalCoherence.tensorRight', BicategoricalCoherence.left,
      BicategoricalCoherence.left', BicategoricalCoherence.right,
      BicategoricalCoherence.right', BicategoricalCoherence.assoc, BicategoricalCoherence.assoc']
    simp only [F.mapId_eq_eqToIso, Iso.refl_trans, Iso.trans_refl, Functor.mapIso_trans,
      Functor.mapIso_symm, F.mapComp_eq_eqToIso, Iso.trans_hom, Iso.symm_hom, eqToIso.inv,
      Functor.mapIso_hom, PrelaxFunctor.mapFunctor_map, whiskerRightIso_hom,
      Pseudofunctor.map₂_whisker_right, eqToIso.hom, PrelaxFunctor.map₂_iso_inv,
      Pseudofunctor.map₂_right_unitor, whiskerLeft_eqToHom, eqToHom_trans_assoc, IsIso.inv_comp,
      IsIso.Iso.inv_hom, inv_eqToHom, comp_whiskerRight, eqToHom_whiskerRight, Category.assoc,
      eqToHom_trans, whiskerLeftIso_hom, whisker_assoc, PrelaxFunctor.map₂_comp,
      Pseudofunctor.map₂_associator, Pseudofunctor.map₂_whisker_left, whiskerLeft_comp,
      eqToHom_refl, Category.id_comp, Iso.refl_hom, whiskerRight_comp, id_whiskerRight,
      Iso.inv_hom_id, Category.comp_id, Functor.mapIso_inv, Iso.trans_assoc,
      pentagon_hom_hom_inv_inv_hom]
    dsimp only [PrelaxFunctor.mapFunctor]
    simp only [Category.assoc]
    simp only [eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.inv_hom_id_assoc]
    bicategory
    have hUnitComp := F.map_comp e'.hom e'.inv
    have hInvComp := F.map_comp e'.inv e.inv
    have hHomComp := F.map_comp e.hom e'.hom
    generalize_proofs
    generalize F.map (e'.hom ≫ e'.inv) = unitComposite at *
    generalize F.map (e'.inv ≫ e.inv) = invComposite at *
    generalize F.map (e.hom ≫ e'.hom) = homComposite at *
    subst_vars
    simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    bicategory
  · apply iso_hext _ _ (by rw [F.map_comp, F.map_comp]) rfl
    apply (conj_eqToHom_iff_heq _ _
      (by rw [F.map_comp, F.map_comp]) rfl).mp
    dsimp [Pseudofunctor.mapEquivalence.counitIso, Bicategory.Equivalence.trans.counitIso,
      bicategoricalIsoComp, PrelaxFunctor.mapFunctor, BicategoricalCoherence.refl,
      BicategoricalCoherence.whiskerLeft,
      BicategoricalCoherence.whiskerRight, BicategoricalCoherence.tensorRight,
      BicategoricalCoherence.tensorRight', BicategoricalCoherence.left,
      BicategoricalCoherence.left', BicategoricalCoherence.right,
      BicategoricalCoherence.right', BicategoricalCoherence.assoc, BicategoricalCoherence.assoc']
    simp only [F.mapComp_eq_eqToIso, Iso.trans_refl, Iso.trans_assoc, Iso.refl_trans,
      Functor.mapIso_trans, Functor.mapIso_symm, F.mapId_eq_eqToIso, Iso.trans_hom, Iso.symm_hom,
      eqToIso.inv, Functor.mapIso_hom, PrelaxFunctor.mapFunctor_map, Pseudofunctor.map₂_associator,
      eqToIso.hom, eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans, eqToHom_trans_assoc,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id, Pseudofunctor.map₂_whisker_left, PrelaxFunctor.map₂_iso_inv,
      IsIso.inv_comp, inv_eqToHom, IsIso.Iso.inv_hom, Category.assoc, whiskerLeft_comp,
      Functor.mapIso_inv, whisker_assoc, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
      eqToHom_refl, Pseudofunctor.map₂_left_unitor, comp_whiskerRight, triangle_assoc,
      pentagon_hom_inv_inv_inv_hom_assoc, Category.comp_id]
    dsimp only [PrelaxFunctor.mapFunctor]
    simp only [Category.assoc]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id_assoc,
      F.map_comp, eqToHom_iso_hom_naturality_assoc]
    bicategory
    generalize hCounit : F.map₂ e.counit.hom = mappedCounit
    generalize hCounit' : F.map₂ e'.counit.hom = mappedCounit'
    clear hCounit hCounit'
    have hCounitComp := F.map_comp e.inv e.hom
    have hId := F.map_id y
    have hCounitComp' := F.map_comp e'.inv e'.hom
    have hId' := F.map_id z
    have hHomComp := F.map_comp e.hom e'.hom
    have hInvComp := F.map_comp e'.inv e.inv
    generalize_proofs
    generalize F.map (e.inv ≫ e.hom) = counitComposite at *
    generalize F.map (𝟙 y) = mappedId at *
    generalize F.map (e'.inv ≫ e'.hom) = counitComposite' at *
    generalize F.map (𝟙 z) = mappedId' at *
    generalize F.map (e.hom ≫ e'.hom) = homComposite at *
    generalize F.map (e'.inv ≫ e.inv) = invComposite at *
    subst_vars
    simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    bicategory
  · exact proof_irrel_heq _ _

/-- Mapping an equivalence through the identity strict pseudofunctor recovers the original
equivalence data. -/
@[simp]
theorem id_mapEquivalence (e : x ≌ y) :
    (StrictPseudofunctor.id B).mapEquivalence e = e := by
  rcases e with ⟨f, g, η, ε, h⟩
  dsimp only [mapEquivalence, Pseudofunctor.mapEquivalence]
  congr 1
  · apply Iso.ext
    change 𝟙 _ ≫ η.hom ≫ 𝟙 _ = η.hom
    simp only [Category.id_comp, Category.comp_id]
  · apply Iso.ext
    change 𝟙 _ ≫ ε.hom ≫ 𝟙 _ = ε.hom
    simp only [Category.id_comp, Category.comp_id]

section Composition

variable {D : Type u''} [Bicategory.{w'', v''} D]

/-- Mapping an equivalence through a composite strict pseudofunctor agrees with iterated
mapping as an equality of equivalence data. -/
@[simp]
theorem comp_mapEquivalence
    (F : StrictPseudofunctor B C)
    (G : StrictPseudofunctor C D) (e : x ≌ y) :
    (F.comp G).mapEquivalence e =
      G.mapEquivalence (F.mapEquivalence e) := by
  dsimp only [mapEquivalence, Pseudofunctor.mapEquivalence]
  congr 1
  · apply Iso.ext
    change ((G.mapId (F.obj x)).inv ≫ G.map₂ (F.mapId x).inv) ≫
      G.map₂ (F.map₂ e.unit.hom) ≫ G.map₂ (F.mapComp e.hom e.inv).hom ≫
        (G.mapComp (F.map e.hom) (F.map e.inv)).hom =
      (G.mapId (F.obj x)).inv ≫
        G.map₂ ((F.mapId x).inv ≫ F.map₂ e.unit.hom ≫
          (F.mapComp e.hom e.inv).hom) ≫
        (G.mapComp (F.map e.hom) (F.map e.inv)).hom
    simp only [PrelaxFunctor.map₂_comp, Category.assoc]
  · apply Iso.ext
    change ((G.mapComp (F.map e.inv) (F.map e.hom)).inv ≫
      G.map₂ (F.mapComp e.inv e.hom).inv) ≫ G.map₂ (F.map₂ e.counit.hom) ≫
        G.map₂ (F.mapId y).hom ≫ (G.mapId (F.obj y)).hom =
      (G.mapComp (F.map e.inv) (F.map e.hom)).inv ≫
        G.map₂ ((F.mapComp e.inv e.hom).inv ≫ F.map₂ e.counit.hom ≫
          (F.mapId y).hom) ≫ (G.mapId (F.obj y)).hom
    simp only [PrelaxFunctor.map₂_comp, Category.assoc]

end Composition

end StrictPseudofunctor

end CategoryTheory
