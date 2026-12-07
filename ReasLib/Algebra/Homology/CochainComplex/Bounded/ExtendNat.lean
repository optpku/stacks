module

public import Mathlib.Algebra.Homology.CochainComplexPlus
import Mathlib.Tactic.CrossRefAttribute

/-!
# Extending Nonnegative Cochain Complexes

This file packages extension by zero from `ℕ`-indexed cochain complexes as a functor to
bounded-below `ℤ`-indexed cochain complexes.  The underlying functor remains
`ComplexShape.embeddingUpNat.extendFunctor`; the boundedness proof is kept behind a separate
proposition-valued theorem.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

universe v u v' u'

namespace CochainComplex.Plus

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

/-- Extension by zero of a nonnegative cochain complex is bounded below, with lower bound zero. -/
@[stacks 01GY "extension of a nonnegative complex is bounded below"]
theorem extendNat_obj_mem (K : CochainComplex C ℕ) :
    CochainComplex.plus C ((embeddingUpNat.extendFunctor C).obj K) :=
  ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE (K.extend embeddingUpNat) 0)⟩

/-- The canonical functor extending an `ℕ`-indexed cochain complex by zero and regarding it as
a bounded-below `ℤ`-indexed cochain complex. -/
@[stacks 01GY "extension of nonnegative complexes to bounded-below complexes"]
noncomputable def extendNat :
    CochainComplex C ℕ ⥤ CochainComplex.Plus C :=
  (CochainComplex.plus C).lift
    (embeddingUpNat.extendFunctor C) (extendNat_obj_mem C)

/-- Forgetting the bounded-below structure after `extendNat` recovers extension by zero. -/
@[stacks 01GY "underlying functor of nonnegative extension"]
noncomputable def extendNatCompInclusionIso :
    extendNat C ⋙ CochainComplex.Plus.ι C ≅ embeddingUpNat.extendFunctor C :=
  ObjectProperty.liftCompιIso
    (CochainComplex.plus C) (embeddingUpNat.extendFunctor C) (extendNat_obj_mem C)

/-- The underlying object of `extendNat` is the extension by zero of the original complex. -/
@[simp, stacks 01GY "object computation for nonnegative extension"]
theorem extendNat_obj (K : CochainComplex C ℕ) :
    ((extendNat C).obj K).obj = K.extend embeddingUpNat := rfl

/-- The underlying morphism of `extendNat` is the extension by zero of the original morphism. -/
@[simp, stacks 01GY "morphism computation for nonnegative extension"]
theorem extendNat_map {K L : CochainComplex C ℕ} (f : K ⟶ L) :
    ((extendNat C).map f).hom = HomologicalComplex.extendMap f embeddingUpNat := rfl

section Map

variable {C}
variable {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] [HasZeroObject D]
variable (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- Extension by zero commutes degreewise with a zero-preserving functor. -/
noncomputable def mapExtendNatXIso (K : CochainComplex C ℕ) (n : ℤ) :
    (((F.mapHomologicalComplex (up ℕ)).obj K).extend embeddingUpNat).X n ≅
      ((F.mapHomologicalComplex (up ℤ)).obj
        (K.extend embeddingUpNat)).X n :=
  match n with
  | .ofNat k =>
    ((F.mapHomologicalComplex (up ℕ)).obj K).extendXIso embeddingUpNat rfl ≪≫
      (F.mapIso (K.extendXIso embeddingUpNat (i := k) rfl)).symm
  | .negSucc k =>
    IsZero.iso
      (CochainComplex.isZero_of_isStrictlyGE
        (((F.mapHomologicalComplex (up ℕ)).obj K).extend embeddingUpNat)
        0 _ (by omega))
      (F.map_isZero
        (CochainComplex.isZero_of_isStrictlyGE (K.extend embeddingUpNat) 0 _ (by omega)))

set_option backward.isDefEq.respectTransparency false in
/-- The degreewise extension comparison intertwines the differentials. -/
theorem mapExtendNatXIso_comm (K : CochainComplex C ℕ)
    (i j : ℤ) (h : (up ℤ).Rel i j) :
    (mapExtendNatXIso F K i).hom ≫
        ((F.mapHomologicalComplex (up ℤ)).obj
          (K.extend embeddingUpNat)).d i j =
      (((F.mapHomologicalComplex (up ℕ)).obj K).extend embeddingUpNat).d i j ≫
        (mapExtendNatXIso F K j).hom := by
  obtain rfl : j = i + 1 := h.symm
  cases i with
  | ofNat n =>
    change (mapExtendNatXIso F K (n : ℤ)).hom ≫ _ =
      _ ≫ (mapExtendNatXIso F K ((n+1 : ℕ) : ℤ)).hom
    dsimp only [mapExtendNatXIso, Iso.trans_hom, Iso.symm_hom]
    change (_ ≫ F.map _) ≫ F.map _ = _ ≫ _
    erw [K.extend_d_eq embeddingUpNat (i := n) (j := n+1) rfl rfl]
    erw [HomologicalComplex.extend_d_eq _ embeddingUpNat (i := n) (j := n+1) rfl rfl]
    simp [Functor.map_comp, Category.assoc]
  | negSucc n =>
    exact (CochainComplex.isZero_of_isStrictlyGE
      (((F.mapHomologicalComplex (up ℕ)).obj K).extend embeddingUpNat)
      0 _ (by omega)).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
/-- The explicit bounded-below comparison between mapping and nonnegative extension. -/
noncomputable def mapExtendNatIsoApp (K : CochainComplex C ℕ) :
    (CochainComplex.Plus.extendNat D).obj
        ((F.mapHomologicalComplex (up ℕ)).obj K) ≅
      F.mapCochainComplexPlus.obj
        ((CochainComplex.Plus.extendNat C).obj K) :=
  (CochainComplex.plus D).isoMk
    (HomologicalComplex.Hom.isoOfComponents (mapExtendNatXIso F K) (mapExtendNatXIso_comm F K))


set_option backward.isDefEq.respectTransparency false in
/-- The extension comparison is natural in the nonnegative complex. -/
theorem mapExtendNatIsoApp_naturality
    {K L : CochainComplex C ℕ} (g : K ⟶ L) :
    (CochainComplex.Plus.extendNat D).map
        ((F.mapHomologicalComplex (up ℕ)).map g) ≫
        (mapExtendNatIsoApp F L).hom =
      (mapExtendNatIsoApp F K).hom ≫
        F.mapCochainComplexPlus.map
          ((CochainComplex.Plus.extendNat C).map g) := by
  apply ObjectProperty.hom_ext _
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | ofNat k =>
    change (HomologicalComplex.extendMap
      ((F.mapHomologicalComplex (up ℕ)).map g) embeddingUpNat).f (k : ℤ) ≫
        (mapExtendNatXIso F L (k : ℤ)).hom =
      (mapExtendNatXIso F K (k : ℤ)).hom ≫
        F.map ((HomologicalComplex.extendMap g embeddingUpNat).f (k : ℤ))
    erw [HomologicalComplex.extendMap_f _ embeddingUpNat rfl,
      HomologicalComplex.extendMap_f g embeddingUpNat rfl]
    simp [mapExtendNatXIso, Functor.map_comp, Category.assoc]
  | negSucc k =>
    exact (CochainComplex.isZero_of_isStrictlyGE
      (((F.mapHomologicalComplex (up ℕ)).obj K).extend embeddingUpNat)
      0 _ (by omega)).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
/-- Mapping by a zero-preserving functor commutes naturally with nonnegative extension. -/
noncomputable def mapExtendNatIso :
    F.mapHomologicalComplex (up ℕ) ⋙
      CochainComplex.Plus.extendNat D ≅
    CochainComplex.Plus.extendNat C ⋙
      F.mapCochainComplexPlus :=
  NatIso.ofComponents (mapExtendNatIsoApp F) (mapExtendNatIsoApp_naturality F)


end Map

end CochainComplex.Plus


