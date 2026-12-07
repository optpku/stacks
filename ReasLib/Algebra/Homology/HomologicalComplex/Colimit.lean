module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import ReasLib.Algebra.Homology.ShortComplex.Colimits.Homology
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology and Exact Colimits

This file owns the shape-independent comparison between homology of a colimit
and the colimit of homology.  Resolution towers, filtrations, and telescopes
can use the same preservation instance and canonical comparison formulas.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe t w' w v u

namespace HomologicalComplex

section Comparison

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A]
  [CategoryWithHomology A]
variable {ι : Type t} {c : ComplexShape ι}
variable {J : Type w} [Category.{w'} J]

/-- Taking the three consecutive terms at a degree preserves colimits, with descent supplied
by the three evaluation functors. -/
noncomputable instance shortComplexFunctor_preservesColimitsOfShape
    [HasColimitsOfShape J A] (i : ι) :
    PreservesColimitsOfShape J (shortComplexFunctor A c i) where
  preservesColimit :=
    { preserves := fun hc ↦ ⟨ShortComplex.isColimitOfIsColimitπ _
        (isColimitOfPreserves (eval A c (c.prev i)) hc)
        (isColimitOfPreserves (eval A c i) hc)
        (isColimitOfPreserves (eval A c (c.next i)) hc)⟩ }

/-- The canonical isomorphism from the colimit of homology objects to the
homology of a colimit, whenever the relevant homology functor preserves that
colimit. -/
noncomputable def homologyColimitIso (T : J ⥤ HomologicalComplex A c) (i : ι)
    [HasColimit T] [PreservesColimit T (homologyFunctor A c i)] :
    colimit (T ⋙ homologyFunctor A c i) ≅ (colimit T).homology i :=
  (preservesColimitIso (homologyFunctor A c i) T).symm

/-- The forward homology-colimit comparison sends every colimit leg to the
corresponding map on homology. -/
@[reassoc (attr := simp)]
theorem homologyColimitIso_hom_ι (T : J ⥤ HomologicalComplex A c) (i : ι)
    [HasColimit T] [PreservesColimit T (homologyFunctor A c i)] (j : J) :
    colimit.ι (T ⋙ homologyFunctor A c i) j ≫ (homologyColimitIso T i).hom =
      homologyMap (colimit.ι T j) i := by
  exact ι_preservesColimitIso_inv (homologyFunctor A c i) T j

/-- The inverse homology-colimit comparison sends the homology map induced by
a colimit leg back to the corresponding colimit-of-homology leg. -/
@[reassoc (attr := simp)]
theorem homologyColimitIso_inv_homologyMap_ι
    (T : J ⥤ HomologicalComplex A c) (i : ι)
    [HasColimit T] [PreservesColimit T (homologyFunctor A c i)] (j : J) :
    homologyMap (colimit.ι T j) i ≫ (homologyColimitIso T i).inv =
      colimit.ι (T ⋙ homologyFunctor A c i) j := by
  exact ι_preservesColimitIso_hom (homologyFunctor A c i) T j

/-- Naturality of the canonical comparison for homology and colimits. -/
@[reassoc]
theorem homologyColimitIso_naturality
    [HasColimitsOfShape J (HomologicalComplex A c)] [HasColimitsOfShape J A]
    (i : ι) [PreservesColimitsOfShape J (homologyFunctor A c i)]
    {S T : J ⥤ HomologicalComplex A c} (f : S ⟶ T) :
    colim.map (Functor.whiskerRight f (homologyFunctor A c i)) ≫
        (homologyColimitIso T i).hom =
      (homologyColimitIso S i).hom ≫ homologyMap (colim.map f) i := by
  apply colimit.hom_ext
  intro j
  simp only [colimit.ι_map_assoc, Functor.whiskerRight_app,
    homologyColimitIso_hom_ι, homologyColimitIso_hom_ι_assoc,
    ← homologyMap_comp, colimit.ι_map]
  exact (homologyMap_comp (f.app j) (colimit.ι T j) i).symm

/-- A cocone whose image under every homology functor is colimiting induces a
quasi-isomorphism from the chosen colimit, provided homology preserves that
colimit. -/
theorem quasiIso_colimitDesc_of_mapCocone_isColimit
    (T : J ⥤ HomologicalComplex A c) (s : Cocone T) [HasColimit T]
    [∀ i : ι, PreservesColimit T (homologyFunctor A c i)]
    (hs : ∀ i : ι, IsColimit ((homologyFunctor A c i).mapCocone s)) :
    QuasiIso (colimit.desc T s) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let e := (isColimitOfPreserves (homologyFunctor A c i) (colimit.isColimit T)).coconePointUniqueUpToIso (hs i)
  have he : homologyMap (colimit.desc T s) i = e.hom := by
    apply (isColimitOfPreserves (homologyFunctor A c i) (colimit.isColimit T)).hom_ext
    intro j
    change homologyMap (colimit.ι T j) i ≫ homologyMap (colimit.desc T s) i = _
    rw [← homologyMap_comp, colimit.ι_desc]
    exact (IsColimit.comp_coconePointUniqueUpToIso_hom _ (hs i) j).symm
  rw [he]
  infer_instance

end Comparison

section Exact

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {ι : Type t} {c : ComplexShape ι}
variable {J : Type w} [Category.{w'} J]

/-- Homology preserves colimits of any shape for which colimits in the
ambient abelian category are exact. -/
@[stacks 0794]
noncomputable instance homologyFunctor_preservesColimitsOfShape_of_exact
    [HasColimitsOfShape J A] [HasExactColimitsOfShape J A] (i : ι) :
    PreservesColimitsOfShape J (homologyFunctor A c i) :=
  preservesColimitsOfShape_of_natIso (homologyFunctorIso A c i).symm

/-- Exact colimits carry pointwise quasi-isomorphisms to quasi-isomorphisms.
In particular, the discrete countable case uses only `CountableAB4`. -/
theorem quasiIso_colim_map_of_exact
    [HasColimitsOfShape J A] [HasExactColimitsOfShape J A]
    {S T : J ⥤ HomologicalComplex A c} (f : S ⟶ T)
    (hf : ∀ j, QuasiIso (f.app j)) : QuasiIso (colim.map f) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let g := Functor.whiskerRight f (homologyFunctor A c i)
  haveI : ∀ j, IsIso (g.app j) := fun j ↦ by
    letI := hf j
    change IsIso (homologyMap (f.app j) i)
    infer_instance
  haveI : IsIso g := NatIso.isIso_of_isIso_app g
  have he : homologyMap (colim.map f) i =
      (homologyColimitIso S i).inv ≫ colim.map g ≫
        (homologyColimitIso T i).hom := by
    rw [homologyColimitIso_naturality, Iso.inv_hom_id_assoc]
  rw [he]
  infer_instance

/-- Countable coproducts of quasi-isomorphisms are quasi-isomorphisms under AB4.
This is the coproduct step in the nonpositive-window telescope argument. -/
theorem quasiIso_sigma_map [HasCountableCoproducts A] [CountableAB4 A]
    {S T : ℕ → HomologicalComplex A c} (f : ∀ n, S n ⟶ T n)
    (hf : ∀ n, QuasiIso (f n)) : QuasiIso (Limits.Sigma.map f) := by
  exact quasiIso_colim_map_of_exact (S := Discrete.functor S) (T := Discrete.functor T)
    (Discrete.natTrans (fun n ↦ f n.as))
    (fun n ↦ hf n.as)

end Exact

end HomologicalComplex
