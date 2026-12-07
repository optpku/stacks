module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import ReasLib.AlgebraicTopology.SimplicialSet.Truncated.SkeletonULift
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.ConstHom
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Functor.Constant
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Skeletons and simplicial copowers

This file owns the canonical comparison between the skeleton of a copower by a constant
simplicial object and the copower indexed by the skeleton.  Its Hom equivalence is assembled
from the skeleton adjunctions and the constant-source tensor-hom equivalences.  The objectwise
comparison is packaged naturally in both the constant-object and indexing variables.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

namespace copower

namespace truncation

set_option backward.isDefEq.respectTransparency false in
/-- The inverse lifted skeleton adjunction is restriction after the lifted unit. -/
private theorem liftedSkeletonHomEquiv_symm_apply (n : ℕ) (U : SSet.{w}) (V : SSet.{v})
    (a : (SSet.uliftFunctor.{v, w}).obj ((SSet.sk n).obj U) ⟶
      (SSet.uliftFunctor.{w, v}).obj V) :
    (SSet.sk.uliftHomEquiv n U V).symm a =
      (SSet.Truncated.uliftFunctor.{v, w} n).map
          ((SSet.skAdj n).unit.app ((SSet.truncation n).obj U)) ≫
        (SSet.truncation n).map a := by
  change (SSet.skAdj n).homEquiv _ _
      ((SSet.sk.uliftIso.{w, v} n).inv.app U ≫ a) = _
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
  congr 1
  apply NatTrans.ext
  funext d
  have hi : (SSet.sk.uliftIso.{w, v} n).inv.app U =
      (CategoryTheory.uliftFunctor.{v, w}.leftKanExtensionCompIsoOfPreserves
        ((SSet.truncation n).obj U) (SimplexCategory.Truncated.inclusion n).op).inv := by
    simp [SSet.sk.uliftIso, SSet.Truncated.sk.uliftIso, SSet.truncation.uliftIso]
  simp only [hi, SSet.skAdj, SimplicialObject.skAdj, Functor.lanAdjunction_unit]
  change ((SimplexCategory.Truncated.inclusion n).op.leftKanExtensionUnit
      ((SSet.truncation n).obj U ⋙ CategoryTheory.uliftFunctor.{v, w})).app d ≫
      (CategoryTheory.uliftFunctor.{v, w}.leftKanExtensionCompIsoOfPreserves
        ((SSet.truncation n).obj U) (SimplexCategory.Truncated.inclusion n).op).inv.app
          ((SimplexCategory.Truncated.inclusion n).op.obj d) =
    CategoryTheory.uliftFunctor.{v, w}.map
      (((SimplexCategory.Truncated.inclusion n).op.leftKanExtensionUnit
        ((SSet.truncation n).obj U)).app d)
  exact Functor.leftKanExtensionCompIsoOfPreserves_inv_fac_app
    CategoryTheory.uliftFunctor.{v, w} ((SSet.truncation n).obj U)
    (SimplexCategory.Truncated.inclusion n).op d

section SkeletonIndex

variable (n : ℕ) (U : SSet.{w}) (X : C)
variable [HasCopower U ((const C).obj X)]
variable [HasCopower ((SSet.sk n).obj U) ((const C).obj X)]

/-- Maps from the truncation of a constant copower are equivalently maps from the copower
indexed by the simplicial-set skeleton. This is the coefficient-category-free core of the
skeleton-copower comparison. -/
@[stacks 018V "truncated copower and skeleton-indexed copower Hom equivalence"]
noncomputable def skeletonHomEquiv (V : SimplicialObject C) :
    ((truncation n).obj (copower U ((const C).obj X)) ⟶ (truncation n).obj V) ≃
      (copower ((SSet.sk n).obj U) ((const C).obj X) ⟶ V) :=
  (copower.truncation.constHom.uliftEquiv n U X V).trans
    ((SSet.sk.uliftHomEquiv n U (Functor.homFromConst X V)).trans
      (copower.constHom.uliftEquiv ((SSet.sk n).obj U) X V).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse truncated-copower equivalence is reindexing by the skeleton unit followed by
restriction of the given morphism. -/
theorem skeletonHomEquiv.symm_apply (V : SimplicialObject C)
    (f : copower ((SSet.sk n).obj U) ((const C).obj X) ⟶ V) :
    (skeletonHomEquiv n U X V).symm f =
      indexHom (U := U) (W := (SSet.sk n).obj U) n ((const C).obj X)
          ((SSet.skAdj n).unit.app ((SSet.truncation n).obj U)) ≫
        (SimplicialObject.truncation n).map f := by
  apply (constHom.uliftEquiv n U X V).injective
  change (constHom.uliftEquiv n U X V)
      ((constHom.uliftEquiv n U X V).symm
        ((SSet.sk.uliftHomEquiv n U (Functor.homFromConst X V)).symm
          (copower.constHom.uliftEquiv ((SSet.sk n).obj U) X V f))) = _
  rw [Equiv.apply_symm_apply, liftedSkeletonHomEquiv_symm_apply]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  let j := (SimplexCategory.Truncated.inclusion n).op
  let η := (SSet.skAdj n).unit.app ((SSet.truncation n).obj U)
  change ULift.up
      (Sigma.ι (fun _ : ((SSet.sk n).obj U).obj (j.obj d) ↦ X)
        (η.app d x.down) ≫ f.app (j.obj d)) =
    ULift.up (Sigma.ι (fun _ : U.obj (j.obj d) ↦ X) x.down ≫
      (𝟙 _ ≫ ((indexHom (U := U) (W := (SSet.sk n).obj U) n
        ((const C).obj X) η).app d ≫ f.app (j.obj d)) ≫ 𝟙 _))
  simp only [Category.id_comp, Category.comp_id]
  exact congrArg ULift.up (Functor.indexedCoprod.indexHom.ι_assoc
    (U₁ := (SSet.truncation n).obj U)
    (U₂ := (SSet.truncation n).obj ((SSet.sk n).obj U))
    ((SimplicialObject.truncation n).obj ((const C).obj X))
    η d x.down (f.app (j.obj d))).symm

set_option backward.isDefEq.respectTransparency false in
/-- The truncated-copower equivalence is natural under postcomposition. -/
@[stacks 018V "truncated skeleton-indexed copower target naturality"]
theorem skeletonHomEquiv.comp {V W : SimplicialObject C}
    (f : (truncation n).obj (copower U ((const C).obj X)) ⟶ (truncation n).obj V)
    (g : V ⟶ W) :
    skeletonHomEquiv n U X W (f ≫ (truncation n).map g) =
      skeletonHomEquiv n U X V f ≫ g := by
  apply (skeletonHomEquiv n U X W).symm.injective
  rw [Equiv.symm_apply_apply, skeletonHomEquiv.symm_apply,
    Functor.map_comp, ← Category.assoc, ← skeletonHomEquiv.symm_apply,
    Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The truncated-copower equivalence is contravariantly natural in the constant object. -/
@[stacks 018V "truncated skeleton-indexed copower source naturality"]
theorem skeletonHomEquiv.precomp {Y : C} {V : SimplicialObject C}
    [HasCopower U ((const C).obj Y)]
    [HasCopower ((SSet.sk n).obj U) ((const C).obj Y)]
    (f : X ⟶ Y)
    (g : (truncation n).obj (copower U ((const C).obj Y)) ⟶ (truncation n).obj V) :
    skeletonHomEquiv n U X V
        ((truncation n).map (copower.hom U ((const C).map f)) ≫ g) =
      copower.hom ((SSet.sk n).obj U) ((const C).map f) ≫
        skeletonHomEquiv n U Y V g := by
  have h :
      (SimplicialObject.truncation n).map (copower.hom U ((const C).map f)) ≫
        indexHom (U := U) (W := (SSet.sk n).obj U) n ((const C).obj Y)
          ((SSet.skAdj n).unit.app ((SSet.truncation n).obj U)) =
      indexHom (U := U) (W := (SSet.sk n).obj U) n ((const C).obj X)
          ((SSet.skAdj n).unit.app ((SSet.truncation n).obj U)) ≫
        (SimplicialObject.truncation n).map
          (copower.hom ((SSet.sk n).obj U) ((const C).map f)) :=
    Functor.indexedCoprod.indexHom.naturality
      (U₁ := (SSet.truncation n).obj U)
      (U₂ := (SSet.truncation n).obj ((SSet.sk n).obj U))
      (V := (SimplicialObject.truncation n).obj ((const C).obj X))
      (W := (SimplicialObject.truncation n).obj ((const C).obj Y))
      ((SSet.skAdj n).unit.app ((SSet.truncation n).obj U))
      ((SimplicialObject.truncation n).map ((const C).map f))
  apply (skeletonHomEquiv n U X V).symm.injective
  rw [Equiv.symm_apply_apply, skeletonHomEquiv.symm_apply, Functor.map_comp,
    ← Category.assoc, ← h, Category.assoc, ← skeletonHomEquiv.symm_apply,
    Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The truncated-copower equivalence is contravariantly natural in the indexing set. -/
theorem skeletonHomEquiv.restrict {T : SSet.{w}} {V : SimplicialObject C}
    [HasCopower T ((const C).obj X)]
    [HasCopower ((SSet.sk n).obj T) ((const C).obj X)]
    (a : U ⟶ T)
    (g : (SimplicialObject.truncation n).obj (copower T ((const C).obj X)) ⟶
      (SimplicialObject.truncation n).obj V) :
    skeletonHomEquiv n U X V
      ((SimplicialObject.truncation n).map (copower.indexHom ((const C).obj X) a) ≫ g) =
    copower.indexHom ((const C).obj X) ((SSet.sk n).map a) ≫
      skeletonHomEquiv n T X V g := by
  have h :
      (SSet.truncation n).map a ≫
        (SSet.skAdj n).unit.app ((SSet.truncation n).obj T) =
      (SSet.skAdj n).unit.app ((SSet.truncation n).obj U) ≫
        (SSet.truncation n).map ((SSet.sk n).map a) :=
    (SSet.skAdj n).unit.naturality ((SSet.truncation n).map a)
  have hi :
      (SimplicialObject.truncation n).map (copower.indexHom ((const C).obj X) a) ≫
        indexHom (U := T) (W := (SSet.sk n).obj T) n ((const C).obj X)
          ((SSet.skAdj n).unit.app ((SSet.truncation n).obj T)) =
      indexHom (U := U) (W := (SSet.sk n).obj U) n ((const C).obj X)
          ((SSet.skAdj n).unit.app ((SSet.truncation n).obj U)) ≫
        (SimplicialObject.truncation n).map
          (copower.indexHom ((const C).obj X) ((SSet.sk n).map a)) := by
    calc
      _ = Functor.indexedCoprod.indexHom
          (U₁ := (SSet.truncation n).obj U)
          (U₂ := (SSet.truncation n).obj ((SSet.sk n).obj T))
          ((SimplicialObject.truncation n).obj ((const C).obj X))
          ((SSet.truncation n).map a ≫
            (SSet.skAdj n).unit.app ((SSet.truncation n).obj T)) :=
        (Functor.indexedCoprod.indexHom.comp
          (U₁ := (SSet.truncation n).obj U) (U₂ := (SSet.truncation n).obj T)
          (U₃ := (SSet.truncation n).obj ((SSet.sk n).obj T)) _ _ _).symm
      _ = Functor.indexedCoprod.indexHom
          (U₁ := (SSet.truncation n).obj U)
          (U₂ := (SSet.truncation n).obj ((SSet.sk n).obj T))
          ((SimplicialObject.truncation n).obj ((const C).obj X))
          ((SSet.skAdj n).unit.app ((SSet.truncation n).obj U) ≫
            (SSet.truncation n).map ((SSet.sk n).map a)) := congrArg _ h
      _ = _ := Functor.indexedCoprod.indexHom.comp
        (U₁ := (SSet.truncation n).obj U)
        (U₂ := (SSet.truncation n).obj ((SSet.sk n).obj U))
        (U₃ := (SSet.truncation n).obj ((SSet.sk n).obj T)) _ _ _
  apply (skeletonHomEquiv n U X V).symm.injective
  rw [Equiv.symm_apply_apply, skeletonHomEquiv.symm_apply, Functor.map_comp,
    ← Category.assoc, ← hi, Category.assoc, ← skeletonHomEquiv.symm_apply,
    Equiv.symm_apply_apply]

end SkeletonIndex

end truncation

namespace skeleton

section SkeletonComparison

variable (n : ℕ)
variable [SimplicialObject.Truncated.HasSkeletons C n]
variable (U : SSet.{w}) (X : C)
variable [hU : HasCopower U ((const C).obj X)]
variable [hskU : HasCopower ((SSet.sk n).obj U) ((const C).obj X)]

/-- The natural Hom equivalence expressing that skeleton commutes with a copower by a constant
simplicial object. -/
@[stacks 018V "skeleton-copower Hom equivalence"]
noncomputable def homEquiv (V : SimplicialObject C) :
    ((sk n).obj (copower U ((const C).obj X)) ⟶ V) ≃
      (copower ((SSet.sk n).obj U) ((const C).obj X) ⟶ V) :=
  ((skAdj n).homEquiv
      ((truncation n).obj (copower U ((const C).obj X))) V).trans
    ((copower.truncation.constHom.uliftEquiv n U X V).trans
      ((SSet.sk.uliftHomEquiv n U (Functor.homFromConst X V)).trans
        (copower.constHom.uliftEquiv ((SSet.sk n).obj U) X V).symm))

/-- The skeleton-copower Hom equivalence is natural under postcomposition. -/
@[stacks 018V "skeleton-copower Hom equivalence naturality"]
theorem homEquiv.comp {V W : SimplicialObject C}
    (f : (sk n).obj (copower U ((const C).obj X)) ⟶ V) (g : V ⟶ W) :
    homEquiv n U X W (f ≫ g) =
      homEquiv n U X V f ≫ g := by
  change truncation.skeletonHomEquiv n U X W ((skAdj n).homEquiv _ W (f ≫ g)) =
    truncation.skeletonHomEquiv n U X V ((skAdj n).homEquiv _ V f) ≫ g
  rw [(skAdj n).homEquiv_naturality_right]
  exact truncation.skeletonHomEquiv.comp n U X _ g

/-- The forward comparison morphism from the skeleton of a constant copower. -/
@[stacks 018V "skeleton-copower comparison morphism"]
noncomputable def iso.hom :
    (sk n).obj (copower U ((const C).obj X)) ⟶
      copower ((SSet.sk n).obj U) ((const C).obj X) :=
  (homEquiv n U X
    (copower ((SSet.sk n).obj U) ((const C).obj X))).symm
      (𝟙 (copower ((SSet.sk n).obj U) ((const C).obj X)))

/-- The inverse comparison morphism from the copower indexed by the skeleton. -/
@[stacks 018V "inverse skeleton-copower comparison morphism"]
noncomputable def iso.inv :
    copower ((SSet.sk n).obj U) ((const C).obj X) ⟶
      (sk n).obj (copower U ((const C).obj X)) :=
  homEquiv n U X ((sk n).obj (copower U ((const C).obj X)))
    (𝟙 ((sk n).obj (copower U ((const C).obj X))))

/-- The forward and inverse skeleton-copower comparison maps compose to the identity. -/
@[stacks 018V]
theorem iso.hom_inv_id :
    iso.hom n U X ≫ iso.inv n U X =
      𝟙 ((sk n).obj (copower U ((const C).obj X))) := by
  apply (homEquiv n U X _).injective
  rw [homEquiv.comp]
  simp [iso.hom, iso.inv]

/-- The inverse and forward skeleton-copower comparison maps compose to the identity. -/
@[stacks 018V]
theorem iso.inv_hom_id :
    iso.inv n U X ≫ iso.hom n U X =
      𝟙 (copower ((SSet.sk n).obj U) ((const C).obj X)) := by
  have h := homEquiv.comp n U X (𝟙 _) (iso.hom n U X)
  simpa [iso.hom, iso.inv] using h.symm

/-- Tag 018V, skeleton-copower comparison: skeleton commutes with a simplicial-set copower by a
constant simplicial object whenever the displayed copowers exist. -/
@[stacks 018V "skeleton-copower comparison"]
noncomputable def iso :
    (sk n).obj (copower U ((const C).obj X)) ≅
      copower ((SSet.sk n).obj U) ((const C).obj X) where
  hom := iso.hom n U X
  inv := iso.inv n U X
  hom_inv_id := iso.hom_inv_id n U X
  inv_hom_id := iso.inv_hom_id n U X

namespace iso

set_option backward.isDefEq.respectTransparency false in
/-- The skeleton-copower comparison is characterized by the skeleton unit after truncation. -/
@[stacks 018V]
theorem unit :
    (skAdj n).unit.app ((truncation n).obj (copower U ((const C).obj X))) ≫
        (truncation n).map (iso n U X).hom =
      copower.truncation.indexHom (U := U) (W := (SSet.sk n).obj U) n ((const C).obj X)
        ((SSet.skAdj n).unit.app ((SSet.truncation n).obj U)) := by
  change ((skAdj n).homEquiv _ _)
      (((skAdj n).homEquiv _ _).symm
        ((truncation.skeletonHomEquiv n U X _).symm (𝟙 _))) = _
  rw [Equiv.apply_symm_apply, truncation.skeletonHomEquiv.symm_apply,
    Functor.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The skeleton-copower comparison intertwines the two canonical skeleton counits. -/
@[stacks 018V]
theorem counit :
    (iso n U X).hom ≫
        copower.indexHom (U := (SSet.sk n).obj U) (V := U) ((const C).obj X)
          ((SSet.skAdj n).counit.app U) =
      (skAdj n).counit.app (copower U ((const C).obj X)) := by
  apply ((skAdj n).homEquiv _ _).injective
  rw [← (skAdj n).homEquiv_symm_id, Equiv.apply_symm_apply,
    Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, unit]
  let F := (SimplicialObject.truncation n).obj ((const C).obj X)
  calc
    _ = Functor.indexedCoprod.indexHom
        (U₁ := (SSet.truncation n).obj U) (U₂ := (SSet.truncation n).obj U) F
        ((SSet.skAdj n).unit.app ((SSet.truncation n).obj U) ≫
          (SSet.truncation n).map ((SSet.skAdj n).counit.app U)) :=
      (Functor.indexedCoprod.indexHom.comp
        (U₁ := (SSet.truncation n).obj U)
        (U₂ := (SSet.truncation n).obj ((SSet.sk n).obj U))
        (U₃ := (SSet.truncation n).obj U) F _ _).symm
    _ = Functor.indexedCoprod.indexHom F (𝟙 ((SSet.truncation n).obj U)) :=
      congrArg (Functor.indexedCoprod.indexHom
        (U₁ := (SSet.truncation n).obj U) (U₂ := (SSet.truncation n).obj U) F)
        ((SSet.skAdj n).right_triangle_components U)
    _ = _ := Functor.indexedCoprod.indexHom.id F _

/-- The skeleton-copower comparison is natural in the constant object. -/
@[stacks 018V]
theorem object.naturality {Y : C}
    [HasCopower U ((const C).obj Y)]
    [HasCopower ((SSet.sk n).obj U) ((const C).obj Y)] (f : X ⟶ Y) :
    (sk n).map (copower.hom U ((const C).map f)) ≫
        (iso n U Y).hom =
      (iso n U X).hom ≫
        copower.hom ((SSet.sk n).obj U) ((const C).map f) := by
  apply (homEquiv n U X _).injective
  rw [homEquiv.comp n U X (iso n U X).hom]
  change truncation.skeletonHomEquiv n U X _
      ((skAdj n).homEquiv _ _
        ((Truncated.sk n).map ((truncation n).map
          (copower.hom U ((const C).map f))) ≫ (iso n U Y).hom)) = _
  rw [(skAdj n).homEquiv_naturality_left]
  rw [truncation.skeletonHomEquiv.precomp]
  change copower.hom ((SSet.sk n).obj U) ((const C).map f) ≫
      homEquiv n U Y _ (iso.hom n U Y) =
    homEquiv n U X _ (iso.hom n U X) ≫
      copower.hom ((SSet.sk n).obj U) ((const C).map f)
  simp [iso.hom]

end iso

end SkeletonComparison

namespace object

section ObjectComparison

variable (n : ℕ) [SimplicialObject.Truncated.HasSkeletons C n]
variable (U : SSet.{w})
variable [HasConstCopowers U C]
variable [HasConstCopowers ((SSet.sk n).obj U) C]

/-- The skeleton-copower comparison is a natural isomorphism in the constant object. -/
@[stacks 018V "skeleton-copower comparison natural in the constant object"]
noncomputable def natIso :
    copower.constFunctor (C := C) U ⋙ sk n ≅
      copower.constFunctor (C := C) ((SSet.sk n).obj U) :=
  NatIso.ofComponents (fun X ↦ iso n U X)
    (fun f ↦ iso.object.naturality n U _ f)

namespace natIso

/-- Evaluating the constant-object natural comparison recovers the canonical objectwise
skeleton-copower comparison. -/
@[simp, stacks 018V "component of the constant-object skeleton-copower comparison"]
theorem app (X : C) :
    (object.natIso (C := C) n U).app X = iso n U X := by
  ext
  rfl

/-- The forward component of the constant-object natural comparison is the objectwise
skeleton-copower comparison. -/
@[simp, stacks 018V "forward component of the constant-object skeleton-copower comparison"]
theorem hom_app (X : C) :
    (object.natIso (C := C) n U).hom.app X = (iso n U X).hom := rfl

/-- The inverse component of the constant-object natural comparison is the inverse objectwise
skeleton-copower comparison. -/
@[simp, stacks 018V "inverse component of the constant-object skeleton-copower comparison"]
theorem inv_app (X : C) :
    (object.natIso (C := C) n U).inv.app X = (iso n U X).inv := rfl

end natIso

end ObjectComparison

end object

namespace iso

section IndexNaturality

variable (n : ℕ) [SimplicialObject.Truncated.HasSkeletons C n]
variable (U : SSet.{w}) (X : C)
variable [copowerU : HasCopower U ((SimplicialObject.const C).obj X)]
variable [copowerSkU : HasCopower ((SSet.sk n).obj U) ((SimplicialObject.const C).obj X)]

/-- The skeleton-copower comparison is natural in the indexing simplicial set. -/
@[stacks 018V]
theorem index.naturality {W : SSet.{w}}
    [copowerW : HasCopower W ((SimplicialObject.const C).obj X)]
    [copowerSkW : HasCopower ((SSet.sk n).obj W) ((SimplicialObject.const C).obj X)]
    (a : U ⟶ W) :
    (sk n).map (copower.indexHom (U := U) (V := W)
      ((SimplicialObject.const C).obj X) a) ≫
        (iso n W X).hom =
      (iso n U X).hom ≫
        copower.indexHom (U := (SSet.sk n).obj U) (V := (SSet.sk n).obj W)
          ((SimplicialObject.const C).obj X) ((SSet.sk n).map a) := by
  apply (homEquiv n U X _).injective
  rw [homEquiv.comp n U X (iso n U X).hom]
  change truncation.skeletonHomEquiv n U X _
      ((skAdj n).homEquiv _ _
        ((Truncated.sk n).map ((SimplicialObject.truncation n).map
          (copower.indexHom ((const C).obj X) a)) ≫ (iso n W X).hom)) = _
  rw [(skAdj n).homEquiv_naturality_left, truncation.skeletonHomEquiv.restrict]
  change copower.indexHom ((const C).obj X) ((SSet.sk n).map a) ≫
      homEquiv n W X _ (iso.hom n W X) =
    homEquiv n U X _ (iso.hom n U X) ≫
      copower.indexHom ((const C).obj X) ((SSet.sk n).map a)
  simp [iso.hom]

end IndexNaturality

end iso

namespace index

section IndexComparison

variable (n : ℕ) [SimplicialObject.Truncated.HasSkeletons C n]
variable (X : C) [((SimplicialObject.const C).obj X).HasCopowersOf]

/-- The skeleton-copower comparison is a natural isomorphism in the indexing simplicial set. -/
@[stacks 018V "skeleton-copower comparison natural in the indexing simplicial set"]
noncomputable def natIso :
    copower.indexFunctor ((SimplicialObject.const C).obj X) ⋙ SimplicialObject.sk n ≅
      SSet.sk n ⋙ copower.indexFunctor ((SimplicialObject.const C).obj X) :=
  NatIso.ofComponents (fun U ↦ iso n U X)
    (fun {_ _} a ↦ iso.index.naturality n _ X a)

namespace natIso

/-- Evaluating the index-variable natural comparison recovers the canonical objectwise
skeleton-copower comparison. -/
@[simp, stacks 018V "component of the index-variable skeleton-copower comparison"]
theorem app (U : SSet.{w}) :
    (index.natIso (C := C) n X).app U = iso n U X := by
  ext
  rfl

/-- The forward component of the index-variable natural comparison is the objectwise
skeleton-copower comparison. -/
@[simp, stacks 018V "forward component of the index-variable skeleton-copower comparison"]
theorem hom_app (U : SSet.{w}) :
    (index.natIso (C := C) n X).hom.app U = (iso n U X).hom := rfl

/-- The inverse component of the index-variable natural comparison is the inverse objectwise
skeleton-copower comparison. -/
@[simp, stacks 018V "inverse component of the index-variable skeleton-copower comparison"]
theorem inv_app (U : SSet.{w}) :
    (index.natIso (C := C) n X).inv.app U = (iso n U X).inv := rfl

end natIso

end IndexComparison

end index

end skeleton

end copower

end CategoryTheory.SimplicialObject
