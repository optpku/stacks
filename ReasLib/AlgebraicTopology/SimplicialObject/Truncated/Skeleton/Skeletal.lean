module

public import ReasLib.AlgebraicTopology.SimplicialObject.Skeletal
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Between.Restriction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Chosen skeleta and skeletal simplicial objects

This file connects the intrinsic predicate `SimplicialObject.IsSkeletal` to a chosen objectwise
skeleton.  The primary comparison requires a skeleton only for the single truncated object under
consideration; APIs involving `skAdj` are compatibility bridges for ambient categories carrying
all skeleta.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

namespace Truncated.skeleton

/-- The canonical comparison from a chosen skeleton of the truncation of `X` to `X`. -/
noncomputable def counit (X : SimplicialObject C) (n : ℕ)
    [((SimplicialObject.truncation n).obj X).HasSkeleton] :
    ((SimplicialObject.truncation n).obj X).skeleton ⟶ X :=
  desc ((SimplicialObject.truncation n).obj X) X (𝟙 _)

/-- Restricting the chosen-skeleton comparison recovers the identity of the truncation. -/
@[reassoc (attr := simp)]
theorem unit_counit (X : SimplicialObject C) (n : ℕ)
    [((SimplicialObject.truncation n).obj X).HasSkeleton] :
    unit ((SimplicialObject.truncation n).obj X) ≫
        (SimplexCategory.Truncated.inclusion n).op.whiskerLeft (counit X n) =
      𝟙 _ := by
  letI : (SimplexCategory.Truncated.inclusion n).op.HasLeftKanExtension
      ((SimplexCategory.Truncated.inclusion n).op ⋙ X) :=
    inferInstanceAs (((SimplicialObject.truncation n).obj X).HasSkeleton)
  exact Functor.descOfIsLeftKanExtension_fac _
    ((SimplexCategory.Truncated.inclusion n).op.leftKanExtensionUnit _) X (𝟙 _)

/-- A simplicial object is skeletal exactly when its chosen single-object skeleton comparison is
invertible. -/
theorem isSkeletal_iff_isIso (X : SimplicialObject C) (n : ℕ)
    [((SimplicialObject.truncation n).obj X).HasSkeleton] :
    X.IsSkeletal n ↔ IsIso (counit X n) := by
  rw [isSkeletal_iff]
  exact Functor.isLeftKanExtension_iff_isIso (counit X n)
    ((SimplexCategory.Truncated.inclusion n).op.leftKanExtensionUnit _) _
    (unit_counit X n)

namespace counit

/-- The chosen-skeleton comparison of a skeletal object is invertible. -/
instance isIso (X : SimplicialObject C) (n : ℕ)
    [((SimplicialObject.truncation n).obj X).HasSkeleton]
    [X.IsSkeletal n] : IsIso (Truncated.skeleton.counit X n) := by
  exact (isSkeletal_iff_isIso X n).mp inferInstance

end counit

end Truncated.skeleton

namespace IsSkeletal

set_option backward.isDefEq.respectTransparency false in
/-- An `n`-skeletal object is `m`-skeletal for `n ≤ m`, assuming the exact pointwise skeleton
needed for the intermediate truncation. -/
theorem ofLE {X : SimplicialObject C} {n m : ℕ}
    [X.IsSkeletal n] (h : n ≤ m)
    [Truncated.HasPointwiseSkeleton ((SimplicialObject.truncation n).obj X)] :
    X.IsSkeletal m := by
  let U := (SimplicialObject.truncation n).obj X
  let e := asIso (Truncated.skeleton.counit X n)
  haveI : ((SimplicialObject.truncation m).obj X).IsLeftKanExtension
      (L := (SimplexCategory.Truncated.incl n m h).op)
      (𝟙 ((SimplexCategory.Truncated.incl n m h).op ⋙
        (SimplicialObject.truncation m).obj X)) := by
    have hp : (Functor.LeftExtension.mk _
        (Truncated.Between.skeleton.restriction.unit U m h)).IsPointwiseLeftKanExtension := by
      intro Y
      exact (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension U.skeleton
        ((SimplexCategory.Truncated.inclusion n).op.leftKanExtensionUnit U)
        ((SimplexCategory.Truncated.inclusion m).op.obj Y)).whiskerEquivalence
          (CostructuredArrow.post (SimplexCategory.Truncated.incl n m h).op
            (SimplexCategory.Truncated.inclusion m).op Y).asEquivalence
    apply (Functor.isLeftKanExtension_iff_of_iso₂
      (Truncated.Between.skeleton.restriction.unit U m h) (𝟙 _)
      (Iso.refl _) ((SimplicialObject.truncation m).mapIso e) ?_).mp
        hp.isLeftKanExtension
    ext Y
    change (Truncated.skeleton.unit ((SimplicialObject.truncation n).obj X)).app Y ≫
      (Truncated.skeleton.counit X n).app
        ((SimplexCategory.Truncated.inclusion n).op.obj Y) = 𝟙 _ ≫ 𝟙 _
    simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app,
      Category.id_comp] using NatTrans.congr_app (Truncated.skeleton.unit_counit X n) Y
  constructor
  exact (Functor.isLeftKanExtension_iff_postcompose
    (L := (SimplexCategory.Truncated.incl n m h).op)
    (L' := (SimplexCategory.Truncated.inclusion m).op)
    (𝟙 ((SimplexCategory.Truncated.incl n m h).op ⋙
      (SimplicialObject.truncation m).obj X))
    (SimplexCategory.Truncated.inclusion n).op (Iso.refl _)
    (𝟙 ((SimplexCategory.Truncated.inclusion m).op ⋙ X))
    (𝟙 ((SimplexCategory.Truncated.inclusion n).op ⋙ X)) (by ext Y; dsimp; simp; rfl)).mpr
      (IsSkeletal.isLeftKanExtension (X := X) (n := n))

/-- Explicit-proof form of monotonicity of skeletality. -/
theorem ofLE.explicit {X : SimplicialObject C} {n m : ℕ}
    (hX : X.IsSkeletal n) (h : n ≤ m)
    [Truncated.HasPointwiseSkeleton ((SimplicialObject.truncation n).obj X)] :
    X.IsSkeletal m := by
  letI := hX
  exact ofLE h

namespace counit

/-- The chosen skeleton comparison at every higher level is invertible. -/
theorem isIso_of_le {X : SimplicialObject C} {n m : ℕ}
    [X.IsSkeletal n] (h : n ≤ m)
    [Truncated.HasPointwiseSkeleton ((SimplicialObject.truncation n).obj X)]
    [Truncated.HasSkeleton ((SimplicialObject.truncation m).obj X)] :
    IsIso (Truncated.skeleton.counit X m) := by
  letI := IsSkeletal.ofLE (X := X) h
  infer_instance

/-- Explicit-proof form of invertibility of higher chosen-skeleton comparisons. -/
theorem isIso_of_le.explicit {X : SimplicialObject C} {n m : ℕ}
    (hX : X.IsSkeletal n) (h : n ≤ m)
    [Truncated.HasPointwiseSkeleton ((SimplicialObject.truncation n).obj X)]
    [Truncated.HasSkeleton ((SimplicialObject.truncation m).obj X)] :
    IsIso (Truncated.skeleton.counit X m) := by
  letI := hX
  exact isIso_of_le h

end counit

end IsSkeletal

namespace Truncated.skeleton

/-- A pointwise chosen skeleton is skeletal at its defining truncation level. -/
@[stacks 018N "a chosen pointwise skeleton is skeletal"]
instance isSkeletal {n : ℕ} (U : SimplicialObject.Truncated C n)
    [U.HasPointwiseSkeleton] : U.skeleton.IsSkeletal n := by
  constructor
  exact (Functor.isLeftKanExtension_iff_of_iso₂
    ((SimplexCategory.Truncated.inclusion n).op.leftKanExtensionUnit U) (𝟙 _)
    (Functor.LeftKanExtension.unitIso (SimplexCategory.Truncated.inclusion n).op U)
    (Iso.refl _) (by simp [Functor.LeftKanExtension.unitIso])).mp inferInstance

/-- A pointwise chosen `n`-skeleton is skeletal at every level at least `n`. -/
@[stacks 018N "skeletality of a chosen skeleton is monotone"]
theorem isSkeletal_of_le {n m : ℕ} (U : SimplicialObject.Truncated C n)
    [U.HasPointwiseSkeleton] (h : n ≤ m) :
    U.skeleton.IsSkeletal m := by
  let e := Functor.LeftKanExtension.unitIso (SimplexCategory.Truncated.inclusion n).op U
  haveI : ((SimplicialObject.truncation n).obj U.skeleton).HasPointwiseSkeleton :=
    Functor.HasPointwiseLeftKanExtension.of_iso (Iso.refl _) e
  exact IsSkeletal.ofLE h

end Truncated.skeleton

namespace Truncated.sk

variable {n : ℕ}

/-- The canonical `n`-skeleton is `n`-skeletal. -/
@[stacks 018N "a canonical skeleton is skeletal"]
instance isSkeletal (U : SimplicialObject.Truncated C n)
    [Truncated.HasSkeletons C n] :
    ((Truncated.sk n).obj U).IsSkeletal n := sorry

/-- A canonical `n`-skeleton is skeletal at every level at least `n`. -/
theorem isSkeletal_of_le {m : ℕ} (U : SimplicialObject.Truncated C n) (h : n ≤ m)
    [Truncated.HasPointwiseSkeletons C n] :
    ((Truncated.sk n).obj U).IsSkeletal m := by
  exact Truncated.skeleton.isSkeletal_of_le U h

/-- The higher skeleton counit at a canonical `n`-skeleton is an isomorphism. -/
theorem counit.isIso_of_le {m : ℕ}
    [Truncated.HasPointwiseSkeletons C n] [Truncated.HasSkeletons C m]
    (U : SimplicialObject.Truncated C n) (h : n ≤ m) :
    IsIso ((skAdj m).counit.app ((Truncated.sk n).obj U)) := by
  haveI := Truncated.sk.isSkeletal_of_le U h
  exact (Functor.isIso_lanAdjunction_counit_app_iff _ _).mpr
    (IsSkeletal.isLeftKanExtension (n := m))

end Truncated.sk

/-- Under ambient chosen skeleta, the single-object comparison agrees with the counit of
`skAdj`. -/
theorem Truncated.skeleton.counit_eq_skAdj (X : SimplicialObject C) (n : ℕ)
    [Truncated.HasSkeletons C n] :
    Truncated.skeleton.counit X n = (skAdj n).counit.app X := by
  rfl

/-- With ambient chosen skeleta, skeletality is equivalent to invertibility of the skeleton
adjunction counit. -/
theorem isSkeletal_iff_isIso (X : SimplicialObject C) (n : ℕ)
    [Truncated.HasSkeletons C n] :
    X.IsSkeletal n ↔ IsIso ((skAdj n).counit.app X) := by
  rw [← Truncated.skeleton.counit_eq_skAdj]
  exact Truncated.skeleton.isSkeletal_iff_isIso X n

namespace skAdj.counit

/-- The skeleton-adjunction counit of a skeletal object is invertible. -/
instance isIso_of_isSkeletal (X : SimplicialObject C) (n : ℕ)
    [Truncated.HasSkeletons C n] [X.IsSkeletal n] :
    IsIso ((skAdj n).counit.app X) := by
  exact (isSkeletal_iff_isIso X n).mp inferInstance

/-- Invertibility of skeleton-adjunction counits is monotone in the truncation level. -/
theorem isIso_of_le {X : SimplicialObject C} {n m : ℕ} (h : n ≤ m)
    [Truncated.HasSkeletons C n] [Truncated.HasSkeletons C m]
    [Truncated.HasPointwiseSkeleton ((SimplicialObject.truncation n).obj X)]
    [IsIso ((skAdj n).counit.app X)] :
    IsIso ((skAdj m).counit.app X) := by
  letI : X.IsSkeletal n := (isSkeletal_iff_isIso X n).mpr inferInstance
  letI := IsSkeletal.ofLE (X := X) h
  infer_instance

/-- Explicit-proof form of monotonicity of skeleton-adjunction counits. -/
theorem isIso_of_le.explicit {X : SimplicialObject C} {n m : ℕ} (h : n ≤ m)
    [Truncated.HasSkeletons C n] [Truncated.HasSkeletons C m]
    [Truncated.HasPointwiseSkeleton ((SimplicialObject.truncation n).obj X)]
    (hn : IsIso ((skAdj n).counit.app X)) :
    IsIso ((skAdj m).counit.app X) := by
  letI := hn
  exact isIso_of_le h

end skAdj.counit

end CategoryTheory.SimplicialObject
