module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.Presheaf

/-!
# Relative Picard classes before sheafification

For an arbitrary morphism `X → S`, quotient the raw Picard group of `T ×ₛ X`
by the image of pullback from `T`. Pullback preserves this subgroup by the
commutative square of first projections, so it descends to the quotient.
This presheaf is distinct from its fppf sheafification. In particular, no
claim about its value agreeing with the Picard sheaf is made here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.RelativePicard

/-- Classes pulled back from the test scheme inside `Pic(T ×ₛ X)`. -/
noncomputable def baseClasses {S : Scheme.{u}} (X : Over S) (T : (Over S)ᵒᵖ) :
    AddSubgroup ((T.unop ⊗ X).left.PicardGroup) :=
  (Scheme.Hom.picardPullback (pullback.fst T.unop.hom X.hom)).range

/-- Base change of a class from the test scheme is the class from the new test scheme. -/
theorem pullback_baseClass {S : Scheme.{u}} (X : Over S)
    {T U : (Over S)ᵒᵖ} (g : T ⟶ U) (L : T.unop.left.PicardGroup) :
    Scheme.Hom.picardPullback ((g.unop ▷ X).left)
        (Scheme.Hom.picardPullback (pullback.fst T.unop.hom X.hom) L) =
      Scheme.Hom.picardPullback (pullback.fst U.unop.hom X.hom)
        (Scheme.Hom.picardPullback g.unop.left L) := by
  calc
    _ = Scheme.Hom.picardPullback
        ((g.unop ▷ X).left ≫ pullback.fst T.unop.hom X.hom) L :=
      (Scheme.Hom.picardPullback_comp_apply _ _ L).symm
    _ = Scheme.Hom.picardPullback
        (pullback.fst U.unop.hom X.hom ≫ g.unop.left) L :=
      congrArg (fun h : (U.unop ⊗ X).left ⟶ T.unop.left ↦
        Scheme.Hom.picardPullback h L) (Over.whiskerRight_left_fst g.unop)
    _ = _ := Scheme.Hom.picardPullback_comp_apply _ _ L

/-- Base classes remain base classes after further base change. -/
theorem map_mem_baseClasses {S : Scheme.{u}} (X : Over S)
    {T U : (Over S)ᵒᵖ} (g : T ⟶ U) {L : (T.unop ⊗ X).left.PicardGroup}
    (hL : L ∈ baseClasses X T) :
    Scheme.Hom.picardPullback ((g.unop ▷ X).left) L ∈ baseClasses X U := by
  obtain ⟨N, rfl⟩ := hL
  exact ⟨Scheme.Hom.picardPullback g.unop.left N, (pullback_baseClass X g N).symm⟩

/-- The group-valued presheaf `T ↦ Pic(T ×ₛ X) / image(Pic(T))`. -/
noncomputable def quotientPresheaf {S : Scheme.{u}} (X : Over S) :
    (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj T := AddCommGrpCat.of ((T.unop ⊗ X).left.PicardGroup ⧸ baseClasses X T)
  map g := AddCommGrpCat.ofHom
    (QuotientAddGroup.map _ _ (Scheme.Hom.picardPullback ((g.unop ▷ X).left))
      (fun _ hL ↦ map_mem_baseClasses X g hL))
  map_id := by
    intro T
    apply AddCommGrpCat.ext
    intro q
    refine QuotientAddGroup.induction_on q ?_
    intro L
    exact congrArg (fun a : (T.unop ⊗ X).left.PicardGroup ↦
      (QuotientAddGroup.mk a : (T.unop ⊗ X).left.PicardGroup ⧸ baseClasses X T))
      (congrArg (fun f ↦ f L) ((presheaf X).map_id T))
  map_comp := by
    intro T U V f g
    apply AddCommGrpCat.ext
    intro q
    refine QuotientAddGroup.induction_on q ?_
    intro L
    exact congrArg (fun a : (V.unop ⊗ X).left.PicardGroup ↦
      (QuotientAddGroup.mk a : (V.unop ⊗ X).left.PicardGroup ⧸ baseClasses X V))
      (congrArg (fun h ↦ h L) ((presheaf X).map_comp f g))

/-- The actual quotient group on each test scheme. -/
theorem quotientPresheaf_obj {S : Scheme.{u}} (X : Over S) (T : (Over S)ᵒᵖ) :
    (quotientPresheaf X).obj T =
      AddCommGrpCat.of ((T.unop ⊗ X).left.PicardGroup ⧸ baseClasses X T) := rfl

/-- The canonical additive quotient homomorphism on an individual test scheme. -/
noncomputable def quotientProjection {S : Scheme.{u}} (X : Over S)
    (T : (Over S)ᵒᵖ) :
    (T.unop ⊗ X).left.PicardGroup →+ (quotientPresheaf X).obj T :=
  QuotientAddGroup.mk' (baseClasses X T)

/-- Projection from the existing raw presheaf to relative classes. -/
noncomputable def toQuotientPresheaf {S : Scheme.{u}} (X : Over S) :
    presheaf X ⟶ quotientPresheaf X ⋙ forget AddCommGrpCat where
  app T := TypeCat.ofHom (quotientProjection X T)
  naturality := by
    intro T U g
    ext L
    rfl

/-- The projection on an individual class is the quotient map. -/
@[simp]
theorem toQuotientPresheaf_app {S : Scheme.{u}} (X : Over S)
    (T : (Over S)ᵒᵖ) (L : (T.unop ⊗ X).left.PicardGroup) :
    (toQuotientPresheaf X).app T L = QuotientAddGroup.mk L := rfl

/-- Pullback in the quotient is induced by the ordinary Picard pullback. -/
@[simp]
theorem quotientPresheaf_map_mk {S : Scheme.{u}} (X : Over S)
    {T U : (Over S)ᵒᵖ} (g : T ⟶ U) (L : (T.unop ⊗ X).left.PicardGroup) :
    (quotientPresheaf X).map g (QuotientAddGroup.mk L) =
      QuotientAddGroup.mk (Scheme.Hom.picardPullback ((g.unop ▷ X).left) L) := rfl

/-- The quotient projection preserves the trivial line-bundle class. -/
@[simp]
theorem toQuotientPresheaf_zero {S : Scheme.{u}} (X : Over S) (T : (Over S)ᵒᵖ) :
    (toQuotientPresheaf X).app T (0 : (T.unop ⊗ X).left.PicardGroup) = 0 :=
  (quotientProjection X T).map_zero

/-- Tensor product of raw classes becomes addition in the quotient. -/
@[simp]
theorem toQuotientPresheaf_add {S : Scheme.{u}} (X : Over S) (T : (Over S)ᵒᵖ)
    (L N : (T.unop ⊗ X).left.PicardGroup) :
    (toQuotientPresheaf X).app T (L + N) =
      (toQuotientPresheaf X).app T L + (toQuotientPresheaf X).app T N :=
  (quotientProjection X T).map_add L N

/-- Dualizing a raw class gives its negative in the quotient. -/
@[simp]
theorem toQuotientPresheaf_neg {S : Scheme.{u}} (X : Over S) (T : (Over S)ᵒᵖ)
    (L : (T.unop ⊗ X).left.PicardGroup) :
    (toQuotientPresheaf X).app T (-L) = -(toQuotientPresheaf X).app T L :=
  (quotientProjection X T).map_neg L

/-- A raw class vanishes in the quotient exactly when it comes from the base. -/
@[simp]
theorem toQuotientPresheaf_eq_zero_iff {S : Scheme.{u}} (X : Over S)
    (T : (Over S)ᵒᵖ) (L : (T.unop ⊗ X).left.PicardGroup) :
    (toQuotientPresheaf X).app T L = 0 ↔
      L ∈ (Scheme.Hom.picardPullback (pullback.fst T.unop.hom X.hom)).range :=
  QuotientAddGroup.eq_zero_iff L

/-- The quotient unit commutes with base change on every raw class. -/
theorem toQuotientPresheaf_naturality_apply {S : Scheme.{u}} (X : Over S)
    {T U : (Over S)ᵒᵖ} (g : T ⟶ U) (L : (T.unop ⊗ X).left.PicardGroup) :
    (quotientPresheaf X).map g ((toQuotientPresheaf X).app T L) =
      (toQuotientPresheaf X).app U ((presheaf X).map g L) := rfl

/-- Pullback preserves the trivial relative class. -/
@[simp]
theorem quotientPresheaf_map_zero {S : Scheme.{u}} (X : Over S)
    {T U : (Over S)ᵒᵖ} (g : T ⟶ U) :
    (quotientPresheaf X).map g 0 = 0 :=
  ((quotientPresheaf X).map g).hom.map_zero

/-- Pullback preserves addition of relative classes. -/
@[simp]
theorem quotientPresheaf_map_add {S : Scheme.{u}} (X : Over S)
    {T U : (Over S)ᵒᵖ} (g : T ⟶ U) (L N : (quotientPresheaf X).obj T) :
    (quotientPresheaf X).map g (L + N) =
      (quotientPresheaf X).map g L + (quotientPresheaf X).map g N :=
  ((quotientPresheaf X).map g).hom.map_add L N

/-- Pullback preserves inverses of relative classes. -/
@[simp]
theorem quotientPresheaf_map_neg {S : Scheme.{u}} (X : Over S)
    {T U : (Over S)ᵒᵖ} (g : T ⟶ U) (L : (quotientPresheaf X).obj T) :
    (quotientPresheaf X).map g (-L) = -(quotientPresheaf X).map g L :=
  ((quotientPresheaf X).map g).hom.map_neg L

/-- Every relative class is represented by a raw class. -/
theorem toQuotientPresheaf_surjective {S : Scheme.{u}} (X : Over S)
    (T : (Over S)ᵒᵖ) : Function.Surjective ((toQuotientPresheaf X).app T) :=
  QuotientAddGroup.mk'_surjective (baseClasses X T)

end AlgebraicGeometry.RelativePicard
