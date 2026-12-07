module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u v z

namespace CategoryTheory.AbelianSheaf

/-- On a site bounded by the coefficient universe, sheafification inverts exactly
the locally bijective morphisms of additive presheaves. -/
instance wEqualsLocallyBijective_of_univLE
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [UnivLE.{max u v, z}] : J.WEqualsLocallyBijective AddCommGrpCat.{z} := by
  have hSmall : Small.{z} C :=
    @Small.trans_univLE.{max u v, z, u} C (small_max.{v} C) inferInstance
  have hLocal : LocallySmall.{z} C :=
    ⟨fun U V => @Small.trans_univLE.{max u v, z, v} (U ⟶ V)
      (small_max.{u} (U ⟶ V)) inferInstance⟩
  have hEssential : EssentiallySmall.{z} C :=
    @essentiallySmall_of_small_of_locallySmall _ _ hSmall hLocal
  have hLimits : ∀ V : Cᵒᵖ,
      HasLimitsOfShape (StructuredArrow V (equivSmallModel.{z} C).inverse.op)
        AddCommGrpCat.{z} := fun _ => HasLimitsOfShape.of_small _ _
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall J

/-- Additive sheaves on a site bounded by the coefficient universe form a
Grothendieck abelian category in that universe. -/
instance isGrothendieckAbelian_of_univLE
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [UnivLE.{max u v, z}] [HasSheafify J AddCommGrpCat.{z}] :
    IsGrothendieckAbelian.{z} (Sheaf J AddCommGrpCat.{z}) := by
  letI : Small.{z} C :=
    @Small.trans_univLE.{max u v, z, u} C (small_max.{v} C) inferInstance
  letI : LocallySmall.{z} C :=
    ⟨fun U V => @Small.trans_univLE.{max u v, z, v} (U ⟶ V)
      (small_max.{u} (U ⟶ V)) inferInstance⟩
  letI : EssentiallySmall.{z} C := essentiallySmall_of_small_of_locallySmall C
  letI : ∀ V : Cᵒᵖ,
      HasLimitsOfShape (StructuredArrow V (equivSmallModel.{z} C).inverse.op)
        AddCommGrpCat.{z} := fun _ => HasLimitsOfShape.of_small _ _
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall J AddCommGrpCat.{z}

/-- AB5 for additive sheaves only needs sheafification; it does not use a
Grothendieck-category certificate or a bound on the universe of the site. -/
theorem ab5_of_hasSheafify
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{z}] :
    AB5OfSize.{z, z} (Sheaf J AddCommGrpCat.{z}) := by
  infer_instance

/-- Sequential colimits of additive sheaves exist as sheafifications of
presheaf colimits, independently of a Grothendieck-category certificate. -/
theorem hasSequentialColimits_of_hasSheafify
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{z}] :
    HasColimitsOfShape ℕ (Sheaf J AddCommGrpCat.{z}) := by
  infer_instance

/-- Sequential colimits of additive sheaves are exact because sheafification
is left exact and filtered colimits of abelian groups are exact. -/
theorem hasExactSequentialColimits_of_hasSheafify
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{z}] :
    HasExactColimitsOfShape ℕ (Sheaf J AddCommGrpCat.{z}) := by
  letI : AB5OfSize.{0, 0} (Sheaf J AddCommGrpCat.{z}) :=
    AB5OfSize_shrink.{0, 0, z, z} (Sheaf J AddCommGrpCat.{z})
  infer_instance

end CategoryTheory.AbelianSheaf
