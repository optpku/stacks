module

public import ReasLib.CategoryTheory.Sites.Topos.InternalModule
public import ReasLib.CategoryTheory.Sites.Topos.Morphism
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u₀ v₀ u₁ v₁ w

namespace CategoryTheory.Sheaf

/-- Compatible sections are precisely maps from the constant singleton sheaf. -/
noncomputable def sectionsTerminalHomEquiv
    {C : Type u₀} [Category.{v₀} C] {J : GrothendieckTopology C}
    (F : Sheaf J (Type w)) :
    F.obj.sections ≃ (Sheaf.terminal J Types.isTerminalPUnit ⟶ F) where
  toFun s := ⟨F.obj.sectionsEquivHom PUnit s⟩
  invFun h := (F.obj.sectionsEquivHom PUnit).symm h.hom
  left_inv s := (F.obj.sectionsEquivHom PUnit).left_inv s
  right_inv h := by
    apply ObjectProperty.hom_ext
    exact (F.obj.sectionsEquivHom PUnit).right_inv h.hom

end CategoryTheory.Sheaf

namespace CategoryTheory.MorphismOfTopoiIn

variable {C₀ : Type u₀} [Category.{v₀} C₀] {J₀ : GrothendieckTopology C₀}
variable {C₁ : Type u₁} [Category.{v₁} C₁] {J₁ : GrothendieckTopology C₁}
variable (f : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, w} J₀ J₁)

/-- The canonical direct-image global-section equivalence. Its maps are
adjoint transposes transported through the terminal-object comparison. -/
noncomputable def pushforwardSectionsEquiv (F : Sheaf J₁ (Type w)) :
    (f.pushforward.obj F).obj.sections ≃ F.obj.sections where
  toFun s := (Sheaf.sectionsTerminalHomEquiv F).symm
    (f.inverseImageTerminalIso.inv ≫
      (f.adjunction.homEquiv _ _).symm
        (Sheaf.sectionsTerminalHomEquiv (f.pushforward.obj F) s))
  invFun s := (Sheaf.sectionsTerminalHomEquiv (f.pushforward.obj F)).symm
    ((f.adjunction.homEquiv _ _)
      (f.inverseImageTerminalIso.hom ≫ Sheaf.sectionsTerminalHomEquiv F s))
  left_inv s := by
    apply (Sheaf.sectionsTerminalHomEquiv (f.pushforward.obj F)).injective
    change Sheaf.sectionsTerminalHomEquiv (f.pushforward.obj F)
      ((Sheaf.sectionsTerminalHomEquiv (f.pushforward.obj F)).symm _) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp, Equiv.apply_symm_apply]
  right_inv s := by
    apply (Sheaf.sectionsTerminalHomEquiv F).injective
    change Sheaf.sectionsTerminalHomEquiv F
      ((Sheaf.sectionsTerminalHomEquiv F).symm _) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]


/-- Direct-image global sections commute with morphisms of sheaves. -/
theorem pushforwardSectionsEquiv_naturality
    {F G : Sheaf J₁ (Type w)} (g : F ⟶ G)
    (s : (f.pushforward.obj F).obj.sections) :
    f.pushforwardSectionsEquiv G
        ((Functor.sectionsFunctor _).map (f.pushforward.map g).hom s) =
      (Functor.sectionsFunctor _).map g.hom (f.pushforwardSectionsEquiv F s) := by
  apply (Sheaf.sectionsTerminalHomEquiv G).injective
  change Sheaf.sectionsTerminalHomEquiv G
      ((Sheaf.sectionsTerminalHomEquiv G).symm _) = _
  rw [Equiv.apply_symm_apply]
  change _ = Sheaf.sectionsTerminalHomEquiv F (f.pushforwardSectionsEquiv F s) ≫ g
  change _ = Sheaf.sectionsTerminalHomEquiv F
    ((Sheaf.sectionsTerminalHomEquiv F).symm _) ≫ g
  rw [Equiv.apply_symm_apply, Category.assoc]
  congr 1
  change (f.adjunction.homEquiv _ _).symm
    (Sheaf.sectionsTerminalHomEquiv (f.pushforward.obj F) s ≫ f.pushforward.map g) = _
  exact f.adjunction.homEquiv_naturality_right_symm _ _

end CategoryTheory.MorphismOfTopoiIn
