module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal
public import ReasLib.CategoryTheory.Abelian.KernelSubobject.Quotient

/-! # The module cokernel of a kernel ideal

The epimorphism hypothesis is imposed on the specified module map, not on the map of rings.
This comparison is distinct from the existing quotient comparison of ring sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.KernelIdeal

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {A Q : Sheaf J CommRingCat.{w}} (π : A ⟶ Q)

/-- The actual module cokernel comparison for the specified module epimorphism. -/
def moduleCokernelIso [Epi (map π)] :
    cokernel (ι π) ≅ (SheafOfModules.pushforward (ringedSiteStructureMap π)).obj
      (SheafOfModules.unit (ringSheaf J Q)) :=
  Abelian.kernelSubobjectCokernelIso (map π)

/-- The comparison carries the native cokernel projection to `map π`. -/
@[reassoc (attr := simp)]
theorem π_comp_moduleCokernelIso_hom [Epi (map π)] :
    cokernel.π (ι π) ≫ (moduleCokernelIso π).hom = map π :=
  Abelian.π_comp_kernelSubobjectCokernelIso_hom (map π)

/-- The universal descent map from a module cokernel comparison target. -/
def moduleCokernelDesc [Epi (map π)]
    {M : SheafOfModules (ringSheaf J A)}
    (g : unitModule J A ⟶ M) (h : ι π ≫ g = 0) :
    (SheafOfModules.pushforward (ringedSiteStructureMap π)).obj
      (SheafOfModules.unit (ringSheaf J Q)) ⟶ M :=
  (moduleCokernelIso π).inv ≫ cokernel.desc (ι π) g h

@[reassoc (attr := simp)]
theorem map_comp_moduleCokernelDesc [Epi (map π)]
    {M : SheafOfModules (ringSheaf J A)}
    (g : unitModule J A ⟶ M) (h : ι π ≫ g = 0) :
    map π ≫ moduleCokernelDesc π g h = g := by
  dsimp only [moduleCokernelDesc]
  rw [← π_comp_moduleCokernelIso_hom π, Category.assoc,
    Iso.hom_inv_id_assoc, cokernel.π_desc]

theorem moduleCokernelDesc_unique [Epi (map π)]
    {M : SheafOfModules (ringSheaf J A)}
    (g : unitModule J A ⟶ M) (h : ι π ≫ g = 0)
    (k : (SheafOfModules.pushforward (ringedSiteStructureMap π)).obj
      (SheafOfModules.unit (ringSheaf J Q)) ⟶ M)
    (hk : map π ≫ k = g) :
    k = moduleCokernelDesc π g h := by
  apply (cancel_epi (map π)).1
  calc
    map π ≫ k = g := hk
    _ = map π ≫ moduleCokernelDesc π g h :=
      (map_comp_moduleCokernelDesc π g h).symm

end SheafOfModules.RingedSite.KernelIdeal
