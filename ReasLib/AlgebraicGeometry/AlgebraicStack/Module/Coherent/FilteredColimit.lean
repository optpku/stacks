module

public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.CategoryTheory.Subobject.Lattice
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.Category
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.Grothendieck
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Filtered colimits of coherent submodules

Coherent subobjects of a quasi-coherent module on a Noetherian algebraic stack form a filtered
diagram inside `QCoh X`, with the quasi-coherent module as its colimit.
Applying `QCoh.inclusion X` gives a colimit in all big-fppf module sheaves.
The resulting cocone components need not be monomorphisms in that ambient category.
For example, the internal inclusions `(1/n!)ℤ ⊆ ℚ` on `Spec ℤ` cease to be
monomorphisms after evaluation on nonflat objects such as `Spec 𝔽_p`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory GroupoidsOver
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]

/-- The coherent subobjects internal to `QCoh X` on a locally Noetherian stack. -/
def coherentSubobjects [IsLocallyNoetherian X]
    (F : QCoh X) : Set (Subobject F) :=
  {G | AlgebraicStack.IsCoherent (G : QCoh X).obj}

/-- A subobject belongs to `coherentSubobjects F` exactly when its underlying module is
coherent. -/
@[simp] theorem mem_coherentSubobjects [IsLocallyNoetherian X]
    (F : QCoh X) (G : Subobject F) :
    G ∈ coherentSubobjects F ↔ AlgebraicStack.IsCoherent (G : QCoh X).obj :=
  Iff.rfl

/-- The inclusion diagram of all coherent subobjects of a module. -/
def coherentSubobjectsDiagram [IsLocallyNoetherian X]
    (F : QCoh X) :
    (coherentSubobjects F) ⥤ QCoh X where
  obj G := (G.1 : QCoh X)
  map f := Subobject.ofLE _ _ f.le
  map_id G := by
    exact Subobject.ofLE_refl G.1
  map_comp f g := by
    exact (Subobject.ofLE_comp_ofLE _ _ _ f.le g.le).symm

/-- The cocone of canonical inclusions from coherent subobjects into the quasi-coherent module. -/
def coherentSubobjectsCocone [IsLocallyNoetherian X]
    (F : QCoh X) :
    Cocone (coherentSubobjectsDiagram F) where
  pt := F
  ι := {
    app := fun G => G.1.arrow
    naturality := by
      intro G H f
      exact Subobject.ofLE_arrow f.le
  }

/-- The object of the coherent-subobject diagram at an index is its underlying module. -/
@[simp] theorem coherentSubobjectsDiagram_obj [IsLocallyNoetherian X]
    (F : QCoh X) (G : coherentSubobjects F) :
    (coherentSubobjectsDiagram F).obj G =
      (G.1 : QCoh X) := rfl

/-- The map of the coherent-subobject diagram is the canonical inclusion map. -/
@[simp] theorem coherentSubobjectsDiagram_map [IsLocallyNoetherian X]
    (F : QCoh X)
    {G H : coherentSubobjects F} (f : G ⟶ H) :
    (coherentSubobjectsDiagram F).map f = Subobject.ofLE G.1 H.1 f.le := rfl

/-- The vertex of the coherent-subobject cocone is the quasi-coherent module. -/
@[simp] theorem coherentSubobjectsCocone_pt [IsLocallyNoetherian X]
    (F : QCoh X) :
    (coherentSubobjectsCocone F).pt = F := rfl

/-- The cocone component at a coherent subobject is its canonical inclusion. -/
@[simp] theorem coherentSubobjectsCocone_app [IsLocallyNoetherian X]
    (F : QCoh X) (G : coherentSubobjects F) :
    (coherentSubobjectsCocone F).ι.app G = G.1.arrow := rfl

/-- The coherent-subobject diagram sent to all big-fppf module sheaves. Its maps
are images of internal inclusions and need not be ambient monomorphisms. -/
def coherentSubobjectsDiagramInModules [IsLocallyNoetherian X] (F : QCoh X) :
    (coherentSubobjects F) ⥤ SheafOfModules.{u} (structureSheaf X) :=
  coherentSubobjectsDiagram F ⋙ QCoh.inclusion X

/-- The image of the internal canonical cocone under `QCoh.inclusion X`. -/
def coherentSubobjectsCoconeInModules [IsLocallyNoetherian X] (F : QCoh X) :
    Cocone (coherentSubobjectsDiagramInModules F) :=
  (QCoh.inclusion X).mapCocone (coherentSubobjectsCocone F)

@[simp] theorem coherentSubobjectsCoconeInModules_pt [IsLocallyNoetherian X]
    (F : QCoh X) : (coherentSubobjectsCoconeInModules F).pt = F.obj := rfl

/-- The ambient cocone component is the underlying map of the internal inclusion. -/
@[simp] theorem coherentSubobjectsCoconeInModules_app [IsLocallyNoetherian X]
    (F : QCoh X) (G : coherentSubobjects F) :
    (coherentSubobjectsCoconeInModules F).ι.app G =
      (QCoh.inclusion X).map G.1.arrow := rfl

/-- On a Noetherian algebraic stack, the coherent subobjects of a quasi-coherent module are
directed by inclusion and have supremum the whole module. -/
theorem coherentSubobjects_isDirectedColimit [IsNoetherian X]
    (F : QCoh X) :
    DirectedOn (· ≤ ·) (coherentSubobjects F) ∧
      IsLUB (coherentSubobjects F) (⊤ : Subobject F) :=
  sorry

/-- On a Noetherian algebraic stack, every quasi-coherent module is a small filtered colimit of
coherent modules. -/
theorem isCoherent_ind [IsNoetherian X]
    (F : SheafOfModules.{u} (structureSheaf X)) [F.IsQuasicoherent] :
    (coherentModuleProperty X).ind.{u} F :=
  sorry

/-- The coherent-subobject inclusion diagram is filtered and its canonical cocone is a colimit. -/
theorem coherentSubobjects_isFilteredColimit [IsNoetherian X]
    (F : QCoh X) :
    CategoryTheory.IsFiltered (coherentSubobjects F) ∧
      Nonempty (CategoryTheory.Limits.IsColimit (coherentSubobjectsCocone F)) :=
  sorry

/-- The internal coherent-subobject colimit remains a colimit in all big-fppf
module sheaves because `QCoh.inclusion X` preserves colimits. No ambient
monomorphism assumption is made on its components. -/
theorem coherentSubobjects_isFilteredColimit_inModules [IsNoetherian X]
    (F : QCoh X) :
    CategoryTheory.IsFiltered (coherentSubobjects F) ∧
      Nonempty (IsColimit (coherentSubobjectsCoconeInModules F)) := by
  obtain ⟨hfiltered, ⟨hc⟩⟩ := coherentSubobjects_isFilteredColimit F
  exact ⟨hfiltered, ⟨isColimitOfPreserves (QCoh.inclusion X) hc⟩⟩

end AlgebraicGeometry.AlgebraicStack
