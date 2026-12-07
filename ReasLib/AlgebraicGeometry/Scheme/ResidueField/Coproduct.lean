module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Residue-field point coproducts

This module defines the coproduct of the spectra of the residue fields at a specified set of
points of a scheme, together with its canonical morphism to the scheme.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The coproduct of the spectra of the residue fields of the points of `E ⊆ X`. -/
noncomputable def pointSpectrumCoproduct (X : Scheme.{u}) (E : Set X) : Scheme.{u} :=
  ∐ fun x : E ↦ Spec (X.residueField x.1)

/-- The canonical morphism from the coproduct of the residue-field spectra over `E` to `X`. -/
noncomputable def pointSpectrumCoproductTo (X : Scheme.{u}) (E : Set X) :
    pointSpectrumCoproduct X E ⟶ X :=
  Limits.Sigma.desc (fun x : E ↦ X.fromSpecResidueField x.1)

/-- The residue-field point coproduct morphism is the descent map of its canonical legs. -/
theorem pointSpectrumCoproductTo_def (X : Scheme.{u}) (E : Set X) :
    pointSpectrumCoproductTo X E =
      Limits.Sigma.desc (fun x : E ↦ X.fromSpecResidueField x.1) := rfl

/-- The `x`-th leg of the residue-field point coproduct morphism is the canonical morphism
from the spectrum of the residue field at `x`. -/
@[simp, reassoc]
theorem pointSpectrumCoproductTo_ι (X : Scheme.{u}) (E : Set X) (x : E) :
    Limits.Sigma.ι
        (fun x : E ↦
          Spec (X.residueField x.1)) x ≫
      pointSpectrumCoproductTo X E =
        X.fromSpecResidueField x.1 := by
  simpa [pointSpectrumCoproductTo_def] using
    (Limits.Sigma.ι_desc (fun x : E ↦ X.fromSpecResidueField x.1) x)

section

-- Component indices use definitional equalities of the underlying point maps.
set_option backward.isDefEq.respectTransparency false

/-- The canonical map on residue-field coproducts induced by a morphism carrying `E` into
`F`. The residue-field map is contravariant, and `Spec.map` reverses it again. -/
noncomputable def pointSpectrumCoproductMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    {E : Set X} {F : Set Y} (hf : Set.MapsTo f E F) :
    pointSpectrumCoproduct X E ⟶ pointSpectrumCoproduct Y F :=
  Limits.Sigma.desc fun x : E ↦
    Spec.map (f.residueFieldMap x.1) ≫
      Limits.Sigma.ι (fun y : F ↦ Spec (Y.residueField y.1)) ⟨f x.1, hf x.2⟩

/-- The map on the `x`-th component is induced by the residue-field map at `x`. -/
@[simp, reassoc]
theorem pointSpectrumCoproductMap_ι {X Y : Scheme.{u}} (f : X ⟶ Y)
    {E : Set X} {F : Set Y} (hf : Set.MapsTo f E F) (x : E) :
    Limits.Sigma.ι (fun x : E ↦ Spec (X.residueField x.1)) x ≫
        pointSpectrumCoproductMap f hf =
      Spec.map (f.residueFieldMap x.1) ≫
        Limits.Sigma.ι (fun y : F ↦ Spec (Y.residueField y.1)) ⟨f x.1, hf x.2⟩ := by
  apply Limits.Sigma.ι_desc

/-- The point coproduct map commutes with the structure arrows to the schemes. -/
@[reassoc]
theorem pointSpectrumCoproductMap_to {X Y : Scheme.{u}} (f : X ⟶ Y)
    {E : Set X} {F : Set Y} (hf : Set.MapsTo f E F) :
    pointSpectrumCoproductMap f hf ≫ pointSpectrumCoproductTo Y F =
      pointSpectrumCoproductTo X E ≫ f := by
  dsimp only [pointSpectrumCoproductMap, pointSpectrumCoproductTo, pointSpectrumCoproduct]
  apply Limits.Sigma.hom_ext
  intro x
  simp only [Limits.Sigma.ι_desc_assoc, Category.assoc, Limits.Sigma.ι_desc]
  exact f.SpecMap_residueFieldMap_fromSpecResidueField x.1

/-- The map is independent of the proof that the points land in the target set. -/
theorem pointSpectrumCoproductMap_congr {X Y : Scheme.{u}} (f : X ⟶ Y)
    {E : Set X} {F : Set Y} (hf hf' : Set.MapsTo f E F) :
    pointSpectrumCoproductMap f hf = pointSpectrumCoproductMap f hf' := rfl

/-- Identity morphisms induce identity maps, for any proof of `MapsTo`. -/
@[simp]
theorem pointSpectrumCoproductMap_id (X : Scheme.{u}) (E : Set X)
    (hf : Set.MapsTo (𝟙 X) E E) :
    pointSpectrumCoproductMap (𝟙 X) hf = 𝟙 (pointSpectrumCoproduct X E) := by
  dsimp only [pointSpectrumCoproductMap, pointSpectrumCoproduct]
  apply Limits.Sigma.hom_ext
  intro x
  simp only [Limits.Sigma.ι_desc, Scheme.residueFieldMap_id, Category.comp_id]
  change Spec.map (𝟙 (X.residueField x.1)) ≫
    Limits.Sigma.ι (fun y : E ↦ Spec (X.residueField y.1)) x = _
  rw [Spec.map_id, Category.id_comp]

/-- Composition of scheme morphisms induces composition of point coproduct maps.
The proof for the composite may be chosen independently of those for the factors. -/
theorem pointSpectrumCoproductMap_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {E : Set X} {F : Set Y} {G : Set Z} (hf : Set.MapsTo f E F)
    (hg : Set.MapsTo g F G) (hfg : Set.MapsTo (f ≫ g) E G) :
    pointSpectrumCoproductMap (f ≫ g) hfg =
      pointSpectrumCoproductMap f hf ≫ pointSpectrumCoproductMap g hg := by
  dsimp only [pointSpectrumCoproductMap, pointSpectrumCoproduct]
  apply Limits.Sigma.hom_ext
  intro x
  simp only [Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc, Scheme.residueFieldMap_comp,
    Spec.map_comp, Category.assoc]
  rfl

end

end AlgebraicGeometry

end
