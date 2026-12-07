module

public import ReasLib.AlgebraicGeometry.Scheme.ResidueField.Coproduct

/-!
# Generic-point residue-field coproducts

This module defines the coproduct of the spectra of the residue fields at the
generic points of a scheme, together with its canonical morphism to the scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The coproduct of the spectra of the residue fields of the generic points of `X`. -/
noncomputable def genericPointSpectrumCoproduct (X : Scheme.{u}) : Scheme.{u} :=
  pointSpectrumCoproduct X (genericPoints X)

/-- The canonical morphism from the generic-point residue-field coproduct to `X`. -/
noncomputable def genericPointSpectrumCoproductTo (X : Scheme.{u}) :
    genericPointSpectrumCoproduct X ⟶ X :=
  pointSpectrumCoproductTo X (genericPoints X)

/-- The generic-point coproduct map is the coproduct descent map of the residue-field legs. -/
theorem genericPointSpectrumCoproductTo_def (X : Scheme.{u}) :
    genericPointSpectrumCoproductTo X =
      Limits.Sigma.desc (fun η : genericPoints X ↦ X.fromSpecResidueField η.1) := rfl

/-- The `η`-th coproduct leg of `genericPointSpectrumCoproductTo X`. -/
@[simp, reassoc]
theorem genericPointSpectrumCoproductTo_ι (X : Scheme.{u}) (η : genericPoints X) :
    Limits.Sigma.ι
        (fun η : genericPoints X ↦
          Spec (X.residueField η.1)) η ≫
      genericPointSpectrumCoproductTo X =
        X.fromSpecResidueField η.1 := by
  simpa [genericPointSpectrumCoproduct, genericPointSpectrumCoproductTo] using
    pointSpectrumCoproductTo_ι X (genericPoints X) η

/-- The point coproduct map specialized to the generic points. No finiteness hypothesis
or base scheme is needed. -/
noncomputable def genericPointSpectrumCoproductMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : Set.MapsTo f (genericPoints X) (genericPoints Y)) :
    genericPointSpectrumCoproduct X ⟶ genericPointSpectrumCoproduct Y :=
  pointSpectrumCoproductMap f hf

/-- Computation on a generic-point component. -/
@[simp, reassoc]
theorem genericPointSpectrumCoproductMap_ι {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : Set.MapsTo f (genericPoints X) (genericPoints Y)) (η : genericPoints X) :
    Limits.Sigma.ι (fun η : genericPoints X ↦ Spec (X.residueField η.1)) η ≫
        genericPointSpectrumCoproductMap f hf =
      Spec.map (f.residueFieldMap η.1) ≫
        Limits.Sigma.ι (fun ξ : genericPoints Y ↦ Spec (Y.residueField ξ.1))
          ⟨f η.1, hf η.2⟩ :=
  pointSpectrumCoproductMap_ι f hf η

/-- Compatibility with the structure arrows, distinct from the composition law. -/
@[reassoc]
theorem genericPointSpectrumCoproductMap_to {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : Set.MapsTo f (genericPoints X) (genericPoints Y)) :
    genericPointSpectrumCoproductMap f hf ≫ genericPointSpectrumCoproductTo Y =
      genericPointSpectrumCoproductTo X ≫ f :=
  pointSpectrumCoproductMap_to f hf

/-- Independence of the `MapsTo` proof. -/
theorem genericPointSpectrumCoproductMap_congr {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf hf' : Set.MapsTo f (genericPoints X) (genericPoints Y)) :
    genericPointSpectrumCoproductMap f hf = genericPointSpectrumCoproductMap f hf' := rfl

/-- Identity law for the generic-point specialization. -/
@[simp]
theorem genericPointSpectrumCoproductMap_id (X : Scheme.{u})
    (hf : Set.MapsTo (𝟙 X) (genericPoints X) (genericPoints X)) :
    genericPointSpectrumCoproductMap (𝟙 X) hf = 𝟙 (genericPointSpectrumCoproduct X) :=
  pointSpectrumCoproductMap_id X (genericPoints X) hf

/-- Genuine composition law for the generic-point specialization. -/
theorem genericPointSpectrumCoproductMap_comp {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Set.MapsTo f (genericPoints X) (genericPoints Y))
    (hg : Set.MapsTo g (genericPoints Y) (genericPoints Z))
    (hfg : Set.MapsTo (f ≫ g) (genericPoints X) (genericPoints Z)) :
    genericPointSpectrumCoproductMap (f ≫ g) hfg =
      genericPointSpectrumCoproductMap f hf ≫ genericPointSpectrumCoproductMap g hg :=
  pointSpectrumCoproductMap_comp f g hf hg hfg

end AlgebraicGeometry
