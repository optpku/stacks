module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale

universe u

/- Lemma 59.39.4: if `f : X ⟶ S` is universally submersive and the geometric fibres of `f` are
connected, then for every sheaf `F` on `S_étale` one has
`Γ(S, F) = Γ(X, f_small⁻¹ F)`, as bijectivity of `restrictGlobalSection`. -/
-- The printed statement is false: in characteristic 2, Spec k[t,1/t] → Spec {g ∈ k[t] | g(0) = g(1)} is submersive but does not descend sections of z²+z=t²+t.
@[stacks 0EZK] #check
  (AlgebraicGeometry.Scheme.Etale.restrictGlobalSection_bijective_of_submersive_geometricallyConnected :
    ∀ {X S : Scheme.{u}} (f : X ⟶ S) [UniversallySubmersive f]
      (h_geomConnected : ∀ y : S, GeometricallyConnected (f.fiberToSpecResidueField y))
      [HasWeakSheafify S.smallEtaleTopology (Type (u + 1))]
      [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
      [∀ P : S.Etaleᵒᵖ ⥤ Type (u + 1),
        (smallEtalePullback f).op.HasLeftKanExtension P]
      (F : Sheaf S.smallEtaleTopology (Type (u + 1))),
      Function.Bijective (restrictGlobalSection f F))
