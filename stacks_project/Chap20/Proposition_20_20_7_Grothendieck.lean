module

public import ReasLib.Topology.Sheaf.Cohomology.Noetherian
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat

/- Proposition 20.20.7 (Grothendieck): if `X` is a Noetherian topological space of Krull
dimension at most `d`, then every abelian sheaf on `X` has vanishing global cohomology in degrees
strictly larger than `d`. -/
@[stacks 02UZ] #check
  (CategoryTheory.Sheaf.isZero_higherCohomology_of_noetherianSpace_of_topologicalKrullDim_le :
    ∀ {X : TopCat.{u}} [NoetherianSpace X]
      [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
      [HasExt.{u} (X.Sheaf AddCommGrpCat.{u})] (d : ℕ),
      topologicalKrullDim X ≤ d →
        ∀ (F : X.Sheaf AddCommGrpCat.{u}) {p : ℕ}, d < p →
          IsZero (F.H' p (⊤ : Opens X)))
