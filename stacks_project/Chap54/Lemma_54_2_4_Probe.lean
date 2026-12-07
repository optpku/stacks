module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.PurelyInseparableTrace
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
open AlgebraicGeometry.Scheme.PurelyInseparableTrace

noncomputable section

/-- The canonical trace-map specification unfolds to the generic-stalk extension equation. -/
theorem StacksProject.Chap54.canonicalTraceMapSpec_iff
    (p : ℕ) [Fact p.Prime]
    (S : SchemeOverField (ZMod p)) (X Y : Over S.left)
    [IsNoetherian X.left] [IsNoetherian Y.left]
    [IsIntegral X.left] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] [IsDominant f.left]
    (hX : X.left.isNormal) (hY : Y.left.isNormal)
    (h_pi : (f.left.functionFieldMap
      f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
    (h_degree : f.left.inducedFunctionFieldDegree = p)
    (i : ℕ) (h_i : 1 ≤ i)
    [SheafOfModules.IsCoherent (Ω[X.hom.toShHom])]
    (φ : sourceModule p S X Y f i ⟶ targetModule p S X i) :
    canonicalTraceMapSpec p S X Y f hX hY h_pi h_degree i h_i φ ↔
      RingedSpace.moduleStalkHom (genericPoint X.left) φ =
        genericTrace hX hY h_pi h_degree h_i ≫
          RingedSpace.moduleStalkHom (genericPoint X.left)
            (Scheme.Modules.toReflexiveHull
              ((Λ[i] Ω[X.hom.toShHom]) : X.left.Modules)) := Iff.rfl

/- Lemma 54.2.4 -/
@[stacks 0AX6] #check
  (AlgebraicGeometry.Scheme.PurelyInseparableTrace.traceMap :
    ∀ (p : ℕ) [Fact p.Prime]
      (S : SchemeOverField (ZMod p))
      (X Y : Over S.left)
      [IsNoetherian X.left] [IsNoetherian Y.left]
      [IsIntegral X.left] [IsIntegral Y.left]
      (f : Y ⟶ X) [IsFinite f.left] [IsDominant f.left]
      (hX : X.left.isNormal) (hY : Y.left.isNormal)
      (h_pi : (f.left.functionFieldMap
        f.left.map_genericPoint_eq_of_isDominant).IsPurelyInseparable)
      (h_degree : f.left.inducedFunctionFieldDegree = p)
      (i : ℕ) (h_i : 1 ≤ i)
      [SheafOfModules.IsCoherent (Ω[X.hom.toShHom])],
      sourceModule p S X Y f i ⟶ targetModule p S X i)

end
