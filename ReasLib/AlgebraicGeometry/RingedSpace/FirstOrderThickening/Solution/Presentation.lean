module

public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Solution.AlgebraExtension
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Ext

/-!
# Presentation chart of a square-zero identity-diagram ringed-space extension

A locally surjective polynomial evaluation arising from a commutative triangle
`E ⟶ i⁻¹𝒪_{X'} ⟶ 𝒪_X` presents `NL[f]` by the two-term complex of
`f⁻¹𝒪_S[E]`. The lift to `i⁻¹𝒪_{X'}` induces the conormal map `J / J² ⟶ 𝒢`
whose `Ext¹` class is the class of the extension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Thickening
open AlgebraicGeometry.RingedSpace.Thickening.Solution
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.NaiveCotangent
open TopologicalSpace
open scoped AlgebraicGeometry DerivedExt RingedSpaceDerivedPullback
open scoped CategoryTheory.Sheaf.FreeAlgebra

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening
namespace Solution

set_option backward.isDefEq.respectTransparency false

variable {S X : RingedSpace.{u}} {f : X ⟶ S} {G : X.Modules}

/-- Assignment of generators to `𝒪_X` obtained by composing a lift
`α' : E ⟶ i⁻¹𝒪_{X'}` with the underlying map of `sol.i^♯`. -/
def assignOf (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol)) :
    E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f) :=
  α' ≫ (sheafForget (Opens.grothendieckTopology X)).map
    (inverseImageStructureSheafHomComm sol.i)

/-- `assignOf` is postcomposition of the lift `α'` with the underlying map of `sol.i^♯`. -/
theorem assignOf_eq (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol)) :
    assignOf sol E α' =
      α' ≫ (sheafForget (Opens.grothendieckTopology X)).map
        (inverseImageStructureSheafHomComm sol.i) := rfl

/-- Evaluation `f⁻¹𝒪_S[E] ⟶ 𝒪_X` determined by an assignment of generators to `𝒪_X`. -/
abbrev eval (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f)) :
    FreeAlgebra.underlying
      ((TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj S.sheaf) E ⟶ X.sheaf :=
  (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right

/-- `eval` is the underlying ring map of free-algebra evaluation at `α`. -/
theorem eval_eq_evaluation (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f)) :
    eval E α = (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right := rfl

/-- Coefficient map `f⁻¹𝒪_S ⟶ i⁻¹𝒪_{X'}` of the identity-diagram extension. -/
def structureMap (sol : Solution (𝟙 S) f G (zeroKernelMap f G)) :
    (TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj S.sheaf ⟶ inverseImageX' sol :=
  (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
      (congrArg (fun k : X ⟶ S ↦ k.hom.base)
        (Category.comp_id f).symm)).hom.app S.sheaf ≫
    (inverseImageS'IsoComposite sol).inv ≫ inverseImageS'ToX' sol

/-- `structureMap` identifies `f⁻¹𝒪_S` with `(f ≫ 𝟙 S)⁻¹𝒪_S` and then uses
`inverseImageS'ToX'`. -/
theorem structureMap_spec (sol : Solution (𝟙 S) f G (zeroKernelMap f G)) :
    structureMap sol =
      (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
          (congrArg (fun k : X ⟶ S ↦ k.hom.base)
            (Category.comp_id f).symm)).hom.app S.sheaf ≫
        (inverseImageS'IsoComposite sol).inv ≫ inverseImageS'ToX' sol := rfl

/-- Evaluation `f⁻¹𝒪_S[E] ⟶ i⁻¹𝒪_{X'}` determined by a lift of generators. -/
abbrev eval' (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol)) :
    FreeAlgebra.underlying
      ((TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj S.sheaf) E ⟶
      inverseImageX' sol :=
  (FreeAlgebra.evaluation (Under.mk (structureMap sol)) E α').right

/-- `eval'` is the underlying ring map of free-algebra evaluation at `α'`. -/
theorem eval'_eq_evaluation (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol)) :
    eval' sol E α' = (FreeAlgebra.evaluation (Under.mk (structureMap sol)) E α').right := rfl

/-- If the triangle `α' ≫ forget(sol.i^♯) = α` commutes, then `eval' ≫ sol.i^♯ = eval`. -/
theorem eval'_comp_proj (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))
    (hα : assignOf sol E α' = α) :
    eval' sol E α' ≫ inverseImageStructureSheafHomComm sol.i = eval E α := sorry

/-- The coefficient map and polynomial evaluation commute. -/
theorem presentationHom_baseSq (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))
    (hα : assignOf sol E α' = α) :
    FreeAlgebra.base ((TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj S.sheaf) E ≫
      eval' sol E α' = structureMap sol ≫ 𝟙 (inverseImageX' sol) := by
  exact (FreeAlgebra.evaluation_base (Under.mk (structureMap sol)) E α').trans
    (Category.comp_id _).symm

/-- Polynomial evaluation commutes with reduction to the given assignment. -/
theorem presentationHom_targetSq (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))
    (hα : assignOf sol E α' = α) :
    (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right ≫ 𝟙 X.sheaf =
      eval' sol E α' ≫ inverseImageStructureSheafHomComm sol.i := by
  exact (Category.comp_id _).trans (eval'_comp_proj sol E α' α hα).symm

/-- Presentation morphism from the polynomial presentation of `f` to the thickening
`sol.i`, determined by a triangle of generators. -/
def presentationHom (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))
    (hα : assignOf sol E α' = α) :
    Presentation.Hom
      (FreeAlgebra.base ((TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj S.sheaf) E)
      (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right
      (𝟙 (inverseImageX' sol)) (inverseImageStructureSheafHomComm sol.i) where
  base := structureMap sol
  middle := eval' sol E α'
  target := 𝟙 X.sheaf
  baseSq := ⟨(presentationHom_baseSq sol E α' α hα).symm⟩
  targetSq := ⟨(presentationHom_targetSq sol E α' α hα).symm⟩

/-- The base map of `presentationHom` is the coefficient map of the solution. -/
theorem presentationHom_base (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))
    (hα : assignOf sol E α' = α) :
    (presentationHom sol E α' α hα).base = structureMap sol := rfl

/-- The middle map of `presentationHom` is evaluation at the lift `α'`. -/
theorem presentationHom_middle (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))
    (hα : assignOf sol E α' = α) :
    (presentationHom sol E α' α hα).middle = eval' sol E α' := rfl

/-- Degree `-1` of the presentation map, as a map into the conormal sheaf of `sol.i`. -/
def presentationConormal (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))
    (hα : assignOf sol E α' = α) :
    (Presentation.ofGenerators (B := inverseImageStructureSheafUnder f) E α).X (-1) ⟶ Hom.conormalSheaf sol.i :=
  ((extendComplexIdIso X.sheaf).inv.app (Presentation.ofGenerators (B := inverseImageStructureSheafUnder f) E α) ≫
    Presentation.Hom.map (presentationHom sol E α' α hα)).f (-1)

/-- `presentationConormal` is degree `-1` of the presentation map. -/
theorem presentationConormal_spec (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))
    (hα : assignOf sol E α' = α) :
    presentationConormal sol E α' α hα =
      ((extendComplexIdIso X.sheaf).inv.app (Presentation.ofGenerators (B := inverseImageStructureSheafUnder f) E α) ≫
        Presentation.Hom.map (presentationHom sol E α' α hα)).f (-1) := rfl

/-- The map `J / J² ⟶ 𝒢` induced by the lift `α'` through the presentation morphism. -/
def conormalHom (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))
    (hα : assignOf sol E α' = α) :
    (Presentation.ofGenerators (B := inverseImageStructureSheafUnder f) E α).X (-1) ⟶ G :=
  presentationConormal sol E α' α hα ≫
    conormalToIdeal sol ≫ sol.kernelIso.hom

/-- `conormalHom` is degree `-1` of the presentation map, followed by the square-zero
conormal identification with `𝒢`. -/
theorem conormalHom_spec (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))
    (hα : assignOf sol E α' = α) :
    conormalHom sol E α' α hα =
      presentationConormal sol E α' α hα ≫
        conormalToIdeal sol ≫ sol.kernelIso.hom := rfl

/-- The `Ext¹` class of `conormalHom` on the presentation model `NL(α)`. -/
def presentationExtClass (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))
    (hα : assignOf sol E α' = α) :=
  SheafOfModules.RingedSite.NaiveCotangent.conormalHomClass
    (inverseImageStructureSheafUnder f).hom G E α (conormalHom sol E α' α hα)

/-- `presentationExtClass` is `conormalHomClass` of `conormalHom`. -/
theorem presentationExtClass_def (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))
    (hα : assignOf sol E α' = α) :
    presentationExtClass sol E α' α hα =
      SheafOfModules.RingedSite.NaiveCotangent.conormalHomClass
        (inverseImageStructureSheafUnder f).hom G E α
        (conormalHom sol E α' α hα) := rfl

/-- The `Ext¹` class of the extension on `NL[f]`, obtained by transporting
`presentationExtClass` along the derived presentation comparison. -/
def extClass (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))
    [Sheaf.IsLocallySurjective
      (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right]
    (hα : assignOf sol E α' = α) :
    Ext⁽(1 : ℤ)⁾((DerivedCategory.Q (C := X.Modules)).obj NL[f],
      (DerivedCategory.Q (C := X.Modules)).obj ((CochainComplex.singleFunctor X.Modules 0).obj G)) :=
  (Presentation.derivedComparisonIso E α).inv ≫ presentationExtClass sol E α' α hα

/-- Transporting `extClass` along the derived comparison recovers `presentationExtClass`. -/
theorem extClass_spec (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))
    [Sheaf.IsLocallySurjective
      (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right]
    (hα : assignOf sol E α' = α) :
    Presentation.derivedComparison E α ≫ extClass sol E α' α hα =
      presentationExtClass sol E α' α hα := by
  change Presentation.derivedComparison E α ≫
    (Presentation.derivedComparisonInv E α ≫ presentationExtClass sol E α' α hα) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k ↦ k ≫ presentationExtClass sol E α' α hα)
      (Presentation.derivedComparison_comp_derivedComparisonInv E α)).trans
        (Category.id_comp _))

/-- A locally surjective lift of generators to a square-zero extension induces a locally
surjective polynomial evaluation on the quotient. -/
theorem eval_assignOf_isLocallySurjective
    (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol))
    [Sheaf.IsLocallySurjective α'] :
    Sheaf.IsLocallySurjective (eval E (assignOf sol E α')) := sorry

/-- Underlying sheaf of sets of the inverse image `i⁻¹𝒪_{X'}`. -/
abbrev underlyingSets (sol : Solution (𝟙 S) f G (zeroKernelMap f G)) :
    Sheaf (Opens.grothendieckTopology X) (Type u) :=
  (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol)

/-- The identity assignment of the underlying sheaf of sets of `i⁻¹𝒪_{X'}`. -/
abbrev underlyingAssign' (sol : Solution (𝟙 S) f G (zeroKernelMap f G)) :
    underlyingSets sol ⟶
      (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol) :=
  𝟙 _

/-- Evaluation on the underlying sheaf of sets of the extension, reduced along its
projection, is locally surjective. -/
theorem underlying_eval_isLocallySurjective
    (sol : Solution (𝟙 S) f G (zeroKernelMap f G)) :
    Sheaf.IsLocallySurjective
      (eval (underlyingSets sol)
        (assignOf sol (underlyingSets sol) (underlyingAssign' sol))) := by
  exact eval_assignOf_isLocallySurjective sol (underlyingSets sol) (underlyingAssign' sol)

/-- The class determined by a lifted polynomial presentation is the negative of the inverse
obstruction chart at the split extension. Indeed, `compare` puts its first argument at the
back, and `mapObstruction` uses back minus front. Thus the inverse chart of `sol` is
`obstruction (trivialSolution f G) sol`, the negative of its conormal class as in Stacks,
Remark 0GQ0. -/
theorem extClass_eq_extensionEquiv_symm
    (sol : Solution (𝟙 S) f G (zeroKernelMap f G))
    (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α' : E ⟶ (sheafForget (Opens.grothendieckTopology X)).obj (inverseImageX' sol))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))
    [Sheaf.IsLocallySurjective
      (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right]
    (hα : assignOf sol E α' = α) :
    extClass sol E α' α hα = -((extensionEquiv f G).symm (isoClassMk sol)) := sorry


/-! Polynomial generators lifted to an actual identity-base solution by a fiber product.
This is the second enlargement in the proof of Stacks, choices-ringed-spaces;
it is separate from the `E ×_Ω H` enlargement used to obtain a representative. -/
namespace BasedPresentation

variable (S0 : Solution (𝟙 S) f G (zeroKernelMap f G))
variable (E : Sheaf (Opens.grothendieckTopology X) (Type u))
variable (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))

/-- The pullback gives actual pairs of generators and lifts, without selecting lifts. -/
def generators := Limits.pullback α
  ((sheafForget (Opens.grothendieckTopology X)).map
    (inverseImageStructureSheafHomComm S0.i))

/-- The specified lift is the second projection. -/
def lift : generators S0 E α ⟶ underlyingSets S0 := Limits.pullback.snd _ _

/-- Reduction of the lifted generators. -/
def assignment : generators S0 E α ⟶
    FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f) :=
  Limits.pullback.fst _ _ ≫ α

/-- The pullback square supplies the required triangle of generators. -/
theorem assignOf_lift : assignOf S0 _ (lift S0 E α) = assignment S0 E α :=
  (Limits.pullback.condition).symm

/-- Comparison with the original polynomial presentation, induced by the first projection. -/
def comparisonHom :
    Presentation.Hom
      (FreeAlgebra.base _ (generators S0 E α))
      (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f)
        (generators S0 E α) (assignment S0 E α)).right
      (FreeAlgebra.base _ E)
      (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right where
  base := 𝟙 _
  middle := (FreeAlgebra.evaluation
    (Under.mk (FreeAlgebra.base _ E)) (generators S0 E α)
    (Limits.pullback.fst _ _ ≫ FreeAlgebra.generator _ E)).right
  target := 𝟙 _
  baseSq := ⟨by
    rw [Category.id_comp]
    exact (FreeAlgebra.evaluation_base (Under.mk (FreeAlgebra.base _ E))
      (generators S0 E α) (Limits.pullback.fst _ _ ≫ FreeAlgebra.generator _ E)).symm⟩
  targetSq := ⟨by
    rw [Category.comp_id]
    apply FreeAlgebra.evaluation_unique (inverseImageStructureSheafUnder f)
      (generators S0 E α) (assignment S0 E α)
    · rw [← Category.assoc, FreeAlgebra.evaluation_base]
      exact FreeAlgebra.evaluation_base (inverseImageStructureSheafUnder f) E α
    · rw [Functor.map_comp, ← Category.assoc, FreeAlgebra.evaluation_generator,
        Category.assoc, FreeAlgebra.evaluation_generator]
      rfl⟩

set_option maxHeartbeats 800000 in
/-- The induced map of conormal modules. -/
def conormalComparison :
    (Presentation.ofGenerators (B := inverseImageStructureSheafUnder f) (generators S0 E α) (assignment S0 E α)).X (-1) ⟶
      (Presentation.ofGenerators E α).X (-1) := by
  change conormalSource.{u, u, u} (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f)
    (generators S0 E α) (assignment S0 E α)).right ⟶
    conormalSource.{u, u, u} (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right
  let k := Presentation.Hom.Conormal.map (comparisonHom S0 E α)
  change (extendAlong (𝟙 X.sheaf)).obj
      (conormalSource.{u, u, u} (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f)
        (generators S0 E α) (assignment S0 E α)).right) ⟶
    conormalSource.{u, u, u} (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right at k
  exact (extendIdIso.{u, u, u} X.sheaf).inv.app _ ≫ k

/-- Restriction of evaluation at the actual lift to the polynomial kernel. -/
def front :
    (Presentation.ofGenerators (B := inverseImageStructureSheafUnder f) (generators S0 E α) (assignment S0 E α)).X (-1) ⟶ G :=
  conormalHom S0 _ (lift S0 E α) (assignment S0 E α) (assignOf_lift S0 E α)

/-- In the back-minus-front convention the new conormal map is front minus δ.
The zero-based realization takes the negative of its input, so its input is δ minus front. -/
def difference (δ : (Presentation.ofGenerators E α).X (-1) ⟶ G) :
    (Presentation.ofGenerators (B := inverseImageStructureSheafUnder f) (generators S0 E α) (assignment S0 E α)).X (-1) ⟶ G :=
  conormalComparison S0 E α ≫ δ - front S0 E α

/-- The sign of the graph coefficient is explicit at the level of module maps. -/
theorem neg_difference (δ : (Presentation.ofGenerators E α).X (-1) ⟶ G) :
    -difference S0 E α δ = front S0 E α - conormalComparison S0 E α ≫ δ := by
  exact neg_sub _ _

/-- Enlarging generators by their lifts preserves local surjectivity of evaluation. -/
theorem evaluation_isLocallySurjective
    [Sheaf.IsLocallySurjective
      (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right] :
    Sheaf.IsLocallySurjective
      (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f)
        (generators S0 E α) (assignment S0 E α)).right := sorry

end BasedPresentation

/-! Change of coefficient ring for a supplied conormal representative. -/
namespace RelativeBasedPresentation

variable {S S' X : RingedSpace.{u}} (t : S ⟶ S') (f : X ⟶ S)

/-- Reduction from the inverse image of the ambient base to the original base. -/
def coefficients :
    (TopCat.Sheaf.pullback CommRingCat.{u} (f ≫ t).hom.base).obj S'.sheaf ⟶
      (TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj S.sheaf :=
  (Hom.StructureSheaf.compIso f t).inv ≫
    (TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).map
      (inverseImageStructureSheafHomComm t)

/-- The coefficient reduction is compatible with evaluation on `X`. -/
theorem coefficients_comp :
    coefficients t f ≫ inverseImageStructureSheafHomComm f =
      inverseImageStructureSheafHomComm (f ≫ t) := by
  dsimp only [coefficients]
  rw [Category.assoc]
  change (Hom.StructureSheaf.compIso f t).inv ≫ Hom.StructureSheaf.compositeMap f t = _
  rw [Hom.StructureSheaf.compositeMap_eq, Iso.inv_hom_id_assoc]

variable (E : Sheaf (Opens.grothendieckTopology X) (Type u))
variable (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))

/-- The same assignment, regarded over the ambient base. -/
def assignment : E ⟶
    FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder (f ≫ t)) := α

/-- Reduction of coefficients induces a specified morphism of polynomial presentations. -/
def comparisonHom :
    Presentation.Hom
      (FreeAlgebra.base _ E)
      (FreeAlgebra.evaluation (inverseImageStructureSheafUnder (f ≫ t)) E
        (assignment t f E α)).right
      (FreeAlgebra.base _ E)
      (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right where
  base := coefficients t f
  middle := (FreeAlgebra.evaluation
    (Under.mk (coefficients t f ≫ FreeAlgebra.base _ E)) E
    (FreeAlgebra.generator _ E)).right
  target := 𝟙 _
  baseSq := ⟨by
    exact (FreeAlgebra.evaluation_base
      (Under.mk (coefficients t f ≫ FreeAlgebra.base _ E)) E
      (FreeAlgebra.generator _ E)).symm⟩
  targetSq := ⟨by
    rw [Category.comp_id]
    apply FreeAlgebra.evaluation_unique (inverseImageStructureSheafUnder (f ≫ t))
      E (assignment t f E α)
    · rw [← Category.assoc, FreeAlgebra.evaluation_base]
      change (coefficients t f ≫ FreeAlgebra.base _ E) ≫
        (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right = _
      rw [Category.assoc, FreeAlgebra.evaluation_base]
      exact coefficients_comp t f
    · rw [Functor.map_comp, ← Category.assoc, FreeAlgebra.evaluation_generator,
        FreeAlgebra.evaluation_generator]
      rfl⟩

set_option maxHeartbeats 800000 in
/-- The conormal comparison uses coefficient reduction and the identity on generators. -/
def conormalComparison :
    (Presentation.ofGenerators (B := inverseImageStructureSheafUnder (f ≫ t)) E
      (assignment t f E α)).X (-1) ⟶
        (Presentation.ofGenerators E α).X (-1) := by
  change conormalSource.{u, u, u} (FreeAlgebra.evaluation
    (inverseImageStructureSheafUnder (f ≫ t)) E (assignment t f E α)).right ⟶
      conormalSource.{u, u, u}
        (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right
  let k := Presentation.Hom.Conormal.map (comparisonHom t f E α)
  change (extendAlong (𝟙 X.sheaf)).obj
      (conormalSource.{u, u, u} (FreeAlgebra.evaluation
        (inverseImageStructureSheafUnder (f ≫ t)) E (assignment t f E α)).right) ⟶
    conormalSource.{u, u, u}
      (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right at k
  exact (extendIdIso.{u, u, u} X.sheaf).inv.app _ ≫ k

/-- A representative over `S` gives a representative over `S'` by coefficient reduction. -/
def representative {G : X.Modules}
    (δ : (Presentation.ofGenerators E α).X (-1) ⟶ G) :
    (Presentation.ofGenerators (B := inverseImageStructureSheafUnder (f ≫ t)) E
      (assignment t f E α)).X (-1) ⟶ G :=
  conormalComparison t f E α ≫ δ

/-- Surjective base reduction preserves the polynomial generating presentation. -/
theorem evaluation_isLocallySurjective [IsFirstOrderThickening t]
    [Sheaf.IsLocallySurjective
      (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right] :
    Sheaf.IsLocallySurjective
      (FreeAlgebra.evaluation (inverseImageStructureSheafUnder (f ≫ t)) E
        (assignment t f E α)).right := sorry

end RelativeBasedPresentation

end Solution
end AlgebraicGeometry.RingedSpace.Thickening
