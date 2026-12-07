module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.FiberIsoClass
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace.Tensor
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Versal
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.MinimalVersal
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Schlessinger
public import ReasLib.Algebra.Algebra.ResidueImage
public import ReasLib.CategoryTheory.Cofibered.ULiftHom
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Existence of versal and minimal versal formal objects

A predeformation category satisfying Schlessinger's first two conditions and
having finite-dimensional tangent space admits a versal formal object.
It also admits a minimal versal formal object with orbit-bijective differential.
Existence of a minimal versal formal object with bijective differential implies
these Schlessinger and finiteness conditions. Under separability of the residue
field over the residue image, bijectivity and orbit bijectivity coincide.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat

universe u v w t

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type (u + 1)} [Category.{u + 1} F]
variable {p : F ⥤ ArtinianLocalAlgCat Λ k}

namespace CategoryTheory.Functor

section ULiftHom

variable {D : Type v} [Category.{w} D]

/-- Hom-universe lifting does not change which base arrow a morphism lifts. -/
theorem isHomLift_uliftHomProjection_iff (q : D ⥤ ArtinianLocalAlgCat Λ k)
    {A B : ArtinianLocalAlgCat Λ k} {x y : ULiftHom.{t} D}
    (f : A ⟶ B) (g : x ⟶ y) :
    (ULiftHom.down ⋙ q).IsHomLift f g ↔ q.IsHomLift f g.down := by
  constructor
  · intro h
    cases h
    exact IsHomLift.map (p := q) g.down
  · intro h
    cases h
    exact IsHomLift.map (p := ULiftHom.down ⋙ q) g

/-- The canonical Hom-universe lift preserves predeformation categories. -/
instance instIsPredeformationCategoryULiftHom
    (q : D ⥤ ArtinianLocalAlgCat Λ k) [IsPredeformationCategory q] :
    IsPredeformationCategory
      (ULiftHom.down ⋙ q : ULiftHom.{t} D ⥤ ArtinianLocalAlgCat Λ k) where
  nonempty_residueFiber := by
    obtain ⟨x⟩ := IsPredeformationCategory.nonempty_residueFiber (p := q)
    exact ⟨⟨ULiftHom.objUp x.val, x.property⟩⟩
  unique_residueHom x y := by
    let x' : q.Fiber (residue Λ k) := ⟨x.val.objDown, x.property⟩
    let y' : q.Fiber (residue Λ k) := ⟨y.val.objDown, y.property⟩
    obtain ⟨hne, huniq⟩ := IsPredeformationCategory.unique_residueHom x' y'
    refine ⟨?_, ?_⟩
    · obtain ⟨f⟩ := hne
      exact ⟨⟨⟨f.val⟩, (isHomLift_uliftHomProjection_iff q _ _).mpr f.property⟩⟩
    · constructor
      intro f g
      apply Subtype.ext
      apply ULift.ext
      exact congrArg Subtype.val (huniq.elim
        (⟨f.val.down, (isHomLift_uliftHomProjection_iff q _ _).mp f.property⟩ : x' ⟶ y')
        (⟨g.val.down, (isHomLift_uliftHomProjection_iff q _ _).mp g.property⟩ : x' ⟶ y'))

/-- The canonical Hom-universe lift preserves Schlessinger's first condition. -/
instance instHasSchlessingerS1ULiftHom
    (q : D ⥤ ArtinianLocalAlgCat Λ k) [HasSchlessingerS1 q] :
    HasSchlessingerS1
      (ULiftHom.down ⋙ q : ULiftHom.{t} D ⥤ ArtinianLocalAlgCat Λ k) where
  isCofiberedInGroupoids := by
    letI := HasSchlessingerS1.isCofiberedInGroupoids (p := q)
    infer_instance
  exists_completion f₁ f₂ hf₂ := by
    obtain ⟨y, π₁, π₂, hsq, hpb⟩ :=
      HasSchlessingerS1.exists_completion (p := q) f₁.down f₂.down hf₂
    exact ⟨ULiftHom.objUp y, ⟨π₁⟩, ⟨π₂⟩, ⟨congrArg ULift.up hsq.w⟩, hpb⟩

/-- The canonical Hom-universe lift preserves Schlessinger's second condition. -/
instance instHasSchlessingerS2ULiftHom
    (q : D ⥤ ArtinianLocalAlgCat Λ k) [HasSchlessingerS2 q] :
    HasSchlessingerS2
      (ULiftHom.down ⋙ q : ULiftHom.{t} D ⥤ ArtinianLocalAlgCat Λ k) where
  isCofiberedInGroupoids := by
    letI := HasSchlessingerS2.isCofiberedInGroupoids (p := q)
    infer_instance
  exists_completion d e he := by
    obtain ⟨y, a, c, hsq, hpb⟩ :=
      HasSchlessingerS2.exists_completion (p := q) d.down e.down
        ((isHomLift_uliftHomProjection_iff q _ _).mp he)
    exact ⟨ULiftHom.objUp y, ⟨a⟩, ⟨c⟩, ⟨congrArg ULift.up hsq.w⟩, hpb⟩
  exists_vertical d e a c a' c' he hsq hsq' hpb hobj ha hc := by
    obtain ⟨b, hb, hba⟩ := HasSchlessingerS2.exists_vertical (p := q)
      d.down e.down a.down c.down a'.down c'.down
      ((isHomLift_uliftHomProjection_iff q _ _).mp he)
      ⟨congrArg ULift.down hsq.w⟩ ⟨congrArg ULift.down hsq'.w⟩ hpb hobj
      ((isHomLift_uliftHomProjection_iff q _ _).mp ha)
      ((isHomLift_uliftHomProjection_iff q _ _).mp hc)
    exact ⟨⟨b⟩, (isHomLift_uliftHomProjection_iff q _ _).mpr hb,
      congrArg ULift.up hba⟩

/-- Finite-dimensionality of the canonical tangent space is preserved by the
canonical Hom-universe lift. The hypotheses concern the original projection,
so callers need not supply a second finiteness assumption on its lift. -/
theorem finiteDimensional_tangentSpace_uliftHom
    (q : D ⥤ ArtinianLocalAlgCat Λ k)
    [IsPredeformationCategory q] [HasSchlessingerS2 q]
    [FiniteDimensional k ((fiberIsoClassFunctor q).obj (dualNumber Λ k))] :
    FiniteDimensional k
      ((fiberIsoClassFunctor
        (ULiftHom.down ⋙ q : ULiftHom.{t} D ⥤ ArtinianLocalAlgCat Λ k)).obj
          (dualNumber Λ k)) := by
  sorry

end ULiftHom

/-- A predeformation category satisfying (S1) and (S2) with finite-dimensional
tangent space admits a versal formal object. -/
theorem exists_isVersal (p : F ⥤ ArtinianLocalAlgCat Λ k)
    [IsPredeformationCategory p] [HasSchlessingerS1 p] [HasSchlessingerS2 p]
    [FiniteDimensional k ((fiberIsoClassFunctor p).obj (dualNumber Λ k))] :
    ∃ ξ : FormalObject p, FormalObject.IsVersal ξ := by
  sorry

/-- A predeformation category admitting a minimal versal formal object with
bijective differential satisfies Schlessinger's condition (S2). -/
theorem hasSchlessingerS2_of_isMinimalVersal_bijectiveDifferential
    [IsPredeformationCategory p] (ξ : FormalObject p)
    [minimal : FormalObject.IsMinimalVersal ξ]
    (h : FormalObject.BijectiveDifferential ξ) :
    HasSchlessingerS2 p := sorry

/-- The canonical tangent space of a predeformation category satisfying (S2) is
finite-dimensional if it admits a minimal versal formal object with bijective differential. -/
theorem finiteDimensional_tangentSpace_of_isMinimalVersal_bijectiveDifferential
    [IsPredeformationCategory p] [HasSchlessingerS2 p] (ξ : FormalObject p)
    [minimal : FormalObject.IsMinimalVersal ξ]
    (h : FormalObject.BijectiveDifferential ξ) :
    FiniteDimensional k ((fiberIsoClassFunctor p).obj (dualNumber Λ k)) := sorry

/-- Fact-certified existence of a minimal versal formal object with bijective
differential gives Schlessinger's condition (S2). -/
instance instHasSchlessingerS2OfMiniversalBijectiveDifferential
    (p : F ⥤ ArtinianLocalAlgCat Λ k) [IsPredeformationCategory p]
    [Fact (∃ ξ : FormalObject p,
      FormalObject.IsMinimalVersal ξ ∧ FormalObject.BijectiveDifferential ξ)] :
    HasSchlessingerS2 p := by
  obtain ⟨ξ, minimal, bijective⟩ :=
    (Fact.out : ∃ ξ : FormalObject p,
      FormalObject.IsMinimalVersal ξ ∧ FormalObject.BijectiveDifferential ξ)
  exact hasSchlessingerS2_of_isMinimalVersal_bijectiveDifferential
    ξ (minimal := minimal) bijective

/-- Fact-certified existence of a minimal versal formal object with bijective
differential makes the canonical tangent space finite-dimensional under (S2). -/
instance instFiniteDimensionalOfMiniversalBijectiveDifferential
    (p : F ⥤ ArtinianLocalAlgCat Λ k) [IsPredeformationCategory p]
    [HasSchlessingerS2 p]
    [Fact (∃ ξ : FormalObject p,
      FormalObject.IsMinimalVersal ξ ∧ FormalObject.BijectiveDifferential ξ)] :
    FiniteDimensional k ((fiberIsoClassFunctor p).obj (dualNumber Λ k)) := by
  obtain ⟨ξ, minimal, bijective⟩ :=
    (Fact.out : ∃ ξ : FormalObject p,
      FormalObject.IsMinimalVersal ξ ∧ FormalObject.BijectiveDifferential ξ)
  exact finiteDimensional_tangentSpace_of_isMinimalVersal_bijectiveDifferential
    ξ (minimal := minimal) bijective

end CategoryTheory.Functor

namespace FormalObject

/-- A predeformation category satisfying (S1) and (S2) with finite-dimensional
canonical tangent space admits a minimal versal formal object with orbit-bijective differential. -/
theorem exists_isMinimalVersal_bijectiveDifferentialOnOrbits
    [Functor.IsPredeformationCategory p] [Functor.HasSchlessingerS1 p]
    [Functor.HasSchlessingerS2 p]
    [FiniteDimensional k ((Functor.fiberIsoClassFunctor p).obj (dualNumber Λ k))] :
    ∃ ξ : FormalObject p, IsMinimalVersal ξ ∧ BijectiveDifferentialOnOrbits ξ := by
  obtain ⟨ξ, versal⟩ := Functor.exists_isVersal p
  letI := versal
  obtain ⟨η, minimal⟩ := exists_isMinimalVersal ξ
  letI := minimal
  exact ⟨η, minimal, bijectiveDifferentialOnOrbits_of_isMinimalVersal η⟩

/-- Over a residue field separable over the residue image, a formal object's
differential is bijective if and only if it is bijective on residue-derivation orbits. -/
theorem bijectiveDifferential_iff_bijectiveDifferentialOnOrbits
    [Functor.IsPredeformationCategory p]
    [Algebra.IsSeparable (Algebra.residueImage Λ k) k] (ξ : FormalObject p) :
    BijectiveDifferential ξ ↔ BijectiveDifferentialOnOrbits ξ := sorry

/-- Over a residue field separable over the residue image, a predeformation
category satisfying (S1) and (S2) with finite-dimensional canonical tangent space
admits a minimal versal formal object with bijective differential. -/
theorem exists_isMinimalVersal_bijectiveDifferential
    [Functor.IsPredeformationCategory p] [Functor.HasSchlessingerS1 p]
    [Functor.HasSchlessingerS2 p]
    [FiniteDimensional k ((Functor.fiberIsoClassFunctor p).obj (dualNumber Λ k))]
    [Algebra.IsSeparable (Algebra.residueImage Λ k) k] :
    ∃ ξ : FormalObject p, IsMinimalVersal ξ ∧ BijectiveDifferential ξ := by
  obtain ⟨ξ, minimal, bijective⟩ :=
    exists_isMinimalVersal_bijectiveDifferentialOnOrbits (p := p)
  exact ⟨ξ, minimal, (bijectiveDifferential_iff_bijectiveDifferentialOnOrbits ξ).mpr bijective⟩

end FormalObject

namespace CategoryTheory.Functor

/-- A minimal versal formal object with bijective differential implies (S1),
(S2), and finite-dimensional canonical tangent space; these conditions imply
existence of a minimal versal formal object with orbit-bijective differential.
Over a residue field separable over the residue image, the two differential
conditions coincide for every formal object. -/
theorem miniversalExistence (p : F ⥤ ArtinianLocalAlgCat Λ k)
    [IsPredeformationCategory p] :
    ((∃ ξ : FormalObject p, FormalObject.IsMinimalVersal ξ ∧
        FormalObject.BijectiveDifferential ξ) →
      HasSchlessingerS1 p ∧ HasSchlessingerS2 p ∧
        (∀ [HasSchlessingerS2 p],
          FiniteDimensional k ((fiberIsoClassFunctor p).obj (dualNumber Λ k)))) ∧
    (∀ [HasSchlessingerS1 p] [HasSchlessingerS2 p]
        [FiniteDimensional k ((fiberIsoClassFunctor p).obj (dualNumber Λ k))],
      ∃ ξ : FormalObject p, FormalObject.IsMinimalVersal ξ ∧
        FormalObject.BijectiveDifferentialOnOrbits ξ) ∧
    (∀ [Algebra.IsSeparable (Algebra.residueImage Λ k) k] (ξ : FormalObject p),
      FormalObject.BijectiveDifferential ξ ↔
        FormalObject.BijectiveDifferentialOnOrbits ξ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨ξ, minimal, bijective⟩
    letI := minimal
    refine ⟨hasSchlessingerS1_of_isVersal p ξ,
      hasSchlessingerS2_of_isMinimalVersal_bijectiveDifferential ξ bijective, ?_⟩
    intro hS2
    letI := hS2
    exact finiteDimensional_tangentSpace_of_isMinimalVersal_bijectiveDifferential ξ bijective
  · intro _ _ _
    exact FormalObject.exists_isMinimalVersal_bijectiveDifferentialOnOrbits
  · intro _ ξ
    exact FormalObject.bijectiveDifferential_iff_bijectiveDifferentialOnOrbits ξ

/-- Version of versal existence for the object/Hom universes of the projections
in 06L8 and Chapter 98. All assumptions are on the original projection; the
formal object uses the canonical Hom lift, equivalent to the original category. -/
theorem exists_isVersal_uliftHom {D : Type (u + 1)} [Category.{u} D]
    (q : D ⥤ ArtinianLocalAlgCat Λ k)
    [IsPredeformationCategory q] [HasSchlessingerS1 q] [HasSchlessingerS2 q]
    [FiniteDimensional k ((fiberIsoClassFunctor q).obj (dualNumber Λ k))] :
    ∃ ξ : FormalObject
        (ULiftHom.down ⋙ q : ULiftHom.{u + 1} D ⥤ ArtinianLocalAlgCat Λ k),
      FormalObject.IsVersal ξ := by
  letI : FiniteDimensional k
      ((fiberIsoClassFunctor
        (ULiftHom.down ⋙ q : ULiftHom.{u + 1} D ⥤ ArtinianLocalAlgCat Λ k)).obj
          (dualNumber Λ k)) := finiteDimensional_tangentSpace_uliftHom q
  exact exists_isVersal _

/-- The (S1), (S2), and finite-dimensionality hypotheses of 06IX on an ordinary
predeformation projection give a minimal versal object in its canonical Hom
lift, with orbit-bijective differential (and bijective differential in the
separable case). No hypotheses on the lifted projection are required. -/
theorem exists_miniversal_uliftHom {D : Type (u + 1)} [Category.{u} D]
    (q : D ⥤ ArtinianLocalAlgCat Λ k)
    [IsPredeformationCategory q] [HasSchlessingerS1 q] [HasSchlessingerS2 q]
    [FiniteDimensional k ((fiberIsoClassFunctor q).obj (dualNumber Λ k))] :
    ∃ ξ : FormalObject
        (ULiftHom.down ⋙ q : ULiftHom.{u + 1} D ⥤ ArtinianLocalAlgCat Λ k),
      FormalObject.IsMinimalVersal ξ ∧
        FormalObject.BijectiveDifferentialOnOrbits ξ ∧
        (∀ [Algebra.IsSeparable (Algebra.residueImage Λ k) k],
          FormalObject.BijectiveDifferential ξ) := by
  letI : FiniteDimensional k
      ((fiberIsoClassFunctor
        (ULiftHom.down ⋙ q : ULiftHom.{u + 1} D ⥤ ArtinianLocalAlgCat Λ k)).obj
          (dualNumber Λ k)) := finiteDimensional_tangentSpace_uliftHom q
  obtain ⟨ξ, minimal, bijective⟩ :=
    (miniversalExistence
      (ULiftHom.down ⋙ q : ULiftHom.{u + 1} D ⥤ ArtinianLocalAlgCat Λ k)).2.1
  refine ⟨ξ, minimal, bijective, ?_⟩
  intro hsep
  letI := hsep
  exact (FormalObject.bijectiveDifferential_iff_bijectiveDifferentialOnOrbits ξ).mpr bijective

end CategoryTheory.Functor
