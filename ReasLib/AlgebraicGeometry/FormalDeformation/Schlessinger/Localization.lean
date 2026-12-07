module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Over
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger

/-!
# Localization of Schlessinger conditions

Schlessinger conditions are preserved by slicing at an object in the residue
fibre and applying the forgetful functor from the resulting over category.
-/

@[expose] public section

open CategoryTheory

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

/-- Slicing a functor satisfying Schlessinger's condition (S1) at a residue-fibre
object preserves condition (S1). -/
instance instHasSchlessingerS1_overForget
    (p : F ⥤ ArtinianLocalAlgCat Λ k)
    [IsFibered.InGroupoids p.op] [HasSchlessingerS1 p]
    (x : p.Fiber (ArtinianLocalAlgCat.residue Λ k)) :
    HasSchlessingerS1 (Over.forget (Fiber.fiberInclusion.obj x) ⋙ p) := by
  refine { isCofiberedInGroupoids := inferInstance, exists_completion := ?_ }
  intro z z1 z2 f1 f2 hs
  obtain ⟨y, a, c, hsq, hP⟩ :=
    HasSchlessingerS1.exists_completion (p := p) f1.left f2.left hs
  let Y := Over.mk (a ≫ z1.hom)
  let A : Y ⟶ z1 := Over.homMk a rfl
  let C : Y ⟶ z2 := Over.homMk c (by
    change c ≫ z2.hom = a ≫ z1.hom
    simpa only [Category.assoc, Over.w] using
      (congrArg (fun t ↦ t ≫ z.hom) hsq.w).symm)
  exact ⟨Y, A, C, ⟨Over.OverMorphism.ext hsq.w⟩, hP⟩

/-- Slicing a functor satisfying Schlessinger's condition (S2) at a residue-fibre
object preserves condition (S2). -/
instance instHasSchlessingerS2_overForget
    (p : F ⥤ ArtinianLocalAlgCat Λ k)
    [IsFibered.InGroupoids p.op] [HasSchlessingerS2 p]
    (x : p.Fiber (ArtinianLocalAlgCat.residue Λ k)) :
    HasSchlessingerS2 (Over.forget (Fiber.fiberInclusion.obj x) ⋙ p) := by
  let q := Over.forget (Fiber.fiberInclusion.obj x) ⋙ p
  have forgetLift {R S : ArtinianLocalAlgCat Λ k} {a b : Over x.1}
      {f : R ⟶ S} {φ : a ⟶ b} (h : q.IsHomLift f φ) : p.IsHomLift f φ.left := by
    cases h
    exact .map _
  have sliceLift {R S : ArtinianLocalAlgCat Λ k} {a b : Over x.1}
      {f : R ⟶ S} {φ : a ⟶ b} (h : p.IsHomLift f φ.left) : q.IsHomLift f φ :=
    IsHomLift.of_fac' q f φ
      (@IsHomLift.domain_eq _ _ _ _ p _ _ _ _ f φ.left h)
      (@IsHomLift.codomain_eq _ _ _ _ p _ _ _ _ f φ.left h)
      (@IsHomLift.fac' _ _ _ _ p _ _ _ _ f φ.left h)
  refine { isCofiberedInGroupoids := inferInstance
           exists_completion := ?_
           exists_vertical := ?_ }
  · intro z z0 zε d e he
    obtain ⟨y, a, c, hsq, hP⟩ :=
      HasSchlessingerS2.exists_completion (p := p) d.left e.left (forgetLift he)
    let Y := Over.mk (a ≫ z.hom)
    let A : Y ⟶ z := Over.homMk a rfl
    let C : Y ⟶ zε := Over.homMk c (by
      change c ≫ zε.hom = a ≫ z.hom
      simpa only [Category.assoc, Over.w] using
        (congrArg (fun t ↦ t ≫ z0.hom) hsq.w).symm)
    exact ⟨Y, A, C, ⟨Over.OverMorphism.ext hsq.w⟩, hP⟩
  · intro z z0 zε y y' d e a c a' c' he hsq hsq' hP hyy ha hc
    obtain ⟨b, hb, hba⟩ := HasSchlessingerS2.exists_vertical (p := p)
      d.left e.left a.left c.left a'.left c'.left (forgetLift he)
      ⟨congrArg Over.Hom.left hsq.w⟩ ⟨congrArg Over.Hom.left hsq'.w⟩
      hP hyy (forgetLift ha) (forgetLift hc)
    let B : y ⟶ y' := Over.homMk b (by
      calc b ≫ y'.hom = b ≫ (a'.left ≫ z.hom) := by rw [Over.w a']
           _ = a.left ≫ z.hom := by rw [← Category.assoc, hba]
           _ = y.hom := Over.w a)
    exact ⟨B, sliceLift hb, Over.OverMorphism.ext hba⟩

end CategoryTheory.Functor
