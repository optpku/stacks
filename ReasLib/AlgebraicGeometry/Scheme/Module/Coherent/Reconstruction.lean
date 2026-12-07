module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.FunctorExtension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Reconstruction

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- A coherent-module equivalence on Noetherian schemes is naturally isomorphic to
pullback along a scheme isomorphism followed by tensoring with an invertible module. -/
theorem coherent_equivalence_pullback_tensor_invertible_naturally
    {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (F : RingedSpace.Coh X.toRingedSpace ⥤ RingedSpace.Coh Y.toRingedSpace)
    [F.IsEquivalence] :
    ∃ (f : Y ≅ X) (L : Y.Modules),
      Scheme.Modules.Invertible L ∧
        Nonempty
          ((F ⋙ (SheafOfModules.isCoherent Y.toRingedSpace.ringCatSheaf).ι ⋙
              Scheme.Modules.fromRingedSpace Y) ≅
            ((SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf).ι ⋙
              Scheme.Modules.fromRingedSpace X ⋙
              Scheme.Modules.pullback f.hom ⋙
              CategoryTheory.MonoidalCategory.tensorRight L)) := sorry

/-- The objectwise consequence of
`coherent_equivalence_pullback_tensor_invertible_naturally`. -/
theorem coherent_equivalence_pullback_tensor_invertible
    {X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (F : RingedSpace.Coh X.toRingedSpace ⥤ RingedSpace.Coh Y.toRingedSpace)
    [F.IsEquivalence] :
    ∃ (f : Y ≅ X) (L : Y.Modules),
      Scheme.Modules.Invertible L ∧
        ∀ 𝓕 : RingedSpace.Coh X.toRingedSpace,
          Nonempty ((F.obj 𝓕).obj ≅
            (CategoryTheory.MonoidalCategory.tensorRight L).obj
              ((Scheme.Modules.pullback f.hom).obj 𝓕.obj)) := by
  obtain ⟨f, L, hL, ⟨e⟩⟩ := coherent_equivalence_pullback_tensor_invertible_naturally F
  exact ⟨f, L, hL, fun 𝓕 => ⟨e.app 𝓕⟩⟩

end AlgebraicGeometry.Scheme
