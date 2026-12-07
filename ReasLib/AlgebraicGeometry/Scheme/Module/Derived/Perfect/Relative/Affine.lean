module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Characterization
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.TorDimension.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation

@[expose] public section

/-!
# Affine criteria for relative perfectness

This file characterizes relative perfectness of a derived module with quasicoherent
cohomology in terms of relatively perfect derived sections over affine opens.
The sections remain complexes over the source section ring; only the Tor-dimension
condition is measured after restriction to the target section ring.
-/

open CategoryTheory
open scoped AlgebraicGeometry

universe u

attribute [local instance] SheafOfModules.RingedSite.moduleCategoryHasMapBifunctor

namespace AlgebraicGeometry.Scheme.ModuleDerived

/-- A derived module with quasicoherent cohomology is perfect relative to a flat, locally
finitely presented morphism exactly when its derived sections over every compatible pair of
affine opens are relatively perfect over the target section ring: pseudo-coherent over
the source section ring and of finite Tor dimension over the target section ring. -/
theorem isPerfectRelativeTo_iff_affineSectionsPerfect {X S : Scheme.{u}} (f : X ⟶ S)
    [Flat f] [LocallyOfFinitePresentation f]
    [∀ U : TopologicalSpace.Opens (RingedSpace.Hom.inverseImageBase f.toShHom).carrier,
      DerivedCategory.DerivedTensor.Right.Has
        (C := RingedSpace.Modules
          ((RingedSpace.Hom.inverseImageBase f.toShHom).restrict U.isOpenEmbedding))]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) :
    IsPerfectRelativeTo f E.obj ↔
      ∀ (V : S.affineOpens) (U : X.affineOpens)
        (e : (U : X.Opens) ≤ f ⁻¹ᵁ (V : S.Opens)),
        letI := (f.resLE (V : S.Opens) (U : X.Opens) e).appTop.hom.toAlgebra
        letI : Module.Flat (Scheme.globalSectionsRing (V : S.Opens).toScheme)
            (Scheme.globalSectionsRing (U : X.Opens).toScheme) :=
          (f.resLE (V : S.Opens) (U : X.Opens) e).flat_appTop
        letI : Algebra.FinitePresentation (Scheme.globalSectionsRing (V : S.Opens).toScheme)
            (Scheme.globalSectionsRing (U : X.Opens).toScheme) :=
          (f.resLE (V : S.Opens) (U : X.Opens) e).finitePresentation_appTop
        DerivedCategory.IsPerfectOver
          (Scheme.globalSectionsRing (V : S.Opens).toScheme)
          ((DerivedQCoh.globalSections (U : X.Opens).toScheme).obj
            ((DerivedQCoh.OpenImmersion.pullback (U : X.Opens).ι).obj E)) := sorry

/-- A derived module with quasicoherent cohomology is perfect relative to a flat, locally
finitely presented morphism exactly when its derived sections are relatively perfect on affine
covers of the inverse images of the members of an affine cover of the base. Pseudo-coherence
is over each source section ring, and finite Tor dimension is over the base section ring. -/
theorem isPerfectRelativeTo_iff_affineCoverSectionsPerfect {X S : Scheme.{u}} (f : X ⟶ S)
    [Flat f] [LocallyOfFinitePresentation f]
    [∀ U : TopologicalSpace.Opens (RingedSpace.Hom.inverseImageBase f.toShHom).carrier,
      DerivedCategory.DerivedTensor.Right.Has
        (C := RingedSpace.Modules
          ((RingedSpace.Hom.inverseImageBase f.toShHom).restrict U.isOpenEmbedding))]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) :
    IsPerfectRelativeTo f E.obj ↔
      ∃ 𝒱 : S.AffineOpenCover, ∀ j : 𝒱.I₀,
        ∃ 𝒰 : ((𝒱.openCover.pullback₁ f).X j).AffineOpenCover, ∀ i : 𝒰.I₀,
          letI : Flat (𝒱.openCover.pullbackHom f j) :=
            MorphismProperty.pullback_snd f (𝒱.f j) inferInstance
          letI : LocallyOfFinitePresentation (𝒱.openCover.pullbackHom f j) :=
            MorphismProperty.pullback_snd f (𝒱.f j) inferInstance
          letI : Algebra (Scheme.globalSectionsRing (𝒱.openCover.X j))
              (Scheme.globalSectionsRing (𝒰.openCover.X i)) :=
            (𝒰.f i ≫ 𝒱.openCover.pullbackHom f j).appTop.hom.toAlgebra
          letI : Module.Flat (Scheme.globalSectionsRing (𝒱.openCover.X j))
              (Scheme.globalSectionsRing (𝒰.openCover.X i)) :=
            (𝒰.f i ≫ 𝒱.openCover.pullbackHom f j).flat_appTop
          letI : Algebra.FinitePresentation (Scheme.globalSectionsRing (𝒱.openCover.X j))
              (Scheme.globalSectionsRing (𝒰.openCover.X i)) :=
            (𝒰.f i ≫ 𝒱.openCover.pullbackHom f j).finitePresentation_appTop
          DerivedCategory.IsPerfectOver (Scheme.globalSectionsRing (𝒱.openCover.X j))
            ((DerivedQCoh.globalSections (𝒰.openCover.X i)).obj
              ((DerivedQCoh.OpenImmersion.pullback
                (𝒰.f i ≫ (𝒱.openCover.pullback₁ f).f j)).obj E)) := sorry

end AlgebraicGeometry.Scheme.ModuleDerived
