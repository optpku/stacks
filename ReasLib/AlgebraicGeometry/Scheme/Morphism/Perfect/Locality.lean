module

import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.TorAmplitude
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Perfect.Composition
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Perfect.Flat
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Perfect.PseudoCoherent
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Perfect.TorDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.PseudoCoherent.Locality
public import ReasLib.RingTheory.RingHom.Perfect.Basic

/-!
# Local criteria for perfect morphisms

This file identifies the canonical `LocallyOfType` predicate for perfect ring maps with
perfectness on an affine cover and on every compatible pair of affine opens. It also records
that perfectness is local at the source for the fppf precoverage.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

/-- The canonical perfect-morphism predicate agrees with both affine criteria of Stacks 0686.
No finite-type hypothesis is needed: perfect ring maps are of finite type, so the affine
neighborhoods in `LocallyOfType` already imply that the morphism is locally of finite type. -/
theorem perfect_locallyOfType_tfae (f : X ⟶ S) :
    List.TFAE [
      LocallyOfType RingHom.IsPerfectRingMap f,
      ∃ 𝒱 : S.AffineOpenCover,
        ∀ j : 𝒱.I₀,
          ∃ 𝒰 : ((𝒱.openCover.pullback₁ f).X j).AffineOpenCover,
            ∀ i : 𝒰.I₀,
              RingHom.IsPerfectRingMap
                ((𝒰.f i ≫ 𝒱.openCover.pullbackHom f j).appTop).hom,
      ∀ {V : S.Opens}, IsAffineOpen V →
        ∀ {U : X.Opens}, IsAffineOpen U →
          ∀ e : U ≤ f ⁻¹ᵁ V,
            RingHom.IsPerfectRingMap (f.appLE V U e).hom
    ] := sorry

/-- For a locally finite-type morphism, perfectness of the section-ring maps on one compatible
pair of affine covers is equivalent to perfectness on every compatible pair of affine opens. -/
theorem perfect_tfae (f : X ⟶ S) [LocallyOfFiniteType f] :
    List.TFAE [
      ∃ 𝒱 : S.AffineOpenCover,
        ∀ j : 𝒱.I₀,
          ∃ 𝒰 : ((𝒱.openCover.pullback₁ f).X j).AffineOpenCover,
            ∀ i : 𝒰.I₀,
              RingHom.IsPerfectRingMap
                ((𝒰.f i ≫ 𝒱.openCover.pullbackHom f j).appTop).hom,
      ∀ {V : S.Opens}, IsAffineOpen V →
        ∀ {U : X.Opens}, IsAffineOpen U →
          ∀ e : U ≤ f ⁻¹ᵁ V,
            RingHom.IsPerfectRingMap (f.appLE V U e).hom
    ] := by
  exact (List.tfae_cons_cons.mp (perfect_locallyOfType_tfae f)).2

/-- Perfectness in the canonical pointwise affine-neighborhood sense is equivalent to
perfectness of every compatible affine section-ring map, without auxiliary locality premises. -/
theorem locallyOfType_isPerfectRingMap_iff (f : X ⟶ S) :
    LocallyOfType RingHom.IsPerfectRingMap f ↔
      ∀ {V : S.Opens}, IsAffineOpen V →
        ∀ {U : X.Opens}, IsAffineOpen U →
          ∀ e : U ≤ f ⁻¹ᵁ V,
            RingHom.IsPerfectRingMap (f.appLE V U e).hom :=
  (perfect_locallyOfType_tfae.{u, u, u} f).out 0 2

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.LocallyOfType

/-- Perfectness of scheme morphisms is local at the source for the fppf precoverage. -/
instance isPerfectRingMap_isLocalAtSourceFppf :
    CategoryTheory.MorphismProperty.IsLocalAtSource
      (@AlgebraicGeometry.LocallyOfType.{u} RingHom.IsPerfectRingMap)
      AlgebraicGeometry.Scheme.fppfPrecoverage := sorry

end AlgebraicGeometry.LocallyOfType
