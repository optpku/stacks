module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Exact
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Composition
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.BaseChangeHomology
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Pushout.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.AffinePullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.Comparison.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.Comparison.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Tensor

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Functor.LeftDerived.Homotopy.Composition
open CategoryTheory.ModuleCat.Pushout.DerivedExtension
open AlgebraicGeometry.Scheme.Modules.Hom
open AlgebraicGeometry.RingedSpace.ModuleDerived
open scoped AlgebraicGeometry
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- The square of section-ring maps on a compatible affine chart commutes. -/
theorem affineChart_sectionRingSquare
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g)
    (V : S.affineOpens) (U : X.affineOpens) (V' : S'.affineOpens)
    (hU : U ≤ f ⁻¹ᵁ V) (hV' : V' ≤ g ⁻¹ᵁ V) :
    let U' := g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)
    f.appLE V U hU ≫ g'.appLE U U' inf_le_left =
      g.appLE V V' hV' ≫ f'.appLE V' U' inf_le_right := sorry

/-- The scalar structures on the left side of a compatible affine section-ring square form a
scalar tower. -/
theorem affineChart_leftScalarTower
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g)
    (V : S.affineOpens) (U : X.affineOpens) (V' : S'.affineOpens)
    (hU : U ≤ f ⁻¹ᵁ V) (hV' : V' ≤ g ⁻¹ᵁ V) :
    let U' := g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)
    let R := RingedSpace.sectionsRingOnOpen S.toRingedSpace V
    let A := RingedSpace.sectionsRingOnOpen X.toRingedSpace U
    let A' := RingedSpace.sectionsRingOnOpen X'.toRingedSpace U'
    -- Local instance justification (noncanonical choice): the chosen chart map fixes the
    -- `R`-algebra structure on `A`.
    let _ : Algebra R A := (f.appLE V U hU).hom.toAlgebra
    -- Local instance justification (noncanonical choice): the pullback chart map fixes the
    -- `A`-algebra structure on `A'`.
    let _ : Algebra A A' := (g'.appLE U U' inf_le_left).hom.toAlgebra
    -- Local instance justification (defeq pin): the upper composite is the scalar action whose
    -- tower law is asserted by this declaration.
    let _ : Algebra R A' := (f.appLE V U hU ≫ g'.appLE U U' inf_le_left).hom.toAlgebra
    IsScalarTower R A A' := sorry

/-- The scalar structures on the right side of a compatible affine section-ring square form a
scalar tower. -/
theorem affineChart_rightScalarTower
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g)
    (V : S.affineOpens) (U : X.affineOpens) (V' : S'.affineOpens)
    (hU : U ≤ f ⁻¹ᵁ V) (hV' : V' ≤ g ⁻¹ᵁ V) :
    let U' := g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)
    let R := RingedSpace.sectionsRingOnOpen S.toRingedSpace V
    let R' := RingedSpace.sectionsRingOnOpen S'.toRingedSpace V'
    let A' := RingedSpace.sectionsRingOnOpen X'.toRingedSpace U'
    -- Local instance justification (noncanonical choice): the chosen base chart map fixes the
    -- `R`-algebra structure on `R'`.
    let _ : Algebra R R' := (g.appLE V V' hV').hom.toAlgebra
    -- Local instance justification (noncanonical choice): the target chart map fixes the
    -- `R'`-algebra structure on `A'`.
    let _ : Algebra R' A' := (f'.appLE V' U' inf_le_right).hom.toAlgebra
    -- Local instance justification (defeq pin): the upper composite agrees propositionally
    -- with the lower composite and fixes the common `R`-action used by this tower statement.
    let _ : Algebra R A' := (f.appLE V U hU ≫ g'.appLE U U' inf_le_left).hom.toAlgebra
    IsScalarTower R R' A' := sorry

/-- The section-ring square of a cartesian affine chart is a pushout square of algebras. -/
theorem affineChart_sectionsIsPushout
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g)
    (V : S.affineOpens) (U : X.affineOpens) (V' : S'.affineOpens)
    (hU : U ≤ f ⁻¹ᵁ V) (hV' : V' ≤ g ⁻¹ᵁ V) :
    let U' := g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)
    let R := RingedSpace.sectionsRingOnOpen S.toRingedSpace V
    let A := RingedSpace.sectionsRingOnOpen X.toRingedSpace U
    let R' := RingedSpace.sectionsRingOnOpen S'.toRingedSpace V'
    let A' := RingedSpace.sectionsRingOnOpen X'.toRingedSpace U'
    -- Local instance justification (noncanonical choice): the chosen chart map fixes the
    -- `R`-algebra structure on `A`.
    let _ : Algebra R A := (f.appLE V U hU).hom.toAlgebra
    -- Local instance justification (noncanonical choice): the chosen base chart map fixes the
    -- `R`-algebra structure on `R'`.
    let _ : Algebra R R' := (g.appLE V V' hV').hom.toAlgebra
    -- Local instance justification (defeq pin): the upper composite fixes the common
    -- `R`-algebra structure on the target chart.
    let _ : Algebra R A' := (f.appLE V U hU ≫ g'.appLE U U' inf_le_left).hom.toAlgebra
    -- Local instance justification (noncanonical choice): the pullback chart map fixes the
    -- `A`-algebra structure on `A'`.
    let _ : Algebra A A' := (g'.appLE U U' inf_le_left).hom.toAlgebra
    -- Local instance justification (noncanonical choice): the target chart map fixes the
    -- `R'`-algebra structure on `A'`.
    let _ : Algebra R' A' := (f'.appLE V' U' inf_le_right).hom.toAlgebra
    -- Local instance justification (proof-local temporary data): this is the left scalar tower
    -- attached to the fixed commuting section-ring square.
    let _ : IsScalarTower R A A' :=
      affineChart_leftScalarTower g' f' f g sq V U V' hU hV'
    -- Local instance justification (proof-local temporary data): this is the right scalar tower
    -- attached to the fixed commuting section-ring square.
    let _ : IsScalarTower R R' A' :=
      affineChart_rightScalarTower g' f' f g sq V U V' hU hV'
    Algebra.IsPushout R R' A A' := sorry

/-- The canonical derived pushout base-change arrow applied to an explicit affine module model. -/
noncomputable def affineChartFirstMapOf
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g)
    (V : S.affineOpens) (U : X.affineOpens) (V' : S'.affineOpens)
    (hU : U ≤ f ⁻¹ᵁ V) (hV' : V' ≤ g ⁻¹ᵁ V)
    (M : DerivedCategory (ModuleCat
      (RingedSpace.sectionsRingOnOpen X.toRingedSpace U))) :
    let U' := g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)
    affineBaseChangedSections
        (RingedSpace.sectionsRingOnOpen S.toRingedSpace V)
        (RingedSpace.sectionsRingOnOpen X.toRingedSpace U)
        (RingedSpace.sectionsRingOnOpen S'.toRingedSpace V')
        (f.appLE V U hU) (g.appLE V V' hV') M ⟶
      affinePullbackSections
        (RingedSpace.sectionsRingOnOpen X.toRingedSpace U)
        (RingedSpace.sectionsRingOnOpen S'.toRingedSpace V')
        (RingedSpace.sectionsRingOnOpen X'.toRingedSpace U')
        (g'.appLE U U' inf_le_left) (f'.appLE V' U' inf_le_right) M :=
  let U' := g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)
  let R := RingedSpace.sectionsRingOnOpen S.toRingedSpace V
  let A := RingedSpace.sectionsRingOnOpen X.toRingedSpace U
  let R' := RingedSpace.sectionsRingOnOpen S'.toRingedSpace V'
  let A' := RingedSpace.sectionsRingOnOpen X'.toRingedSpace U'
  -- Local instance justification (noncanonical choice): the chart fixes this scalar map.
  let _ : Algebra R A := (f.appLE V U hU).hom.toAlgebra
  -- Local instance justification (noncanonical choice): the chart fixes this scalar map.
  let _ : Algebra R R' := (g.appLE V V' hV').hom.toAlgebra
  -- Local instance justification (noncanonical choice): the composite through `U` fixes the
  -- ambient `R`-algebra structure on the target chart.
  let _ : Algebra R A' := (f.appLE V U hU ≫ g'.appLE U U' inf_le_left).hom.toAlgebra
  -- Local instance justification (noncanonical choice): the chart fixes this scalar map.
  let _ : Algebra A A' := (g'.appLE U U' inf_le_left).hom.toAlgebra
  -- Local instance justification (noncanonical choice): the chart fixes this scalar map.
  let _ : Algebra R' A' := (f'.appLE V' U' inf_le_right).hom.toAlgebra
  -- Local instance justification (proof-local temporary data): this witnesses the left route
  -- through the fixed affine section-ring square.
  let _ : IsScalarTower R A A' :=
    affineChart_leftScalarTower g' f' f g sq V U V' hU hV'
  -- Local instance justification (proof-local temporary data): this witnesses the right route
  -- through the fixed affine section-ring square.
  let _ : IsScalarTower R R' A' :=
    affineChart_rightScalarTower g' f' f g sq V U V' hU hV'
  -- Local instance justification (proof-local temporary data): cartesianness of the affine
  -- chart supplies precisely the pushout instance consumed by the comparison.
  let _ : Algebra.IsPushout R R' A A' :=
    affineChart_sectionsIsPushout g' f' f g sq V U V' hU hV'
  comparisonApp M

/-- The canonical derived pushout base-change arrow on a compatible affine chart.

This is the geometric specialization of `affineChartFirstMapOf` at the actual derived
sections object, so the chart square and all scalar structures are assembled in one place. -/
noncomputable def affineChartFirstMap
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (K : ModuleDerived.Quasicoherent X)
    (V : S.affineOpens) (U : X.affineOpens) (V' : S'.affineOpens)
    (hU : U ≤ f ⁻¹ᵁ V) (hV' : V' ≤ g ⁻¹ᵁ V) :
    let U' := g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)
    affineBaseChangedSections
        (RingedSpace.sectionsRingOnOpen S.toRingedSpace V)
        (RingedSpace.sectionsRingOnOpen X.toRingedSpace U)
        (RingedSpace.sectionsRingOnOpen S'.toRingedSpace V')
        (f.appLE V U hU) (g.appLE V V' hV')
        ((RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace U).obj
          ((ModuleDerived.Quasicoherent.inclusion X).obj K)) ⟶
      affinePullbackSections
        (RingedSpace.sectionsRingOnOpen X.toRingedSpace U)
        (RingedSpace.sectionsRingOnOpen S'.toRingedSpace V')
        (RingedSpace.sectionsRingOnOpen X'.toRingedSpace U')
        (g'.appLE U U' inf_le_left) (f'.appLE V' U' inf_le_right)
        ((RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace U).obj
          ((ModuleDerived.Quasicoherent.inclusion X).obj K)) :=
  affineChartFirstMapOf g' f' f g sq V U V' hU hV'
    ((RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace U).obj
      ((ModuleDerived.Quasicoherent.inclusion X).obj K))

/-- The geometric first arrow is the general chart comparison evaluated on derived sections. -/
theorem affineChartFirstMap_eq_affineChartFirstMapOf
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (K : ModuleDerived.Quasicoherent X)
    (V : S.affineOpens) (U : X.affineOpens) (V' : S'.affineOpens)
    (hU : U ≤ f ⁻¹ᵁ V) (hV' : V' ≤ g ⁻¹ᵁ V) :
    affineChartFirstMap g' f' f g sq K V U V' hU hV' =
      affineChartFirstMapOf g' f' f g sq V U V' hU hV'
        ((RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace U).obj
          ((ModuleDerived.Quasicoherent.inclusion X).obj K)) := rfl

/-- On a compatible affine chart, extend derived sections along the map induced by `g'` and
then restrict scalars along the map induced by `f'`. -/
noncomputable def affinePullbackSectionsFunctor
    {X' X S' : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S')
    (U : X.affineOpens) (V' : S'.affineOpens) :
    CategoryTheory.Functor (ModuleDerived.Quasicoherent X)
      (DerivedCategory (ModuleCat
        (RingedSpace.sectionsRingOnOpen S'.toRingedSpace V'))) :=
  let U' := g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)
  ModuleDerived.Quasicoherent.inclusion X ⋙
    RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace U ⋙
    ModuleCat.derivedExtensionOfScalars (g'.appLE U U' inf_le_left).hom ⋙
    ModuleCat.derivedRestrictionOfScalars (f'.appLE V' U' inf_le_right).hom

/-- On a compatible affine chart, take derived sections of the pullback and then view them
over the changed base ring. -/
noncomputable def affineTargetPullbackSectionsFunctor
    {X' X S' : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S')
    (U : X.affineOpens) (V' : S'.affineOpens) :
    CategoryTheory.Functor (ModuleDerived.Quasicoherent X)
      (DerivedCategory (ModuleCat
        (RingedSpace.sectionsRingOnOpen S'.toRingedSpace V'))) :=
  let U' := g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)
  pullback g' ⋙ ModuleDerived.Quasicoherent.inclusion X' ⋙
    RingedSpace.moduleDerivedSectionsAtOpen X'.toRingedSpace U' ⋙
    ModuleCat.derivedRestrictionOfScalars (f'.appLE V' U' inf_le_right).hom

/-- The right tensor-factor map for the stalk square at `x'`. -/
noncomputable def pointBaseChangeRightMap
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (x' : X') :
    S'.presheaf.stalk (f' x') ⟶
      baseChangeRing (S.presheaf.stalk (f (g' x'))) (X.presheaf.stalk (g' x'))
        (S'.presheaf.stalk (f' x')) (f.stalkMap (g' x'))
        (baseChangeStalkMap g' f' f g sq x') :=
  -- Local instance justification (noncanonical choice): the stalk map of `f` fixes the left
  -- tensor-factor scalar structure at `x'`.
  let _ : Algebra (S.presheaf.stalk (f (g' x')))
      (X.presheaf.stalk (g' x')) := (f.stalkMap (g' x')).hom.toAlgebra
  -- Local instance justification (noncanonical choice): the transported stalk map of `g`
  -- fixes the right tensor-factor scalar structure at `x'`.
  let _ : Algebra (S.presheaf.stalk (f (g' x')))
      (S'.presheaf.stalk (f' x')) :=
    (baseChangeStalkMap g' f' f g sq x').hom.toAlgebra
  CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight :
      S'.presheaf.stalk (f' x') →ₐ[S.presheaf.stalk (f (g' x'))]
        X.presheaf.stalk (g' x') ⊗[S.presheaf.stalk (f (g' x'))]
          S'.presheaf.stalk (f' x')).toRingHom

/-- The canonical underlying stalkwise derived base change: restrict from
`𝒪_{X,g'(x')}` to `𝒪_{S,f(g'(x'))}` and then derive extension to
`𝒪_{S',f'(x')}`. -/
noncomputable def pointBaseChangeUnderlyingFunctor
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (x' : X') :
    CategoryTheory.Functor
      (DerivedCategory (ModuleCat (X.presheaf.stalk (g' x'))))
      (DerivedCategory (ModuleCat (S'.presheaf.stalk (f' x')))) :=
  ModuleCat.derivedRestrictionOfScalars (f.stalkMap (g' x')).hom ⋙
    ModuleCat.derivedExtensionOfScalars (baseChangeStalkMap g' f' f g sq x').hom

/-- A compatible affine quadruple for a cartesian square of schemes. -/
structure AffineBaseChangeChart.{v}
    {X' X S' S : Scheme.{v}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) where
  V : S.affineOpens
  U : X.affineOpens
  V' : S'.affineOpens
  U' : X'.affineOpens
  mapU : U ≤ f ⁻¹ᵁ V
  mapV' : V' ≤ g ⁻¹ᵁ V
  pullback_eq : (U' : X'.Opens) =
    g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)

namespace AffineBaseChangeChart

/-- The open fiber product of compatible affine opens is affine. This is local on the
base; no separation or quasi-compactness hypothesis on the ambient schemes is needed. -/
theorem isAffineOpen_pullback
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (sq : IsPullback g' f' f g)
    (V : S.affineOpens) (U : X.affineOpens) (V' : S'.affineOpens)
    (hU : U ≤ f ⁻¹ᵁ V) (hV' : V' ≤ g ⁻¹ᵁ V) :
    IsAffineOpen (g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)) := by
  let a : (U : X.Opens).toScheme ⟶ (V : S.Opens).toScheme := f.resLE _ _ hU
  let b : (V' : S'.Opens).toScheme ⟶ (V : S.Opens).toScheme := g.resLE _ _ hV'
  let p : CategoryTheory.Limits.pullback a b ⟶ CategoryTheory.Limits.pullback f g :=
    pullback.map a b f g (U : X.Opens).ι (V' : S'.Opens).ι (V : S.Opens).ι
      (by simp [a]) (by simp [b])
  haveI : IsAffine (U : X.Opens).toScheme := U.2
  haveI : IsAffine (V' : S'.Opens).toScheme := V'.2
  haveI : IsAffine (V : S.Opens).toScheme := V.2
  have hp : IsAffineOpen (pullback.fst f g ⁻¹ᵁ (U : X.Opens) ⊓
      pullback.snd f g ⁻¹ᵁ (V' : S'.Opens)) := by
    convert isAffineOpen_opensRange p using 1
    apply TopologicalSpace.Opens.ext
    simp [p, Scheme.Pullback.range_map]
  convert hp.preimage_of_isIso sq.isoPullback.hom using 1 <;>
    simp [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage]

/-- Compatible affine base-change charts cover every cartesian square of schemes.
Choose an affine neighborhood of the common image, then affine neighborhoods inside
its two inverse images; their open fiber product contains the original point. -/
theorem exists_mem
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (sq : IsPullback g' f' f g) (x' : X') :
    ∃ c : AffineBaseChangeChart g' f' f g, x' ∈ (c.U' : X'.Opens) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, _⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open
      (show f (g' x') ∈ (⊤ : S.Opens) from trivial) (⊤ : S.Opens).isOpen
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxV (f ⁻¹ᵁ V).isOpen
  have hxV' : g (f' x') ∈ V := by
    rw [← Scheme.Hom.comp_apply, ← sq.w, Scheme.Hom.comp_apply]
    exact hxV
  obtain ⟨_, ⟨V', hV', rfl⟩, hxV', hV'V⟩ :=
    S'.isBasis_affineOpens.exists_subset_of_mem_open hxV' (g ⁻¹ᵁ V).isOpen
  exact ⟨⟨⟨V, hV⟩, ⟨U, hU⟩, ⟨V', hV'⟩,
    ⟨g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V', isAffineOpen_pullback sq
      ⟨V, hV⟩ ⟨U, hU⟩ ⟨V', hV'⟩ hUV hV'V⟩, hUV, hV'V, rfl⟩,
    hxU, hxV'⟩

/-- Construct a compatible affine chart from its four affine opens and compatibility data. -/
noncomputable def of
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (V : S.affineOpens) (U : X.affineOpens) (V' : S'.affineOpens)
    (U' : X'.affineOpens) (mapU : U ≤ f ⁻¹ᵁ V) (mapV' : V' ≤ g ⁻¹ᵁ V)
    (pullback_eq : (U' : X'.Opens) =
      g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)) :
    AffineBaseChangeChart g' f' f g where
  V := V
  U := U
  V' := V'
  U' := U'
  mapU := mapU
  mapV' := mapV'
  pullback_eq := pullback_eq

/-- A compatible affine chart satisfies the two mapping conditions and the pullback-open
identity from its construction. -/
theorem spec
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (c : AffineBaseChangeChart g' f' f g) :
    c.U ≤ f ⁻¹ᵁ c.V ∧ c.V' ≤ g ⁻¹ᵁ c.V ∧
      (c.U' : X'.Opens) =
        g' ⁻¹ᵁ (c.U : X.Opens) ⊓ f' ⁻¹ᵁ (c.V' : S'.Opens) := sorry

/-- Every point of the pullback affine open maps into its chosen affine open in `S'`. -/
theorem mapU'
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (c : AffineBaseChangeChart g' f' f g) :
    (c.U' : X'.Opens) ≤ f' ⁻¹ᵁ (c.V' : S'.Opens) := sorry

/-- Membership in the chosen target affine open gives membership in its pullback-open
presentation. -/
theorem memPullback
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (c : AffineBaseChangeChart g' f' f g) {x' : X'}
    (hx' : x' ∈ (c.U' : X'.Opens)) :
    x' ∈ g' ⁻¹ᵁ (c.U : X.Opens) ⊓ f' ⁻¹ᵁ (c.V' : S'.Opens) := sorry

end AffineBaseChangeChart

/-- The affine open presented by the fiber-product equation of a compatible chart. -/
def AffineBaseChangeChart.inducedU'
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (c : AffineBaseChangeChart g' f' f g) : X'.affineOpens :=
  ⟨g' ⁻¹ᵁ (c.U : X.Opens) ⊓ f' ⁻¹ᵁ (c.V' : S'.Opens),
    c.pullback_eq ▸ c.U'.2⟩

/-- The affine open induced by the fiber-product presentation is the chart's chosen
target affine open. -/
theorem AffineBaseChangeChart.inducedU'_eq
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (c : AffineBaseChangeChart g' f' f g) : c.inducedU' = c.U' := sorry

/-- Iterated derived pullback on `ModuleDerived.Quasicoherent` is canonically isomorphic to pullback along
the composite. -/
noncomputable def pullbackCompObjIso
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (K : ModuleDerived.Quasicoherent X) :
    (pullback g).obj ((pullback f).obj K) ≅ (pullback (g ≫ f)).obj K :=
  (ModuleDerived.quasicoherentProperty Z).fullyFaithfulι.preimageIso
    ((pullback.inclusionIso g).app ((pullback f).obj K) ≪≫
      (RingedSpace.modulePullbackDerived g.toLRSHom.toShHom).mapIso
        ((pullback.inclusionIso f).app K) ≪≫
      (RingedSpace.modulePullbackDerived.compIso g.toLRSHom.toShHom
        f.toLRSHom.toShHom
        (RingedSpace.modulePullbackDerived.compComparison_isIso
          g.toLRSHom.toShHom f.toLRSHom.toShHom)).app ((ModuleDerived.Quasicoherent.inclusion X).obj K) ≪≫
      (pullback.inclusionIso (g ≫ f)).symm.app K)

/-- The affine functor is an equivalence, by the derived module equivalence followed by the
affine cohomology comparison. -/
noncomputable instance affineFunctorIsEquivalence (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)] :
    Functor.IsEquivalence (affineFunctor A) :=
  (((affineModuleEquivalence A).mapDerivedCategory.trans
    (DerivedCategory.CohomologyIn.Comparison.functor
      (RingedSpace.quasiCoherentModuleProperty
        (Spec A).toRingedSpace)).asEquivalence)).isEquivalence_functor

/-- The canonical affine module model of a derived quasi-coherent complex on an affine open. -/
noncomputable def affineLocalModel
    {X : Scheme.{u}} (K : ModuleDerived.Quasicoherent X) (U : X.affineOpens) :
    DerivedCategory (ModuleCat
      (RingedSpace.sectionsRingOnOpen X.toRingedSpace U)) :=
  (affineFunctor (RingedSpace.sectionsRingOnOpen X.toRingedSpace U)).inv.obj
    ((pullback U.2.fromSpec).obj K)

/-- The affine module model is a canonical representative of derived sections on the affine
open. -/
theorem affineLocalModel_represents_sections
    {X : Scheme.{u}} (K : ModuleDerived.Quasicoherent X) (U : X.affineOpens) :
    IsIsomorphic (affineLocalModel K U)
      ((RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace U).obj
        ((ModuleDerived.Quasicoherent.inclusion X).obj K)) := sorry

/-- The canonical `𝒪_{X'}(U')`-linear second arrow of the affine base-change comparison. -/
noncomputable def canonicalAffineLinearMap
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (c : AffineBaseChangeChart g' f' f g) :
    let U' := c.inducedU'
    (ModuleCat.derivedExtensionOfScalars (g'.appLE c.U U' inf_le_left).hom).obj
        (affineLocalModel K c.U) ⟶ affineLocalModel K' U' :=
  let U' := c.inducedU'
  let A := RingedSpace.sectionsRingOnOpen X.toRingedSpace c.U
  let A' := RingedSpace.sectionsRingOnOpen X'.toRingedSpace U'
  let φ := g'.appLE c.U U' inf_le_left
  let E := (pullback c.U.2.fromSpec).obj K
  let E' := (pullback U'.2.fromSpec).obj K'
  let hcomm : Spec.map φ ≫ c.U.2.fromSpec = U'.2.fromSpec ≫ g' :=
    IsAffineOpen.SpecMap_appLE_fromSpec g' c.U.2 U'.2 inf_le_left
  (affineFunctor A').preimage
    ((affinePullbackIso φ).hom.app (affineLocalModel K c.U) ≫
      (pullback (Spec.map φ)).map
        ((affineFunctor A).asEquivalence.counitIso.hom.app E) ≫
      (pullbackCompObjIso c.U.2.fromSpec (Spec.map φ) K).hom ≫
      eqToHom (congrArg (fun q : Spec A' ⟶ X ↦ (pullback q).obj K) hcomm) ≫
      (pullbackCompObjIso g' U'.2.fromSpec K).inv ≫
      (pullback U'.2.fromSpec).map α ≫
      (affineFunctor A').asEquivalence.counitIso.inv.app E')

/-- The two canonical arrows in the affine base-change comparison on a compatible chart. -/
noncomputable def canonicalAffineComparison
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (c : AffineBaseChangeChart g' f' f g) :
    let U' := c.inducedU'
    AffineBaseChangeComparison
      (RingedSpace.sectionsRingOnOpen S.toRingedSpace c.V)
      (RingedSpace.sectionsRingOnOpen X.toRingedSpace c.U)
      (RingedSpace.sectionsRingOnOpen S'.toRingedSpace c.V')
      (RingedSpace.sectionsRingOnOpen X'.toRingedSpace U')
      (f.appLE c.V c.U c.mapU) (g.appLE c.V c.V' c.mapV')
      (g'.appLE c.U U' inf_le_left) (f'.appLE c.V' U' inf_le_right)
      (affineLocalModel K c.U) (affineLocalModel K' U') :=
  let U' := c.inducedU'
  AffineBaseChangeComparison.of
    (RingedSpace.sectionsRingOnOpen S.toRingedSpace c.V)
    (RingedSpace.sectionsRingOnOpen X.toRingedSpace c.U)
    (RingedSpace.sectionsRingOnOpen S'.toRingedSpace c.V')
    (RingedSpace.sectionsRingOnOpen X'.toRingedSpace U')
    (f.appLE c.V c.U c.mapU) (g.appLE c.V c.V' c.mapV')
    (g'.appLE c.U U' inf_le_left) (f'.appLE c.V' U' inf_le_right)
    (affineLocalModel K c.U) (affineLocalModel K' U')
    (affineChartFirstMapOf g' f' f g sq c.V c.U c.V' c.mapU c.mapV'
      (affineLocalModel K c.U))
    ((ModuleCat.derivedRestrictionOfScalars
      (f'.appLE c.V' U' inf_le_right).hom).map
        (canonicalAffineLinearMap K K' α c))

/-- The canonical affine comparison map is the composite of its two canonical arrows. -/
noncomputable def canonicalAffineComparisonMap
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (c : AffineBaseChangeChart g' f' f g) :=
  (canonicalAffineComparison g' f' f g sq K K' α c).map


/-- The canonical section-pullback transformation before restriction to the base ring.
It is defined for every pair of opens; invertibility is asserted only for compatible
cartesian affine charts. -/
noncomputable def affineChartPullbackMap
    {X' X S' : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ S')
    (U : X.affineOpens) (V' : S'.affineOpens) :
    let U' := g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)
    ModuleDerived.Quasicoherent.inclusion X ⋙
        RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace U ⋙
        ModuleCat.derivedExtensionOfScalars (g'.appLE U U' inf_le_left).hom ⟶
      pullback g' ⋙ ModuleDerived.Quasicoherent.inclusion X' ⋙
        RingedSpace.moduleDerivedSectionsAtOpen X'.toRingedSpace U' :=
  let U' := g' ⁻¹ᵁ (U : X.Opens) ⊓ f' ⁻¹ᵁ (V' : S'.Opens)
  Functor.whiskerLeft (ModuleDerived.Quasicoherent.inclusion X)
      (RingedSpace.ModuleDerived.Sections.Pullback.natTrans g'.toShHom U U' inf_le_left) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (pullback.inclusionIso g').inv _ ≫
    (Functor.associator _ _ _).hom

/-- On a compatible cartesian affine chart, the canonical section-pullback map
is invertible. Both mapping conditions are essential to ensure the target open is affine. -/
theorem affineChartPullbackMap_isIso
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g)
    (V : S.affineOpens) (U : X.affineOpens) (V' : S'.affineOpens)
    (hU : U ≤ f ⁻¹ᵁ V) (hV' : V' ≤ g ⁻¹ᵁ V) :
    IsIso (affineChartPullbackMap g' f' U V') := sorry

/-- The affine identification inverts the specified section-pullback map. -/
noncomputable def affineChartPullbackIso
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g)
    (V : S.affineOpens) (U : X.affineOpens) (V' : S'.affineOpens)
    (hU : U ≤ f ⁻¹ᵁ V) (hV' : V' ≤ g ⁻¹ᵁ V) :=
  letI := affineChartPullbackMap_isIso g' f' f g sq V U V' hU hV'
  asIso (affineChartPullbackMap g' f' U V')



structure CohomologyBaseChangeModel.{v}
    {X' X S' S : Scheme.{v}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) where
  affineComparison : ∀ (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (c : AffineBaseChangeChart g' f' f g),
    let U' := c.inducedU'
    AffineBaseChangeComparison
      (RingedSpace.sectionsRingOnOpen S.toRingedSpace c.V)
      (RingedSpace.sectionsRingOnOpen X.toRingedSpace c.U)
      (RingedSpace.sectionsRingOnOpen S'.toRingedSpace c.V')
      (RingedSpace.sectionsRingOnOpen X'.toRingedSpace U')
      (f.appLE c.V c.U c.mapU) (g.appLE c.V c.V' c.mapV')
      (g'.appLE c.U U' inf_le_left) (f'.appLE c.V' U' inf_le_right)
      (affineLocalModel K c.U) (affineLocalModel K' U')

namespace CohomologyBaseChangeModel

noncomputable def canonical
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) :
    CohomologyBaseChangeModel g' f' f g sq where
  affineComparison := fun K K' α c ↦
    canonicalAffineComparison g' f' f g sq K K' α c

noncomputable def pointComparison
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g} (_D : CohomologyBaseChangeModel g' f' f g sq)
    (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (x' : X') :=
  canonicalPointComparisonMap g' f' f g sq K K' α x'

noncomputable def pointMap
    {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    {sq : IsPullback g' f' f g} (_D : CohomologyBaseChangeModel g' f' f g sq)
    (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (x' : X') (i : ℤ) :=
  canonicalPointCohomologyMap g' f' f g sq K K' α x' i

theorem canonical_pointMap_spec
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (x' : X') (i : ℤ) :
    (canonical g' f' f g sq).pointMap K K' α x' i =
      canonicalPointCohomologyMap g' f' f g sq K K' α x' i := rfl

theorem canonical_affineComparison_spec
    {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    (sq : IsPullback g' f' f g) (K : ModuleDerived.Quasicoherent X) (K' : ModuleDerived.Quasicoherent X')
    (α : (pullback g').obj K ⟶ K') (c : AffineBaseChangeChart g' f' f g) :
    (canonical g' f' f g sq).affineComparison K K' α c =
      canonicalAffineComparison g' f' f g sq K K' α c := sorry

end CohomologyBaseChangeModel

end AlgebraicGeometry.Scheme.DerivedQCoh

end

