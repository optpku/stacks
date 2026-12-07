module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.StructureSheaf
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.Acyclic
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism
import ReasLib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous.Quasicoherent
import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.LeftDerived
import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology

/-!
# Derived pushforward along an affine morphism

Derived direct image along the canonical morphism to the pushed-forward structure sheaf is an
equivalence on derived modules with quasicoherent cohomology. Its composite with restriction of
scalars agrees with ordinary derived pushforward.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X S : Scheme.{u}}

namespace affinePushforwardToPushforwardStructure

/-- For an affine morphism, derived direct image to `(S, f_*𝒪_X)` preserves quasicoherent
cohomology. -/
theorem mapsTo (f : X ⟶ S) [IsAffineHom f] :
    DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ≤
      (DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty
          (RingedSpace.Hom.PushforwardStructure.target f.toShHom))).inverseImage
        (RingedSpace.moduleDerivedPushforward
          (RingedSpace.Hom.PushforwardStructure.lift f.toShHom)) := sorry

end affinePushforwardToPushforwardStructure

/-- Derived direct image along `X ⟶ (S, f_*𝒪_X)`, restricted to derived modules with
quasicoherent cohomology. -/
noncomputable def affinePushforwardToPushforwardStructure (f : X ⟶ S) [IsAffineHom f] :
    DerivedCategory.CohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ⥤
      PushforwardQCoh f :=
  FullSubcategory.restrict
    (RingedSpace.moduleDerivedPushforward
      (RingedSpace.Hom.PushforwardStructure.lift f.toShHom))
    (affinePushforwardToPushforwardStructure.mapsTo f)

/-- At a point over `q ∈ Spec B`, the stalk map of the canonical lift is the
localization map `A_q → A_p` on an affine chart `Spec A → Spec B`. In particular it is
flat. This assertion concerns the lift to the pushed-forward structure sheaf, and does not
require the original scheme morphism to be flat. -/
theorem affineLift_flatAt (f : X ⟶ S) [IsAffineHom f] (x : X) :
    RingedSpace.Hom.FlatAt
      (RingedSpace.Hom.PushforwardStructure.lift f.toShHom) x := sorry

/-- The canonical ringed-space lift of an affine morphism is flat. -/
instance affineLift_isFlat (f : X ⟶ S) [IsAffineHom f] :
    RingedSpace.Hom.IsFlat (RingedSpace.Hom.PushforwardStructure.lift f.toShHom) :=
  ⟨affineLift_flatAt f⟩

/-- Actual pullback along the affine lift is exact, by the stalkwise flatness criterion. -/
theorem affineLift_pullback_exact (f : X ⟶ S) [IsAffineHom f] :
    exactFunctor _ _
      (RingedSpace.Hom.pullback (RingedSpace.Hom.PushforwardStructure.lift f.toShHom)) :=
  RingedSpace.Hom.IsFlat.pullback_exact _

namespace affinePullbackFromPushforwardStructure

/-- Actual derived pullback along the canonical lift preserves quasi-coherent cohomology. -/
theorem mapsTo (f : X ⟶ S) [IsAffineHom f] :
    DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty
          (RingedSpace.Hom.PushforwardStructure.target f.toShHom)) ≤
      (DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).inverseImage
        (RingedSpace.modulePullbackDerived
          (RingedSpace.Hom.PushforwardStructure.lift f.toShHom)) := by
  intro K hK n
  let g := RingedSpace.Hom.PushforwardStructure.lift f.toShHom
  let F := RingedSpace.Hom.IsFlat.exactPullback g
  let ε := (RingedSpace.modulePullbackToDerived g).totalLeftDerivedCounit
    DerivedCategory.Qh (RingedSpace.ModuleQis (RingedSpace.Hom.PushforwardStructure.target f.toShHom))
  have h := RingedSpace.modulePullbackDerived.isLeftDerivedFunctor g
  let e := ExactFunctor.LeftDerived.comparisonIso F
    (RingedSpace.modulePullbackDerived g) ε h
    (ExactFunctor.LeftDerived.comparison_isIso F
      (RingedSpace.modulePullbackDerived g) ε h)
  let M := (DerivedCategory.homologyFunctor (RingedSpace.Hom.PushforwardStructure.target f.toShHom).Modules n).obj K
  haveI : M.IsQuasicoherent := hK n
  have hM : RingedSpace.quasiCoherentModuleProperty X.toRingedSpace
      ((RingedSpace.Hom.pullback g).obj M) := by infer_instance
  exact (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace).prop_of_iso
    ((F.homologyIso K n).symm ≪≫
      (DerivedCategory.homologyFunctor X.toRingedSpace.Modules n).mapIso (e.app K)) hM

end affinePullbackFromPushforwardStructure

/-- The actual `Lg^*`, for `g : X → (S, f_*𝒪_X)`, restricted to quasi-coherent cohomology. -/
noncomputable def affinePullbackFromPushforwardStructure (f : X ⟶ S) [IsAffineHom f] :
    PushforwardQCoh f ⥤ DerivedQCoh X :=
  FullSubcategory.restrict
    (RingedSpace.modulePullbackDerived
      (RingedSpace.Hom.PushforwardStructure.lift f.toShHom))
    (affinePullbackFromPushforwardStructure.mapsTo f)

/-- The actual derived-adjunction unit restricted to quasi-coherent cohomology. -/
noncomputable def affineLiftUnit (f : X ⟶ S) [IsAffineHom f] :
    𝟭 (PushforwardQCoh f) ⟶
      affinePullbackFromPushforwardStructure f ⋙ affinePushforwardToPushforwardStructure f where
  app K := homMk ((RingedSpace.moduleDerivedAdjunction
    (RingedSpace.Hom.PushforwardStructure.lift f.toShHom)).unit.app K.obj)
  naturality _ _ a := by
    apply ObjectProperty.hom_ext
    exact (RingedSpace.moduleDerivedAdjunction
      (RingedSpace.Hom.PushforwardStructure.lift f.toShHom)).unit.naturality a.hom

/-- The actual derived-adjunction counit restricted to quasi-coherent cohomology. -/
noncomputable def affineLiftCounit (f : X ⟶ S) [IsAffineHom f] :
    affinePushforwardToPushforwardStructure f ⋙ affinePullbackFromPushforwardStructure f ⟶
      𝟭 (DerivedQCoh X) where
  app K := homMk ((RingedSpace.moduleDerivedAdjunction
    (RingedSpace.Hom.PushforwardStructure.lift f.toShHom)).counit.app K.obj)
  naturality _ _ a := by
    apply ObjectProperty.hom_ext
    exact (RingedSpace.moduleDerivedAdjunction
      (RingedSpace.Hom.PushforwardStructure.lift f.toShHom)).counit.naturality a.hom

/-- The specified adjunction unit is invertible on quasi-coherent complexes for affine `f`. -/
theorem affineLiftUnit_isIso (f : X ⟶ S) [IsAffineHom f] :
    IsIso (affineLiftUnit f) := sorry

/-- The specified adjunction counit is invertible on quasi-coherent complexes for affine `f`. -/
theorem affineLiftCounit_isIso (f : X ⟶ S) [IsAffineHom f] :
    IsIso (affineLiftCounit f) := sorry

/-- Affine pushforward with the actual pullback as its quasi-inverse. The only inverses taken
are those of the specified derived-adjunction unit and counit. -/
noncomputable def affinePushforwardToPushforwardStructureEquivalence
    (f : X ⟶ S) [IsAffineHom f] : DerivedQCoh X ≌ PushforwardQCoh f := by
  letI := affineLiftUnit_isIso f
  letI := affineLiftCounit_isIso f
  exact CategoryTheory.Equivalence.mk (affinePushforwardToPushforwardStructure f)
    (affinePullbackFromPushforwardStructure f)
    (asIso (affineLiftCounit f)).symm (asIso (affineLiftUnit f)).symm

/-- The inverse of the constructed affine equivalence is the actual restricted pullback. -/
@[simp]
theorem affinePushforwardToPushforwardStructureEquivalence_inverse
    (f : X ⟶ S) [IsAffineHom f] :
    (affinePushforwardToPushforwardStructureEquivalence f).inverse =
      affinePullbackFromPushforwardStructure f := rfl

namespace affinePushforwardToPushforwardStructure

/-- Derived direct image to `(S, f_*𝒪_X)` is an equivalence for an affine morphism. -/
instance isEquivalence (f : X ⟶ S) [IsAffineHom f] :
    Functor.IsEquivalence (affinePushforwardToPushforwardStructure f) :=
  (affinePushforwardToPushforwardStructureEquivalence f).isEquivalence_functor

/-- Restriction of scalars after affine derived pushforward is naturally isomorphic to the
usual derived pushforward restricted to quasicoherent cohomology. -/
theorem compRestriction_isomorphic (f : X ⟶ S) [IsAffineHom f] :
    IsIsomorphic
      (affinePushforwardToPushforwardStructure f ⋙ pushforwardQCohRestriction f)
      (pushforwardCohomologyIn f) := sorry

end affinePushforwardToPushforwardStructure

namespace pushforwardCohomologyIn

/-- Derived pushforward on complexes with quasicoherent cohomology reflects isomorphisms along
an affine morphism. -/
instance reflectsIsomorphisms_of_isAffineHom (f : X ⟶ S) [IsAffineHom f] :
    (pushforwardCohomologyIn f).ReflectsIsomorphisms := sorry

end pushforwardCohomologyIn

/-- For a morphism of commutative rings `φ : A ⟶ B`, derived pushforward along
`Spec.map φ : Spec B ⟶ Spec A` intertwines the inverse affine global-sections
equivalences with derived restriction of scalars along `φ.hom`. -/
theorem affinePushforwardSquare_isomorphic {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    IsIsomorphic
      ((affineGlobalSections B).inv ⋙ pushforwardCohomologyIn (Spec.map φ))
      (ModuleCat.derivedRestrictionOfScalars φ.hom ⋙
        (affineGlobalSections A).inv) := sorry

/-- Along an affine morphism, derived quasicoherent pushforward commutes up to natural
isomorphism with comparison to derived modules having quasicoherent cohomology. -/
theorem pushforwardComparison_isomorphic_of_isAffineHom {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] :
    IsIsomorphic (QCoh.Derived.pushforward f ⋙ comparison Y)
      (comparison X ⋙ pushforwardCohomologyIn f) := sorry

end AlgebraicGeometry.Scheme.DerivedQCoh
