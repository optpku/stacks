module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.PseudoCoherent.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.Coextension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint.BoundedBelow
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded
import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.LeftDerived

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty
open DerivedCategory.TStructure
open DerivedCategory.Plus
open DerivedCategory.Plus.CohomologyIn
open AlgebraicGeometry
open RingedSpace.Hom RingedSpace.ModuleDerived
open RingedSpace.Hom.PushforwardStructure
open SheafOfModules.RingedSite.DerivedCoextension
open RingedSpace.ModuleDerived.KFlat
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X Y : Scheme.{u}}

/-- The bounded-below derived category of modules with quasi-coherent cohomology over the
pushed-forward structure sheaf `f_*𝒪_Y`. -/
abbrev PushforwardQCohPlus (f : Y ⟶ X) :=
  CohomologyIn
    (RingedSpace.quasiCoherentModuleProperty
      (target f.toShHom))

/-- Derived coextension from bounded-below quasi-coherent complexes on `X`, viewed in the
ambient derived category of modules over `f_*𝒪_Y`. -/
noncomputable abbrev derivedCoextensionAmbient (f : Y ⟶ X) :
    Plus X ⥤ RingedSpace.ModuleDerived
      (target f.toShHom) :=
  CohomologyIn.ambient
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ⋙
    functor.{u, u}
      (commRingSheafPushforwardMap f.toShHom)

/-- Pseudo-coherence and finiteness make derived coextension preserve bounded-below
objects. -/
theorem derivedCoextensionAmbient_boundedBelow (f : Y ⟶ X)
    [IsFinite f] [PseudoCoherent f] :
    ∀ K : Plus X,
      (t.plus : ObjectProperty
        (RingedSpace.ModuleDerived
          (target f.toShHom)))
        ((derivedCoextensionAmbient f).obj K) := sorry

/-- The bounded-below lift of derived coextension along `𝒪_X ⟶ f_*𝒪_Y`. -/
noncomputable def derivedCoextensionToPlus (f : Y ⟶ X)
    [IsFinite f] [PseudoCoherent f] :
    Plus X ⥤ DerivedCategory.Plus
      (target f.toShHom).Modules :=
  (t.plus : ObjectProperty
      (RingedSpace.ModuleDerived
        (target f.toShHom))).lift
    (derivedCoextensionAmbient f) (derivedCoextensionAmbient_boundedBelow f)

/-- Derived coextension from a bounded-below quasi-coherent complex has quasi-coherent
cohomology over `f_*𝒪_Y`. -/
theorem derivedCoextensionToPlus_quasicoherent (f : Y ⟶ X)
    [IsFinite f] [PseudoCoherent f] :
    ∀ K : Plus X,
      cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty
          (target f.toShHom))
        ((derivedCoextensionToPlus f).obj K) := sorry

/-- The bounded-below finite pseudo-coherent internal-Hom/coextension functor. -/
noncomputable def derivedInternalHomPlus (f : Y ⟶ X)
    [IsFinite f] [PseudoCoherent f] : Plus X ⥤ PushforwardQCohPlus f :=
  (cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty
        (target f.toShHom))).lift
    (derivedCoextensionToPlus f) (derivedCoextensionToPlus_quasicoherent f)

/-- The underlying `𝒪_X`-linear functor of the bounded internal-Hom construction is derived
internal Hom from `f_*𝒪_Y`. -/
theorem derivedInternalHomPlus_restriction_isomorphic
    (f : Y ⟶ X) [IsFinite f] [PseudoCoherent f]
    [HomotopyTensorDescends X.toRingedSpace]
    [TensorDescends X.toRingedSpace]
    [IsLocalization X.toRingedSpace]
    (H : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace)) :
    IsIsomorphic
      (derivedInternalHomPlus f ⋙
        CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty
            (target f.toShHom)) ⋙
        restriction.{u, u}
          (commRingSheafPushforwardMap f.toShHom))
      (CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ⋙
        MonoidalClosed.ihomOf H (pushforwardStructureSheaf f).obj) := sorry

/-- The chosen right adjoint to derived pushforward, viewed as an ambient functor on
bounded-below objects. -/
noncomputable abbrev rightAdjointAmbient
    (a : DerivedQCoh X ⥤ DerivedQCoh Y) :
    Plus X ⥤ RingedSpace.ModuleDerived Y.toRingedSpace :=
  toUnbounded
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ⋙ a ⋙
    (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).ι

/-- A finite morphism over a quasi-compact, quasi-separated target gives a bounded-below
ambient right-adjoint image. -/
theorem rightAdjointAmbient_boundedBelow (f : Y ⟶ X)
    [IsFinite f] [PseudoCoherent f] [CompactSpace X] [QuasiSeparatedSpace X]
    (a : DerivedQCoh X ⥤ DerivedQCoh Y)
    (adj : pushforwardCohomologyIn f ⊣ a) :
    ∀ K : Plus X,
      (t.plus : ObjectProperty (RingedSpace.ModuleDerived Y.toRingedSpace))
        ((rightAdjointAmbient a).obj K) := sorry

/-- The lift of a chosen right adjoint to the bounded-below ambient derived category. -/
noncomputable def rightAdjointToPlus (f : Y ⟶ X)
    [IsFinite f] [PseudoCoherent f] [CompactSpace X] [QuasiSeparatedSpace X]
    (a : DerivedQCoh X ⥤ DerivedQCoh Y)
    (adj : pushforwardCohomologyIn f ⊣ a) :
    Plus X ⥤ DerivedCategory.Plus Y.toRingedSpace.Modules :=
  (t.plus : ObjectProperty (RingedSpace.ModuleDerived Y.toRingedSpace)).lift
    (rightAdjointAmbient a) (rightAdjointAmbient_boundedBelow f a adj)

/-- The bounded-below lift of a chosen right adjoint retains quasi-coherent cohomology. -/
theorem rightAdjointToPlus_quasicoherent (f : Y ⟶ X)
    [IsFinite f] [PseudoCoherent f] [CompactSpace X] [QuasiSeparatedSpace X]
    (a : DerivedQCoh X ⥤ DerivedQCoh Y)
    (adj : pushforwardCohomologyIn f ⊣ a) :
    ∀ K : Plus X,
      DerivedCategory.Plus.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)
        ((rightAdjointToPlus f a adj).obj K) := by
  intro K
  exact (a.obj ((toUnbounded _).obj K)).property

/-- The bounded-below restriction of a chosen right adjoint to derived pushforward. -/
noncomputable def rightAdjointPlus (f : Y ⟶ X)
    [IsFinite f] [PseudoCoherent f] [CompactSpace X] [QuasiSeparatedSpace X]
    (a : DerivedQCoh X ⥤ DerivedQCoh Y)
    (adj : pushforwardCohomologyIn f ⊣ a) : Plus X ⥤ Plus Y :=
  (DerivedCategory.Plus.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).lift
    (rightAdjointToPlus f a adj) (rightAdjointToPlus_quasicoherent f a adj)

/-- The ambient affine pushforward to the pushed-forward structure sheaf on bounded-below
objects. -/
noncomputable abbrev affinePushforwardAmbient (f : Y ⟶ X) [IsAffineHom f] :
    Plus Y ⥤ RingedSpace.ModuleDerived
      (target f.toShHom) :=
  toUnbounded
      (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace) ⋙
    affinePushforwardToPushforwardStructure f ⋙
    (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty
        (target f.toShHom))).ι

/-- Affine pushforward to the pushed-forward structure sheaf preserves the bounded-below
condition. -/
theorem affinePushforwardAmbient_boundedBelow (f : Y ⟶ X) [IsAffineHom f] :
    ∀ K : Plus Y,
      (t.plus : ObjectProperty
        (RingedSpace.ModuleDerived
          (target f.toShHom)))
        ((affinePushforwardAmbient f).obj K) := sorry

/-- The lift of affine pushforward to the bounded-below ambient derived category. -/
noncomputable def affinePushforwardToPlus (f : Y ⟶ X) [IsAffineHom f] :
    Plus Y ⥤ DerivedCategory.Plus
      (target f.toShHom).Modules :=
  (t.plus : ObjectProperty
      (RingedSpace.ModuleDerived
        (target f.toShHom))).lift
    (affinePushforwardAmbient f) (affinePushforwardAmbient_boundedBelow f)

/-- The bounded-below lift of affine pushforward retains quasi-coherent cohomology. -/
theorem affinePushforwardToPlus_quasicoherent (f : Y ⟶ X) [IsAffineHom f] :
    ∀ K : Plus Y,
      cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty
          (target f.toShHom))
        ((affinePushforwardToPlus f).obj K) := by
  intro K
  exact ((affinePushforwardToPushforwardStructure f).obj
    ((toUnbounded _).obj K)).property

/-- The bounded-below restriction of the canonical affine pushforward equivalence. -/
noncomputable def affinePushforwardToPushforwardStructurePlus (f : Y ⟶ X)
    [IsAffineHom f] : Plus Y ⥤ PushforwardQCohPlus f :=
  (cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty
        (target f.toShHom))).lift
    (affinePushforwardToPlus f) (affinePushforwardToPlus_quasicoherent f)

/-- Actual affine pullback, on bounded-below inputs, before imposing its output bound. -/
noncomputable abbrev affinePullbackAmbient (f : Y ⟶ X) [IsAffineHom f] :
    PushforwardQCohPlus f ⥤ RingedSpace.ModuleDerived Y.toRingedSpace :=
  CohomologyIn.ambient
      (RingedSpace.quasiCoherentModuleProperty (target f.toShHom)) ⋙
    RingedSpace.modulePullbackDerived (lift f.toShHom)

/-- Flatness of the canonical affine lift makes its actual derived pullback preserve
bounded-below objects. No finiteness or pseudo-coherence assumption is needed. -/
theorem affinePullbackAmbient_boundedBelow (f : Y ⟶ X) [IsAffineHom f] :
    ∀ K : PushforwardQCohPlus f,
      (t.plus : ObjectProperty (RingedSpace.ModuleDerived Y.toRingedSpace))
        ((affinePullbackAmbient f).obj K) := by
  intro K
  let g := lift f.toShHom
  let F := RingedSpace.Hom.IsFlat.exactPullback g
  let ε := (RingedSpace.modulePullbackToDerived g).totalLeftDerivedCounit
    DerivedCategory.Qh (RingedSpace.ModuleQis (target f.toShHom))
  have h := RingedSpace.modulePullbackDerived.isLeftDerivedFunctor g
  let e := ExactFunctor.LeftDerived.comparisonIso F
    (RingedSpace.modulePullbackDerived g) ε h
    (ExactFunctor.LeftDerived.comparison_isIso F
      (RingedSpace.modulePullbackDerived g) ε h)
  exact (t.plus : ObjectProperty (RingedSpace.ModuleDerived Y.toRingedSpace)).prop_of_iso
    (e.app K.obj.obj) (ExactFunctor.Derived.Plus.mapsTo F K.obj.obj K.obj.property)

/-- Lift the actual affine pullback to bounded-below derived modules. -/
noncomputable def affinePullbackToPlus (f : Y ⟶ X) [IsAffineHom f] :
    PushforwardQCohPlus f ⥤ DerivedCategory.Plus Y.toRingedSpace.Modules :=
  (t.plus : ObjectProperty (RingedSpace.ModuleDerived Y.toRingedSpace)).lift
    (affinePullbackAmbient f) (affinePullbackAmbient_boundedBelow f)

/-- The bounded-below lift retains the quasi-coherent cohomology of actual affine pullback. -/
theorem affinePullbackToPlus_quasicoherent (f : Y ⟶ X) [IsAffineHom f] :
    ∀ K : PushforwardQCohPlus f,
      cohomologyIn (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)
        ((affinePullbackToPlus f).obj K) := by
  intro K
  exact affinePullbackFromPushforwardStructure.mapsTo f K.obj.obj K.property

/-- The actual affine `Lg^*`, restricted to bounded-below quasi-coherent complexes. -/
noncomputable def affinePullbackFromPushforwardStructurePlus (f : Y ⟶ X) [IsAffineHom f] :
    PushforwardQCohPlus f ⥤ Plus Y :=
  (cohomologyIn (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).lift
    (affinePullbackToPlus f) (affinePullbackToPlus_quasicoherent f)

/-- The specified derived-adjunction unit on bounded-below quasi-coherent complexes. -/
noncomputable def affineLiftUnitPlus (f : Y ⟶ X) [IsAffineHom f] :
    𝟭 (PushforwardQCohPlus f) ⟶
      affinePullbackFromPushforwardStructurePlus f ⋙
        affinePushforwardToPushforwardStructurePlus f where
  app K := homMk (homMk (((affineLiftUnit f).app ((toUnbounded _).obj K)).hom))
  naturality _ _ a := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact (RingedSpace.moduleDerivedAdjunction (lift f.toShHom)).unit.naturality a.hom.hom

/-- The specified derived-adjunction counit on bounded-below quasi-coherent complexes. -/
noncomputable def affineLiftCounitPlus (f : Y ⟶ X) [IsAffineHom f] :
    affinePushforwardToPushforwardStructurePlus f ⋙
      affinePullbackFromPushforwardStructurePlus f ⟶ 𝟭 (Plus Y) where
  app K := homMk (homMk (((affineLiftCounit f).app ((toUnbounded _).obj K)).hom))
  naturality _ _ a := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact (RingedSpace.moduleDerivedAdjunction (lift f.toShHom)).counit.naturality a.hom.hom

/-- Invertibility of the Plus unit is inherited from the specified unbounded unit. -/
theorem affineLiftUnitPlus_isIso (f : Y ⟶ X) [IsAffineHom f] :
    IsIso (affineLiftUnitPlus f) := by
  letI := affineLiftUnit_isIso f
  haveI (K : PushforwardQCohPlus f) : IsIso ((affineLiftUnitPlus f).app K) := by
    haveI : IsIso ((CohomologyIn.ambient
        (RingedSpace.quasiCoherentModuleProperty (target f.toShHom))).map
          ((affineLiftUnitPlus f).app K)) := by
      change IsIso (((affineLiftUnit f).app ((toUnbounded _).obj K)).hom)
      infer_instance
    exact isIso_of_reflects_iso _
      (CohomologyIn.ambient (RingedSpace.quasiCoherentModuleProperty (target f.toShHom)))
  exact NatIso.isIso_of_isIso_app _

/-- Invertibility of the Plus counit is inherited from the specified unbounded counit. -/
theorem affineLiftCounitPlus_isIso (f : Y ⟶ X) [IsAffineHom f] :
    IsIso (affineLiftCounitPlus f) := by
  letI := affineLiftCounit_isIso f
  haveI (K : Plus Y) : IsIso ((affineLiftCounitPlus f).app K) := by
    haveI : IsIso ((CohomologyIn.ambient
        (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).map
          ((affineLiftCounitPlus f).app K)) := by
      change IsIso (((affineLiftCounit f).app ((toUnbounded _).obj K)).hom)
      infer_instance
    exact isIso_of_reflects_iso _
      (CohomologyIn.ambient (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace))
  exact NatIso.isIso_of_isIso_app _

/-- The affine equivalence with its actual bounded-below pullback quasi-inverse. Only the
specified adjunction maps are inverted; no inverse functor is chosen from an existence proof. -/
noncomputable def affinePushforwardToPushforwardStructurePlusEquivalence
    (f : Y ⟶ X) [IsAffineHom f] : Plus Y ≌ PushforwardQCohPlus f := by
  letI := affineLiftUnitPlus_isIso f
  letI := affineLiftCounitPlus_isIso f
  exact CategoryTheory.Equivalence.mk (affinePushforwardToPushforwardStructurePlus f)
    (affinePullbackFromPushforwardStructurePlus f)
    (asIso (affineLiftCounitPlus f)).symm (asIso (affineLiftUnitPlus f)).symm

/-- The Plus equivalence has the actual affine pullback as inverse. -/
@[simp]
theorem affinePushforwardToPushforwardStructurePlusEquivalence_inverse
    (f : Y ⟶ X) [IsAffineHom f] :
    (affinePushforwardToPushforwardStructurePlusEquivalence f).inverse =
      affinePullbackFromPushforwardStructurePlus f := rfl

/-- The bounded-below affine pushforward is an equivalence, with actual pullback as inverse. -/
noncomputable instance affinePushforwardToPushforwardStructurePlus.isEquivalence
    (f : Y ⟶ X) [IsAffineHom f] :
    Functor.IsEquivalence (affinePushforwardToPushforwardStructurePlus f) :=
  (affinePushforwardToPushforwardStructurePlusEquivalence f).isEquivalence_functor

/-- The bounded-below affine equivalence agrees with the affine equivalence after passing to
unbounded derived categories. -/
theorem affinePushforwardToPushforwardStructurePlus_comp_toUnbounded_isomorphic
    (f : Y ⟶ X) [IsAffineHom f] :
    IsIsomorphic
      (affinePushforwardToPushforwardStructurePlus f ⋙
        toUnbounded
          (RingedSpace.quasiCoherentModuleProperty
            (target f.toShHom)))
      (toUnbounded
          (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace) ⋙
        affinePushforwardToPushforwardStructure f) := ⟨Iso.refl _⟩

/-- The bounded-below right adjoint followed by the affine equivalence is the bounded
internal-Hom functor. -/
theorem rightAdjointPlus_comp_affinePushforwardPlus_isomorphic
    (f : Y ⟶ X) [IsFinite f] [PseudoCoherent f]
    [CompactSpace X] [QuasiSeparatedSpace X]
    (a : DerivedQCoh X ⥤ DerivedQCoh Y)
    (adj : pushforwardCohomologyIn f ⊣ a) :
    IsIsomorphic
      (rightAdjointPlus f a adj ⋙ affinePushforwardToPushforwardStructurePlus f)
      (derivedInternalHomPlus f) := sorry

end AlgebraicGeometry.Scheme.DerivedQCoh
