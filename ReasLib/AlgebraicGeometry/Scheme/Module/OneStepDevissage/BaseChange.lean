module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissage
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.LocalGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.AffineBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension.Operations

/-!
# Base change of a one-step dévissage

This module constructs the canonical pullback of a one-step dévissage along a
pointed morphism with affine source.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.OneStepDevissage

variable {S S' : Scheme.{u}} {X : Over S} {F : X.left.Modules} {s : S}

private theorem overMap_isPullback {S S' : Scheme.{u}} {A B : Over S}
    (f : A ⟶ B) (g : S' ⟶ S) :
    IsPullback (pullback.fst A.hom g) ((Over.pullback g).map f).left
      f.left (pullback.fst B.hom g) := by
  apply IsPullback.of_bot (t := IsPullback.of_hasPullback B.hom g)
  · simpa only [Over.pullback_map_left, pullback.lift_snd, Over.w] using
      (IsPullback.of_hasPullback A.hom g)
  · exact (pullback.lift_fst _ _ _).symm

/-- The structure morphism of an `Over`-pullback is locally of finite type. -/
theorem baseChange_locallyOfFiniteType {g : S' ⟶ S} [LocallyOfFiniteType X.hom] :
    LocallyOfFiniteType ((Over.pullback g).obj X).hom := by
  exact inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom g))

/-- Base change preserves quasicoherence of the original module. -/
theorem baseChangeModule_isQuasicoherent {g : S' ⟶ S} [F.IsQuasicoherent] :
    (Scheme.Modules.baseChangeModule X.hom g F :
      ((Over.pullback g).obj X).left.Modules).IsQuasicoherent := by
  exact Scheme.Modules.pullback_isQuasicoherent _ F

/-- Base change preserves finite type of the original module. -/
theorem baseChangeModule_isFiniteType {g : S' ⟶ S} [F.IsFiniteType] :
    (Scheme.Modules.baseChangeModule X.hom g F :
      ((Over.pullback g).obj X).left.Modules).IsFiniteType := by
  exact Scheme.Modules.pullback_isFiniteType _ F

section

variable [hX : LocallyOfFiniteType X.hom] [hFqc : F.IsQuasicoherent]
  [hFft : F.IsFiniteType]

/-- The pullback of the affine source of a one-step dévissage is affine. -/
theorem baseChange_affineSource (D : OneStepDevissage X F s)
    (g : S' ⟶ S) [IsAffine S'] : IsAffine ((Over.pullback g).obj X).left := by
  letI := D.isAffineS
  letI := D.isAffineX
  exact inferInstanceAs (IsAffine (CategoryTheory.Limits.pullback X.hom g))

/-- The pullback of the affine auxiliary scheme is affine. -/
theorem baseChange_affineAuxiliary (D : OneStepDevissage X F s)
    (g : S' ⟶ S) [IsAffine S'] : IsAffine ((Over.pullback g).obj D.Z).left := by
  letI := D.isAffineS
  letI := D.isAffineZ
  exact inferInstanceAs (IsAffine (CategoryTheory.Limits.pullback D.Z.hom g))

/-- The pullback of the affine smooth model is affine. -/
theorem baseChange_affineModel (D : OneStepDevissage X F s)
    (g : S' ⟶ S) [IsAffine S'] : IsAffine ((Over.pullback g).obj D.Y).left := by
  letI := D.isAffineS
  letI := D.isAffineY
  exact inferInstanceAs (IsAffine (CategoryTheory.Limits.pullback D.Y.hom g))

/-- The base change of the immersion in a one-step dévissage is a closed immersion. -/
theorem baseChange_closedImmersion (D : OneStepDevissage X F s)
    (g : S' ⟶ S) : IsClosedImmersion ((Over.pullback g).map D.i).left := by
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (overMap_isPullback D.i g) D.isClosedImmersion

/-- The base change of the immersion in a one-step dévissage is of finite presentation. -/
theorem baseChange_finitePresentation (D : OneStepDevissage X F s)
    (g : S' ⟶ S) :
    Scheme.Hom.FinitePresentation ((Over.pullback g).map D.i).left := by
  letI := D.finitePresentation
  let h := overMap_isPullback D.i g
  exact
    { toLocallyOfFinitePresentation :=
        MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) h inferInstance
      toQuasiCompact := MorphismProperty.of_isPullback (P := @QuasiCompact) h inferInstance
      toQuasiSeparated := MorphismProperty.of_isPullback (P := @QuasiSeparated) h inferInstance }

/-- The base-changed auxiliary module is quasicoherent. -/
theorem baseChange_quasicoherent (D : OneStepDevissage X F s)
    (g : S' ⟶ S) :
    (Scheme.Modules.baseChangeModule D.Z.hom g D.G).IsQuasicoherent := by
  letI := D.quasicoherent
  exact Scheme.Modules.pullback_isQuasicoherent _ D.G

/-- The base-changed auxiliary module is of finite type. -/
theorem baseChange_finiteType (D : OneStepDevissage X F s)
    (g : S' ⟶ S) :
    (Scheme.Modules.baseChangeModule D.Z.hom g D.G).IsFiniteType := by
  letI := D.finiteType
  exact Scheme.Modules.pullback_isFiniteType _ D.G

/-- Affine base change transports the module isomorphism in a one-step dévissage. -/
theorem baseChange_moduleIso (D : OneStepDevissage X F s) (g : S' ⟶ S)
    [IsAffine S'] :
    Nonempty
      (Scheme.Modules.baseChangeModule X.hom g F ≅
        (Scheme.Modules.pushforward ((Over.pullback g).map D.i).left).obj
          (Scheme.Modules.baseChangeModule D.Z.hom g D.G)) := by
  letI := D.isClosedImmersion
  letI := D.quasicoherent
  obtain ⟨e⟩ := D.moduleIso
  obtain ⟨e'⟩ := Scheme.affineBaseChange_pushforward_isomorphic
    (pullback.fst D.Z.hom g) ((Over.pullback g).map D.i).left D.i.left
    (pullback.fst X.hom g) (overMap_isPullback D.i g) D.G
  exact ⟨(Scheme.Modules.pullback (pullback.fst X.hom g)).mapIso e ≪≫ e'⟩

/-- The base change of the finite model map is finite. -/
theorem baseChange_finite (D : OneStepDevissage X F s) (g : S' ⟶ S) :
    IsFinite ((Over.pullback g).map D.π).left := by
  exact MorphismProperty.of_isPullback (P := @IsFinite)
    (overMap_isPullback D.π g) D.finite

/-- The base change of the smooth model remains smooth over the new base. -/
theorem baseChange_smooth (D : OneStepDevissage X F s) (g : S' ⟶ S) :
    Smooth ((Over.pullback g).obj D.Y).hom := by
  letI := D.smooth
  exact inferInstanceAs (Smooth (pullback.snd D.Y.hom g))

/-- The base change of the model has geometrically irreducible fibres. -/
theorem baseChange_geometricallyIrreducible
    (D : OneStepDevissage X F s) (g : S' ⟶ S) :
    GeometricallyIrreducible ((Over.pullback g).obj D.Y).hom := by
  letI := D.geometricallyIrreducible
  exact inferInstanceAs (GeometricallyIrreducible (pullback.snd D.Y.hom g))

/-- Realize fibrewise module support as the fibre of its closed support subscheme. -/
private theorem supportDimension_eq {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) [F.IsFiniteType] (I : X.IdealSheafData)
    (hI : (I.support : Set X) = Scheme.Modules.moduleSupport F) (s : S) :
    Scheme.Modules.fiberSupportDimension f F s = (I.subschemeι ≫ f).fiberDimension s := by
  unfold Scheme.Modules.fiberSupportDimension Scheme.Hom.fiberDimension
  rw [Scheme.Modules.moduleSupport_pullback_eq_preimage, ← hI]
  have hs : ((I.comap (f.fiberι s)).support : Set (f.fiber s)) =
      (f.fiberι s) ⁻¹' (I.support : Set X) := by
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  rw [← hs]
  change topologicalKrullDim (I.comap (f.fiberι s)).subscheme =
    topologicalKrullDim ((I.subschemeι ≫ f).fiber s)
  let e := I.comapIso (f.fiberι s) ≪≫
    pullbackSymmetry (f.fiberι s) I.subschemeι ≪≫
    pullbackRightPullbackFstIso f (S.fromSpecResidueField s) I.subschemeι
  exact (Scheme.homeoOfIso e).isHomeomorph.topologicalKrullDim_eq _

/-- Base change preserves support dimension by base-changing its closed subscheme. -/
private theorem supportDimension_baseChange {X S S' : Scheme.{u}} (f : X ⟶ S)
    [Scheme.Hom.FiniteType f] (g : S' ⟶ S) (F : X.Modules) [F.IsFiniteType]
    (s' : S') :
    Scheme.Modules.fiberSupportDimension (pullback.snd f g)
      (Scheme.Modules.baseChangeModule f g F) s' =
    Scheme.Modules.fiberSupportDimension f F (g s') := by
  let I := Scheme.IdealSheafData.vanishingIdeal
    (⟨Scheme.Modules.moduleSupport F, Scheme.Modules.isClosed_moduleSupport F⟩ :
      TopologicalSpace.Closeds X)
  have hI : (I.support : Set X) = Scheme.Modules.moduleSupport F := by
    simp [I]
  let a : (CategoryTheory.Limits.pullback f g : Scheme) ⟶ X := pullback.fst f g
  letI := Scheme.Modules.pullback_isFiniteType a F
  let J := I.comap a
  have hJ : (J.support : Set (CategoryTheory.Limits.pullback f g : Scheme)) =
      Scheme.Modules.moduleSupport (Scheme.Modules.baseChangeModule f g F) := by
    rw [Scheme.Modules.moduleSupport_pullback_eq_preimage, ← hI]
    exact congrArg (fun Z : TopologicalSpace.Closeds
        (CategoryTheory.Limits.pullback f g : Scheme) ↦
      (Z : Set (CategoryTheory.Limits.pullback f g : Scheme))) (I.support_comap a)
  let k : J.subscheme ⟶ I.subscheme := (I.comapIso a).hom ≫ pullback.snd a I.subschemeι
  have sq : IsPullback J.subschemeι k a I.subschemeι := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ (I.comapIso a) (I.comapIso_hom_fst a) rfl
    dsimp [k, J]
    rw [← I.comapIso_hom_fst a, Category.assoc, pullback.condition]
    simp only [Category.assoc]
  have sq' := sq.flip.paste_vert (IsPullback.of_hasPullback f g)
  have hd := Scheme.Hom.fiberDimension_baseChange (I.subschemeι ≫ f) g k
    (J.subschemeι ≫ pullback.snd f g) sq'
  rw [supportDimension_eq _ _ J hJ, supportDimension_eq _ _ I hI]
  exact congrFun hd s'

set_option backward.isDefEq.respectTransparency false in
/-- Fibre dimension and support dimension agree after the pointed base change. -/
theorem baseChange_fiberDimension (D : OneStepDevissage X F s) (g : S' ⟶ S)
    (s' : S') (h_point : g s' = s) [IsAffine S'] :
    ((Over.pullback g).obj D.Y).hom.fiberDimension =
      fun _ ↦ fiberSupportDimension ((Over.pullback g).obj X).hom
        (Scheme.Modules.baseChangeModule X.hom g F) s' := by
  letI := D.isAffineS
  letI := D.isAffineX
  letI := D.isAffineY
  letI := D.smooth
  calc
    _ = D.Y.hom.fiberDimension ∘ g :=
      Scheme.Hom.fiberDimension_baseChange D.Y.hom g
        (pullback.fst D.Y.hom g) (pullback.snd D.Y.hom g)
        (IsPullback.of_hasPullback D.Y.hom g)
    _ = _ := by
      funext t
      change D.Y.hom.fiberDimension (g t) = _
      rw [D.fiberDimension]
      change fiberSupportDimension X.hom F s =
        fiberSupportDimension (pullback.snd X.hom g)
          (Scheme.Modules.baseChangeModule X.hom g F) s'
      rw [supportDimension_baseChange, h_point]

/-- Pull a one-step dévissage back along a pointed morphism whose source is affine. -/
noncomputable def baseChange (D : OneStepDevissage X F s) (g : S' ⟶ S)
    (s' : S') (h_point : g s' = s) [hS' : IsAffine S'] :
    @OneStepDevissage S' ((Over.pullback g).obj X)
      (Scheme.Modules.baseChangeModule X.hom g F :
        ((Over.pullback g).obj X).left.Modules)
      (@baseChange_locallyOfFiniteType S S' X g hX)
      (@baseChangeModule_isQuasicoherent S S' X F g hFqc)
      (@baseChangeModule_isFiniteType S S' X F g hFft) s' :=
  @OneStepDevissage.ofDiagram S' ((Over.pullback g).obj X)
    (Scheme.Modules.baseChangeModule X.hom g F :
      ((Over.pullback g).obj X).left.Modules)
    (@baseChange_locallyOfFiniteType S S' X g hX)
    (@baseChangeModule_isQuasicoherent S S' X F g hFqc)
    (@baseChangeModule_isFiniteType S S' X F g hFft) s'
    ((Over.pullback g).obj D.Z) ((Over.pullback g).obj D.Y)
    ((Over.pullback g).map D.i) ((Over.pullback g).map D.π)
    (Scheme.Modules.baseChangeModule D.Z.hom g D.G)
    hS' (baseChange_affineSource D g)
    (baseChange_affineAuxiliary D g) (baseChange_affineModel D g)
    (baseChange_closedImmersion D g) (baseChange_finitePresentation D g)
    (baseChange_quasicoherent D g) (baseChange_finiteType D g)
    (baseChange_moduleIso D g) (baseChange_finite D g) (baseChange_smooth D g)
    (baseChange_geometricallyIrreducible D g)
    (baseChange_fiberDimension D g s' h_point)

/-- The auxiliary scheme of `D.baseChange g s' h_point` is the canonical pullback of `D.Z`. -/
theorem baseChange_Z (D : OneStepDevissage X F s) (g : S' ⟶ S)
    (s' : S') (h_point : g s' = s) [hS' : IsAffine S'] :
    @OneStepDevissage.Z S' ((Over.pullback g).obj X)
      (Scheme.Modules.baseChangeModule X.hom g F)
      (@baseChange_locallyOfFiniteType S S' X g hX)
      (@baseChangeModule_isQuasicoherent S S' X F g hFqc)
      (@baseChangeModule_isFiniteType S S' X F g hFft) s'
      (@baseChange S S' X F s hX hFqc hFft D g s' h_point hS') =
        (Over.pullback g).obj D.Z := rfl

/-- The model of `D.baseChange g s' h_point` is the canonical pullback of `D.Y`. -/
theorem baseChange_Y (D : OneStepDevissage X F s) (g : S' ⟶ S)
    (s' : S') (h_point : g s' = s) [hS' : IsAffine S'] :
    @OneStepDevissage.Y S' ((Over.pullback g).obj X)
      (Scheme.Modules.baseChangeModule X.hom g F)
      (@baseChange_locallyOfFiniteType S S' X g hX)
      (@baseChangeModule_isQuasicoherent S S' X F g hFqc)
      (@baseChangeModule_isFiniteType S S' X F g hFft) s'
      (@baseChange S S' X F s hX hFqc hFft D g s' h_point hS') =
        (Over.pullback g).obj D.Y := rfl

/-- The immersion of `D.baseChange g s' h_point` is the canonical pulled-back immersion. -/
theorem baseChange_i (D : OneStepDevissage X F s) (g : S' ⟶ S)
    (s' : S') (h_point : g s' = s) [hS' : IsAffine S'] :
    @OneStepDevissage.i S' ((Over.pullback g).obj X)
      (Scheme.Modules.baseChangeModule X.hom g F)
      (@baseChange_locallyOfFiniteType S S' X g hX)
      (@baseChangeModule_isQuasicoherent S S' X F g hFqc)
      (@baseChangeModule_isFiniteType S S' X F g hFft) s'
      (@baseChange S S' X F s hX hFqc hFft D g s' h_point hS') =
        (Over.pullback g).map D.i := rfl

/-- The finite map of `D.baseChange g s' h_point` is the canonical pulled-back map. -/
theorem baseChange_π (D : OneStepDevissage X F s) (g : S' ⟶ S)
    (s' : S') (h_point : g s' = s) [hS' : IsAffine S'] :
    @OneStepDevissage.π S' ((Over.pullback g).obj X)
      (Scheme.Modules.baseChangeModule X.hom g F)
      (@baseChange_locallyOfFiniteType S S' X g hX)
      (@baseChangeModule_isQuasicoherent S S' X F g hFqc)
      (@baseChangeModule_isFiniteType S S' X F g hFft) s'
      (@baseChange S S' X F s hX hFqc hFft D g s' h_point hS') =
        (Over.pullback g).map D.π := rfl

/-- The module of `D.baseChange g s' h_point` is the canonical module base change of `D.G`. -/
theorem baseChange_G (D : OneStepDevissage X F s) (g : S' ⟶ S)
    (s' : S') (h_point : g s' = s) [hS' : IsAffine S'] :
    @OneStepDevissage.G S' ((Over.pullback g).obj X)
      (Scheme.Modules.baseChangeModule X.hom g F)
      (@baseChange_locallyOfFiniteType S S' X g hX)
      (@baseChangeModule_isQuasicoherent S S' X F g hFqc)
      (@baseChangeModule_isFiniteType S S' X F g hFft) s'
      (@baseChange S S' X F s hX hFqc hFft D g s' h_point hS') =
        Scheme.Modules.baseChangeModule D.Z.hom g D.G := rfl

/-- The square defining the pulled-back immersion is cartesian. -/
theorem baseChange_i_isPullback (D : OneStepDevissage X F s) (g : S' ⟶ S) :
    IsPullback (pullback.fst D.Z.hom g) ((Over.pullback g).map D.i).left
      D.i.left (pullback.fst X.hom g) := overMap_isPullback D.i g

/-- The square defining the pulled-back finite map is cartesian. -/
theorem baseChange_π_isPullback (D : OneStepDevissage X F s) (g : S' ⟶ S) :
    IsPullback (pullback.fst D.Z.hom g) ((Over.pullback g).map D.π).left
      D.π.left (pullback.fst D.Y.hom g) := overMap_isPullback D.π g

end

end AlgebraicGeometry.Scheme.Modules.OneStepDevissage
