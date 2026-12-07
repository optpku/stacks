module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Local
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Support
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.BaseChange.Derived
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Perfect derived modules and open pushforward

This leaf records the closed-support criterion under which derived direct image along an open
immersion preserves perfectness. The public theorem depends only on perfectness and the intrinsic
degreewise support property.
-/

open CategoryTheory
open TopologicalSpace
open scoped ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}} {U : Opens X.carrier}

/-- Derived direct image sends a zero object to zero. Compute on the zero
K-injective complex; no additivity instance for the total derived owner is needed. -/
theorem pushforward_isZero_of_isZero {Y : RingedSpace.{u}} (f : X ⟶ Y)
    {K : ModuleDerived X} (hK : Limits.IsZero K) :
    Limits.IsZero ((moduleDerivedPushforward f).obj K) := by
  let F := RingedSpace.Hom.pushforward f
  let I : _root_.CochainComplex X.Modules ℤ := 0
  let R := Functor.KInjectiveModel.derived F
  have hI0 : Limits.IsZero I := Limits.isZero_zero _
  haveI : I.IsKInjective := by
    constructor
    intro A a _
    exact ⟨Homotopy.ofEq (hI0.eq_of_tgt a 0)⟩
  haveI : IsIso ((Functor.KInjectiveModel.unit F).app I) :=
    OpenSubspace.BaseChange.pushforwardModelUnit_isIso f I
  have hI : Limits.IsZero (R.obj (DerivedCategory.Q.obj I)) := by
    exact (DerivedCategory.Q.map_isZero
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map_isZero
        hI0)).of_iso
      (asIso ((Functor.KInjectiveModel.unit F).app I)).symm
  have hR : Limits.IsZero (R.obj K) :=
    hI.of_iso (R.mapIso (hK.iso (DerivedCategory.Q.map_isZero hI0)))
  exact hR.of_iso ((OpenSubspace.BaseChange.pushforwardModelIso f).app K).symm

/-- Away from the ambient image of the support bound, derived open direct image
vanishes. The comparison is the specified derived open base-change mate. -/
theorem IsSupportedOn.pushforward_restriction_isZero
    {E : moduleDerivedOnOpen X U} {T : Set U} (hE : IsSupportedOn E T)
    (V : Opens X.carrier) (hV : ∀ x ∈ V, x ∉ Subtype.val '' T) :
    Limits.IsZero ((moduleRestrictionToOpenDerived X V).obj
      ((modulePushforwardFromOpenDerived U).obj E)) := by
  let f := X.ofRestrict U.isOpenEmbedding
  have hz := hE.restriction_isZero (preimageOpen f V) (by
    intro x hx hxT
    exact hV x.1 hx ⟨x, hxT, rfl⟩)
  exact (pushforward_isZero_of_isZero (restrictedMorphismToOpen f V) hz).of_iso
    ((OpenSubspace.BaseChange.derivedOpenBaseChangeIso U V).app E)

/-- Lemma 20.49.10: a perfect derived module on an open subspace remains perfect after derived
pushforward when all its cohomology is supported on a subset closed in the ambient space. -/
@[stacks 08DP]
theorem IsPerfect.pushforwardFromOpen_of_isSupportedOn
    {E : moduleDerivedOnOpen X U} (hE : IsPerfect E)
    {T : Set U} (hT : IsClosed (Subtype.val '' T)) (h_support : IsSupportedOn E T) :
    IsPerfect ((modulePushforwardFromOpenDerived U).obj E) := by
  let V : Opens X.carrier := ⟨(Subtype.val '' T)ᶜ, hT.isOpen_compl⟩
  let W : Bool → Opens X.carrier := fun b ↦ if b then U else V
  have hW : IsOpenCover W := by
    apply top_le_iff.mp
    intro x _
    by_cases hx : x ∈ U
    · exact Opens.mem_iSup.mpr ⟨true, hx⟩
    · refine Opens.mem_iSup.mpr ⟨false, ?_⟩
      rintro ⟨y, hy, rfl⟩
      exact hx y.2
  apply isPerfect_of_restriction_isPerfect hW
  intro b
  cases b
  · exact IsPerfect.of_isZero
      (h_support.pushforward_restriction_isZero V (fun _ hx ↦ hx))
  · exact hE.of_iso ((OpenSubspace.Pushforward.derivedCounitIso X U).app E).symm

end AlgebraicGeometry.RingedSpace.ModuleDerived
