module

public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRingSheafificationMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flatness and sheafification of module presheaves

This file owns the two reusable ways of proving that the sheafification of a module presheaf is
flat: categorical flatness before sheafification, and coverwise flatness of sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u v w

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C]
section LocalInjectivity

variable {J : GrothendieckTopology C}
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A map that is injective on a covering of each object becomes a monomorphism after
module sheafification. No injectivity on arbitrary sections is required. -/
theorem sheafification_map_mono_of_locally_injective
    {R₀ : Cᵒᵖ ⥤ RingCat.{w}} {R : Sheaf J RingCat.{w}}
    (α : R₀ ⟶ R.obj)
    [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
    {M N : PresheafOfModules.{w} R₀} (f : M ⟶ N)
    (hlocal : ∀ U : C, ∃ S : Presieve U, Sieve.generate S ∈ J U ∧
      ∀ ⦃V : C⦄ (g : V ⟶ U), S g → Function.Injective (f.app (op V))) :
    Mono ((sheafification α).map f) := by
  let φ := (toPresheaf R₀).map f
  letI : Presheaf.IsLocallyInjective J φ := ⟨by
    intro X x y h
    obtain ⟨S, hS, hlocal⟩ := hlocal X.unop
    apply J.superset_covering ((Sieve.generate_le_iff S _).2 ?_) hS
    intro V g hg
    apply hlocal g hg
    change φ.app (op V) (((toPresheaf R₀).obj M).map g.op x) =
      φ.app (op V) (((toPresheaf R₀).obj M).map g.op y)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]⟩
  letI : Sheaf.IsLocallyInjective ((presheafToSheaf J AddCommGrpCat.{w}).map φ) :=
    (Presheaf.isLocallyInjective_presheafToSheaf_map_iff J φ).2 inferInstance
  exact (SheafOfModules.toSheaf R).mono_of_mono_map
    (Sheaf.mono_of_isLocallyInjective ((presheafToSheaf J AddCommGrpCat.{w}).map φ))

end LocalInjectivity

section General

variable {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Flatness descends along exact monoidal module sheafification. This version also applies
when the coefficient ring is already a sheaf, using its identity structure map. -/
theorem isFlat_sheafification
    {𝒪 : Cᵒᵖ ⥤ CommRingCat.{w}} {O : Sheaf J CommRingCat.{w}}
    (α : ringPresheaf 𝒪 ⟶ (ringSheaf J O).obj)
    [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
    [Functor.Monoidal (sheafification.{w} α)]
    (ℱ : PresheafOfModules.{w} (ringPresheaf 𝒪)) [IsFlat ℱ] :
    SheafOfModules.RingedSite.IsFlat O ((sheafification.{w} α).obj ℱ) := by
  let L := sheafification.{w} α
  let R := SheafOfModules.forget (ringSheaf J O) ⋙
    restrictScalars α
  let adj := sheafificationAdjunction α
  letI : R.IsRightAdjoint := adj.isRightAdjoint
  letI : PreservesFiniteLimits (R ⋙ tensorRight ℱ) := comp_preservesFiniteLimits _ _
  letI : PreservesFiniteLimits ((R ⋙ tensorRight ℱ) ⋙ L) := comp_preservesFiniteLimits _ _
  let e : tensorRight (L.obj ℱ) ≅ (R ⋙ tensorRight ℱ) ⋙ L :=
    (tensorRight (L.obj ℱ)).leftUnitor.symm ≪≫
      Functor.isoWhiskerRight (asIso adj.counit).symm _ ≪≫
      Functor.associator R L _ ≪≫
      Functor.isoWhiskerLeft R (Functor.Monoidal.commTensorRight L ℱ) ≪≫
      (Functor.associator R (tensorRight ℱ) L).symm
  refine ⟨?_, ?_⟩
  · exact preservesFiniteLimits_of_natIso e.symm
  · exact (inferInstance : PreservesFiniteColimits (tensorRight (L.obj ℱ)))

/-- Coverwise flatness suffices for exact monoidal module sheafification. Tensoring an
inclusion of sheaves is injective on the given covers, hence injective after sheafification. -/
theorem isFlat_sheafification_of_locally_flat
    {𝒪 : Cᵒᵖ ⥤ CommRingCat.{w}} {O : Sheaf J CommRingCat.{w}}
    (α : ringPresheaf 𝒪 ⟶ (ringSheaf J O).obj)
    [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
    [Functor.Monoidal (sheafification.{w} α)]
    (ℱ : PresheafOfModules.{w} (ringPresheaf 𝒪))
    (hlocal : ∀ U : C, ∃ S : Presieve U, Sieve.generate S ∈ J U ∧
      ∀ ⦃V : C⦄ (g : V ⟶ U), S g →
        Module.Flat (𝒪.obj (op V)) (ℱ.obj (op V))) :
    SheafOfModules.RingedSite.IsFlat O ((sheafification.{w} α).obj ℱ) := by
  let L := sheafification.{w} α
  let R := SheafOfModules.forget (ringSheaf J O) ⋙ restrictScalars α
  let adj := sheafificationAdjunction α
  letI : R.IsRightAdjoint := adj.isRightAdjoint
  let T := (R ⋙ tensorRight ℱ) ⋙ L
  letI : T.PreservesMonomorphisms := ⟨by
    intro M N f hf
    apply sheafification_map_mono_of_locally_injective α ((tensorRight ℱ).map (R.map f))
    intro U
    obtain ⟨S, hS, hflat⟩ := hlocal U
    refine ⟨S, hS, ?_⟩
    intro V g hg
    letI : Module.Flat ((ringPresheaf 𝒪).obj (op V)) (ℱ.obj (op V)) := hflat g hg
    letI : Mono ((R.map f).app (op V)) := inferInstance
    change Function.Injective (((R.map f).app (op V)).hom.rTensor (ℱ.obj (op V)))
    exact Module.Flat.rTensor_preserves_injective_linearMap _
      ((ModuleCat.mono_iff_injective _).1 inferInstance)⟩
  let e : tensorRight (L.obj ℱ) ≅ T :=
    (tensorRight (L.obj ℱ)).leftUnitor.symm ≪≫
      Functor.isoWhiskerRight (asIso adj.counit).symm _ ≪≫
      Functor.associator R L _ ≪≫
      Functor.isoWhiskerLeft R (Functor.Monoidal.commTensorRight L ℱ) ≪≫
      (Functor.associator R (tensorRight ℱ) L).symm
  letI : (tensorRight (L.obj ℱ)).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms.of_iso e.symm
  letI : (tensorRight (L.obj ℱ)).PreservesHomology :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels _
  exact ⟨Functor.preservesFiniteLimits_of_preservesHomology _,
    (inferInstance : PreservesFiniteColimits (tensorRight (L.obj ℱ)))⟩

end General

variable (J : GrothendieckTopology C)
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable (𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v})

/-- Sheafification carries a flat module presheaf to a flat module sheaf. -/
@[stacks 03ET, instance]
theorem sheafification_isFlat
    (ℱ : PresheafOfModules (ringPresheaf 𝒪)) [IsFlat ℱ] :
    SheafOfModules.RingedSite.IsFlat
      (commRingSheafification J 𝒪) ((moduleSheafification J 𝒪).obj ℱ) := by
  letI : Functor.Monoidal (moduleSheafification J 𝒪) := moduleSheafificationMonoidal J 𝒪
  exact isFlat_sheafification (sheafificationRingMap J 𝒪) ℱ

/-- Coverwise flatness of sections implies flatness after sheafification. -/
@[stacks 0GN1]
theorem sheafification_isFlat_of_locally_flat
    (ℱ : PresheafOfModules (ringPresheaf 𝒪))
    (hlocal :
      ∀ U : C, ∃ R : Presieve U, Sieve.generate R ∈ J U ∧
        ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
          Module.Flat (𝒪.obj (op V)) (ℱ.obj (op V))) :
    SheafOfModules.RingedSite.IsFlat
      (commRingSheafification J 𝒪) ((moduleSheafification J 𝒪).obj ℱ) := by
  letI : Functor.Monoidal (moduleSheafification J 𝒪) := moduleSheafificationMonoidal J 𝒪
  exact isFlat_sheafification_of_locally_flat (sheafificationRingMap J 𝒪) ℱ hlocal

end PresheafOfModules
