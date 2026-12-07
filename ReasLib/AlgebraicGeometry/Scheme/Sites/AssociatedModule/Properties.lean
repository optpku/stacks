module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalProperties
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.CommRing
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.StandardSmall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
public import Mathlib.RingTheory.Finiteness.Descent
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.PullbackSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Properties of associated modules on standard sites

This module records the module properties preserved and reflected by the
associated-module equivalences on standard big and small scheme sites.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule

/-- The module properties preserved and reflected by associated modules on
standard sites without an additional Noetherian hypothesis. -/
structure Property where
  /-- The code of the selected property, with twelve unindexed choices and two
  indexed families. -/
  code : Fin 12 ⊕ (Bool × ℕ)

namespace Property

/-- Freeness. -/
def free : Property := ⟨.inl 0⟩

/-- Finite freeness. -/
def finiteFree : Property := ⟨.inl 1⟩

/-- Global generation. -/
def globallyGenerated : Property := ⟨.inl 2⟩

/-- Generation by a fixed finite number of global sections. -/
def generatedBy (r : ℕ) : Property := ⟨.inr (false, r)⟩

/-- Finite global generation. -/
def finiteGloballyGenerated : Property := ⟨.inl 3⟩

/-- Existence of a global presentation. -/
def globalPresentation : Property := ⟨.inl 4⟩

/-- Existence of a finite global presentation. -/
def finiteGlobalPresentation : Property := ⟨.inl 5⟩

/-- Finite local freeness. -/
def finiteLocallyFree : Property := ⟨.inl 6⟩

/-- Local generation by sections. -/
def locallyGenerated : Property := ⟨.inl 7⟩

/-- Local generation by a fixed finite number of sections. -/
def locallyGeneratedBy (r : ℕ) : Property := ⟨.inr (true, r)⟩

/-- Finite type. -/
def finiteType : Property := ⟨.inl 8⟩

/-- Quasi-coherence. -/
def quasicoherent : Property := ⟨.inl 9⟩

/-- Finite presentation. -/
def finitePresentation : Property := ⟨.inl 10⟩

/-- Flatness. -/
def flat : Property := ⟨.inl 11⟩

/-- Interpret an associated-module property on a quasi-coherent module over a
scheme. -/
def scheme (P : Property) {S : Scheme.{u}} (F : Scheme.QCoh S) : Prop :=
  match P.code with
  | .inl i =>
      match i.1 with
      | 0 => SheafOfModules.IsFree F.obj
      | 1 => SheafOfModules.IsFiniteFree F.obj
      | 2 => SheafOfModules.IsGloballyGenerated F.obj
      | 3 => SheafOfModules.IsFiniteGloballyGenerated F.obj
      | 4 => SheafOfModules.HasGlobalPresentation F.obj
      | 5 => SheafOfModules.HasFiniteGlobalPresentation F.obj
      | 6 => SheafOfModules.IsFiniteLocallyFree F.obj
      | 7 => SheafOfModules.IsLocallyGeneratedBySections F.obj
      | 8 => SheafOfModules.IsFiniteType F.obj
      | 9 => F.obj.IsQuasicoherent
      | 10 => SheafOfModules.IsFinitePresentation F.obj
      | 11 => SheafOfModules.IsFlat F.obj
      | _ => False
  | .inr (false, r) => SheafOfModules.IsGeneratedBy F.obj r
  | .inr (true, r) => SheafOfModules.IsLocallyGeneratedBy F.obj r

/-- The scheme-side interpretation of a property is its corresponding
canonical module predicate. -/
theorem scheme_apply (P : Property) {S : Scheme.{u}} (F : Scheme.QCoh S) :
    P.scheme F = match P.code with
      | .inl i =>
          match i.1 with
          | 0 => SheafOfModules.IsFree F.obj
          | 1 => SheafOfModules.IsFiniteFree F.obj
          | 2 => SheafOfModules.IsGloballyGenerated F.obj
          | 3 => SheafOfModules.IsFiniteGloballyGenerated F.obj
          | 4 => SheafOfModules.HasGlobalPresentation F.obj
          | 5 => SheafOfModules.HasFiniteGlobalPresentation F.obj
          | 6 => SheafOfModules.IsFiniteLocallyFree F.obj
          | 7 => SheafOfModules.IsLocallyGeneratedBySections F.obj
          | 8 => SheafOfModules.IsFiniteType F.obj
          | 9 => F.obj.IsQuasicoherent
          | 10 => SheafOfModules.IsFinitePresentation F.obj
          | 11 => SheafOfModules.IsFlat F.obj
          | _ => False
      | .inr (false, r) => SheafOfModules.IsGeneratedBy F.obj r
      | .inr (true, r) => SheafOfModules.IsLocallyGeneratedBy F.obj r := sorry

/-- Interpret an associated-module property on the image in a standard big
site. -/
def big (P : Property) (τ : StandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) : Prop :=
  match P.code with
  | .inl i =>
      match i.1 with
      | 0 => SheafOfModules.IsFree ((bigFunctor τ S).obj F).obj
      | 1 => SheafOfModules.IsFiniteFree ((bigFunctor τ S).obj F).obj
      | 2 => SheafOfModules.IsGloballyGenerated ((bigFunctor τ S).obj F).obj
      | 3 => SheafOfModules.IsFiniteGloballyGenerated ((bigFunctor τ S).obj F).obj
      | 4 => SheafOfModules.HasGlobalPresentation ((bigFunctor τ S).obj F).obj
      | 5 => SheafOfModules.HasFiniteGlobalPresentation ((bigFunctor τ S).obj F).obj
      | 6 => SheafOfModules.IsFiniteLocallyFree ((bigFunctor τ S).obj F).obj
      | 7 => SheafOfModules.IsLocallyGeneratedBySections ((bigFunctor τ S).obj F).obj
      | 8 => SheafOfModules.IsFiniteType ((bigFunctor τ S).obj F).obj
      | 9 => ((bigFunctor τ S).obj F).obj.IsQuasicoherent
      | 10 => SheafOfModules.IsFinitePresentation ((bigFunctor τ S).obj F).obj
      | 11 => SheafOfModules.RingedSite.IsFlat
          (bigCommStructureSheaf τ S) (bigComm τ S F.obj)
      | _ => False
  | .inr (false, r) =>
      SheafOfModules.IsGeneratedBy ((bigFunctor τ S).obj F).obj r
  | .inr (true, r) =>
      SheafOfModules.IsLocallyGeneratedBy ((bigFunctor τ S).obj F).obj r

/-- The big-site interpretation of a property is its corresponding canonical
module predicate. -/
theorem big_apply (P : Property) (τ : StandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) :
    P.big τ S F = match P.code with
      | .inl i =>
          match i.1 with
          | 0 => SheafOfModules.IsFree ((bigFunctor τ S).obj F).obj
          | 1 => SheafOfModules.IsFiniteFree ((bigFunctor τ S).obj F).obj
          | 2 => SheafOfModules.IsGloballyGenerated ((bigFunctor τ S).obj F).obj
          | 3 =>
              SheafOfModules.IsFiniteGloballyGenerated ((bigFunctor τ S).obj F).obj
          | 4 => SheafOfModules.HasGlobalPresentation ((bigFunctor τ S).obj F).obj
          | 5 =>
              SheafOfModules.HasFiniteGlobalPresentation ((bigFunctor τ S).obj F).obj
          | 6 => SheafOfModules.IsFiniteLocallyFree ((bigFunctor τ S).obj F).obj
          | 7 =>
              SheafOfModules.IsLocallyGeneratedBySections ((bigFunctor τ S).obj F).obj
          | 8 => SheafOfModules.IsFiniteType ((bigFunctor τ S).obj F).obj
          | 9 => ((bigFunctor τ S).obj F).obj.IsQuasicoherent
          | 10 => SheafOfModules.IsFinitePresentation ((bigFunctor τ S).obj F).obj
          | 11 => SheafOfModules.RingedSite.IsFlat
              (bigCommStructureSheaf τ S) (bigComm τ S F.obj)
          | _ => False
      | .inr (false, r) =>
          SheafOfModules.IsGeneratedBy ((bigFunctor τ S).obj F).obj r
      | .inr (true, r) =>
          SheafOfModules.IsLocallyGeneratedBy ((bigFunctor τ S).obj F).obj r := sorry

/-- Interpret an associated-module property on the image in a small standard
site. -/
def small (P : Property) (τ : StandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) : Prop :=
  match P.code with
  | .inl i =>
      match i.1 with
      | 0 => SheafOfModules.IsFree ((StandardSmall.functor τ S).obj F).obj
      | 1 => SheafOfModules.IsFiniteFree ((StandardSmall.functor τ S).obj F).obj
      | 2 => SheafOfModules.IsGloballyGenerated ((StandardSmall.functor τ S).obj F).obj
      | 3 =>
          SheafOfModules.IsFiniteGloballyGenerated ((StandardSmall.functor τ S).obj F).obj
      | 4 => SheafOfModules.HasGlobalPresentation ((StandardSmall.functor τ S).obj F).obj
      | 5 =>
          SheafOfModules.HasFiniteGlobalPresentation ((StandardSmall.functor τ S).obj F).obj
      | 6 => SheafOfModules.IsFiniteLocallyFree ((StandardSmall.functor τ S).obj F).obj
      | 7 =>
          SheafOfModules.IsLocallyGeneratedBySections ((StandardSmall.functor τ S).obj F).obj
      | 8 => SheafOfModules.IsFiniteType ((StandardSmall.functor τ S).obj F).obj
      | 9 => ((StandardSmall.functor τ S).obj F).obj.IsQuasicoherent
      | 10 =>
          SheafOfModules.IsFinitePresentation ((StandardSmall.functor τ S).obj F).obj
      | 11 => SheafOfModules.RingedSite.IsFlat
          (StandardSmall.commStructureSheaf τ S) (StandardSmall.comm τ S F.obj)
      | _ => False
  | .inr (false, r) =>
      SheafOfModules.IsGeneratedBy ((StandardSmall.functor τ S).obj F).obj r
  | .inr (true, r) =>
      SheafOfModules.IsLocallyGeneratedBy ((StandardSmall.functor τ S).obj F).obj r

/-- The small-site interpretation of a property is its corresponding canonical
module predicate. -/
theorem small_apply (P : Property) (τ : StandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) :
    P.small τ S F = match P.code with
      | .inl i =>
          match i.1 with
          | 0 => SheafOfModules.IsFree ((StandardSmall.functor τ S).obj F).obj
          | 1 => SheafOfModules.IsFiniteFree ((StandardSmall.functor τ S).obj F).obj
          | 2 =>
              SheafOfModules.IsGloballyGenerated ((StandardSmall.functor τ S).obj F).obj
          | 3 =>
              SheafOfModules.IsFiniteGloballyGenerated
                ((StandardSmall.functor τ S).obj F).obj
          | 4 =>
              SheafOfModules.HasGlobalPresentation ((StandardSmall.functor τ S).obj F).obj
          | 5 =>
              SheafOfModules.HasFiniteGlobalPresentation
                ((StandardSmall.functor τ S).obj F).obj
          | 6 =>
              SheafOfModules.IsFiniteLocallyFree ((StandardSmall.functor τ S).obj F).obj
          | 7 =>
              SheafOfModules.IsLocallyGeneratedBySections
                ((StandardSmall.functor τ S).obj F).obj
          | 8 => SheafOfModules.IsFiniteType ((StandardSmall.functor τ S).obj F).obj
          | 9 => ((StandardSmall.functor τ S).obj F).obj.IsQuasicoherent
          | 10 =>
              SheafOfModules.IsFinitePresentation ((StandardSmall.functor τ S).obj F).obj
          | 11 => SheafOfModules.RingedSite.IsFlat
              (StandardSmall.commStructureSheaf τ S) (StandardSmall.comm τ S F.obj)
          | _ => False
      | .inr (false, r) =>
          SheafOfModules.IsGeneratedBy ((StandardSmall.functor τ S).obj F).obj r
      | .inr (true, r) =>
          SheafOfModules.IsLocallyGeneratedBy
            ((StandardSmall.functor τ S).obj F).obj r := sorry

/-- Passage to an associated module on any standard big site preserves and
reflects every selected property. -/
theorem big_iff (P : Property) (τ : StandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) : P.scheme F ↔ P.big τ S F := sorry

/-- Passage to an associated module on any small standard site preserves and
reflects every selected property. -/
theorem small_iff (P : Property) (τ : StandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) : P.scheme F ↔ P.small τ S F := sorry

end Property

/-- On a locally Noetherian scheme, passage to the associated module on the
small Zariski or étale site preserves and reflects coherence. -/
theorem coherent_small_iff (σ : SmallStandardTopology) (S : Scheme.{u})
    [IsLocallyNoetherian S] (F : Scheme.QCoh S) :
    F.obj.IsCoherent ↔
      ((StandardSmall.functor σ.toStandard S).obj F).obj.IsCoherent := sorry

/-! The affine algebra step of fixed-rank descent. These statements concern
extension of scalars, before transporting small-site local generators to affine
charts. They do not identify the étale and Zariski fixed-rank predicates. -/

open scoped TensorProduct AlgebraicGeometry

universe v w

/-- Faithfully flat extension detects a constant stalk rank. Finiteness and
flatness ensure that `rankAtStalk` computes the ranks of the localized free
modules; surjectivity on spectra then detects the value at every base prime. -/
theorem affine_rankAtStalk_eq_iff_of_faithfullyFlat
    {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    (M : Type w) [AddCommGroup M] [Module R M]
    [Module.FaithfullyFlat R A] [Module.Finite R M] [Module.Flat R M] (g : ℕ) :
    (∀ q : PrimeSpectrum A, Module.rankAtStalk (A ⊗[R] M) q = g) ↔
      ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = g := by
  constructor
  · intro h p
    obtain ⟨q, hq⟩ :=
      PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := A) p
    rw [← hq, ← Module.rankAtStalk_baseChange]
    exact h q
  · intro h q
    rw [Module.rankAtStalk_baseChange]
    exact h _

/-- Finite presentation descends along a faithfully flat affine base change.
A finite free presentation is chosen only inside this proposition. Flatness
identifies its tensor kernel with the base-changed kernel, whose finite
generation descends by faithful flatness. -/
theorem affine_finitePresentation_of_faithfullyFlat
    {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    (M : Type w) [AddCommGroup M] [Module R M]
    [Module.FaithfullyFlat R A] [Module.FinitePresentation A (A ⊗[R] M)] :
    Module.FinitePresentation R M := by
  letI : Module.Finite R M := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat A
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  let i := (LinearMap.ker f).subtype.baseChange A
  have hi : Function.Injective i :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  have hexact : Function.Exact i (f.baseChange A) :=
    lTensor_exact A f.exact_subtype_ker_map hf
  have hker : LinearMap.range i = LinearMap.ker (f.baseChange A) :=
    (LinearMap.exact_iff.mp hexact).symm
  let e : (A ⊗[R] LinearMap.ker f) ≃ₗ[A] LinearMap.ker (f.baseChange A) :=
    (LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ hker)
  letI : Module.Finite A (LinearMap.ker (f.baseChange A)) :=
    Module.Finite.of_fg (Module.FinitePresentation.fg_ker _ (LinearMap.lTensor_surjective A hf))
  letI : Module.Finite A (A ⊗[R] LinearMap.ker f) := Module.Finite.equiv e.symm
  have hk : Module.Finite R (LinearMap.ker f) :=
    Module.Finite.of_finite_tensorProduct_of_faithfullyFlat A
  exact Module.finitePresentation_of_free_of_surjective f hf (Module.Finite.iff_fg.mp hk)

/-- The fixed-rank affine criterion descends along a faithfully flat algebra.
Finite projectivity descends separately; equality of ranks is detected on the
surjective map of prime spectra. No nonemptiness assumption is used, including
when both spectra are empty. -/
theorem affine_finiteLocallyFreeOfRank_iff_of_faithfullyFlat
    {R A : CommRingCat.{u}} [Algebra R A] [Module.FaithfullyFlat R A]
    (M : ModuleCat.{u} R) (g : ℕ) :
    Module.FiniteLocallyFreeOfRank A (A ⊗[R] M) g ↔
      Module.FiniteLocallyFreeOfRank R M g := by
  rw [Modules.module_finiteLocallyFreeOfRank_iff_finite_projective_rankAtStalk
      (ModuleCat.of A (A ⊗[R] M)) g,
    Modules.module_finiteLocallyFreeOfRank_iff_finite_projective_rankAtStalk M g]
  constructor
  · rintro ⟨hfinite, hprojective, hrank⟩
    letI := hfinite
    letI := hprojective
    letI : Module.FinitePresentation A (A ⊗[R] M) :=
      Module.finitePresentation_of_projective A (A ⊗[R] M)
    letI : Module.FinitePresentation R M :=
      affine_finitePresentation_of_faithfullyFlat (A := A) M
    letI : Module.Flat A (A ⊗[R] M) :=
      @Module.Flat.of_projective A (A ⊗[R] M) _ _ _ hprojective
    letI : Module.Flat R M := Module.Flat.of_flat_tensorProduct R M A
    exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation (R := R) (M := M),
      (affine_rankAtStalk_eq_iff_of_faithfullyFlat (R := R) (A := A) M g).mp hrank⟩
  · rintro ⟨hfinite, hprojective, hrank⟩
    letI := hfinite
    letI := hprojective
    exact ⟨inferInstance, inferInstance,
      (affine_rankAtStalk_eq_iff_of_faithfullyFlat (R := R) (A := A) M g).mpr hrank⟩

/-- In affine sheaf coordinates, faithfully flat scalar extension detects
finite local freeness of the given rank. The two sheaves are associated to the
specified module and its actual tensor base change. -/
theorem tilde_finiteLocallyFreeOfRank_iff_of_faithfullyFlat
    {R A : CommRingCat.{u}} [Algebra R A] [Module.FaithfullyFlat R A]
    (M : ModuleCat.{u} R) (g : ℕ) :
    SheafOfModules.IsFiniteLocallyFreeOfRank g
        (AlgebraicGeometry.tilde (ModuleCat.of A (A ⊗[R] M))) ↔
      SheafOfModules.IsFiniteLocallyFreeOfRank g (AlgebraicGeometry.tilde M) := by
  rw [Modules.tilde_isFiniteLocallyFreeOfRank_iff_module_finiteLocallyFreeOfRank,
    Modules.tilde_isFiniteLocallyFreeOfRank_iff_module_finiteLocallyFreeOfRank]
  exact affine_finiteLocallyFreeOfRank_iff_of_faithfullyFlat M g

set_option backward.isDefEq.respectTransparency false in
/-- On an affine chart over an affine base, the canonical pullback-section
comparison detects the fixed module rank along a faithfully flat map of global
functions. Both affine hypotheses are explicit: this is not a global-ring
criterion for a non-affine base. -/
theorem pullbackSectionsAffine_finiteLocallyFreeOfRank_iff {C : Type w} [Category.{v} C] {B : Scheme.{u}}
    (p : C ⥤ CategoryTheory.Over B) (F : B.Modules) (U : Cᵒᵖ)
    [IsAffine B] [IsAffine (p.obj U.unop).left] [F.IsQuasicoherent]
    (hff : (p.obj U.unop).hom.appTop.hom.FaithfullyFlat) (g : ℕ) :
    Module.FiniteLocallyFreeOfRank Γ((p.obj U.unop).left, ⊤)
        (Modules.PullbackSections.sectionModule
          ((Modules.pullback (p.obj U.unop).hom).obj F)) g ↔
      Module.FiniteLocallyFreeOfRank Γ(B, ⊤) (Modules.PullbackSections.sectionModule F) g := by
  letI : Algebra Γ(B, ⊤) Γ((p.obj U.unop).left, ⊤) :=
    (p.obj U.unop).hom.appTop.hom.toAlgebra
  letI : Module.FaithfullyFlat Γ(B, ⊤) Γ((p.obj U.unop).left, ⊤) := hff
  let e := Modules.pullbackSectionsAffineIso p F U
  exact (Module.FiniteLocallyFreeOfRank.iff_of_linearEquiv _ _ e.toLinearEquiv).symm.trans
    (affine_finiteLocallyFreeOfRank_iff_of_faithfullyFlat
      (R := Γ(B, ⊤)) (A := Γ((p.obj U.unop).left, ⊤))
      (Modules.PullbackSections.sectionModule F) g)

attribute [local instance] CategoryTheory.final_of_representablyFlat

/-- The canonical scheme pullback, with the native module-sheaf categories
explicit on both sides. -/
noncomputable def openPresentationPullbackFunctor {X Y : Scheme.{u}} (f : X ⟶ Y) :
    SheafOfModules Y.ringCatSheaf ⥤ SheafOfModules X.ringCatSheaf :=
  SheafOfModules.pullback f.toRingCatSheafHom

local instance openPresentationPullback_preservesColimits {S T : Scheme.{u}} (f : T ⟶ S) :
    Limits.PreservesColimitsOfSize.{u, u} (openPresentationPullbackFunctor f) :=
  (SheafOfModules.pullbackPushforwardAdjunction f.toRingCatSheafHom).leftAdjoint_preservesColimits

/-- The canonical open restriction equivalence, with native module-sheaf
categories explicit on both sides. -/
noncomputable def openPresentationOpenEquivalence (S : Scheme.{u}) (U : S.Opens) :
    SheafOfModules (S.ringCatSheaf.over U) ≌
      SheafOfModules (U : Scheme).ringCatSheaf :=
  U.sheafOfModulesEquivOver S.ringCatSheaf

/-- Regard an open subscheme, with its actual inclusion, as a small étale chart. -/
abbrev smallEtaleOpenChart (S : Scheme.{u}) (U : S.Opens) :
    S.Etale :=
  MorphismProperty.Over.mk (P := @Etale) ⊤ U.ι (inferInstance : Etale U.ι)

set_option backward.isDefEq.respectTransparency false in
/-- Express the supplied open-slice generators on the scheme-theoretic pullback
to the open. This uses the specified restriction/pullback comparison. -/
noncomputable def openPresentationNativeGenerators {S : Scheme.{u}}
    (F : S.Modules) (U : S.Opens) (G : (F.over U).GeneratingSections) :
    ((Modules.pullback U.ι).obj F).GeneratingSections :=
  (G.map (openPresentationOpenEquivalence S U).functor
    (U.sheafOfModulesEquivOverUnit S.ringCatSheaf).symm).ofEpi
      (((Modules.overFunctorEquiv U).app F ≪≫
        (Modules.restrictFunctorIsoPullback U.ι).app F).hom)

@[simp] theorem openPresentationNativeGenerators_index {S : Scheme.{u}}
    (F : S.Modules) (U : S.Opens) (G : (F.over U).GeneratingSections) :
    (openPresentationNativeGenerators F U G).I = G.I := rfl

set_option backward.isDefEq.respectTransparency false in
instance openPresentationNativeGenerators_isIso {S : Scheme.{u}}
    (F : S.Modules) (U : S.Opens) (G : (F.over U).GeneratingSections) [IsIso G.π] :
    IsIso (openPresentationNativeGenerators F U G).π := by
  dsimp only [openPresentationNativeGenerators]
  erw [SheafOfModules.GeneratingSections.ofEpi_π,
    SheafOfModules.GeneratingSections.map_π_eq]
  exact ((SheafOfModules.mapFreeIso
    (openPresentationOpenEquivalence S U).functor G.I
    (U.sheafOfModulesEquivOverUnit S.ringCatSheaf).symm ≪≫
    (openPresentationOpenEquivalence S U).functor.mapIso (asIso G.π)) ≪≫
    ((Modules.overFunctorEquiv U).app F ≪≫
      (Modules.restrictFunctorIsoPullback U.ι).app F)).isIso_hom

set_option backward.isDefEq.respectTransparency false in
/-- The canonical pullback of generators is pullback of their actual sections. -/
theorem openPresentation_pullback_section {X Y : Scheme.{u}}
    (f : X ⟶ Y) (M : Y.Modules) (G : M.GeneratingSections) (i : G.I) :
    ((G.map (openPresentationPullbackFunctor f)
      (asIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)).symm).s i) =
      Modules.sectionsPullback f M (G.s i) := by
  rw [Modules.sectionsPullback_eq_unitHomEquiv]
  have hi : M.unitHomEquiv.symm (G.s i) = SheafOfModules.ιFree i ≫ G.π := by
    simpa only [SheafOfModules.GeneratingSections.π, Equiv.apply_symm_apply] using
      (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply G.π i)
  change ((Modules.pullback f).obj M).unitHomEquiv
    (SheafOfModules.ιFree i ≫
      (SheafOfModules.mapFreeIso (openPresentationPullbackFunctor f) G.I
        (asIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)).symm).hom ≫
      (Modules.pullback f).map G.π) = _
  rw [← Category.assoc, SheafOfModules.ιFree_mapFreeIso_hom, Category.assoc, hi]
  change ((Modules.pullback f).obj M).unitHomEquiv
    ((asIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)).inv ≫
      (openPresentationPullbackFunctor f).map (SheafOfModules.ιFree i) ≫
      (openPresentationPullbackFunctor f).map G.π) =
    ((Modules.pullback f).obj M).unitHomEquiv
      ((asIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)).inv ≫
        (openPresentationPullbackFunctor f).map (SheafOfModules.ιFree i ≫ G.π))
  rw [Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The original open generators pulled to a specified object of its small
étale slice, with the actual structural morphism as the endpoint. -/
noncomputable def smallEtaleOpenNativeGenerators (S : Scheme.{u})
    (F : S.Modules) (U : S.Opens) (G : (F.over U).GeneratingSections)
    (V : Over (smallEtaleOpenChart S U)) :
    ((Modules.pullback V.left.hom).obj F).GeneratingSections :=
  (((openPresentationNativeGenerators F U G).map (openPresentationPullbackFunctor V.hom.left)
    (asIso (SheafOfModules.pullbackObjUnitToUnit V.hom.left.toRingCatSheafHom)).symm).ofEpi
      ((Modules.pullbackComp V.hom.left U.ι).hom.app F ≫
        eqToHom (congrArg (fun f ↦ (Modules.pullback f).obj F)
          (MorphismProperty.Over.w V.hom))))

@[simp] theorem smallEtaleOpenNativeGenerators_index (S : Scheme.{u})
    (F : S.Modules) (U : S.Opens) (G : (F.over U).GeneratingSections)
    (V : Over (smallEtaleOpenChart S U)) :
    (smallEtaleOpenNativeGenerators S F U G V).I = G.I := rfl

set_option backward.isDefEq.respectTransparency false in
instance smallEtaleOpenNativeGenerators_isIso (S : Scheme.{u})
    (F : S.Modules) (U : S.Opens) (G : (F.over U).GeneratingSections)
    (V : Over (smallEtaleOpenChart S U)) [IsIso G.π] :
    IsIso (smallEtaleOpenNativeGenerators S F U G V).π := by
  letI : IsIso (openPresentationNativeGenerators F U G).π :=
    openPresentationNativeGenerators_isIso F U G
  dsimp only [smallEtaleOpenNativeGenerators]
  erw [SheafOfModules.GeneratingSections.ofEpi_π,
    SheafOfModules.GeneratingSections.map_π_eq]
  exact ((SheafOfModules.mapFreeIso
    (openPresentationPullbackFunctor V.hom.left)
    (openPresentationNativeGenerators F U G).I
    (asIso (SheafOfModules.pullbackObjUnitToUnit V.hom.left.toRingCatSheafHom)).symm ≪≫
    (openPresentationPullbackFunctor V.hom.left).mapIso
      (asIso (openPresentationNativeGenerators F U G).π)) ≪≫
    ((Modules.pullbackComp V.hom.left U.ι).app F ≪≫
      eqToIso (congrArg (fun f ↦ (Modules.pullback f).obj F)
        (MorphismProperty.Over.w V.hom)))).isIso_hom

/-- A section on a slice obtained by restricting a specified value at its
terminal object. All values are the original presheaf restriction maps. -/
noncomputable def openPresentationSectionOver
    {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} (M : SheafOfModules.{u} R)
    (U : C) (m : M.val.obj (Opposite.op U)) : (M.over U).sections := by
  refine (M.over U).val.sectionsMk (fun V ↦ M.val.map V.unop.hom.op m) ?_
  intro V W f
  change M.val.map f.unop.left.op (M.val.map V.unop.hom.op m) =
    M.val.map W.unop.hom.op m
  rw [← M.val.map_comp_apply]
  change M.val.map (f.unop.left ≫ V.unop.hom).op m = M.val.map W.unop.hom.op m
  rw [Over.w]

/-- The actual small-site slice section associated to one of the original open
sections. Its restrictions use the original associated-module maps. -/
noncomputable def smallEtaleOpenSection (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent] (U : S.Opens)
    (G : (F.over U).GeneratingSections) (i : G.I) :
    ((small .etale S F).over (smallEtaleOpenChart S U)).sections :=
  openPresentationSectionOver (small .etale S F) (smallEtaleOpenChart S U)
    (((openPresentationNativeGenerators F U G).s i).eval (Opposite.op ⊤))

set_option backward.isDefEq.respectTransparency false in
/-- The generator section on a refinement is the restriction of the original
section expressed in the canonical open-pullback coordinates. -/
theorem smallEtaleOpenSection_eval (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent] (U : S.Opens)
    (G : (F.over U).GeneratingSections) (i : G.I)
    (V : (Over (smallEtaleOpenChart S U))ᵒᵖ) :
    (smallEtaleOpenSection S F U G i).eval V =
      (small .etale S F).val.map V.unop.hom.op
        (((openPresentationNativeGenerators F U G).s i).eval (Opposite.op ⊤)) := rfl

/-- Evaluation of the structural-map equality is its equality on global
sections. This computes the transport, rather than selecting a comparison. -/
theorem openPresentation_globalSectionsMap_eqToHom {T : Scheme.{u}}
    {M N : T.Modules} (h : M = N) :
    Modules.globalSectionsMap (eqToHom h) =
      eqToHom (congrArg Modules.globalSections h) := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The small-site section is the top value of the original generators pulled
to this very chart, including the structural-map equality. -/
theorem smallEtaleOpenNativeGenerators_section (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent] (U : S.Opens)
    (G : (F.over U).GeneratingSections) (i : G.I)
    (V : Over (smallEtaleOpenChart S U)) :
    ((smallEtaleOpenNativeGenerators S F U G V).s i).eval (Opposite.op ⊤) =
      (smallEtaleOpenSection S F U G i).eval (Opposite.op V) := by
  change (((Modules.pullbackComp V.hom.left U.ι).hom.app F ≫
    eqToHom (congrArg (fun f ↦ (Modules.pullback f).obj F)
      (MorphismProperty.Over.w V.hom))).val.app (Opposite.op ⊤)).hom
    ((((openPresentationNativeGenerators F U G).map (openPresentationPullbackFunctor V.hom.left)
      (asIso (SheafOfModules.pullbackObjUnitToUnit V.hom.left.toRingCatSheafHom)).symm).s i).eval
        (Opposite.op ⊤)) = _
  rw [openPresentation_pullback_section]
  simp only [Modules.sectionsPullback, RingedSpace.sectionFromTop_eval_top]
  change (Modules.globalSectionsMap (eqToHom
    (congrArg (fun f ↦ (Modules.pullback f).obj F) (MorphismProperty.Over.w V.hom)))).hom
      ((Modules.globalSectionsMap ((Modules.pullbackComp V.hom.left U.ι).hom.app F)).hom
        ((Modules.globalSectionsPullback V.hom.left ((Modules.pullback U.ι).obj F)).hom
          (((openPresentationNativeGenerators F U G).s i).eval (Opposite.op ⊤)))) = _
  rw [openPresentation_globalSectionsMap_eqToHom]
  rfl

/-- The specified free presentation on the actual small étale slice. Its index
type is exactly the original one, in particular retaining a supplied `Fin g`. -/
noncomputable def smallEtaleOpenPresentation (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent] (U : S.Opens)
    (G : (F.over U).GeneratingSections) :
    SheafOfModules.free G.I ⟶
      (small .etale S F).over (smallEtaleOpenChart S U) :=
  (SheafOfModules.freeHomEquiv _).symm (smallEtaleOpenSection S F U G)

/-- The small-site presentation maps each generator to the specified original
section. -/
@[simp] theorem smallEtaleOpenPresentation_generator (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent] (U : S.Opens)
    (G : (F.over U).GeneratingSections) (i : G.I) :
    SheafOfModules.sectionsMap (smallEtaleOpenPresentation S F U G)
        (SheafOfModules.freeSection i) = smallEtaleOpenSection S F U G i :=
  SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection _ i

set_option backward.isDefEq.respectTransparency false in
/-- The specified small-site presentation is invertible whenever the original
finite presentation on the open is invertible. Evaluation preserves the finite
coproduct on its original index type, and the two presentations have the same
sections on every chart. -/
theorem smallEtaleOpenPresentation_isIso (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent] (U : S.Opens)
    (G : (F.over U).GeneratingSections) [IsIso G.π]
    (g : ℕ) (b : G.I ≃ Fin g) :
    IsIso (smallEtaleOpenPresentation S F U G) := by
  classical
  let p := smallEtaleOpenPresentation S F U G
  have hp (V : (Over (smallEtaleOpenChart S U))ᵒᵖ) : IsIso (p.val.app V) := by
    let T := V.unop.left.left
    let L := smallEtaleOpenNativeGenerators S F U G V.unop
    letI : IsIso L.π := smallEtaleOpenNativeGenerators_isIso S F U G V.unop
    let E₀ := SheafOfModules.evaluation
      ((smallStructureSheaf .etale S).over (smallEtaleOpenChart S U)) V
    let E₁ := SheafOfModules.evaluation T.ringCatSheaf (Opposite.op ⊤)
    letI : E₀.Additive := ⟨by intros; rfl⟩
    letI : E₁.Additive := ⟨by intros; rfl⟩
    letI : Limits.PreservesColimitsOfShape (Discrete (Fin g)) E₀ :=
      (Functor.preservesFiniteCoproductsOfAdditive E₀).preserves g
    letI : Limits.PreservesColimitsOfShape (Discrete G.I) E₀ :=
      Limits.preservesColimitsOfShape_of_equiv (Discrete.equivalence b.symm) E₀
    letI : Limits.PreservesColimitsOfShape (Discrete (Fin g)) E₁ :=
      (Functor.preservesFiniteCoproductsOfAdditive E₁).preserves g
    letI : Limits.PreservesColimitsOfShape (Discrete G.I) E₁ :=
      Limits.preservesColimitsOfShape_of_equiv (Discrete.equivalence b.symm) E₁
    let c : E₀.obj (SheafOfModules.free G.I) ≅ E₁.obj (SheafOfModules.free G.I) :=
      (Limits.isColimitOfPreserves E₀ (SheafOfModules.isColimitFreeCofan G.I)).coconePointUniqueUpToIso
        (Limits.isColimitOfPreserves E₁ (SheafOfModules.isColimitFreeCofan G.I))
    have hc (i : G.I) : E₀.map (SheafOfModules.ιFree i) ≫ c.hom =
        E₁.map (SheafOfModules.ιFree i) :=
      Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
        (Limits.isColimitOfPreserves E₀ (SheafOfModules.isColimitFreeCofan G.I))
        (Limits.isColimitOfPreserves E₁ (SheafOfModules.isColimitFreeCofan G.I)) (Discrete.mk i)
    have he : E₀.map p = c.hom ≫ E₁.map L.π := by
      apply (Limits.isColimitOfPreserves E₀
        (SheafOfModules.isColimitFreeCofan G.I)).hom_ext
      intro i
      change E₀.map (SheafOfModules.ιFree i.as) ≫ E₀.map p =
        E₀.map (SheafOfModules.ιFree i.as) ≫ c.hom ≫ E₁.map L.π
      rw [← Category.assoc, hc]
      let a := E₀.map (SheafOfModules.ιFree i.as) ≫ E₀.map p
      let d := E₁.map (SheafOfModules.ιFree i.as) ≫ E₁.map L.π
      have h₁ : a.hom (1 : Γ(T, ⊤)) = d.hom (1 : Γ(T, ⊤)) := by
        change (SheafOfModules.freeHomEquiv _ p i.as).eval V =
          (SheafOfModules.freeHomEquiv _ L.π i.as).eval (Opposite.op ⊤)
        simpa only [p, smallEtaleOpenPresentation, SheafOfModules.GeneratingSections.π,
          Equiv.apply_symm_apply] using
          (smallEtaleOpenNativeGenerators_section S F U G i.as V.unop).symm
      change a = d
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      calc
        a.hom r = r • a.hom (1 : Γ(T, ⊤)) := by simpa using a.hom.map_smul r (1 : Γ(T, ⊤))
        _ = r • d.hom (1 : Γ(T, ⊤)) := congrArg (fun x ↦ r • x) h₁
        _ = d.hom r := by simpa using (d.hom.map_smul r (1 : Γ(T, ⊤))).symm
    change IsIso (E₀.map p)
    rw [he]
    exact (c ≪≫ E₁.mapIso (asIso L.π)).isIso_hom
  letI := hp
  let e := PresheafOfModules.isoMk (fun V ↦ asIso (p.val.app V))
    (fun {_ _} f ↦ p.val.naturality f)
  have he : e.hom = p.val := by ext V; rfl
  haveI : IsIso p.val := by rw [← he]; infer_instance
  haveI : IsIso ((SheafOfModules.forget _).map p) := ‹IsIso p.val›
  exact isIso_of_reflects_iso p (SheafOfModules.forget _)

/-- The canonical small-affine generator map is an isomorphism for a fixed finite
rank generating family.  This is the chart-level interface used when building
fixed-rank local-generator data on the small site. -/
theorem small_affine_finiteLocallyFreeOfRank_of_generators (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent] (U : S.Opens)
    (G : (F.over U).GeneratingSections) [IsIso G.π]
    (g : ℕ) (b : G.I ≃ Fin g) :
    IsIso (smallEtaleOpenPresentation S F U G) := by
  exact smallEtaleOpenPresentation_isIso S F U G g b

/-- An actual open covering of the scheme covers the terminal sheaf on its small
étale site. The objects are the supplied open subschemes with their inclusion maps. -/
theorem smallEtale_coversTop_of_open_cover (S : Scheme.{u})
    {I : Type v} (U : I → S.Opens)
    (hU : (Opens.grothendieckTopology S).CoversTop U) :
    S.smallEtaleTopology.CoversTop
      (fun i ↦ MorphismProperty.Over.mk (P := @Etale) ⊤ (U i).ι inferInstance) := by
  let X : S.Etale := MorphismProperty.Over.mk ⊤ (𝟙 S) inferInstance
  have hX : Limits.IsTerminal X :=
    Limits.IsTerminal.ofUniqueHom
      (fun Y ↦ MorphismProperty.Over.homMk Y.hom)
      (by
        intro Y f
        apply MorphismProperty.Over.Hom.ext
        have hw : f.left ≫ 𝟙 S = Y.hom := MorphismProperty.Over.w f
        change f.left = Y.hom
        exact (Category.comp_id f.left).symm.trans hw)
  let V : I → S.Etale :=
    fun i ↦ MorphismProperty.Over.mk ⊤ (U i).ι inferInstance
  let f : ∀ i, V i ⟶ X := fun i ↦ MorphismProperty.Over.homMk (U i).ι
  apply (GrothendieckTopology.coversTop_iff_of_isTerminal _ X hX V).mpr
  apply S.smallEtaleTopology.superset_covering (Sieve.ofArrows_le_ofObjects V f)
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := ((Opens.coversTop_iff (S : Type u) U).mp hU).exists_mem x
  exact ⟨i, ⟨x, hi⟩, rfl⟩

/-- Zariski local freeness of the specified finite rank transports to the
small étale associated module. The cover consists of the original open
subschemes, and the new presentations use the original generating sections. -/
theorem finiteLocallyFreeOfRank_small_of (S : Scheme.{u}) (G : Scheme.QCoh S)
    (g : ℕ) (h : SheafOfModules.IsFiniteLocallyFreeOfRank g G.obj) :
    SheafOfModules.IsFiniteLocallyFreeOfRank g
      ((StandardSmall.functor .etale S).obj G).obj := by
  obtain ⟨q, hq⟩ := h.exists_rank_data
  letI := hq
  let M := small .etale S G.obj
  let q' : M.LocalGeneratorsData.{u + 1} := {
    I := ULift.{u + 1} q.I
    X := fun i ↦ smallEtaleOpenChart S (q.X i.down)
    coversTop X := by
      apply S.smallEtaleTopology.superset_covering _
        (smallEtale_coversTop_of_open_cover S q.X q.coversTop X)
      rintro Y f ⟨i, ⟨a⟩⟩
      exact ⟨ULift.up i, ⟨a⟩⟩
    generators i := {
      I := (q.generators i.down).I
      s := smallEtaleOpenSection S G.obj (q.X i.down) (q.generators i.down)
      epi := by
        obtain ⟨b⟩ := SheafOfModules.LocalGeneratorsData.IsFreeOfRank.equivFin
          (q := q) (r := g) i.down
        haveI := small_affine_finiteLocallyFreeOfRank_of_generators S G.obj (q.X i.down)
          (q.generators i.down) g b
        exact inferInstanceAs
          (Epi (smallEtaleOpenPresentation S G.obj (q.X i.down) (q.generators i.down))) }
  }
  have hq' : q'.IsFreeOfRank g := by
    refine { isIso := ?_, equivFin := ?_ }
    · intro i
      change IsIso (smallEtaleOpenPresentation S G.obj (q.X i.down) (q.generators i.down))
      obtain ⟨b⟩ := SheafOfModules.LocalGeneratorsData.IsFreeOfRank.equivFin
        (q := q) (r := g) i.down
      exact small_affine_finiteLocallyFreeOfRank_of_generators S G.obj (q.X i.down)
        (q.generators i.down) g b
    · intro i
      exact SheafOfModules.LocalGeneratorsData.IsFreeOfRank.equivFin
        (q := q) (r := g) i.down
  exact {
    toIsFiniteLocallyFree := ⟨q', hq'.toIsLocallyFreeData, ⟨fun i ↦ ⟨by
      obtain ⟨b⟩ := hq'.equivFin i
      exact Finite.of_equiv (Fin g) b.symm⟩⟩⟩
    exists_rank_data := ⟨q', hq'⟩ }

/-! Local realization of a small étale free presentation. The refinement is an
object of the actual étale slice; it is never treated as an open of the base. -/

/-! The following three declarations are the reverse interface: they start
with a presentation on an arbitrary object of the small étale site and
transport its sections to the scheme pullback over that object. -/

/- The section of the actual pullback represented by a section on the slice. -/
noncomputable def etaleLocalSection (S : Scheme.{u}) (F : Scheme.QCoh S)
    (p : S.Etale)
    (σ : (((StandardSmall.functor .etale S).obj F).obj.over p).GeneratingSections)
    (i : σ.I) : ((Modules.pullback p.hom).obj F.obj).sections :=
  let m : ((Modules.pullback p.hom).obj F.obj).val.presheaf.obj
      (Opposite.op (⊤ : p.left.Opens)) :=
    ((StandardSmall.etaleOpenEvaluationIso F p).hom.app
      (Opposite.op (⊤ : p.left.Opens))).hom
      ((σ.s i).eval (Opposite.op ((StandardSmall.etaleOpensToOver p).obj ⊤)))
  RingedSpace.sectionFromTop _ m

@[simp] theorem etaleLocalSection_top (S : Scheme.{u}) (F : Scheme.QCoh S)
    (p : S.Etale)
    (σ : (((StandardSmall.functor .etale S).obj F).obj.over p).GeneratingSections)
    (i : σ.I) :
    (etaleLocalSection S F p σ i).eval (Opposite.op ⊤) =
      ((StandardSmall.etaleOpenEvaluationIso F p).hom.app
        (Opposite.op (⊤ : p.left.Opens))).hom
        ((σ.s i).eval (Opposite.op ((StandardSmall.etaleOpensToOver p).obj ⊤))) :=
  RingedSpace.sectionFromTop_eval_top _ _

/-- On every open of the chart, the transported section is the evaluation of
exactly the supplied slice section under the canonical comparison. -/
@[simp] theorem etaleLocalSection_eval (S : Scheme.{u}) (F : Scheme.QCoh S)
    (p : S.Etale)
    (σ : (((StandardSmall.functor .etale S).obj F).obj.over p).GeneratingSections)
    (i : σ.I) (W : p.left.Opens) :
    (etaleLocalSection S F p σ i).eval (Opposite.op W) =
      ((StandardSmall.etaleOpenEvaluationIso F p).hom.app (Opposite.op W)).hom
        ((σ.s i).eval (Opposite.op ((StandardSmall.etaleOpensToOver p).obj W))) := by
  let f : W ⟶ (⊤ : p.left.Opens) := homOfLE le_top
  have hn := ConcreteCategory.congr_hom
    (StandardSmall.etaleOpenEvaluationIso_restrict F p f)
    ((σ.s i).eval (Opposite.op ((StandardSmall.etaleOpensToOver p).obj ⊤)))
  have hs := PresheafOfModules.sections_property (σ.s i)
    ((StandardSmall.etaleOpensToOver p).map f).op
  change ((Modules.pullback p.hom).obj F.obj).val.map f.op
    (((StandardSmall.etaleOpenEvaluationIso F p).hom.app (Opposite.op ⊤)).hom
      ((σ.s i).eval (Opposite.op ((StandardSmall.etaleOpensToOver p).obj ⊤)))) = _
  exact hn.symm.trans (congrArg
    ((StandardSmall.etaleOpenEvaluationIso F p).hom.app (Opposite.op W)).hom hs)

/- The free presentation obtained from supplied slice sections, retaining σ.I. -/
noncomputable def etaleLocalPresentation (S : Scheme.{u}) (F : Scheme.QCoh S)
    (p : S.Etale)
    (σ : (((StandardSmall.functor .etale S).obj F).obj.over p).GeneratingSections) :
    SheafOfModules.free σ.I ⟶ (Modules.pullback p.hom).obj F.obj :=
  (SheafOfModules.freeHomEquiv _).symm (etaleLocalSection S F p σ)

@[simp] theorem etaleLocalPresentation_generator (S : Scheme.{u}) (F : Scheme.QCoh S)
    (p : S.Etale)
    (σ : (((StandardSmall.functor .etale S).obj F).obj.over p).GeneratingSections)
    (i : σ.I) :
    SheafOfModules.sectionsMap (etaleLocalPresentation S F p σ)
      (SheafOfModules.freeSection i) = etaleLocalSection S F p σ i :=
  SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection _ i

set_option backward.isDefEq.respectTransparency false in
/-- The specified presentation agrees with the given slice presentation on
all generators on every open, before imposing any finite-rank hypothesis. -/
theorem etaleLocalPresentation_generator_eval (S : Scheme.{u}) (F : Scheme.QCoh S)
    (p : S.Etale)
    (σ : (((StandardSmall.functor .etale S).obj F).obj.over p).GeneratingSections)
    (i : σ.I) (W : p.left.Opens) :
    (etaleLocalPresentation S F p σ).val.app (Opposite.op W)
        ((SheafOfModules.freeSection (R := p.left.ringCatSheaf) i).eval (Opposite.op W)) =
      ((StandardSmall.etaleOpenEvaluationIso F p).hom.app (Opposite.op W)).hom
        (σ.π.val.app (Opposite.op ((StandardSmall.etaleOpensToOver p).obj W))
          ((SheafOfModules.freeSection
            (R := (StandardSmall.structureSheaf .etale S).over p) i).eval
            (Opposite.op ((StandardSmall.etaleOpensToOver p).obj W)))) := by
  change (SheafOfModules.sectionsMap (etaleLocalPresentation S F p σ)
      (SheafOfModules.freeSection i)).eval (Opposite.op W) = _
  rw [etaleLocalPresentation_generator, etaleLocalSection_eval]
  exact congrArg
    ((StandardSmall.etaleOpenEvaluationIso F p).hom.app (Opposite.op W)).hom
    (congrArg (fun s ↦ s.eval
      (Opposite.op ((StandardSmall.etaleOpensToOver p).obj W)))
      (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection σ.s i)).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Finite free evaluation identifies the realized presentation with the supplied
slice presentation, using the canonical coefficient transport on each open. -/
theorem etaleLocalPresentation_isIso (S : Scheme.{u}) (F : Scheme.QCoh S)
    (p : S.Etale)
    (σ : (((StandardSmall.functor .etale S).obj F).obj.over p).GeneratingSections)
    (g : ℕ) (b : σ.I ≃ Fin g) [IsIso σ.π] :
    IsIso (etaleLocalPresentation S F p σ) := by
  classical
  letI : Finite σ.I := Finite.of_equiv (Fin g) b.symm
  letI : σ.IsFiniteType := ⟨inferInstance⟩
  let f := etaleLocalPresentation S F p σ
  have hp (W : p.left.Opens) : IsIso (f.val.app (Opposite.op W)) := by
    let R := Γ(W.toScheme, ⊤)
    let A := Γ(p.left, W)
    let N := ((Modules.pullback p.hom).obj F.obj).val.obj (Opposite.op W)
    let κ : R ≃+* A :=
      ((W.ι.appIso ⊤).symm ≪≫
        p.left.presheaf.mapIso (eqToIso W.ι_image_top).op.symm).commRingCatIsoToRingEquiv
    letI : Module R N := Module.compHom N κ.toRingHom
    let e := (StandardSmall.etaleOpenEvaluationIso F p).app (Opposite.op W)
    let l :
        ((((StandardSmall.functor .etale S).obj F).obj.over p).val.obj
          (Opposite.op ((StandardSmall.etaleOpensToOver p).obj W))) ≃ₗ[R] N :=
      { e.addCommGroupIsoToAddEquiv with
        map_smul' := fun r x ↦ StandardSmall.etaleOpenEvaluationIso_smul F p W r x }
    let B₀ : Module.Basis σ.I R N := Module.Basis.map (R := R)
      (σ.basis (Opposite.op ((StandardSmall.etaleOpensToOver p).obj W))) l
    let B := B₀.mapCoeffs κ (fun r x ↦ rfl)
    let c := SheafOfModules.freeEvaluationIso p.left.ringCatSheaf σ.I (Opposite.op W)
    let d := (Pi.basisFun A σ.I).equiv B (Equiv.refl σ.I)
    have he : f.val.app (Opposite.op W) = c.hom ≫ d.toModuleIso.hom := by
      apply (cancel_epi c.inv).mp
      apply ModuleCat.hom_ext
      apply (Pi.basisFun A σ.I).ext
      intro i
      have hc : c.inv (Pi.basisFun A σ.I i) =
          (SheafOfModules.freeSection (R := p.left.ringCatSheaf) i).eval (Opposite.op W) := by
        apply c.toLinearEquiv.injective
        exact (c.toLinearEquiv.apply_symm_apply _).trans
          (SheafOfModules.freeEvaluationIso_freeSection
            p.left.ringCatSheaf σ.I (Opposite.op W) i).symm
      change (f.val.app (Opposite.op W)).hom
          (c.inv.hom (Pi.basisFun A σ.I i)) =
        d (c.hom.hom (c.inv.hom (Pi.basisFun A σ.I i)))
      rw [hc]
      have hd : d ((SheafOfModules.freeEvaluationIso p.left.ringCatSheaf σ.I
          (Opposite.op W)).hom
            ((SheafOfModules.freeSection i).eval (Opposite.op W))) = B i := by
        rw [SheafOfModules.freeEvaluationIso_freeSection]
        exact Module.Basis.equiv_apply _ _ _ _
      change (f.val.app (Opposite.op W)).hom
        ((SheafOfModules.freeSection i).eval (Opposite.op W)) = _
      rw [hd]
      change (SheafOfModules.sectionsMap f (SheafOfModules.freeSection i)).eval
        (Opposite.op W) = _
      rw [etaleLocalPresentation_generator, etaleLocalSection_eval]
      dsimp only [B, B₀]
      rw [Module.Basis.mapCoeffs_apply, Module.Basis.map_apply,
        SheafOfModules.GeneratingSections.basis_apply]
      rfl
    rw [he]
    infer_instance
  letI (W : p.left.Opensᵒᵖ) : IsIso (f.val.app W) := hp W.unop
  let e := PresheafOfModules.isoMk (fun W ↦ asIso (f.val.app W))
    (fun {_ _} i ↦ f.val.naturality i)
  have he : e.hom = f.val := by ext W; rfl
  haveI : IsIso f.val := by rw [← he]; infer_instance
  haveI : IsIso ((SheafOfModules.forget _).map f) := ‹IsIso f.val›
  exact isIso_of_reflects_iso f (SheafOfModules.forget _)

@[simp] theorem etaleLocalSection_restrict (S : Scheme.{u}) (F : Scheme.QCoh S)
    (p : S.Etale)
    (σ : (((StandardSmall.functor .etale S).obj F).obj.over p).GeneratingSections)
    (i : σ.I) {V W : p.left.Opens} (f : V ⟶ W) :
    ((Modules.pullback p.hom).obj F.obj).val.map f.op
      ((etaleLocalSection S F p σ i).eval (Opposite.op W)) =
      (etaleLocalSection S F p σ i).eval (Opposite.op V) :=
  PresheafOfModules.sections_property (etaleLocalSection S F p σ i) f.op

set_option backward.isDefEq.respectTransparency false in
theorem etaleLocal_finiteLocallyFreeOfRank (S : Scheme.{u}) (F : Scheme.QCoh S)
    (p : S.Etale)
    (σ : (((StandardSmall.functor .etale S).obj F).obj.over p).GeneratingSections)
    (g : ℕ) (b : σ.I ≃ Fin g) [IsIso σ.π] :
    SheafOfModules.IsFiniteLocallyFreeOfRank g ((Modules.pullback p.hom).obj F.obj) := by
  let c : SheafOfModules.free (R := p.left.ringCatSheaf) σ.I ≅
      SheafOfModules.freeFin g :=
    Limits.Sigma.whiskerEquiv
      (f := fun _ : σ.I ↦ SheafOfModules.unit p.left.ringCatSheaf)
      (g := fun _ : ULift.{u} (Fin g) ↦ SheafOfModules.unit p.left.ringCatSheaf)
      (b.trans Equiv.ulift.symm) (fun _ ↦ Iso.refl _)
  letI := etaleLocalPresentation_isIso S F p σ g b
  exact SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso
    (c.symm ≪≫ asIso (etaleLocalPresentation S F p σ))

/- The transported generators on the actual pullback, with the supplied index. -/
noncomputable def etaleLocalNativeGenerators (S : Scheme.{u}) (F : Scheme.QCoh S)
    (p : S.Etale)
    (σ : (((StandardSmall.functor .etale S).obj F).obj.over p).GeneratingSections)
    (g : ℕ) (b : σ.I ≃ Fin g) [IsIso σ.π] :
    ((Modules.pullback p.hom).obj F.obj).GeneratingSections where
  I := σ.I
  s := etaleLocalSection S F p σ
  epi := by
    letI := etaleLocalPresentation_isIso S F p σ g b
    exact inferInstanceAs (Epi (etaleLocalPresentation S F p σ))

@[simp] theorem etaleLocalNativeGenerators_index (S : Scheme.{u}) (F : Scheme.QCoh S)
    (p : S.Etale)
    (σ : (((StandardSmall.functor .etale S).obj F).obj.over p).GeneratingSections)
    (g : ℕ) (b : σ.I ≃ Fin g) [IsIso σ.π] :
    (etaleLocalNativeGenerators S F p σ g b).I = σ.I := rfl

theorem etaleLocalNativeGenerators_fin (S : Scheme.{u}) (F : Scheme.QCoh S)
    (p : S.Etale)
    (σ : (((StandardSmall.functor .etale S).obj F).obj.over p).GeneratingSections)
    (g : ℕ) (b : σ.I ≃ Fin g) [IsIso σ.π] (a : Fin g) :
    (etaleLocalNativeGenerators S F p σ g b).s (b.symm a) =
      etaleLocalSection S F p σ (b.symm a) := rfl

/-- Evaluate the given local section on the specified refinement. By the
associated-module definition this is a section of the actual scheme pullback. -/
noncomputable def smallEtaleLocalValue (S : Scheme.{u}) (G : Scheme.QCoh S)
    (q : ((StandardSmall.functor .etale S).obj G).obj.LocalGeneratorsData)
    (i : q.I) (V : Over (q.X i)) (a : (q.generators i).I) :
    Modules.PullbackSections.sectionModule ((Modules.pullback V.left.hom).obj G.obj) :=
  ((q.generators i).s a).eval (Opposite.op V)

/-- Refinement of the realized generator is the actual pullback-sections map. -/
theorem smallEtaleLocalValue_restrict (S : Scheme.{u}) (G : Scheme.QCoh S)
    (q : ((StandardSmall.functor .etale S).obj G).obj.LocalGeneratorsData)
    (i : q.I) {V W : Over (q.X i)} (f : W ⟶ V) (a : (q.generators i).I) :
    (Modules.PullbackSections.modulePresheaf (Scheme.Etale.forget S) G.obj).map f.left.op
      (smallEtaleLocalValue S G q i V a) = smallEtaleLocalValue S G q i W a :=
  PresheafOfModules.sections_property ((q.generators i).s a) f.op

/-- The native global section with the specified value at the top open. -/
noncomputable def smallEtaleLocalSection (S : Scheme.{u}) (G : Scheme.QCoh S)
    (q : ((StandardSmall.functor .etale S).obj G).obj.LocalGeneratorsData)
    (i : q.I) (V : Over (q.X i)) (a : (q.generators i).I) :
    ((Modules.pullback V.left.hom).obj G.obj).sections :=
  RingedSpace.sectionFromTop _ (smallEtaleLocalValue S G q i V a)

@[simp] theorem smallEtaleLocalSection_top (S : Scheme.{u}) (G : Scheme.QCoh S)
    (q : ((StandardSmall.functor .etale S).obj G).obj.LocalGeneratorsData)
    (i : q.I) (V : Over (q.X i)) (a : (q.generators i).I) :
    (smallEtaleLocalSection S G q i V a).eval (Opposite.op ⊤) =
      smallEtaleLocalValue S G q i V a :=
  RingedSpace.sectionFromTop_eval_top _ _

/-- On every native open, the realized section restricts its specified top value. -/
theorem smallEtaleLocalSection_eval (S : Scheme.{u}) (G : Scheme.QCoh S)
    (q : ((StandardSmall.functor .etale S).obj G).obj.LocalGeneratorsData)
    (i : q.I) (V : Over (q.X i)) (a : (q.generators i).I)
    (U : V.left.left.Opens) :
    (smallEtaleLocalSection S G q i V a).eval (Opposite.op U) =
      ((Modules.pullback V.left.hom).obj G.obj).val.map
        (homOfLE (show U ≤ ⊤ from le_top)).op (smallEtaleLocalValue S G q i V a) := rfl

/-- The scheme-side free presentation keeps the original generator indices. -/
noncomputable def smallEtaleLocalPresentation (S : Scheme.{u}) (G : Scheme.QCoh S)
    (q : ((StandardSmall.functor .etale S).obj G).obj.LocalGeneratorsData)
    (i : q.I) (V : Over (q.X i)) :
    SheafOfModules.free (q.generators i).I ⟶ (Modules.pullback V.left.hom).obj G.obj :=
  (SheafOfModules.freeHomEquiv _).symm (smallEtaleLocalSection S G q i V)

@[simp] theorem smallEtaleLocalPresentation_generator (S : Scheme.{u}) (G : Scheme.QCoh S)
    (q : ((StandardSmall.functor .etale S).obj G).obj.LocalGeneratorsData)
    (i : q.I) (V : Over (q.X i)) (a : (q.generators i).I) :
    SheafOfModules.sectionsMap (smallEtaleLocalPresentation S G q i V)
      (SheafOfModules.freeSection a) = smallEtaleLocalSection S G q i V a :=
  SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection _ a

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On global sections, the native presentation is exactly the evaluated original
presentation, conjugated only by the canonical finite-free evaluation maps. -/
theorem smallEtaleLocalPresentation_evaluation (S : Scheme.{u}) (G : Scheme.QCoh S)
    (q : ((StandardSmall.functor .etale S).obj G).obj.LocalGeneratorsData)
    (i : q.I) (V : Over (q.X i)) [Finite (q.generators i).I] :
    (SheafOfModules.evaluation V.left.left.ringCatSheaf (Opposite.op ⊤)).map
        (smallEtaleLocalPresentation S G q i V) =
      (SheafOfModules.freeEvaluationIso V.left.left.ringCatSheaf
        (q.generators i).I (Opposite.op ⊤)).hom ≫
      (SheafOfModules.freeEvaluationIso
        ((StandardSmall.structureSheaf .etale S).over (q.X i))
        (q.generators i).I (Opposite.op V)).inv ≫
      (SheafOfModules.evaluation
        ((StandardSmall.structureSheaf .etale S).over (q.X i))
        (Opposite.op V)).map (q.generators i).π := by
  classical
  let R := V.left.left.ringCatSheaf
  let A := (StandardSmall.structureSheaf .etale S).over (q.X i)
  let J := (q.generators i).I
  let E := SheafOfModules.evaluation R (Opposite.op ⊤)
  let D := SheafOfModules.evaluation A (Opposite.op V)
  let c := SheafOfModules.freeEvaluationIso R J (Opposite.op ⊤)
  let d := SheafOfModules.freeEvaluationIso A J (Opposite.op V)
  change E.map (smallEtaleLocalPresentation S G q i V) = c.hom ≫ d.inv ≫ D.map (q.generators i).π
  apply (cancel_epi c.inv).mp
  apply ModuleCat.hom_ext
  apply (Pi.basisFun (Γ(V.left.left, ⊤)) J).ext
  intro a
  have hc : c.inv (Pi.basisFun (Γ(V.left.left, ⊤)) J a) =
      (SheafOfModules.freeSection (R := R) a).val (Opposite.op ⊤) := by
    apply c.toLinearEquiv.injective
    exact (c.toLinearEquiv.apply_symm_apply _).trans
      (SheafOfModules.freeEvaluationIso_freeSection R J (Opposite.op ⊤) a).symm
  have hd : d.inv (Pi.basisFun (Γ(V.left.left, ⊤)) J a) =
      (SheafOfModules.freeSection (R := A) a).val (Opposite.op V) := by
    apply d.toLinearEquiv.injective
    exact (d.toLinearEquiv.apply_symm_apply _).trans
      (SheafOfModules.freeEvaluationIso_freeSection A J (Opposite.op V) a).symm
  change (E.map (smallEtaleLocalPresentation S G q i V)).hom
      (c.inv.hom (Pi.basisFun (Γ(V.left.left, ⊤)) J a)) = _
  rw [hc]
  change (SheafOfModules.sectionsMap (smallEtaleLocalPresentation S G q i V)
    (SheafOfModules.freeSection a)).eval (Opposite.op ⊤) =
      (D.map (q.generators i).π).hom
        (d.inv.hom (c.hom.hom (c.inv.hom (Pi.basisFun (Γ(V.left.left, ⊤)) J a))))
  rw [smallEtaleLocalPresentation_generator, smallEtaleLocalSection_top]
  have hcancel : c.hom.hom (c.inv.hom (Pi.basisFun (Γ(V.left.left, ⊤)) J a)) =
      Pi.basisFun (Γ(V.left.left, ⊤)) J a := c.toLinearEquiv.apply_symm_apply _
  rw [hcancel, hd]
  exact (congrArg (fun t ↦ t.eval (Opposite.op V))
    (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
      (q.generators i).s a)).symm

set_option backward.isDefEq.respectTransparency false in
/-- An affine étale refinement of a member of the supplied rank-`g` datum
has the specified native free presentation. No affine hypothesis on `S` is used. -/
theorem smallEtaleLocalPresentation_isIso (S : Scheme.{u}) (G : Scheme.QCoh S)
    (q : ((StandardSmall.functor .etale S).obj G).obj.LocalGeneratorsData)
    (g : ℕ) [q.IsFreeOfRank g] (i : q.I) (V : Over (q.X i))
    [IsAffine V.left.left] : IsIso (smallEtaleLocalPresentation S G q i V) := by
  classical
  obtain ⟨b⟩ := SheafOfModules.LocalGeneratorsData.IsFreeOfRank.equivFin (q := q) (r := g) i
  letI : Finite (q.generators i).I := Finite.of_equiv (Fin g) b.symm
  haveI : IsIso ((SheafOfModules.evaluation V.left.left.ringCatSheaf (Opposite.op ⊤)).map
      (smallEtaleLocalPresentation S G q i V)) := by
    rw [smallEtaleLocalPresentation_evaluation]
    infer_instance
  -- Reflect the evaluated presentation through the canonical affine tilde counit.
  let X := V.left.left
  let M : X.Modules := SheafOfModules.free (q.generators i).I
  let N : X.Modules := (Modules.pullback V.left.hom).obj G.obj
  let f : M ⟶ N := smallEtaleLocalPresentation S G q i V
  let e := X.isoSpec
  let D := Modules.restrictFunctor e.inv
  haveI : (D.obj M).IsQuasicoherent := Modules.isQuasicoherent_restrictFunctor e.inv M
  haveI : (D.obj N).IsQuasicoherent := Modules.isQuasicoherent_restrictFunctor e.inv N
  let φ := D.map f
  have ht : e.inv ''ᵁ ⊤ = ⊤ := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_of_isIso]
  have hb : Function.Bijective (φ.val.app (Opposite.op ⊤)) := by
    change Function.Bijective (f.val.app (Opposite.op (e.inv ''ᵁ ⊤)))
    rw [ht]
    exact ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation X.ringCatSheaf (Opposite.op ⊤)).map f)
  haveI : IsIso ((moduleSpecΓFunctor (R := Γ(X, ⊤))).map φ) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  haveI : IsIso φ := by
    have h :
        (tilde.functor Γ(X, ⊤)).map ((moduleSpecΓFunctor (R := Γ(X, ⊤))).map φ) ≫
          (D.obj N).fromTildeΓ = (D.obj M).fromTildeΓ ≫ φ :=
      Modules.fromTildeΓNatTrans.naturality φ
    haveI : IsIso (D.obj M).fromTildeΓ := inferInstance
    haveI : IsIso (D.obj N).fromTildeΓ := inferInstance
    have hi : IsIso ((tilde.functor Γ(X, ⊤)).map
        ((moduleSpecΓFunctor (R := Γ(X, ⊤))).map φ)) :=
      Functor.map_isIso (tilde.functor Γ(X, ⊤)) _
    haveI : IsIso ((tilde.functor Γ(X, ⊤)).map
        ((moduleSpecΓFunctor (R := Γ(X, ⊤))).map φ) ≫ (D.obj N).fromTildeΓ) :=
      IsIso.comp_isIso' hi inferInstance
    exact IsIso.of_isIso_fac_left h.symm
  let E : X.Modules ≌ (Spec Γ(X, ⊤)).Modules :=
    CategoryTheory.Equivalence.mk D (Modules.restrictFunctor e.hom)
      ((Modules.restrictFunctorComp e.hom e.inv).symm ≪≫
        Modules.restrictFunctorCongr e.hom_inv_id ≪≫ Modules.restrictFunctorId).symm
      ((Modules.restrictFunctorComp e.inv e.hom).symm ≪≫
        Modules.restrictFunctorCongr e.inv_hom_id ≪≫ Modules.restrictFunctorId)
  haveI : IsIso (E.functor.map f) := by
    change IsIso φ
    infer_instance
  exact isIso_of_reflects_iso f E.functor

/-- Realized generating data on the affine refinement. Its index type is
literally the supplied index type, independent of a rank equivalence. -/
noncomputable def smallEtaleLocalNativeGenerators (S : Scheme.{u}) (G : Scheme.QCoh S)
    (q : ((StandardSmall.functor .etale S).obj G).obj.LocalGeneratorsData)
    (g : ℕ) [q.IsFreeOfRank g] (i : q.I) (V : Over (q.X i))
    [IsAffine V.left.left] : ((Modules.pullback V.left.hom).obj G.obj).GeneratingSections where
  I := (q.generators i).I
  s := smallEtaleLocalSection S G q i V
  epi := by
    haveI := smallEtaleLocalPresentation_isIso S G q g i V
    exact inferInstanceAs (Epi (smallEtaleLocalPresentation S G q i V))

@[simp] theorem smallEtaleLocalNativeGenerators_index (S : Scheme.{u}) (G : Scheme.QCoh S)
    (q : ((StandardSmall.functor .etale S).obj G).obj.LocalGeneratorsData)
    (g : ℕ) [q.IsFreeOfRank g] (i : q.I) (V : Over (q.X i))
    [IsAffine V.left.left] :
    (smallEtaleLocalNativeGenerators S G q g i V).I = (q.generators i).I := rfl

/-- A supplied identification with `Fin g` evaluates to the very same generator;
no identification with `Fin g` is selected in a data definition. -/
theorem smallEtaleLocalNativeGenerators_fin (S : Scheme.{u}) (G : Scheme.QCoh S)
    (q : ((StandardSmall.functor .etale S).obj G).obj.LocalGeneratorsData)
    (g : ℕ) [q.IsFreeOfRank g] (i : q.I) (V : Over (q.X i))
    [IsAffine V.left.left] (b : (q.generators i).I ≃ Fin g) (a : Fin g) :
    ((smallEtaleLocalNativeGenerators S G q g i V).s (b.symm a)).eval (Opposite.op ⊤) =
      ((q.generators i).s (b.symm a)).eval (Opposite.op V) :=
  smallEtaleLocalSection_top S G q i V (b.symm a)

set_option backward.isDefEq.respectTransparency false in
/-- The scheme pullback to every affine étale refinement has the same rank `g`.
The index equivalence is eliminated only in this proposition. -/
theorem smallEtaleLocal_finiteLocallyFreeOfRank (S : Scheme.{u}) (G : Scheme.QCoh S)
    (q : ((StandardSmall.functor .etale S).obj G).obj.LocalGeneratorsData)
    (g : ℕ) [q.IsFreeOfRank g] (i : q.I) (V : Over (q.X i))
    [IsAffine V.left.left] :
    SheafOfModules.IsFiniteLocallyFreeOfRank g ((Modules.pullback V.left.hom).obj G.obj) := by
  obtain ⟨b⟩ := SheafOfModules.LocalGeneratorsData.IsFreeOfRank.equivFin (q := q) (r := g) i
  let c : SheafOfModules.free (R := V.left.left.ringCatSheaf) (q.generators i).I ≅
      SheafOfModules.freeFin g :=
    Limits.Sigma.whiskerEquiv
      (f := fun _ : (q.generators i).I ↦ SheafOfModules.unit V.left.left.ringCatSheaf)
      (g := fun _ : ULift.{u} (Fin g) ↦ SheafOfModules.unit V.left.left.ringCatSheaf)
      (b.trans Equiv.ulift.symm) (fun _ ↦ Iso.refl _)
  letI := smallEtaleLocalPresentation_isIso S G q g i V
  exact SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso
    (c.symm ≪≫ asIso (smallEtaleLocalPresentation S G q i V))

open CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
/-- A free trivialization on an open immersion gives the same trivialization
on the corresponding open of the base. All comparisons are the canonical
restriction and open-range comparisons. -/
theorem freeOnOpenRange_of_pullback_free {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules) (g : ℕ)
    (e : (Modules.pullback f).obj M ≅ SheafOfModules.freeFin g) :
    Nonempty (M.over f.opensRange ≅ SheafOfModules.freeFin g) := by
  let W := f.opensRange
  let D := Modules.restrictFunctor f.isoOpensRange.inv
  letI : PreservesColimitsOfSize.{u, u} D :=
    (Modules.restrictAdjunction f.isoOpensRange.inv).leftAdjoint_preservesColimits
  let c : (Modules.restrictFunctor W.ι).obj M ≅ SheafOfModules.freeFin g :=
    ((Modules.restrictFunctorCongr f.isoOpensRange_inv_comp).app M).symm ≪≫
      (Modules.restrictFunctorComp f.isoOpensRange.inv f).app M ≪≫
      D.mapIso ((Modules.restrictFunctorIsoPullback f).app M ≪≫ e) ≪≫
      (SheafOfModules.mapFreeIso D (ULift.{u} (Fin g))
        (Modules.restrictUnitIso f.isoOpensRange.inv).symm).symm
  let E := Modules.overEquiv W
  exact ⟨E.functor.preimageIso
    ((Modules.overFunctorEquiv W).app M ≪≫ c ≪≫
      SheafOfModules.mapFreeIso E.functor (ULift.{u} (Fin g))
        (W.sheafOfModulesEquivOverUnit Y.ringCatSheaf).symm)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Fixed rank glues along a jointly surjective family of open immersions.
The free neighborhood obtained upstairs is transported to its actual image
open downstairs, retaining `Fin g`. The empty scheme needs no member of the
cover. -/
theorem finiteLocallyFreeOfRank_of_openImmersionCover {Y : Scheme.{u}}
    {I : Type v} {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ Y)
    [∀ i, IsOpenImmersion (f i)] (M : Y.Modules) (g : ℕ)
    (hcover : ∀ y : Y, ∃ i x, f i x = y)
    (h : ∀ i, SheafOfModules.IsFiniteLocallyFreeOfRank g ((Modules.pullback (f i)).obj M)) :
    SheafOfModules.IsFiniteLocallyFreeOfRank g M := by
  apply (SheafOfModules.IsFiniteLocallyFreeOfRank.iff_exists_neighborhood g M).mpr
  intro y
  obtain ⟨i, x, rfl⟩ := hcover y
  let N := (Modules.pullback (f i)).obj M
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank g N := h i
  obtain ⟨V, hxV, ⟨e⟩⟩ :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.exists_neighborhood g N x
  let U : (X i).Opens := V
  let E := Modules.overEquiv U
  let c : (Modules.pullback (U.ι ≫ f i)).obj M ≅ SheafOfModules.freeFin g :=
    ((Modules.pullbackComp U.ι (f i)).app M).symm ≪≫
      ((Modules.restrictFunctorIsoPullback U.ι).app N).symm ≪≫
      ((Modules.overFunctorEquiv U).app N).symm ≪≫ E.functor.mapIso e ≪≫
      (SheafOfModules.mapFreeIso E.functor (ULift.{u} (Fin g))
        (U.sheafOfModulesEquivOverUnit (X i).ringCatSheaf).symm).symm
  refine ⟨(U.ι ≫ f i).opensRange, ?_,
    freeOnOpenRange_of_pullback_free (U.ι ≫ f i) M g c⟩
  exact ⟨⟨x, hxV⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A finite affine étale covering with specified rank-`g` free pullbacks
detects rank `g` on an affine base. The finite disjoint union is
`Spec (∏ i, Aᵢ)` via `sigmaSpec`; its map is faithfully flat. Tensoring with
this product is the product of the supplied free modules, so the same rank
descends by `affine_finiteLocallyFreeOfRank_iff_of_faithfullyFlat`.
This argument also works for an empty covering and rank zero. -/
theorem affine_finiteLocallyFreeOfRank_of_finite_etale_cover
    (R : CommRingCat.{u}) (F : (Spec R).Modules) [F.IsQuasicoherent]
    (g : ℕ) (𝒱 : Scheme.AffineCover.{u} (@Etale) (Spec R)) [Finite 𝒱.I₀]
    (h : ∀ i, Nonempty
      ((Modules.pullback (𝒱.f i)).obj F ≅ SheafOfModules.freeFin g)) :
    SheafOfModules.IsFiniteLocallyFreeOfRank g F := by
  classical
  letI := Fintype.ofFinite 𝒱.I₀
  letI (i : 𝒱.I₀) : Etale (𝒱.f i) := 𝒱.map_prop i
  let Aᵢ := 𝒱.X
  let φᵢ (i : 𝒱.I₀) : R ⟶ Aᵢ i := Spec.preimage (𝒱.f i)
  letI (i : 𝒱.I₀) : Algebra R (Aᵢ i) := (φᵢ i).hom.toAlgebra
  let A := CommRingCat.of (∀ i, Aᵢ i)
  letI : Algebra R A := Pi.algebra _ _
  let φ : R ⟶ A := CommRingCat.ofHom (algebraMap R A)
  have hfac : sigmaSpec Aᵢ ≫ Spec.map φ = Sigma.desc 𝒱.f := by
    apply Sigma.hom_ext
    intro i
    rw [ι_sigmaSpec_assoc, Sigma.ι_desc, ← Spec.map_comp]
    have he : φ ≫ CommRingCat.ofHom (Pi.evalRingHom (fun i ↦ Aᵢ i) i) = φᵢ i := by
      ext r
      rfl
    rw [he]
    exact Spec.map_preimage _
  haveI : Flat (Sigma.desc 𝒱.f) :=
    IsZariskiLocalAtSource.sigmaDesc (fun i ↦ inferInstance)
  haveI : Flat (Spec.map φ) := by
    apply (MorphismProperty.cancel_left_of_respectsIso @Flat (sigmaSpec Aᵢ) _).mp
    rw [hfac]
    infer_instance
  haveI : Surjective (Spec.map φ) := by
    refine ⟨fun x ↦ ?_⟩
    let i := 𝒱.idx x
    obtain ⟨y, hy⟩ := 𝒱.covers x
    refine ⟨sigmaSpec Aᵢ (Sigma.ι (fun i ↦ Spec (Aᵢ i)) i y), ?_⟩
    change (sigmaSpec Aᵢ ≫ Spec.map φ) (Sigma.ι (fun i ↦ Spec (Aᵢ i)) i y) = x
    rw [hfac]
    simpa only [← Scheme.Hom.comp_apply, Sigma.ι_desc] using hy
  have hff : φ.hom.FaithfullyFlat :=
    (flat_and_surjective_SpecMap_iff φ).mp ⟨inferInstance, inferInstance⟩
  letI : Module.FaithfullyFlat R A := hff
  let N := (moduleSpecΓFunctor (R := R)).obj F
  have hlocal (i : 𝒱.I₀) : Nonempty ((Aᵢ i ⊗[R] N) ≃ₗ[Aᵢ i] (Fin g → Aᵢ i)) := by
    obtain ⟨e⟩ := h i
    let K := (Modules.pullback (𝒱.f i)).obj F
    let d : tilde (ModuleCat.of (Aᵢ i) (Fin g → Aᵢ i)) ≅ SheafOfModules.freeFin g :=
      (tilde.functor (Aᵢ i)).mapIso
        (((Finsupp.linearEquivFunOnFinite (Aᵢ i) (Aᵢ i) (Fin g)).symm.trans
          (Finsupp.domLCongr Equiv.ulift.symm)).toModuleIso) ≪≫ tildeFinsupp _
    let c : (ModuleCat.extendScalars (φᵢ i).hom).obj N ≅
        (moduleSpecΓFunctor (R := Aᵢ i)).obj K :=
      tilde.ChangeOfRings.Pullback.sectionsIso (φᵢ i) F ≪≫
        (moduleSpecΓFunctor (R := Aᵢ i)).mapIso
          ((Modules.pullbackCongr (Spec.map_preimage (𝒱.f i))).app F)
    let b := ((tilde.fullyFaithfulFunctor (R := Aᵢ i)).preimageIso
      ((tilde.functor (Aᵢ i)).mapIso c ≪≫ asIso K.fromTildeΓ ≪≫ e ≪≫ d.symm)).toLinearEquiv
    let T := (ModuleCat.restrictScalars (φᵢ i).hom).obj (ModuleCat.of (Aᵢ i) (Aᵢ i))
    let j : T ≃ₗ[R] Aᵢ i :=
      { toFun := id
        invFun := id
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := by
          intro r a
          exact (Algebra.smul_def (R := R) (A := Aᵢ i) r a).symm }
    let t : (ModuleCat.extendScalars (φᵢ i).hom).obj N ≃ₗ[Aᵢ i] (Aᵢ i ⊗[R] N) :=
      { (TensorProduct.congr j (LinearEquiv.refl R N)).toAddEquiv with
        map_smul' := by
          intro a x
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul b m => rfl
          | add x y hx hy =>
              change (TensorProduct.congr j (LinearEquiv.refl R N)) (a • (x + y)) =
                a • (TensorProduct.congr j (LinearEquiv.refl R N)) (x + y)
              simp only [smul_add, map_add]
              exact congrArg₂ (· + ·) hx hy }
    exact ⟨t.symm.trans b⟩
  let b (i : 𝒱.I₀) := (hlocal i).some
  let t := TensorProduct.piLeft R N (fun i ↦ Aᵢ i)
  have ht (a : A) (x : A ⊗[R] N) (i : 𝒱.I₀) : t (a • x) i = a i • t x i := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c m => rfl
    | add x y hx hy => simp only [smul_add, map_add, Pi.add_apply, hx, hy]
  let bA : (A ⊗[R] N) ≃ₗ[A] (Fin g → A) :=
    { toFun := fun x a i ↦ b i (t x i) a
      invFun := fun x ↦ t.symm (fun i ↦ (b i).symm (fun a ↦ x a i))
      left_inv := by
        intro x
        apply t.injective
        simp
      right_inv := by
        intro x
        funext a i
        simp
      map_add' := by
        intro x y
        funext a i
        simp
      map_smul' := by
        intro a x
        funext k i
        change b i (t (a • x) i) k = a i • b i (t x i) k
        rw [ht, map_smul]
        rfl }
  let d : tilde (ModuleCat.of A (Fin g → A)) ≅ SheafOfModules.freeFin g :=
    (tilde.functor A).mapIso
      (((Finsupp.linearEquivFunOnFinite A A (Fin g)).symm.trans
        (Finsupp.domLCongr Equiv.ulift.symm)).toModuleIso) ≪≫ tildeFinsupp _
  have hstandard : Module.FiniteLocallyFreeOfRank A (Fin g → A) g :=
    (Modules.tilde_isFiniteLocallyFreeOfRank_iff_module_finiteLocallyFreeOfRank _ g).mp
      (SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso d.symm)
  have hN : Module.FiniteLocallyFreeOfRank R N g :=
    (affine_finiteLocallyFreeOfRank_iff_of_faithfullyFlat N g).mp
      (Module.FiniteLocallyFreeOfRank.of_linearEquiv A (A ⊗[R] N) bA hstandard)
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank g (tilde N) :=
    (Modules.tilde_isFiniteLocallyFreeOfRank_iff_module_finiteLocallyFreeOfRank N g).mpr hN
  let hFiso : IsIso (Modules.fromTildeΓ (R := R) F) :=
    Modules.isIso_fromTildeΓ_of_isQuasicoherent F
  let e : tilde N ≅ F := @asIso _ _ _ _ (Modules.fromTildeΓ (R := R) F) hFiso
  exact SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso e

set_option backward.isDefEq.respectTransparency false in
/-- Pull the actual covering sieve of the supplied small-étale datum to an
affine chart, then refine it to a finite affine étale covering. Quasi-compactness
and all choices are used only in this proposition. The local presentations are
the ones supplied by `q`, with the same rank `g`. -/
theorem affineChart_finiteLocallyFreeOfRank_of_small_data
    (S : Scheme.{u}) (G : Scheme.QCoh S)
    (q : ((StandardSmall.functor .etale S).obj G).obj.LocalGeneratorsData)
    (g : ℕ) [q.IsFreeOfRank g] (R : CommRingCat.{u})
    (b : Spec R ⟶ S) [Etale b] :
    SheafOfModules.IsFiniteLocallyFreeOfRank g ((Modules.pullback b).obj G.obj) := by
  classical
  let B : S.Etale := MorphismProperty.Over.mk ⊤ b inferInstance
  obtain ⟨𝒰, h𝒰, p, hle⟩ :=
    (Scheme.mem_smallGrothendieckTopology B (Sieve.ofObjects q.X B)).mp (q.coversTop B)
  letI := h𝒰
  letI : QuasiCompactCover 𝒰.toPreZeroHypercover :=
    QuasiCompactCover.of_isOpenMap (fun i ↦ (𝒰.f i).isOpenMap)
  letI : CompactSpace B.left := by
    change CompactSpace (Spec R)
    infer_instance
  obtain ⟨𝒱, r, hfinite, hr⟩ :
      ∃ (𝒱 : Scheme.AffineCover.{u} (@Etale) (Spec R)) (r : 𝒱.cover ⟶ 𝒰),
        Finite 𝒱.I₀ ∧ ∀ j, IsOpenImmersion (r.h₀ j) :=
    QuasiCompactCover.exists_hom 𝒰
  letI := hfinite
  letI (j : 𝒱.I₀) : Etale (𝒱.f j) := 𝒱.map_prop j
  let F := (Modules.pullback b).obj G.obj
  apply affine_finiteLocallyFreeOfRank_of_finite_etale_cover R F g 𝒱
  intro j
  obtain ⟨i, ⟨a⟩⟩ := hle _ _ (Presieve.ofArrows.mk (r.s₀ j))
  let Z : S.Etale := MorphismProperty.Over.mk ⊤ (𝒱.f j ≫ b) inferInstance
  let z : Z ⟶ (𝒰.X (r.s₀ j)).asOverProp S (p (r.s₀ j)) :=
    MorphismProperty.Over.homMk (r.h₀ j) (by
      change r.h₀ j ≫ (𝒰.X (r.s₀ j) ↘ S) = 𝒱.f j ≫ b
      rw [← comp_over (𝒰.f (r.s₀ j)) S, ← Category.assoc, r.w₀]
      rfl)
  let V : Over (q.X i) := Over.mk (z ≫ a)
  letI : IsAffine V.left.left := by
    change IsAffine (Spec (𝒱.X j))
    infer_instance
  obtain ⟨c⟩ := SheafOfModules.LocalGeneratorsData.IsFreeOfRank.equivFin
    (q := q) (r := g) i
  let d : SheafOfModules.free (R := (Spec (𝒱.X j)).ringCatSheaf) (q.generators i).I ≅
      SheafOfModules.freeFin g :=
    Limits.Sigma.whiskerEquiv
      (f := fun _ : (q.generators i).I ↦ SheafOfModules.unit (Spec (𝒱.X j)).ringCatSheaf)
      (g := fun _ : ULift.{u} (Fin g) ↦ SheafOfModules.unit (Spec (𝒱.X j)).ringCatSheaf)
      (c.trans Equiv.ulift.symm) (fun _ ↦ Iso.refl _)
  letI := smallEtaleLocalPresentation_isIso S G q g i V
  exact ⟨(Modules.pullbackComp (𝒱.f j) b).app G.obj ≪≫
    (asIso (smallEtaleLocalPresentation S G q i V)).symm ≪≫ d⟩

/-- The actual small-étale local-free datum descends on every affine open of
the base. The affine fixed-rank results then glue along the Zariski cover. -/
theorem finiteLocallyFreeOfRank_of_small
    (S : Scheme.{u}) (G : Scheme.QCoh S) (g : ℕ)
    (h : SheafOfModules.IsFiniteLocallyFreeOfRank g
      ((StandardSmall.functor .etale S).obj G).obj) :
    SheafOfModules.IsFiniteLocallyFreeOfRank g G.obj := by
  obtain ⟨q, hq⟩ := h.exists_rank_data
  letI := hq
  apply finiteLocallyFreeOfRank_of_openImmersionCover S.affineCover.f G.obj g
    S.affineCover.exists_eq
  intro i
  letI : IsOpenImmersion (S.affineCover.f i) := S.affineCover.map_prop i
  have hb : Etale (S.affineCover.f i) :=
    HasRingHomProperty.of_isOpenImmersion RingHom.Etale.containsIdentities
  exact @affineChart_finiteLocallyFreeOfRank_of_small_data S G q g hq
    (S.affineOpenCover.X i) (S.affineCover.f i) hb

/-- Fixed-rank finite local freeness is equivalent before and after passage to
the canonical small étale associated module. -/
theorem finiteLocallyFreeOfRank_small_iff
    (S : Scheme.{u}) (G : Scheme.QCoh S) (g : ℕ) :
    SheafOfModules.IsFiniteLocallyFreeOfRank g G.obj ↔
      SheafOfModules.IsFiniteLocallyFreeOfRank g
        ((StandardSmall.functor .etale S).obj G).obj := by
  constructor
  · exact finiteLocallyFreeOfRank_small_of S G g
  · exact finiteLocallyFreeOfRank_of_small S G g

end AlgebraicGeometry.Scheme.AssociatedModule
