module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Colimit
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Flat.Exact
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-flat complexes in short exact sequences on a ringed site

For a short exact sequence of cochain complexes, termwise flatness of the cokernel makes
K-flatness a two-out-of-three property.  The termwise-flat hypothesis uses the generic
`HomologicalComplex.IsTermwiseFlat` owner explicitly; it is not a typeclass.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace CochainComplex

section

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A]
variable [MonoidalCategory A] [MonoidalPreadditive A]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Apply the canonical totalized tensor to the two maps in a short complex.  The objects
and maps are supplied by Mathlib's tensor construction; only the zero-composite law is proved
here. No inverse of a quasi-isomorphism is used. -/
def tensorShortComplex
    (M : CochainComplex (A) ℤ)
    (S : ShortComplex (CochainComplex (A) ℤ))
    [HomologicalComplex.HasTensor M S.X₁]
    [HomologicalComplex.HasTensor M S.X₂]
    [HomologicalComplex.HasTensor M S.X₃] :
    ShortComplex (CochainComplex (A) ℤ) where
  X₁ := HomologicalComplex.tensorObj M S.X₁
  X₂ := HomologicalComplex.tensorObj M S.X₂
  X₃ := HomologicalComplex.tensorObj M S.X₃
  f := HomologicalComplex.tensorHom (𝟙 M) S.f
  g := HomologicalComplex.tensorHom (𝟙 M) S.g
  zero := by
    ext n : 1
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j h
    simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f,
      HomologicalComplex.tensorHom,
      HomologicalComplex.ι_mapBifunctorMap_assoc,
      HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.id_f,
      curriedTensor_obj_obj, curriedTensor_map_app, curriedTensor_obj_map, id_whiskerRight,
      Category.id_comp, Category.assoc, comp_zero]
    rw [← Category.assoc, ← whiskerLeft_comp, ← HomologicalComplex.comp_f,
      S.zero, HomologicalComplex.zero_f, MonoidalPreadditive.whiskerLeft_zero, zero_comp]

end

end CochainComplex

namespace SheafOfModules.RingedSite.CochainComplex.IsKFlat

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable [MonoidalPreadditive (ringedSiteModuleCategory J 𝒪)]
variable {S : ShortComplex (CochainComplex (ringedSiteModuleCategory J 𝒪) ℤ)}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The totalized tensor sequence is short exact when its cokernel has flat terms.
This is the tensor-exactness step in the proof of Stacks tag 0G7B. -/
theorem tensorShortComplex_shortExact
    (M : CochainComplex (ringedSiteModuleCategory J 𝒪) ℤ)
    [HomologicalComplex.HasTensor M S.X₁]
    [HomologicalComplex.HasTensor M S.X₂]
    [HomologicalComplex.HasTensor M S.X₃]
    (hS : S.ShortExact) (hFlat₃ : HomologicalComplex.IsTermwiseFlat S.X₃) :
    (_root_.CochainComplex.tensorShortComplex M S).ShortExact := by
  haveI := hS.mono_f
  haveI := hS.epi_g
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let A := ringedSiteModuleCategory J 𝒪
  letI : AB5OfSize.{0, 0} AddCommGrpCat.{max u v} :=
    AB5OfSize_of_univLE.{0, 0, max u v, max u v} _
  letI : AB4OfSize.{0} AddCommGrpCat.{max u v} := AB4.of_AB5 _
  let P := PresheafOfModules.toPresheaf (ringSheaf J 𝒪).obj
  letI : P.ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_reflectsMonomorphisms_of_reflectsEpimorphisms P
  letI : ReflectsFiniteLimits P := reflectsFiniteLimits_of_reflectsIsomorphisms P
  letI : HasExactColimitsOfShape (Discrete ℤ)
      (PresheafOfModules.{max u v} (ringSheaf J 𝒪).obj) :=
    HasExactColimitsOfShape.domain_of_functor (Discrete ℤ) P
  letI : HasExactColimitsOfShape (Discrete ℤ) A :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J 𝒪).obj)).hasExactColimitsOfShape
      (Discrete ℤ)
  let D : Discrete ℤ ⥤ ShortComplex A := Discrete.functor (fun q ↦
    (S.map (HomologicalComplex.eval A (ComplexShape.up ℤ) q)).map
      (tensorLeft (M.X (n - q))))
  have hD (q : Discrete ℤ) : (D.obj q).ShortExact := by
    letI : CategoryTheory.MonoidalCategory.IsFlat
        (S.map (HomologicalComplex.eval A (ComplexShape.up ℤ) q.as)).X₃ := hFlat₃ q.as
    exact shortExact_map_tensorLeft_of_flat_quotient _
      (hS.map (HomologicalComplex.eval A (ComplexShape.up ℤ) q.as)) _
  let B (K : CochainComplex A ℤ) :=
    Discrete.functor (fun q : ℤ ↦
      MonoidalCategoryStruct.tensorObj (M.X (n - q)) (K.X q))
  let U : ShortComplex (Discrete ℤ ⥤ A) := ShortComplex.mk
    (show B S.X₁ ⟶ B S.X₂ from Discrete.natTrans (fun q ↦
      M.X (n - q.as) ◁ S.f.f q.as))
    (show B S.X₂ ⟶ B S.X₃ from Discrete.natTrans (fun q ↦
      M.X (n - q.as) ◁ S.g.f q.as)) (by
        apply NatTrans.ext
        funext q
        change (M.X (n - q.as) ◁ S.f.f q.as) ≫
          (M.X (n - q.as) ◁ S.g.f q.as) = 0
        rw [← whiskerLeft_comp, ← HomologicalComplex.comp_f, S.zero,
          HomologicalComplex.zero_f, MonoidalPreadditive.whiskerLeft_zero])
  haveI (q : Discrete ℤ) : Mono (U.f.app q) := (hD q).mono_f
  haveI (q : Discrete ℤ) : Epi (U.g.app q) := (hD q).epi_g
  haveI : Mono U.f := NatTrans.mono_of_mono_app _
  have hU : U.Exact := by
    rw [U.exact_iff_isZero_homology]
    apply Functor.isZero
    intro q
    have e := (ShortComplex.homologyFunctorIso
      ((CategoryTheory.evaluation (Discrete ℤ) A).obj q)).app U
    exact IsZero.of_iso
      ((ShortComplex.exact_iff_isZero_homology _).mp (hD q).exact) e.symm
  let c₁ : Cocone U.X₁ := _root_.CochainComplex.tensorCofan M S.X₁ n
  let c₂ : Cocone U.X₂ := _root_.CochainComplex.tensorCofan M S.X₂ n
  let c₃ : Cocone U.X₃ := _root_.CochainComplex.tensorCofan M S.X₃ n
  have hc₁ : IsColimit c₁ := _root_.CochainComplex.tensorCofanIsColimit M S.X₁ n
  have hc₂ : IsColimit c₂ := _root_.CochainComplex.tensorCofanIsColimit M S.X₂ n
  have hc₃ : IsColimit c₃ := _root_.CochainComplex.tensorCofanIsColimit M S.X₃ n
  let V := (_root_.CochainComplex.tensorShortComplex M S).map
    (HomologicalComplex.eval A (ComplexShape.up ℤ) n)
  have hf : ∀ q, c₁.ι.app q ≫ V.f = U.f.app q ≫ c₂.ι.app q := by
    intro q
    simp [c₁, c₂, V, U, _root_.CochainComplex.tensorCofan,
      _root_.CochainComplex.tensorShortComplex, HomologicalComplex.tensorHom]
  have hg : ∀ q, c₂.ι.app q ≫ V.g = U.g.app q ≫ c₃.ι.app q := by
    intro q
    simp [c₂, c₃, V, U, _root_.CochainComplex.tensorCofan,
      _root_.CochainComplex.tensorShortComplex, HomologicalComplex.tensorHom]
  exact
    { mono_f := Limits.colim.map_mono' U.f hc₁ hc₂ V.f hf
      epi_g := Limits.colim.map_epi' U.g c₂ hc₃ V.g hg
      exact := Limits.colim.exact_mapShortComplex hU hc₁ hc₂ hc₃ V.f V.g hf hg }

/-- Lemma 21.17.7 (1): if the first two complexes in a short exact sequence are K-flat and the
third is termwise flat, then the third complex is K-flat. -/
@[stacks 0G7B "(1)"]
theorem obj₃_of_shortExact
    (hS : S.ShortExact) (hFlat₃ : HomologicalComplex.IsTermwiseFlat S.X₃)
    (hK₁ : S.X₁.IsKFlat) (hK₂ : S.X₂.IsKFlat) :
    S.X₃.IsKFlat := by
  apply (_root_.CochainComplex.isKFlat_iff _).2
  intro M _ hM
  have h₁ := _root_.CochainComplex.acyclic_tensorObj_of_isKFlat hK₁ hM
  have h₂ := _root_.CochainComplex.acyclic_tensorObj_of_isKFlat hK₂ hM
  apply (tensorShortComplex_shortExact M hS hFlat₃).acyclic_X₃
  exact (quasiIso_iff _).2 (fun n ↦ (quasiIsoAt_iff_exactAt _ n (h₁ n)).2 (h₂ n))

/-- Lemma 21.17.7 (2): if the outer complexes in a short exact sequence are K-flat and the third
is termwise flat, then the middle complex is K-flat. -/
@[stacks 0G7B "(2)"]
theorem obj₂_of_shortExact
    (hS : S.ShortExact) (hFlat₃ : HomologicalComplex.IsTermwiseFlat S.X₃)
    (hK₁ : S.X₁.IsKFlat) (hK₃ : S.X₃.IsKFlat) :
    S.X₂.IsKFlat := by
  apply (_root_.CochainComplex.isKFlat_iff _).2
  intro M _ hM
  exact (tensorShortComplex_shortExact M hS hFlat₃).acyclic_X₂
    (_root_.CochainComplex.acyclic_tensorObj_of_isKFlat hK₁ hM)
    (_root_.CochainComplex.acyclic_tensorObj_of_isKFlat hK₃ hM)

/-- Lemma 21.17.7 (3): if the last two complexes in a short exact sequence are K-flat and the
third is termwise flat, then the first complex is K-flat. -/
@[stacks 0G7B "(3)"]
theorem obj₁_of_shortExact
    (hS : S.ShortExact) (hFlat₃ : HomologicalComplex.IsTermwiseFlat S.X₃)
    (hK₂ : S.X₂.IsKFlat) (hK₃ : S.X₃.IsKFlat) :
    S.X₁.IsKFlat := by
  apply (_root_.CochainComplex.isKFlat_iff _).2
  intro M _ hM
  have h₂ := _root_.CochainComplex.acyclic_tensorObj_of_isKFlat hK₂ hM
  have h₃ := _root_.CochainComplex.acyclic_tensorObj_of_isKFlat hK₃ hM
  apply (tensorShortComplex_shortExact M hS hFlat₃).acyclic_X₁
  exact (quasiIso_iff _).2 (fun n ↦ (quasiIsoAt_iff_exactAt _ n (h₂ n)).2 (h₃ n))

end

end SheafOfModules.RingedSite.CochainComplex.IsKFlat
