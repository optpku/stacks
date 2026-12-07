module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.Cech.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.Separated
import all ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.OpenImmersion

/-!
# Separated Čech cokernels and lower shriek

The cokernel of the signed separated Čech map is functorial in the sheaf and
compares canonically with the locally quasi-finite lower shriek.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open Opposite
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

section SeparatedComparison

variable {X' X Y : Scheme.{u}} (j : X' ⟶ X) (f : X ⟶ Y)
variable [IsOpenImmersion j] [LocallyQuasiFinite f] [LocallyOfFiniteType f] [IsSeparated f]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
local instance : HasWeakSheafify Y.smallEtaleTopology AddCommGrpCat.{u} := HasSheafify.isRightAdjoint
set_option backward.isDefEq.respectTransparency false in
/-- The separated comparison intertwines open-immersion covariance. -/
theorem lowerShriekCechSeparatedComparison_openImmersion :
    whiskerLeft (etaleRestrictionSheaf j AddCommGrpCat.{u})
        (lowerShriekIso_separated (j ≫ f)).hom ≫ etaleLowerShriekOpenImmersion j f =
      lowerShriekOpenImmersion j f ≫ (lowerShriekIso_separated f).hom := by
  apply NatTrans.ext
  funext F
  have h := congrArg (fun α => α.app F)
    (lowerShriekPresheafOpenImmersion_separated j f).w
  change (lowerShriekPresheafOpenImmersion j f).app F ≫
      (lowerShriekPresheafComparison f).app F =
    (lowerShriekPresheafComparison (j ≫ f)).app
        ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) ≫
      (sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
        ((etaleLowerShriekOpenImmersion j f).app F) at h
  have hs := congrArg (fun α =>
    (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map α) h
  simp only [Functor.map_comp] at hs
  have hn := (sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}).counit.naturality
    ((etaleLowerShriekOpenImmersion j f).app F)
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj] at hn
  have q :
      (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
          ((lowerShriekPresheafComparison (j ≫ f)).app
            ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F)) ≫
        (sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}).counit.app _ ≫
          (etaleLowerShriekOpenImmersion j f).app F =
      (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
          ((lowerShriekPresheafOpenImmersion j f).app F) ≫
        (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
          ((lowerShriekPresheafComparison f).app F) ≫
            (sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}).counit.app _ := by
    erw [← hn, ← Category.assoc, ← hs, Category.assoc]
  dsimp only [lowerShriekIso_separated, Iso.trans_hom, NatTrans.comp_app,
    isoWhiskerRight_hom, isoWhiskerLeft_hom, whiskerRight_app, whiskerLeft_app,
    asIso_hom, Functor.associator, Functor.rightUnitor]
  iterate 8
    try first
      | erw [Category.id_comp]
      | erw [Category.comp_id]
      | erw [Category.assoc]
  all_goals exact q

set_option backward.isDefEq.respectTransparency false in
/-- The inverse separated comparison intertwines open-immersion covariance. -/
@[reassoc]
theorem lowerShriekCechSeparatedComparison_openImmersion_inv_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleLowerShriekOpenImmersion j f).app F ≫ (lowerShriekIso_separated f).inv.app F =
      (lowerShriekIso_separated (j ≫ f)).inv.app
          ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) ≫
        (lowerShriekOpenImmersion j f).app F := by
  have h := congrArg (fun α => α.app F)
    (lowerShriekCechSeparatedComparison_openImmersion j f)
  simp only [NatTrans.comp_app, whiskerLeft_app] at h
  apply (cancel_mono ((lowerShriekIso_separated f).hom.app F)).1
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  erw [← h, Iso.inv_hom_id_app_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse separated comparison is unchanged by equality of morphisms. -/
@[reassoc]
theorem lowerShriekCechSeparatedComparison_congr_inv_app
    {S T : Scheme.{u}} {g h : S ⟶ T}
    [IsSeparated g] [LocallyQuasiFinite g] [LocallyOfFiniteType g]
    [IsSeparated h] [LocallyQuasiFinite h] [LocallyOfFiniteType h]
    [HasSheafify T.smallEtaleTopology AddCommGrpCat.{u}]
    (e : g = h) (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleLowerShriekCongr e).hom.app F ≫ (lowerShriekIso_separated h).inv.app F =
      (lowerShriekIso_separated g).inv.app F ≫ (lowerShriekCongr e).hom.app F := by
  subst h
  simp [etaleLowerShriekCongr, lowerShriekCongr]

end SeparatedComparison

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [LocallyQuasiFinite f] [LocallyOfFiniteType f]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasCoproducts.{u} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
variable {ι : Type u} (𝒰 : ι → X.Opens)
variable [∀ i, IsSeparated ((𝒰 i).ι ≫ f)]

-- Reuse the coproducts used to construct the separated Čech terms.
attribute [local instance] lowerShriekCechHasColimit

-- Use the supplied sheafification rather than searching for a new left adjoint.
local instance : HasWeakSheafify Y.smallEtaleTopology AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

-- Obtain each cokernel directly from the abelian category of sheaves.
local instance {A B : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} (g : A ⟶ B) :
    HasCokernel g :=
  letI : HasCokernels (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :=
    Abelian.has_cokernels
  HasCokernels.has_colimit g

/-- Sheafification identifies a separated Čech summand with the corresponding
locally quasi-finite lower-shriek summand. -/
def etaleLowerShriekCechSummandIso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ)
    (σ : Fin (n + 1) → ι) :
    etaleLowerShriekCechSummand f 𝒰 F n σ ≅
      lowerShriekCechSummand f 𝒰 F n σ :=
  (asIso
      ((sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}).counit.app
        (etaleLowerShriekCechSummand f 𝒰 F n σ))).symm ≪≫
    (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).mapIso
      ((lowerShriekPresheafIso
          ((lowerShriekCechIntersection 𝒰 σ).ι ≫ f)).app
        ((etaleRestrictionSheaf (lowerShriekCechIntersection 𝒰 σ).ι
            AddCommGrpCat.{u}).obj F)).symm

/-- The coproduct of the separated-to-canonical summand identifications. -/
def etaleLowerShriekCechTermIso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    etaleLowerShriekCechTerm f 𝒰 F n ≅ lowerShriekCechTerm f 𝒰 F n :=
  Sigma.mapIso (etaleLowerShriekCechSummandIso f 𝒰 F n)

set_option backward.isDefEq.respectTransparency false in
/-- The separated-to-canonical identification of a summand is natural. -/
@[reassoc]
theorem etaleLowerShriekCechSummandIso_naturality
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    (n : ℕ) (σ : Fin (n + 1) → ι) :
    etaleLowerShriekCechSummandMap f 𝒰 φ n σ ≫
        (etaleLowerShriekCechSummandIso f 𝒰 G n σ).hom =
      (etaleLowerShriekCechSummandIso f 𝒰 F n σ).hom ≫
        lowerShriekCechSummandMap f 𝒰 φ n σ := by
  have hc :=
    (asIso (sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}).counit).inv.naturality
      ((etaleLowerShriek ((lowerShriekCechIntersection 𝒰 σ).ι ≫ f)).map
        ((etaleRestrictionSheaf (lowerShriekCechIntersection 𝒰 σ).ι
          AddCommGrpCat.{u}).map φ))
  simp only [Functor.comp_map, Functor.id_map] at hc
  simp only [asIso_inv, NatIso.isIso_inv_app] at hc
  have hp :=
    (lowerShriekPresheafIso ((lowerShriekCechIntersection 𝒰 σ).ι ≫ f)).inv.naturality
      ((etaleRestrictionSheaf (lowerShriekCechIntersection 𝒰 σ).ι AddCommGrpCat.{u}).map φ)
  have hp' := congrArg (fun α =>
    (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map α) hp
  simp only [Functor.map_comp] at hp'
  dsimp only [etaleLowerShriekCechSummandMap, lowerShriekCechSummandMap,
    etaleLowerShriekCechSummandIso, etaleLowerShriekCechSummand,
    lowerShriekCechSummand, lowerShriek, Functor.comp_obj,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  try erw [Category.assoc]
  erw [reassoc_of% hc, hp']
  rfl


set_option backward.isDefEq.respectTransparency false in
/-- The separated-to-canonical identification of a term is natural. -/
@[reassoc]
theorem etaleLowerShriekCechTermIso_naturality
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) (n : ℕ) :
    etaleLowerShriekCechTermMap f 𝒰 φ n ≫ (etaleLowerShriekCechTermIso f 𝒰 G n).hom =
      (etaleLowerShriekCechTermIso f 𝒰 F n).hom ≫ lowerShriekCechTermMap f 𝒰 φ n := by
  dsimp only [etaleLowerShriekCechTerm, lowerShriekCechTerm]
  apply Sigma.hom_ext
  intro σ
  simp only [etaleLowerShriekCechTermMap, lowerShriekCechTermMap,
    etaleLowerShriekCechTermIso, Sigma.ι_map_assoc, Sigma.ι_map,
    Sigma.ι_mapIso_hom_assoc, Sigma.ι_mapIso_hom, Category.assoc,
    etaleLowerShriekCechSummandIso_naturality_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The summand identification is the inverse of the separated comparison. -/
theorem etaleLowerShriekCechSummandIso_hom_eq_separated
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ)
    (σ : Fin (n + 1) → ι) :
    (etaleLowerShriekCechSummandIso f 𝒰 F n σ).hom =
      (lowerShriekIso_separated ((lowerShriekCechIntersection 𝒰 σ).ι ≫ f)).inv.app
        ((etaleRestrictionSheaf (lowerShriekCechIntersection 𝒰 σ).ι AddCommGrpCat.{u}).obj F) := by
  simp [etaleLowerShriekCechSummandIso, etaleLowerShriekCechSummand,
    lowerShriekCechSummand, lowerShriekIso_separated, lowerShriek, Functor.comp_obj]

-- Use the kernel budget measured for the separated face's transported types.
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The summand identifications transport separated faces to canonical faces. -/
@[reassoc]
theorem etaleLowerShriekCechFace_comp_summandIso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (σ : Fin (n + 2) → ι) (a : Fin (n + 2)) :
    etaleLowerShriekCechFace f 𝒰 F σ a ≫
        (etaleLowerShriekCechSummandIso f 𝒰 F n (σ ∘ a.succAboveEmb)).hom =
      (etaleLowerShriekCechSummandIso f 𝒰 F (n + 1) σ).hom ≫
        lowerShriekCechFace f 𝒰 F σ a := by
  simp only [etaleLowerShriekCechFace, lowerShriekCechFace,
    etaleLowerShriekCechSummandIso_hom_eq_separated, Category.assoc]
  rw [lowerShriekCechSeparatedComparison_openImmersion_inv_app,
    lowerShriekCechSeparatedComparison_congr_inv_app_assoc]
  exact (lowerShriekIso_separated
    ((lowerShriekCechIntersection 𝒰 σ).ι ≫ f)).inv.naturality_assoc
      (lowerShriekCechRestrictionIso 𝒰 F σ a).hom _

set_option backward.isDefEq.respectTransparency false in
/-- The term identifications transport the separated penultimate map. -/
@[reassoc]
theorem etaleLowerShriekCechPenultimate_comp_termIso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    etaleLowerShriekCechPenultimate f 𝒰 F ≫ (etaleLowerShriekCechTermIso f 𝒰 F 0).hom =
      (etaleLowerShriekCechTermIso f 𝒰 F 1).hom ≫ lowerShriekCechDifferential f 𝒰 F 0 := by
  dsimp only [etaleLowerShriekCechTerm, lowerShriekCechTerm]
  apply Sigma.hom_ext
  intro σ
  simp only [etaleLowerShriekCechPenultimate, lowerShriekCechDifferential,
    etaleLowerShriekCechTermIso, etaleLowerShriekCechTerm_ι, lowerShriekCechTerm_ι,
    Sigma.ι_desc_assoc, Sigma.ι_desc, Sigma.ι_mapIso_hom_assoc, Sigma.ι_mapIso_hom,
    Category.assoc, Preadditive.sum_comp, Preadditive.comp_sum,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    etaleLowerShriekCechFace_comp_summandIso_assoc]

/-- The alternative compact-support direct image, as the cokernel of the
separated Čech penultimate map. -/
def lowerShriekCechCokernel
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} :=
  cokernel (etaleLowerShriekCechPenultimate f 𝒰 F)

/-- The cokernel projection from the degree-zero separated Čech term. -/
abbrev lowerShriekCechCokernel_π
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    etaleLowerShriekCechTerm f 𝒰 F 0 ⟶ lowerShriekCechCokernel f 𝒰 F :=
  cokernel.π (etaleLowerShriekCechPenultimate f 𝒰 F)

/-- The cokernel universal property of the alternative construction. -/
abbrev lowerShriekCechCokernel_desc
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    (k : etaleLowerShriekCechTerm f 𝒰 F 0 ⟶ G)
    (h : etaleLowerShriekCechPenultimate f 𝒰 F ≫ k = 0) :
    lowerShriekCechCokernel f 𝒰 F ⟶ G :=
  cokernel.desc (etaleLowerShriekCechPenultimate f 𝒰 F) k h

/-- The cokernel projection is the canonical map out of the degree-zero term. -/
theorem lowerShriekCechCokernel_π_eq
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    lowerShriekCechCokernel_π f 𝒰 F =
      cokernel.π (etaleLowerShriekCechPenultimate f 𝒰 F) :=
  rfl

/-- A morphism of abelian étale sheaves acts on the alternative cokernel by
`cokernel.map`. -/
def lowerShriekCechCokernelMap
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) :
    lowerShriekCechCokernel f 𝒰 F ⟶ lowerShriekCechCokernel f 𝒰 G :=
  cokernel.map (etaleLowerShriekCechPenultimate f 𝒰 F)
    (etaleLowerShriekCechPenultimate f 𝒰 G)
    (etaleLowerShriekCechTermMap f 𝒰 φ 1) (etaleLowerShriekCechTermMap f 𝒰 φ 0)
    (etaleLowerShriekCechPenultimate_naturality f 𝒰 φ)

set_option backward.isDefEq.respectTransparency false in
/-- The map on separated Čech cokernels preserves identity morphisms. -/
theorem lowerShriekCechCokernelMap_id
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    lowerShriekCechCokernelMap f 𝒰 (𝟙 F) = 𝟙 (lowerShriekCechCokernel f 𝒰 F) := by
  dsimp only [lowerShriekCechCokernelMap, lowerShriekCechCokernel]
  apply Cofork.IsColimit.hom_ext (cokernelIsCokernel (etaleLowerShriekCechPenultimate f 𝒰 F))
  simp [lowerShriekCechCokernel_π, lowerShriekCechCokernelMap,
    etaleLowerShriekCechTermMap_id]

set_option backward.isDefEq.respectTransparency false in
/-- The map on separated Čech cokernels preserves composition. -/
theorem lowerShriekCechCokernelMap_comp
    {F G H : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) (ψ : G ⟶ H) :
    lowerShriekCechCokernelMap f 𝒰 (φ ≫ ψ) =
      lowerShriekCechCokernelMap f 𝒰 φ ≫ lowerShriekCechCokernelMap f 𝒰 ψ := by
  dsimp only [lowerShriekCechCokernelMap, lowerShriekCechCokernel]
  apply Cofork.IsColimit.hom_ext (cokernelIsCokernel (etaleLowerShriekCechPenultimate f 𝒰 F))
  simp [lowerShriekCechCokernel_π, lowerShriekCechCokernelMap,
    etaleLowerShriekCechTermMap_comp, Category.assoc]

/-- The functor sending an abelian étale sheaf to the cokernel of the separated
Čech penultimate map. -/
def lowerShriekCechCokernelFunctor :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} where
  obj := lowerShriekCechCokernel f 𝒰
  map := lowerShriekCechCokernelMap f 𝒰
  map_id := lowerShriekCechCokernelMap_id f 𝒰
  map_comp := lowerShriekCechCokernelMap_comp f 𝒰

/-- Evaluating the alternative functor recovers the objectwise cokernel. -/
theorem lowerShriekCechCokernelFunctor_obj
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (lowerShriekCechCokernelFunctor f 𝒰).obj F =
      lowerShriekCechCokernel f 𝒰 F :=
  rfl

/-- The alternative functor acts on morphisms by `lowerShriekCechCokernelMap`. -/
theorem lowerShriekCechCokernelFunctor_map
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) :
    (lowerShriekCechCokernelFunctor f 𝒰).map φ =
      lowerShriekCechCokernelMap f 𝒰 φ :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The transported augmentation annihilates the separated penultimate map. -/
theorem etaleLowerShriekCechPenultimate_comp_augmentation
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    etaleLowerShriekCechPenultimate f 𝒰 F ≫
        (etaleLowerShriekCechTermIso f 𝒰 F 0).hom ≫
          lowerShriekCechAugmentation f 𝒰 F = 0 := by
  rw [etaleLowerShriekCechPenultimate_comp_termIso_assoc]
  have h := lowerShriekCechAugmentation_comp f 𝒰 F
  rw [lowerShriekCechComplex_d] at h
  erw [h, comp_zero]

/-- Comparison from the alternative cokernel to the canonical `f_! F`, induced
by the Čech augmentation after identifying the separated and canonical terms. -/
def lowerShriekCechCokernelComparison
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    lowerShriekCechCokernel f 𝒰 F ⟶ (lowerShriek f).obj F :=
  cokernel.desc (etaleLowerShriekCechPenultimate f 𝒰 F)
    ((etaleLowerShriekCechTermIso f 𝒰 F 0).hom ≫
      lowerShriekCechAugmentation f 𝒰 F)
    (etaleLowerShriekCechPenultimate_comp_augmentation f 𝒰 F)

/-- On an open covering, the comparison morphism is an isomorphism. -/
theorem lowerShriekCechCokernelComparison_isIso (h𝒰 : IsOpenCover 𝒰)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso (lowerShriekCechCokernelComparison f 𝒰 F) :=
  sorry

/-- For an open cover certified by `Fact`, the augmentation-induced cokernel
comparison is canonically invertible. -/
instance lowerShriekCechCokernelComparison_isIso_of_fact [Fact (IsOpenCover 𝒰)]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso (lowerShriekCechCokernelComparison f 𝒰 F) :=
  lowerShriekCechCokernelComparison_isIso f 𝒰 Fact.out F

set_option backward.isDefEq.respectTransparency false in
/-- The augmentation-induced cokernel comparison is natural in the sheaf. -/
theorem lowerShriekCechCokernelComparison_naturality
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) :
    lowerShriekCechCokernelMap f 𝒰 φ ≫ lowerShriekCechCokernelComparison f 𝒰 G =
      lowerShriekCechCokernelComparison f 𝒰 F ≫ (lowerShriek f).map φ := by
  dsimp only [lowerShriekCechCokernelMap, lowerShriekCechCokernelComparison,
    lowerShriekCechCokernel]
  apply Cofork.IsColimit.hom_ext (cokernelIsCokernel (etaleLowerShriekCechPenultimate f 𝒰 F))
  simp only [Cofork.π_ofπ, CokernelCofork.π_ofπ,
    lowerShriekCechCokernel_π, lowerShriekCechCokernelMap,
    lowerShriekCechCokernelComparison, cokernel.π_desc_assoc, cokernel.π_desc,
    Category.assoc, etaleLowerShriekCechTermIso_naturality_assoc,
    lowerShriekCechAugmentation_naturality]

/-- On an open covering, the separated Čech cokernel functor is canonically
isomorphic to `lowerShriek` through its augmentation-induced comparison. -/
def lowerShriekCechCokernelIso (h𝒰 : IsOpenCover 𝒰) :
    lowerShriekCechCokernelFunctor f 𝒰 ≅ lowerShriek f :=
  NatIso.ofComponents
    (fun F ↦ @asIso _ _ _ _ (lowerShriekCechCokernelComparison f 𝒰 F)
      (lowerShriekCechCokernelComparison_isIso f 𝒰 h𝒰 F))
    (fun φ ↦ lowerShriekCechCokernelComparison_naturality f 𝒰 φ)

end AlgebraicGeometry.Scheme.Etale

end
