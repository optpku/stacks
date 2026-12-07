module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.Cech
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.OpenImmersion
import all ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CompactSupport.OpenImmersion

/-!
# Separated Čech terms of étale lower shriek

An open family with separated restrictions of a locally quasi-finite morphism
determines coproduct terms `f_{σ,!}(F|_σ)` using the separated construction
`etaleLowerShriek`, together with the penultimate Čech map on those terms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [LocallyQuasiFinite f] [LocallyOfFiniteType f]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasCoproducts.{u} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]
variable {ι : Type u} (𝒰 : ι → X.Opens)
variable [hSeparated : ∀ i, IsSeparated ((𝒰 i).ι ≫ f)]

-- Reuse the supplied coproducts directly when constructing separated Čech terms.
attribute [local instance] lowerShriekCechHasColimit

/-- Finite Čech intersections of a separated-restriction open family remain
separated over the target. -/
instance isSeparated_lowerShriekCechIntersection {n : ℕ}
    (σ : Fin (n + 1) → ι) :
    IsSeparated ((lowerShriekCechIntersection 𝒰 σ).ι ≫ f) := by
  let i : ι := σ 0
  have hle : lowerShriekCechIntersection 𝒰 σ ≤ 𝒰 i :=
    iInf_le (fun a : Fin (n + 1) => 𝒰 (σ a)) 0
  letI : IsSeparated (X.homOfLE hle) := inferInstance
  letI : IsSeparated ((X.homOfLE hle) ≫ (𝒰 i).ι) := inferInstance
  letI : IsSeparated ((X.homOfLE hle) ≫ (𝒰 i).ι ≫ f) := inferInstance
  convert (inferInstance : IsSeparated ((X.homOfLE hle) ≫ (𝒰 i).ι ≫ f)) using 1
  rw [← Category.assoc, X.homOfLE_ι]

/-- One multi-index compact-support direct image `f_{σ,!}(F|_σ)` formed with
the separated functor `etaleLowerShriek`. -/
def etaleLowerShriekCechSummand
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ)
    (σ : Fin (n + 1) → ι) :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} :=
  (etaleLowerShriek ((lowerShriekCechIntersection 𝒰 σ).ι ≫ f)).obj
    ((etaleRestrictionSheaf (lowerShriekCechIntersection 𝒰 σ).ι
        AddCommGrpCat.{u}).obj F)

/-- The coproduct of separated compact-support direct images over all tuples of
a fixed length. -/
def etaleLowerShriekCechTerm
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} :=
  ∐ etaleLowerShriekCechSummand f 𝒰 F n

/-- The coproduct inclusion of one multi-index separated summand. -/
abbrev etaleLowerShriekCechTerm_ι
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ)
    (σ : Fin (n + 1) → ι) :
    etaleLowerShriekCechSummand f 𝒰 F n σ ⟶ etaleLowerShriekCechTerm f 𝒰 F n :=
  Sigma.ι (etaleLowerShriekCechSummand f 𝒰 F n) σ

/-- The separated covariance map for the face that omits index `j`. -/
def etaleLowerShriekCechFace
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (σ : Fin (n + 2) → ι) (j : Fin (n + 2)) :
    etaleLowerShriekCechSummand f 𝒰 F (n + 1) σ ⟶
      etaleLowerShriekCechSummand f 𝒰 F n (σ ∘ j.succAboveEmb) :=
  (etaleLowerShriek ((lowerShriekCechIntersection 𝒰 σ).ι ≫ f)).map
      (lowerShriekCechRestrictionIso 𝒰 F σ j).hom ≫
    (etaleLowerShriekCongr
        (lowerShriekCechIntersection_ι_comp f 𝒰 σ j).symm).hom.app
      ((etaleRestrictionSheaf (lowerShriekCechInclusion 𝒰 σ j)
          AddCommGrpCat.{u}).obj
        ((etaleRestrictionSheaf
            (lowerShriekCechIntersection 𝒰 (σ ∘ j.succAboveEmb)).ι
            AddCommGrpCat.{u}).obj F)) ≫
    (etaleLowerShriekOpenImmersion (lowerShriekCechInclusion 𝒰 σ j)
        ((lowerShriekCechIntersection 𝒰 (σ ∘ j.succAboveEmb)).ι ≫ f)).app
      ((etaleRestrictionSheaf
          (lowerShriekCechIntersection 𝒰 (σ ∘ j.succAboveEmb)).ι
          AddCommGrpCat.{u}).obj F)

/-- The penultimate Čech map
`⊕_{i0,i1} f_{i0 i1,!}(F|_{X_{i0 i1}}) ⟶ ⊕_{i0} f_{i0,!}(F|_{X_{i0}})`
of separated compact-support direct images. -/
def etaleLowerShriekCechPenultimate
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    etaleLowerShriekCechTerm f 𝒰 F 1 ⟶ etaleLowerShriekCechTerm f 𝒰 F 0 :=
  Sigma.desc fun σ ↦
    ∑ j : Fin 2,
      (-1 : ℤ) ^ (j : ℕ) •
        (etaleLowerShriekCechFace f 𝒰 F σ j ≫
          etaleLowerShriekCechTerm_ι f 𝒰 F 0 (σ ∘ j.succAboveEmb))

/-- A morphism of abelian étale sheaves acts on one separated Čech summand. -/
def etaleLowerShriekCechSummandMap
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    (n : ℕ) (σ : Fin (n + 1) → ι) :
    etaleLowerShriekCechSummand f 𝒰 F n σ ⟶
      etaleLowerShriekCechSummand f 𝒰 G n σ :=
  (etaleLowerShriek ((lowerShriekCechIntersection 𝒰 σ).ι ≫ f)).map
    ((etaleRestrictionSheaf (lowerShriekCechIntersection 𝒰 σ).ι
        AddCommGrpCat.{u}).map φ)

/-- A morphism of abelian étale sheaves acts on a separated Čech coproduct
term. -/
def etaleLowerShriekCechTermMap
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    (n : ℕ) :
    etaleLowerShriekCechTerm f 𝒰 F n ⟶ etaleLowerShriekCechTerm f 𝒰 G n :=
  Limits.Sigma.map (etaleLowerShriekCechSummandMap f 𝒰 φ n)

omit [LocallyQuasiFinite f] [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}] in
/-- The map on separated Čech terms preserves identities. -/
theorem etaleLowerShriekCechTermMap_id
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    etaleLowerShriekCechTermMap f 𝒰 (𝟙 F) n = 𝟙 (etaleLowerShriekCechTerm f 𝒰 F n) := by
  change Limits.Sigma.map (etaleLowerShriekCechSummandMap f 𝒰 (𝟙 F) n) = 𝟙 _
  rw [← Sigma.map_id (f := etaleLowerShriekCechSummand f 𝒰 F n)]
  congr 1

omit [LocallyQuasiFinite f] [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}] in
/-- The map on separated Čech terms preserves composition. -/
theorem etaleLowerShriekCechTermMap_comp
    {F G H : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : F ⟶ G) (ψ : G ⟶ H) (n : ℕ) :
    etaleLowerShriekCechTermMap f 𝒰 (φ ≫ ψ) n =
      etaleLowerShriekCechTermMap f 𝒰 φ n ≫ etaleLowerShriekCechTermMap f 𝒰 ψ n := by
  change Limits.Sigma.map (etaleLowerShriekCechSummandMap f 𝒰 (φ ≫ ψ) n) =
    Limits.Sigma.map (etaleLowerShriekCechSummandMap f 𝒰 φ n) ≫
      Limits.Sigma.map (etaleLowerShriekCechSummandMap f 𝒰 ψ n)
  rw [Sigma.map_comp_map]
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- The restriction identification is natural in the sheaf. -/
theorem etaleLowerShriekCechRestrictionIso_naturality
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    {n : ℕ} (σ : Fin (n + 2) → ι) (j : Fin (n + 2)) :
    (etaleRestrictionSheaf (lowerShriekCechIntersection 𝒰 σ).ι AddCommGrpCat.{u}).map φ ≫
        (lowerShriekCechRestrictionIso 𝒰 G σ j).hom =
      (lowerShriekCechRestrictionIso 𝒰 F σ j).hom ≫
        (etaleRestrictionSheaf (lowerShriekCechInclusion 𝒰 σ j) AddCommGrpCat.{u}).map
          ((etaleRestrictionSheaf
            (lowerShriekCechIntersection 𝒰 (σ ∘ j.succAboveEmb)).ι
            AddCommGrpCat.{u}).map φ) := by
  exact ((etaleRestrictionSheafCongr
      (X.homOfLE_ι (lowerShriekCechIntersection_le_succAbove 𝒰 σ j)).symm).hom ≫
    (etaleAbelianRestrictionSheafCompIso
      (lowerShriekCechIntersection 𝒰 (σ ∘ j.succAboveEmb)).ι
      (lowerShriekCechInclusion 𝒰 σ j)).inv).naturality φ

/-- Equality transport of the separated functor is natural in the sheaf. -/
theorem etaleLowerShriekCechCongr_naturality
    {S T : Scheme.{u}} {g h : S ⟶ T}
    [IsSeparated g] [LocallyOfFiniteType g] [IsSeparated h] [LocallyOfFiniteType h]
    (e : g = h) {F G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) :
    (etaleLowerShriek g).map φ ≫ (etaleLowerShriekCongr e).hom.app G =
      (etaleLowerShriekCongr e).hom.app F ≫ (etaleLowerShriek h).map φ :=
  (etaleLowerShriekCongr e).hom.naturality φ

/-- Open covariance of the separated functor is natural in the sheaf. -/
theorem etaleLowerShriekCechOpenImmersion_naturality
    {S' S T : Scheme.{u}} (j : S' ⟶ S) (g : S ⟶ T)
    [IsOpenImmersion j] [IsSeparated g] [LocallyOfFiniteType g]
    {F G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) :
    (etaleLowerShriek (j ≫ g)).map ((etaleRestrictionSheaf j AddCommGrpCat.{u}).map φ) ≫
        (etaleLowerShriekOpenImmersion j g).app G =
      (etaleLowerShriekOpenImmersion j g).app F ≫ (etaleLowerShriek g).map φ :=
  (etaleLowerShriekOpenImmersion j g).naturality φ

-- The full transported face exceeded the default kernel budget in remote checks.
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each separated Čech face is natural in the sheaf. -/
@[reassoc]
theorem etaleLowerShriekCechFace_naturality
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    {n : ℕ} (σ : Fin (n + 2) → ι) (j : Fin (n + 2)) :
    etaleLowerShriekCechSummandMap f 𝒰 φ (n + 1) σ ≫
        etaleLowerShriekCechFace f 𝒰 G σ j =
      etaleLowerShriekCechFace f 𝒰 F σ j ≫
        etaleLowerShriekCechSummandMap f 𝒰 φ n (σ ∘ j.succAboveEmb) := by
  have hr := etaleLowerShriekCechRestrictionIso_naturality 𝒰 φ σ j
  have hr' := congrArg (fun α =>
    (etaleLowerShriek ((lowerShriekCechIntersection 𝒰 σ).ι ≫ f)).map α) hr
  simp only [Functor.map_comp] at hr'
  have hc :=
    etaleLowerShriekCechCongr_naturality (lowerShriekCechIntersection_ι_comp f 𝒰 σ j).symm
      ((etaleRestrictionSheaf (lowerShriekCechInclusion 𝒰 σ j) AddCommGrpCat.{u}).map
        ((etaleRestrictionSheaf
          (lowerShriekCechIntersection 𝒰 (σ ∘ j.succAboveEmb)).ι
          AddCommGrpCat.{u}).map φ))
  have ho :=
    etaleLowerShriekCechOpenImmersion_naturality (lowerShriekCechInclusion 𝒰 σ j)
      ((lowerShriekCechIntersection 𝒰 (σ ∘ j.succAboveEmb)).ι ≫ f)
        ((etaleRestrictionSheaf
          (lowerShriekCechIntersection 𝒰 (σ ∘ j.succAboveEmb)).ι
          AddCommGrpCat.{u}).map φ)
  dsimp only [etaleLowerShriekCechFace, etaleLowerShriekCechSummandMap]
  simp only [Category.assoc]
  rw [reassoc_of% hr', reassoc_of% hc, ho]


set_option backward.isDefEq.respectTransparency false in
/-- The penultimate map is natural in the abelian étale sheaf. -/
theorem etaleLowerShriekCechPenultimate_naturality
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) :
    etaleLowerShriekCechPenultimate f 𝒰 F ≫
        etaleLowerShriekCechTermMap f 𝒰 φ 0 =
      etaleLowerShriekCechTermMap f 𝒰 φ 1 ≫
        etaleLowerShriekCechPenultimate f 𝒰 G := by
  dsimp only [etaleLowerShriekCechTerm]
  apply Sigma.hom_ext
  intro σ
  simp only [etaleLowerShriekCechPenultimate, etaleLowerShriekCechTermMap,
    etaleLowerShriekCechTerm_ι, Sigma.ι_desc_assoc, Sigma.ι_desc,
    Sigma.ι_map_assoc, Sigma.ι_map, Category.assoc, Preadditive.sum_comp, Preadditive.comp_sum,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    ← etaleLowerShriekCechFace_naturality_assoc]

/-- Evaluating a separated Čech summand recovers `etaleLowerShriek` of the
restricted sheaf. -/
theorem etaleLowerShriekCechSummand_obj
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ)
    (σ : Fin (n + 1) → ι) :
    etaleLowerShriekCechSummand f 𝒰 F n σ =
      (etaleLowerShriek ((lowerShriekCechIntersection 𝒰 σ).ι ≫ f)).obj
        ((etaleRestrictionSheaf (lowerShriekCechIntersection 𝒰 σ).ι
            AddCommGrpCat.{u}).obj F) :=
  rfl

/-- Evaluating a separated Čech term recovers the coproduct of the summands. -/
theorem etaleLowerShriekCechTerm_obj
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    etaleLowerShriekCechTerm f 𝒰 F n = ∐ etaleLowerShriekCechSummand f 𝒰 F n :=
  rfl

end AlgebraicGeometry.Scheme.Etale

end
