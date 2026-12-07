module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Proper.FiniteUnion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek

/-!
# Finite-support and compact-support lower shriek

For a separated locally quasi-finite morphism, zero extension identifies the
finite-support colimit presheaf with the underlying compact-support sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

open FiniteSupport

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

variable [IsSeparated f] [LocallyQuasiFinite f] [LocallyOfFiniteType f]

/-- Under a separated locally quasi-finite morphism, a section has finite
support over `V` if and only if it has proper support over `V`. -/
theorem hasFiniteSupport_iff_hasProperSupport
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : F.obj.obj (op ((smallEtalePullback f).obj V))) :
    HasFiniteSupport f F V σ ↔ HasProperSupport f F V σ :=
  sorry

/-- Under a separated locally quasi-finite morphism, finite-support sections
coincide with compactly supported sections. -/
theorem finiteSupportSections_eq_compactSupportSections
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale) :
    finiteSupportSections f F V = compactSupportSections f F V :=
  sorry

/-- An admissible locally closed support that is finite over `V` is closed in
`X_V`, because `f` is separated. -/
theorem FiniteSupport.Admissible.isClosed {V : Y.Etale} (A : Admissible f V) :
    IsClosed (A.subset : Set (baseChangeScheme f V)) :=
  sorry

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.
set_option backward.privateInPublic true in
/-- The étale `X`-scheme cut out by the ambient open of an admissible
support. -/
private def ambientEtale {V : Y.Etale} (A : Admissible f V) : X.Etale :=
  mk (A.ambient.ι ≫ baseChangeToSource f V)

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.
set_option backward.privateInPublic true in
/-- The open complement of an admissible support in `X_V`. -/
private def complementOpen {V : Y.Etale} (A : Admissible f V) :
    (baseChangeScheme f V).Opens :=
  ⟨(A.subset : Set (baseChangeScheme f V))ᶜ,
    (FiniteSupport.Admissible.isClosed f A).isOpen_compl⟩

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.
set_option backward.privateInPublic true in
/-- The étale `X`-scheme cut out by the complement of an admissible support. -/
private def complementEtale {V : Y.Etale} (A : Admissible f V) : X.Etale :=
  mk ((complementOpen f A).ι ≫ baseChangeToSource f V)

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.
set_option backward.privateInPublic true in
/-- The inclusion of the ambient étale object into the base change `X_V`. -/
private def ambientInclusion {V : Y.Etale} (A : Admissible f V) :
    ambientEtale f A ⟶ (smallEtalePullback f).obj V :=
  MorphismProperty.Over.homMk A.ambient.ι rfl

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.
set_option backward.privateInPublic true in
/-- The inclusion of the complementary étale object into the base change
`X_V`. -/
private def complementInclusion {V : Y.Etale} (A : Admissible f V) :
    complementEtale f A ⟶ (smallEtalePullback f).obj V :=
  MorphismProperty.Over.homMk (complementOpen f A).ι rfl

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.
set_option backward.privateInPublic true in
/-- The two members of the Zariski cover of `X_V` by the ambient open and the
complement of `Z`. -/
private def supportCoverObject {V : Y.Etale} (A : Admissible f V) : Bool → X.Etale
  | false => ambientEtale f A
  | true => complementEtale f A

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.
set_option backward.privateInPublic true in
/-- The two inclusions in the Zariski cover of `X_V` by the ambient open and the
complement of `Z`. -/
private def supportCoverMap {V : Y.Etale} (A : Admissible f V) :
    ∀ i : Bool, supportCoverObject f A i ⟶ (smallEtalePullback f).obj V
  | false => ambientInclusion f A
  | true => complementInclusion f A

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.
set_option backward.privateInPublic true in
/-- The ambient open and the complement of `Z` cover `X_V` in the small étale
topology. -/
private theorem supportCover_mem {V : Y.Etale} (A : Admissible f V) :
    Sieve.ofArrows (supportCoverObject f A) (supportCoverMap f A) ∈
      X.smallEtaleTopology ((smallEtalePullback f).obj V) :=
  sorry

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.
set_option backward.privateInPublic true in
/-- On the ambient member use the supported section; on the complement use
zero. -/
private def supportExtensionLocalMap (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V : Y.Etale} (A : Admissible f V) :
    ∀ i : Bool,
      sections f F A ⟶ F.obj.obj (op (supportCoverObject f A i))
  | false =>
    AddCommGrpCat.ofHom
      (sectionsSupportedIn F (baseChangeToSource f V) A.subset A.ambient
        A.subset_le_ambient A.isClosed_in_ambient).subtype
  | true => 0

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.
set_option backward.privateInPublic true in
/-- The supported section on the ambient open and zero on the complement agree
on every overlap. -/
private theorem supportExtensionLocalMap_compatible
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (A : Admissible f V) :
    ∀ (W : X.Etale) (i k : Bool) (a : W ⟶ supportCoverObject f A i)
      (b : W ⟶ supportCoverObject f A k),
      a ≫ supportCoverMap f A i = b ≫ supportCoverMap f A k →
        supportExtensionLocalMap f F A i ≫ F.obj.map a.op =
          supportExtensionLocalMap f F A k ≫ F.obj.map b.op :=
  sorry

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator requires access to the private cover and gluing maps.
set_option backward.privateInPublic true in
/-- Extend a section supported in an admissible `Z` by zero along the cover
`U ∪ (X_V \ Z)`. -/
def supportExtensionByZero (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V : Y.Etale} (A : Admissible f V) :
    sections f F A ⟶ F.obj.obj (op ((smallEtalePullback f).obj V)) :=
  F.property.amalgamateOfArrows (supportCoverMap f A) (supportCover_mem f A)
    (supportExtensionLocalMap f F A)
    (fun {W i k} a b h ↦
      supportExtensionLocalMap_compatible f F A W i k a b h)

/-- Extension by zero of an admissible supported section lands in the
compact-support subgroup. -/
theorem supportExtensionByZero_mem_compactSupportSections
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (A : Admissible f V) (σ : sections f F A) :
    (supportExtensionByZero f F A).hom σ ∈ compactSupportSections f F V :=
  sorry

/-- The objectwise comparison `H_Z(F) ⟶ f_! F(V)` obtained by extending a
supported section by zero. -/
def sectionsToCompactSupport (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V : Y.Etale} (A : Admissible f V) :
    sections f F A ⟶ AddCommGrpCat.of (compactSupportSections f F V) :=
  AddCommGrpCat.ofHom
    ((supportExtensionByZero f F A).hom.codRestrict
      (compactSupportSections f F V)
      (supportExtensionByZero_mem_compactSupportSections f F A))

set_option backward.privateInPublic true in
/-- Zero extension restricts to the original section on its ambient open. -/
theorem sectionsToCompactSupport_restrict
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (A : Admissible f V) (σ : sections f F A) :
    F.obj.map (ambientInclusion f A).op (sectionsToCompactSupport f F A σ).val = σ.val := by
  exact ConcreteCategory.congr_hom
    (F.property.amalgamateOfArrows_map (supportCoverMap f A) (supportCover_mem f A)
      (supportExtensionLocalMap f F A)
      (fun {W i k} a b h ↦ supportExtensionLocalMap_compatible f F A W i k a b h)
      false) σ

set_option backward.privateInPublic true in
/-- Zero extension vanishes on the complement of the closed admissible support. -/
theorem sectionsToCompactSupport_complement
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (A : Admissible f V) (σ : sections f F A) :
    F.obj.map (complementInclusion f A).op (sectionsToCompactSupport f F A σ).val = 0 := by
  exact ConcreteCategory.congr_hom
    (F.property.amalgamateOfArrows_map (supportCoverMap f A) (supportCover_mem f A)
      (supportExtensionLocalMap f F A)
      (fun {W i k} a b h ↦ supportExtensionLocalMap_compatible f F A W i k a b h)
      true) σ

set_option backward.privateInPublic true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual zero extension has support inside the named admissible subset. -/
theorem sectionsToCompactSupport_support_subset
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (A : Admissible f V) (σ : sections f F A) :
    (abelianSheafSectionSupport F ((smallEtalePullback f).obj V)
      (sectionsToCompactSupport f F A σ).val : Set (baseChangeScheme f V)) ⊆ A.subset := by
  intro x hx
  by_contra hn
  let t : (complementOpen f A).toScheme := ⟨x, hn⟩
  have ht : t ∈ abelianSheafSectionSupport F (complementEtale f A)
      (F.obj.map (complementInclusion f A).op (sectionsToCompactSupport f F A σ).val) := by
    change t ∈ (abelianSheafSectionSupport F (complementEtale f A)
      (F.obj.map (complementInclusion f A).op (sectionsToCompactSupport f F A σ).val) :
        Set (complementEtale f A).left)
    rw [abelianSheafSectionSupport_restrict_eq]
    exact hx
  rw [sectionsToCompactSupport_complement] at ht
  exact ((mem_abelianSheafSectionsSupportedIn_iff F (complementEtale f A) ∅ 0).mp
    (abelianSheafSectionsSupportedIn F (complementEtale f A) ∅).zero_mem) ht

/-- The zero-extension comparison acts by the amalgamation of the supported
section with zero. -/
theorem sectionsToCompactSupport_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (A : Admissible f V) (σ : sections f F A) :
    (sectionsToCompactSupport f F A).hom σ =
      ⟨(supportExtensionByZero f F A).hom σ,
        supportExtensionByZero_mem_compactSupportSections f F A σ⟩ :=
  rfl

-- The compatibility of zero extension with enlargement of an admissible
-- support is a named proposition so that the cocone exposes its gluing law.
private theorem sectionsToCompactSupport_naturality
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    {A B : Admissible f V} (h : A ⟶ B) :
    (diagram f F V).map h ≫ sectionsToCompactSupport f F B =
      sectionsToCompactSupport f F A :=
  sorry

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.
set_option backward.privateInPublic true in
/-- Cocone of zero-extension maps from the finite-support diagram on `X_V`. -/
private def sectionsToCompactSupportCocone
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale) :
    Cocone (diagram f F V) :=
  Cocone.mk (AddCommGrpCat.of (compactSupportSections f F V))
    { app := fun A ↦ sectionsToCompactSupport f F A
      naturality := fun A B h ↦ sectionsToCompactSupport_naturality f F V h }

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator requires access to the private zero-extension cocone.
set_option backward.privateInPublic true in
/-- The canonical comparison `f_{p!} F(V) ⟶ f_! F(V)` obtained by descending
zero-extension maps out of the colimit of `H_Z(F)`. -/
def lowerShriekPresheafComparisonApp
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale) :
    ((lowerShriekPresheaf f).obj F).obj (op V) ⟶
      AddCommGrpCat.of (compactSupportSections f F V) :=
  colimit.desc (diagram f F V) (sectionsToCompactSupportCocone f F V)

theorem lowerShriekPresheafComparisonApp_naturality
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V W : Y.Etaleᵒᵖ} (g : V ⟶ W) :
    ((lowerShriekPresheaf f).obj F).map g ≫
          lowerShriekPresheafComparisonApp f F W.unop =
      lowerShriekPresheafComparisonApp f F V.unop ≫
        ((etaleLowerShriek f ⋙
          sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj F).map g :=
  sorry

/-- The canonical forward comparison `f_{p!} ⟶ f_!` of abelian presheaves on
`Y_étale`. -/
def lowerShriekPresheafComparison :
    lowerShriekPresheaf f ⟶
      etaleLowerShriek f ⋙
        sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u} where
  app F :=
    { app := fun V ↦ lowerShriekPresheafComparisonApp f F V.unop
      naturality := fun V W g ↦ lowerShriekPresheafComparisonApp_naturality f F g }
  naturality := sorry

/-- Evaluating the forward comparison at an abelian étale sheaf and an étale
`Y`-scheme. -/
theorem lowerShriekPresheafComparison_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale) :
    ((lowerShriekPresheafComparison f).app F).app (op V) =
      lowerShriekPresheafComparisonApp f F V :=
  rfl

/-- The forward comparison sends each finite-support coprojection to the
zero-extension map used to define the comparison cocone. -/
theorem lowerShriekPresheafComparisonApp_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (A : Admissible f V) (σ : sections f F A) :
    (lowerShriekPresheafComparisonApp f F V).hom
        ((colimit.ι (diagram f F V) A).hom σ) =
      (sectionsToCompactSupport f F A).hom σ := by
  exact colimit.ι_desc_apply (sectionsToCompactSupportCocone f F V) A σ

/-- The forward comparison commutes with restriction in the étale base. -/
theorem lowerShriekPresheafComparison_restrict
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V W : Y.Etaleᵒᵖ} (g : V ⟶ W) :
    ((lowerShriekPresheaf f).obj F).map g ≫
          ((lowerShriekPresheafComparison f).app F).app W =
      ((lowerShriekPresheafComparison f).app F).app V ≫
        ((etaleLowerShriek f ⋙
          sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj F).map g := by
  exact ((lowerShriekPresheafComparison f).app F).naturality g

/-- Elementwise form of forward restriction compatibility. -/
theorem lowerShriekPresheafComparison_restrict_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V W : Y.Etaleᵒᵖ} (g : V ⟶ W)
    (σ : ((lowerShriekPresheaf f).obj F).obj V) :
    (((lowerShriekPresheafComparison f).app F).app W).hom
        (((lowerShriekPresheaf f).obj F).map g σ) =
      (((etaleLowerShriek f ⋙
        sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj F).map g)
        (((lowerShriekPresheafComparison f).app F).app V σ) := by
  exact ConcreteCategory.congr_hom (lowerShriekPresheafComparison_restrict f F g) σ

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.
set_option backward.privateInPublic true in
/-- The top open of `X_V` as an étale `X`-scheme is canonically the small-étale
pullback object `(smallEtalePullback f).obj V`. -/
private def topOpenEtaleIso (V : Y.Etale) :
    mk ((⊤ : (baseChangeScheme f V).Opens).ι ≫ baseChangeToSource f V) ≅
      (smallEtalePullback f).obj V :=
  MorphismProperty.Over.isoMk (Scheme.topIso (baseChangeScheme f V)) sorry

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.
set_option backward.privateInPublic true in
/-- The locally closed subset of `X_V` underlying the closed étale support of a
section. -/
private def sectionSupportLocallyClosed
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : F.obj.obj (op ((smallEtalePullback f).obj V))) :
    LocallyCloseds (baseChangeScheme f V) :=
  ⟨(abelianSheafSectionSupport F ((smallEtalePullback f).obj V) σ :
      Set (baseChangeScheme f V)),
    (abelianSheafSectionSupport F ((smallEtalePullback f).obj V) σ).isClosed.isLocallyClosed⟩

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator requires access to the private locally closed support view.
set_option backward.privateInPublic true in
/-- The admissible support on `X_V` with ambient open `⊤` associated to the
closed étale support of a compactly supported section. -/
def FiniteSupport.Admissible.ofCompactSupport (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (V : Y.Etale) (σ : compactSupportSections f F V) :
    Admissible f V where
  subset := sectionSupportLocallyClosed f F V σ.1
  ambient := ⊤
  subset_le_ambient := Set.subset_univ _
  isClosed_in_ambient := sorry
  toBase_isFinite := sorry

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator requires access to the private locally closed support view in its statement.
set_option backward.privateInPublic true in
/-- The admissible support of a compactly supported section records its étale
section support with ambient open `⊤`. -/
theorem FiniteSupport.Admissible.ofCompactSupport_spec
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : compactSupportSections f F V) :
    (FiniteSupport.Admissible.ofCompactSupport f F V σ).subset =
      sectionSupportLocallyClosed f F V σ.1 ∧
      (FiniteSupport.Admissible.ofCompactSupport f F V σ).ambient = ⊤ :=
  ⟨rfl, rfl⟩

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.
set_option backward.privateInPublic true in
/-- The transported section on the top open lies in `H_Z(F)` for the admissible
support of `σ`. -/
private theorem topOpen_mem_sectionsSupportedIn
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : compactSupportSections f F V) :
    (F.obj.map (topOpenEtaleIso f V).hom.op).hom σ.1 ∈
      sectionsSupportedIn F (baseChangeToSource f V)
        (FiniteSupport.Admissible.ofCompactSupport f F V σ).subset
        (FiniteSupport.Admissible.ofCompactSupport f F V σ).ambient
        (FiniteSupport.Admissible.ofCompactSupport f F V σ).subset_le_ambient
        (FiniteSupport.Admissible.ofCompactSupport f F V σ).isClosed_in_ambient :=
  sorry

-- The underlying function is kept separate from its additive laws.
set_option backward.privateInPublic true in
/-- Send a compactly supported section to its supported colimit class. -/
def lowerShriekPresheafComparisonInvAppValue
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : compactSupportSections f F V) :
    ((lowerShriekPresheaf f).obj F).obj (op V) :=
  (colimit.ι (diagram f F V) (FiniteSupport.Admissible.ofCompactSupport f F V σ)).hom
    ⟨(F.obj.map (topOpenEtaleIso f V).hom.op).hom σ.1,
      topOpen_mem_sectionsSupportedIn f F V σ⟩

set_option backward.privateInPublic true in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The zero section represents the zero colimit class. -/
theorem lowerShriekPresheafComparisonInvAppValue_zero
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale) :
    lowerShriekPresheafComparisonInvAppValue f F V 0 = 0 := by
  unfold lowerShriekPresheafComparisonInvAppValue
  have hz : (⟨(F.obj.map (topOpenEtaleIso f V).hom.op).hom 0,
      topOpen_mem_sectionsSupportedIn f F V 0⟩ :
      sections f F (FiniteSupport.Admissible.ofCompactSupport f F V 0)) = 0 := by
    apply Subtype.ext
    exact map_zero _
  exact (congrArg (colimit.ι (diagram f F V)
    (FiniteSupport.Admissible.ofCompactSupport f F V 0)).hom hz).trans (map_zero _)

set_option backward.isDefEq.respectTransparency false in
/-- A proper closed subset gives a finite admissible support with top ambient
open. The reduced closed subscheme supplies the eligibility witness. -/
private def admissibleOfProperClosed (V : Y.Etale)
    (Z : Closeds (baseChangeScheme f V))
    (hZ : ClosedSubset.IsProperOver (baseChangeToBase f V) Z) : Admissible f V := by
  have hf : LocallyQuasiFinite f := inferInstance
  let T := Scheme.ClosedSubschemeStructure.reduced Z
  letI : IsProper (T.ι ≫ baseChangeToBase f V) := hZ
  letI : LocallyQuasiFinite (baseChangeToBase f V) :=
    MorphismProperty.pullback_fst (P := @LocallyQuasiFinite) V.hom f hf
  letI : LocallyQuasiFinite (T.ι ≫ baseChangeToBase f V) := inferInstance
  letI : IsFinite (T.ι ≫ baseChangeToBase f V) :=
    IsFinite.of_isProper_of_locallyQuasiFinite _
  exact Admissible.ofIndex f
    ⟨(⟨Z, Z.isClosed.isLocallyClosed⟩, OrderDual.toDual ⊤),
      ⟨⟨T.subscheme, T.ι, inferInstance, inferInstance,
        Scheme.IdealSheafData.range_vanishingIdeal_subschemeι Z⟩,
        Set.subset_univ _, Z.isClosed.preimage (Scheme.Opens.ι _).continuous⟩⟩

set_option backward.privateInPublic true in
set_option backward.isDefEq.respectTransparency false in
/-- A supported colimit class is unchanged after enlarging its closed support.
Both representatives use the same top ambient open. -/
private theorem lowerShriekPresheafComparisonInvAppValue_eq_on_support
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : compactSupportSections f F V) (Z : Closeds (baseChangeScheme f V))
    (hZ : ClosedSubset.IsProperOver (baseChangeToBase f V) Z)
    (hσ : abelianSheafSectionSupport F ((smallEtalePullback f).obj V) σ.val ≤ Z)
    (s : sections f F (admissibleOfProperClosed f V Z hZ))
    (hs : s.val = (F.obj.map (topOpenEtaleIso f V).hom.op).hom σ.val) :
    lowerShriekPresheafComparisonInvAppValue f F V σ =
      colimit.ι (diagram f F V) (admissibleOfProperClosed f V Z hZ) s := by
  let A := FiniteSupport.Admissible.ofCompactSupport f F V σ
  let B := admissibleOfProperClosed f V Z hZ
  have hab : A ≤ B := ⟨hσ, le_rfl⟩
  let t : sections f F A :=
    ⟨(F.obj.map (topOpenEtaleIso f V).hom.op).hom σ.val,
      topOpen_mem_sectionsSupportedIn f F V σ⟩
  have ht : (diagram f F V).map (homOfLE hab) t = s := by
    apply Subtype.ext
    change F.obj.map (FiniteSupportColimit.ambientHom f hab).op t.val = s.val
    have hh : FiniteSupportColimit.ambientHom f hab = 𝟙 _ := by
      apply MorphismProperty.Over.Hom.ext
      change (baseChangeScheme f V).homOfLE (show (⊤ : (baseChangeScheme f V).Opens) ≤ ⊤
        from le_rfl) = 𝟙 _
      simp
    have hm : F.obj.map (FiniteSupportColimit.ambientHom f hab).op = 𝟙 _ := by
      change F.obj.map (FiniteSupportColimit.ambientHom f hab).op =
        𝟙 (F.obj.obj (op (mk ((⊤ : (baseChangeScheme f V).Opens).ι ≫ baseChangeToSource f V))))
      rw [hh]
      exact F.obj.map_id _
    rw [hm]
    exact hs.symm
  have hw := ConcreteCategory.congr_hom (colimit.w (diagram f F V) (homOfLE hab)) t
  change colimit.ι (diagram f F V) B ((diagram f F V).map (homOfLE hab) t) = _ at hw
  rw [ht] at hw
  exact hw.symm

set_option backward.privateInPublic true in
set_option backward.isDefEq.respectTransparency false in
/-- Addition is computed in the single supported section group for the union
of the two closed proper supports, then passed through its colimit leg. -/
theorem lowerShriekPresheafComparisonInvAppValue_add
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ τ : compactSupportSections f F V) :
    lowerShriekPresheafComparisonInvAppValue f F V (σ + τ) =
      lowerShriekPresheafComparisonInvAppValue f F V σ +
        lowerShriekPresheafComparisonInvAppValue f F V τ := by
  let U := (smallEtalePullback f).obj V
  let Zσ := abelianSheafSectionSupport F U σ.val
  let Zτ := abelianSheafSectionSupport F U τ.val
  let Z : Closeds (baseChangeScheme f V) := Zσ ⊔ Zτ
  letI : LocallyOfFiniteType (baseChangeToBase f V) :=
    MorphismProperty.pullback_fst V.hom f inferInstance
  have hZ : ClosedSubset.IsProperOver (baseChangeToBase f V) Z := by
    have hp := ClosedSubset.IsProperOver.iSup (baseChangeToBase f V)
      (fun b : ULift.{u} Bool ↦ if b.down then Zτ else Zσ) (by
        rintro ⟨b⟩
        cases b
        · exact σ.property
        · exact τ.property)
    have he : (⨆ b : ULift.{u} Bool, if b.down then Zτ else Zσ) = Z := by
      simp [Z, iSup_bool_eq, sup_comm]
    exact he ▸ hp
  let B := admissibleOfProperClosed f V Z hZ
  let tσ : sections f F B := ⟨(F.obj.map (topOpenEtaleIso f V).hom.op).hom σ.val, by
    apply (mem_sections f F B _).mpr
    rintro _ ⟨x, hx, rfl⟩
    have hx' := abelianSheafSectionSupport_restrict_subset F
      (topOpenEtaleIso f V).hom σ.val hx
    exact (show Zσ ≤ Z from le_sup_left) hx'⟩
  let tτ : sections f F B := ⟨(F.obj.map (topOpenEtaleIso f V).hom.op).hom τ.val, by
    apply (mem_sections f F B _).mpr
    rintro _ ⟨x, hx, rfl⟩
    have hx' := abelianSheafSectionSupport_restrict_subset F
      (topOpenEtaleIso f V).hom τ.val hx
    exact (show Zτ ≤ Z from le_sup_right) hx'⟩
  have hsum : abelianSheafSectionSupport F U (σ + τ).val ≤ Z := by
    intro x hx
    exact (abelianSheafSectionSupport_add_subset F U σ.val τ.val hx).elim
      (fun h ↦ (show Zσ ≤ Z from le_sup_left) h)
      (fun h ↦ (show Zτ ≤ Z from le_sup_right) h)
  rw [lowerShriekPresheafComparisonInvAppValue_eq_on_support f F V (σ + τ) Z hZ
      hsum (tσ + tτ) (by exact (map_add _ σ.val τ.val).symm),
    lowerShriekPresheafComparisonInvAppValue_eq_on_support f F V σ Z hZ
      le_sup_left tσ rfl,
    lowerShriekPresheafComparisonInvAppValue_eq_on_support f F V τ Z hZ
      le_sup_right tτ rfl,
    map_add]

/-- The objectwise inverse comparison, with its proved additive laws. -/
def lowerShriekPresheafComparisonInvApp
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale) :
    AddCommGrpCat.of (compactSupportSections f F V) ⟶
      ((lowerShriekPresheaf f).obj F).obj (op V) :=
  AddCommGrpCat.ofHom
    { toFun := lowerShriekPresheafComparisonInvAppValue f F V
      map_zero' := lowerShriekPresheafComparisonInvAppValue_zero f F V
      map_add' := lowerShriekPresheafComparisonInvAppValue_add f F V }

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator requires access to the private top-open transport and its support proof in its statement.
set_option backward.privateInPublic true in
/-- The objectwise inverse comparison is the indicated colimit coprojection. -/
theorem lowerShriekPresheafComparisonInvApp_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : compactSupportSections f F V) :
    (lowerShriekPresheafComparisonInvApp f F V).hom σ =
      (colimit.ι (diagram f F V) (FiniteSupport.Admissible.ofCompactSupport f F V σ)).hom
        ⟨(F.obj.map (topOpenEtaleIso f V).hom.op).hom σ.1,
          topOpen_mem_sectionsSupportedIn f F V σ⟩ :=
  rfl

theorem lowerShriekPresheafComparisonInvApp_naturality
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V W : Y.Etaleᵒᵖ} (g : V ⟶ W) :
    ((etaleLowerShriek f ⋙
      sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj F).map g ≫
          lowerShriekPresheafComparisonInvApp f F W.unop =
      lowerShriekPresheafComparisonInvApp f F V.unop ≫
        ((lowerShriekPresheaf f).obj F).map g :=
  sorry

/-- The canonical inverse comparison `f_! ⟶ f_{p!}` of abelian presheaves on
`Y_étale`. -/
def lowerShriekPresheafComparisonInv :
    etaleLowerShriek f ⋙
        sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⟶
      lowerShriekPresheaf f where
  app F :=
    { app := fun V ↦ lowerShriekPresheafComparisonInvApp f F V.unop
      naturality := fun V W g ↦ lowerShriekPresheafComparisonInvApp_naturality f F g }
  naturality := sorry

/-- Evaluating the inverse comparison at an abelian étale sheaf and an étale
`Y`-scheme. -/
theorem lowerShriekPresheafComparisonInv_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale) :
    ((lowerShriekPresheafComparisonInv f).app F).app (op V) =
      lowerShriekPresheafComparisonInvApp f F V :=
  rfl

/-- The inverse comparison commutes with restriction in the étale base. -/
theorem lowerShriekPresheafComparisonInv_restrict
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V W : Y.Etaleᵒᵖ} (g : V ⟶ W) :
    ((etaleLowerShriek f ⋙
      sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj F).map g ≫
          ((lowerShriekPresheafComparisonInv f).app F).app W =
      ((lowerShriekPresheafComparisonInv f).app F).app V ≫
        ((lowerShriekPresheaf f).obj F).map g := by
  exact ((lowerShriekPresheafComparisonInv f).app F).naturality g

/-- Elementwise form of inverse restriction compatibility. -/
theorem lowerShriekPresheafComparisonInv_restrict_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V W : Y.Etaleᵒᵖ} (g : V ⟶ W)
    (σ : ((etaleLowerShriek f ⋙
      sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj F).obj V) :
    (((lowerShriekPresheafComparisonInv f).app F).app W)
        (((etaleLowerShriek f ⋙
          sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj F).map g σ) =
      (((lowerShriekPresheaf f).obj F).map g)
        (((lowerShriekPresheafComparisonInv f).app F).app V σ) := by
  exact ConcreteCategory.congr_hom (lowerShriekPresheafComparisonInv_restrict f F g) σ

/-- The zero-extension comparison and the colimit-coprojection comparison are
mutual inverses on the finite-support presheaf.  The remaining proof is the
sectionwise support-generation argument. -/
theorem lowerShriekPresheafComparison_hom_inv_id :
    lowerShriekPresheafComparison f ≫ lowerShriekPresheafComparisonInv f =
      𝟙 (lowerShriekPresheaf f) :=
  sorry

/-- The colimit-coprojection comparison and zero-extension comparison are
mutual inverses on the compact-support presheaf.  The remaining proof is the
sectionwise support-generation argument. -/
theorem lowerShriekPresheafComparison_inv_hom_id :
    lowerShriekPresheafComparisonInv f ≫ lowerShriekPresheafComparison f =
      𝟙 (etaleLowerShriek f ⋙
        sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :=
  sorry

/-- For a separated locally quasi-finite morphism, the finite-support presheaf
is canonically naturally isomorphic to the underlying compact-support sheaf. -/
@[stacks 0F6N]
def lowerShriekPresheafIso :
    lowerShriekPresheaf f ≅
      etaleLowerShriek f ⋙
        sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u} where
  hom := lowerShriekPresheafComparison f
  inv := lowerShriekPresheafComparisonInv f
  hom_inv_id := lowerShriekPresheafComparison_hom_inv_id f
  inv_hom_id := lowerShriekPresheafComparison_inv_hom_id f

/-- The canonical finite-support identification at an abelian étale sheaf. -/
def lowerShriekPresheafIso_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (lowerShriekPresheaf f).obj F ≅
      (sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj
        ((etaleLowerShriek f).obj F) :=
  (lowerShriekPresheafIso f).app F

/-- The objectwise identification is the component of `lowerShriekPresheafIso`. -/
theorem lowerShriekPresheafIso_app_eq
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    lowerShriekPresheafIso_app f F = (lowerShriekPresheafIso f).app F :=
  rfl

/-- The forward map of `lowerShriekPresheafIso` is the zero-extension
comparison. -/
theorem lowerShriekPresheafIso_hom :
    (lowerShriekPresheafIso f).hom = lowerShriekPresheafComparison f :=
  rfl

/-- The inverse map of `lowerShriekPresheafIso` is the colimit-coprojection
comparison. -/
theorem lowerShriekPresheafIso_inv :
    (lowerShriekPresheafIso f).inv = lowerShriekPresheafComparisonInv f :=
  rfl

/-- The finite-support presheaf of an abelian étale sheaf is a sheaf. -/
theorem lowerShriekPresheaf_isSheaf
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Presheaf.IsSheaf Y.smallEtaleTopology ((lowerShriekPresheaf f).obj F) :=
  sorry

end AlgebraicGeometry.Scheme.Etale

end
