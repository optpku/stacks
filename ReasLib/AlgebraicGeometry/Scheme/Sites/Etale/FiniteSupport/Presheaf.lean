module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Admissible
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SectionsSupportedIn

/-!
# Compact-support lower shriek as a colimit of `H_Z(F)`

The abelian presheaf `f_p! F` on `Y_étale`, with values the colimit of
supported sections `H_Z(F)` over admissible locally closed subsets of `|X_V|`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale
namespace FiniteSupport

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]

/-- The restriction morphism of small-étale `X`-schemes associated to an
inclusion of Zariski opens. -/
def homOfLE {W : Scheme.{u}} (hW : W ⟶ X) [Etale hW] {U V : W.Opens} (h : U ≤ V) :
    mk (U.ι ≫ hW) ⟶ mk (V.ι ≫ hW) :=
  MorphismProperty.Over.homMk (W.homOfLE h)
    ((Category.assoc _ _ _).symm.trans
      (congrArg (fun k ↦ k ≫ hW) (Scheme.homOfLE_ι W h)))

/-- The underlying scheme morphism of an open restriction is `Scheme.homOfLE`. -/
theorem homOfLE_left {W : Scheme.{u}} (hW : W ⟶ X) [Etale hW] {U V : W.Opens}
    (h : U ≤ V) :
    (homOfLE hW h).left = W.homOfLE h :=
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [LocallyQuasiFinite f] in
/-- The underlying base-change maps preserve identity morphisms. -/
theorem baseChangeSchemeMap_id (V : Y.Etale) :
    baseChangeSchemeMap f (𝟙 V) = 𝟙 (baseChangeScheme f V) := by
  change ((smallEtalePullback f).map (𝟙 V)).left = _
  rw [(smallEtalePullback f).map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [LocallyQuasiFinite f] in
/-- The underlying base-change maps preserve composition. -/
theorem baseChangeSchemeMap_comp {V₁ V₂ V₃ : Y.Etale}
    (g : V₁ ⟶ V₂) (h : V₂ ⟶ V₃) :
    baseChangeSchemeMap f (g ≫ h) = baseChangeSchemeMap f g ≫ baseChangeSchemeMap f h := by
  change ((smallEtalePullback f).map (g ≫ h)).left = _
  rw [Functor.map_comp]
  rfl

/-- The scheme morphism from the inverse image of an open of `X_V` to that open. -/
def preimageSchemeHom {V' V : Y.Etale} (g : V' ⟶ V)
    (U : (baseChangeScheme f V).Opens) :
    (baseChangeSchemeMap f g ⁻¹ᵁ U).toScheme ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι
    ((baseChangeSchemeMap f g ⁻¹ᵁ U).ι ≫ baseChangeSchemeMap f g) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      exact x.property)

set_option backward.isDefEq.respectTransparency false in
/-- The morphism of small-étale `X`-schemes from the inverse image of an open of
`X_V` to that open. -/
def preimageHom {V' V : Y.Etale} (g : V' ⟶ V)
    (U : (baseChangeScheme f V).Opens) :
    mk ((baseChangeSchemeMap f g ⁻¹ᵁ U).ι ≫ baseChangeToSource f V') ⟶
      mk (U.ι ≫ baseChangeToSource f V) :=
  MorphismProperty.Over.homMk (preimageSchemeHom f g U) (by
    change preimageSchemeHom f g U ≫ (U.ι ≫ baseChangeToSource f V) =
      (baseChangeSchemeMap f g ⁻¹ᵁ U).ι ≫ baseChangeToSource f V'
    rw [← Category.assoc, preimageSchemeHom, IsOpenImmersion.lift_fac,
      Category.assoc]
    exact congrArg (fun k ↦ (baseChangeSchemeMap f g ⁻¹ᵁ U).ι ≫ k)
      ((smallEtalePullback f).map g).w)

/-- The underlying scheme morphism of `preimageHom` is the open-immersion lift
along `X_{V'} ⟶ X_V`. -/
theorem preimageHom_left {V' V : Y.Etale} (g : V' ⟶ V)
    (U : (baseChangeScheme f V).Opens) :
    (preimageHom f g U).left = preimageSchemeHom f g U :=
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [LocallyQuasiFinite f] in
/-- Open restriction commutes with inverse image. -/
theorem preimageHom_naturality {V' V : Y.Etale} (g : V' ⟶ V)
    {U T : (baseChangeScheme f V).Opens} (h : U ≤ T) :
    homOfLE (baseChangeToSource f V') ((baseChangeSchemeMap f g).preimage_mono h) ≫
        preimageHom f g T =
      preimageHom f g U ≫ homOfLE (baseChangeToSource f V) h := by
  apply MorphismProperty.Over.Hom.ext
  change (baseChangeScheme f V').homOfLE
      ((baseChangeSchemeMap f g).preimage_mono h) ≫ preimageSchemeHom f g T =
    preimageSchemeHom f g U ≫ (baseChangeScheme f V).homOfLE h
  apply (cancel_mono T.ι).1
  simp only [Category.assoc, preimageSchemeHom, IsOpenImmersion.lift_fac,
    Scheme.homOfLE_ι, Scheme.homOfLE_ι_assoc]

/-- The group `H_Z(F)` of supported sections, as an object of `AddCommGrpCat`. -/
def sections (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (A : Admissible f V) : AddCommGrpCat.{u} :=
  FiniteSupportColimit.sections f F (AdmissiblePresentation.toIndex f A)

/-- The compact-support group associated to an admissible support is `H_Z(F)`. -/
theorem sections_eq (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (A : Admissible f V) :
    sections f F A =
      AddCommGrpCat.of
        (sectionsSupportedIn F (baseChangeToSource f V) A.subset A.ambient
          A.subset_le_ambient A.isClosed_in_ambient) :=
  rfl

/-- Membership in `H_Z(F)` is the supported-section condition on the ambient
open. -/
theorem mem_sections (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (A : Admissible f V)
    (σ : F.1.obj (op (mk (A.ambient.ι ≫ baseChangeToSource f V)))) :
    σ ∈ sectionsSupportedIn F (baseChangeToSource f V) A.subset A.ambient
      A.subset_le_ambient A.isClosed_in_ambient ↔
      A.ambient.ι ''
          (abelianSheafSectionSupport F (mk (A.ambient.ι ≫ baseChangeToSource f V)) σ :
            Set (mk (A.ambient.ι ≫ baseChangeToSource f V)).left) ⊆
        (A.subset : Set (baseChangeScheme f V)) :=
  FiniteSupportColimit.mem_sections_iff f F (AdmissiblePresentation.toIndex f A) σ

/-- Restriction of supported sections along an inequality of admissible
supports. -/
def sectionsMap (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    {A B : Admissible f V} (h : A ≤ B) :
    sections f F A ⟶ sections f F B :=
  FiniteSupportColimit.sectionsMap f F h

/-- A support enlargement restricts the underlying section on the ambient open. -/
theorem sectionsMap_apply (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V : Y.Etale} {A B : Admissible f V} (h : A ≤ B) (σ : sections f F A) :
    (sectionsMap f F h σ).val =
      F.1.map (FiniteSupportColimit.ambientHom f h).op σ.val := rfl

/-- The diagram of abelian groups `Z ↦ H_Z(F)` indexed by admissible supports on
`X_V`. -/
def diagram (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale) :
    Admissible f V ⥤ AddCommGrpCat.{u} :=
  Admissible.toIndexFunctor f V ⋙ FiniteSupportColimit.diagram f F V

/-- The finite-support diagram evaluates as `H_Z(F)` at an admissible support. -/
theorem diagram_obj (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (A : Admissible f V) :
    (diagram f F V).obj A = sections f F A :=
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem preimage_restrict_support_subset
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V' V : Y.Etale} (g : V' ⟶ V)
    (U : (baseChangeScheme f V).Opens)
    (σ : F.1.obj (op (mk (U.ι ≫ baseChangeToSource f V)))) :
    (abelianSheafSectionSupport F
      (mk ((baseChangeSchemeMap f g ⁻¹ᵁ U).ι ≫ baseChangeToSource f V'))
      ((F.1.map (preimageHom f g U).op).hom σ) :
        Set (mk ((baseChangeSchemeMap f g ⁻¹ᵁ U).ι ≫ baseChangeToSource f V')).left) ⊆
      (preimageHom f g U).left ⁻¹'
        (abelianSheafSectionSupport F (mk (U.ι ≫ baseChangeToSource f V)) σ :
          Set (mk (U.ι ≫ baseChangeToSource f V)).left) := by
  exact abelianSheafSectionSupport_restrict_subset F (preimageHom f g U) σ

/-- Pullback of an ambient supported section is supported on the inverse-image support. -/
theorem restriction_mem (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V' V : Y.Etale} (g : V' ⟶ V) (A : Admissible f V) (σ : sections f F A) :
    (F.1.map (preimageHom f g A.ambient).op).hom σ.val ∈
      sectionsSupportedIn F (baseChangeToSource f V')
        (Admissible.pullback f g A).subset (Admissible.pullback f g A).ambient
        (Admissible.pullback f g A).subset_le_ambient
        (Admissible.pullback f g A).isClosed_in_ambient := by
  apply (mem_sections f F (Admissible.pullback f g A) _).2
  rintro _ ⟨x, hx, rfl⟩
  have hs := (mem_sections f F A σ.val).mp σ.property
    ⟨_, (preimage_restrict_support_subset f F g A.ambient σ.val) hx,
      rfl⟩
  change (preimageSchemeHom f g A.ambient ≫ A.ambient.ι) x ∈
    (A.subset : Set _) at hs
  rw [preimageSchemeHom, IsOpenImmersion.lift_fac] at hs
  exact hs

omit [LocallyQuasiFinite f] in
private theorem sheaf_map_comp_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {U V W : X.Etale} (g : U ⟶ V) (h : V ⟶ W) (σ : F.1.obj (op W)) :
    F.1.map (g ≫ h).op σ = F.1.map g.op (F.1.map h.op σ) := by
  rw [op_comp, F.1.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of supported sections from `X_V` to `X_{V'}`. -/
def restriction (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V' V : Y.Etale} (g : V' ⟶ V) :
    diagram f F V ⟶ Admissible.pullbackFunctor f g ⋙ diagram f F V' where
  app A :=
    AddCommGrpCat.ofHom
      { toFun := fun σ ↦
          ⟨(F.1.map (preimageHom f g A.ambient).op).hom σ.1,
            restriction_mem f F g A σ⟩
        map_zero' := by
          apply Subtype.ext
          exact map_zero (F.1.map (preimageHom f g A.ambient).op).hom
        map_add' := by
          intro σ τ
          apply Subtype.ext
          exact map_add (F.1.map (preimageHom f g A.ambient).op).hom _ _ }
  naturality {A B} h := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    change F.1.map (preimageHom f g B.ambient).op
        (F.1.map (homOfLE (baseChangeToSource f V) (leOfHom h).2).op σ.val) =
      F.1.map (homOfLE (baseChangeToSource f V')
        ((baseChangeSchemeMap f g).preimage_mono (leOfHom h).2)).op
        (F.1.map (preimageHom f g A.ambient).op σ.val)
    erw [← sheaf_map_comp_apply F, ← sheaf_map_comp_apply F]
    exact congrArg (fun k ↦ F.1.map k.op σ.val)
      (preimageHom_naturality f g (leOfHom h).2).symm

/-- Restriction to an étale base change computes by sheaf restriction on the
inverse-image ambient open. -/
theorem restriction_app_apply (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V' V : Y.Etale} (g : V' ⟶ V) (A : Admissible f V) (σ : sections f F A) :
    ((restriction f F g).app A σ).val =
      F.1.map (preimageHom f g A.ambient).op σ.val := rfl

/-- Restriction of supported sections is natural in admissible supports. -/
theorem restriction_naturality (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V' V : Y.Etale} (g : V' ⟶ V) {A B : Admissible f V} (h : A ⟶ B) :
    (diagram f F V).map h ≫ (restriction f F g).app B =
      (restriction f F g).app A ≫
        ((Admissible.pullbackFunctor f g ⋙ diagram f F V').map h) :=
  (restriction f F g).naturality h

/-- Restriction commutes with support enlargement, using the same section maps
as the colimit diagram. -/
theorem restriction_sectionsMap (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V' V : Y.Etale} (g : V' ⟶ V) {A B : Admissible f V} (h : A ≤ B)
    (σ : sections f F A) :
    (restriction f F g).app B (sectionsMap f F h σ) =
      sectionsMap f F (Admissible.pullback_mono f g h)
        ((restriction f F g).app A σ) :=
  ConcreteCategory.congr_hom
    ((restriction f F g).naturality (CategoryTheory.homOfLE h)) σ

/-- On each coprojection, the restriction map on the colimit is restriction of
the supported section followed by the pulled-back support's coprojection. -/
theorem restriction_colimit_ι
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V' V : Y.Etale} (g : V' ⟶ V) (A : Admissible f V) :
    colimit.ι (diagram f F V) A ≫
        (colimMap (restriction f F g) ≫
          colimit.pre (diagram f F V') (Admissible.pullbackFunctor f g)) =
      (restriction f F g).app A ≫
        colimit.ι (diagram f F V') (Admissible.pullback f g A) := by
  simp only [ι_colimMap_assoc, colimit.ι_pre]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of abelian sheaves induces a morphism of finite-support diagrams. -/
def mapDiagram {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    (V : Y.Etale) : diagram f F V ⟶ diagram f G V where
  app A :=
    AddCommGrpCat.ofHom
      { toFun := fun σ ↦
          ⟨(φ.hom.app (op (mk (A.ambient.ι ≫ baseChangeToSource f V)))).hom σ.1,
            by
              apply (mem_sections f G A _).2
              rintro _ ⟨x, hx, rfl⟩
              have hs := (mem_sections f F A σ.val).mp σ.property
                ⟨x, (abelianSheafSectionSupport_map_subset φ _ σ.val) hx, rfl⟩
              exact hs⟩
        map_zero' := by
          apply Subtype.ext
          exact map_zero (φ.hom.app (op (mk (A.ambient.ι ≫ baseChangeToSource f V)))).hom
        map_add' := by
          intro σ τ
          apply Subtype.ext
          exact map_add (φ.hom.app (op (mk (A.ambient.ι ≫ baseChangeToSource f V)))).hom _ _ }
  naturality {A B} h := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (φ.hom.naturality
        (FiniteSupportColimit.ambientHom f (leOfHom h)).op) σ.val

set_option backward.isDefEq.respectTransparency false in
/-- Sheaf morphisms commute with restriction of supported sections. -/
theorem restriction_mapDiagram
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    {V' V : Y.Etale} (g : V' ⟶ V) (A : Admissible f V) :
    (mapDiagram f φ V).app A ≫ (restriction f G g).app A =
      (restriction f F g).app A ≫ (mapDiagram f φ V').app (Admissible.pullback f g A) := by
  apply ConcreteCategory.hom_ext
  intro σ
  apply Subtype.ext
  exact (ConcreteCategory.congr_hom
    (φ.hom.naturality (preimageHom f g A.ambient).op) σ.val).symm

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along the identity induces the identity on the colimit. -/
theorem restriction_colimit_id
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale) :
    colimMap (restriction f F (𝟙 V)) ≫
        colimit.pre (diagram f F V) (Admissible.pullbackFunctor f (𝟙 V)) =
      𝟙 (colimit (diagram f F V)) := by
  apply colimit.hom_ext
  intro A
  let h : A ≤ Admissible.pullback f (𝟙 V) A := by
    constructor
    · intro x hx
      change x ∈ (A.subset : Set _) at hx
      change baseChangeSchemeMap f (𝟙 V) x ∈ (A.subset : Set _)
      rw [baseChangeSchemeMap_id]
      exact hx
    · intro x hx
      change baseChangeSchemeMap f (𝟙 V) x ∈ A.ambient at hx
      change x ∈ A.ambient
      rw [baseChangeSchemeMap_id] at hx
      exact hx
  have hr : (restriction f F (𝟙 V)).app A =
      (diagram f F V).map (CategoryTheory.homOfLE h) := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    change F.1.map (preimageHom f (𝟙 V) A.ambient).op σ.val =
      F.1.map (FiniteSupportColimit.ambientHom f h).op σ.val
    suffices heq : preimageHom f (𝟙 V) A.ambient =
        FiniteSupportColimit.ambientHom f h by
      exact congrArg (fun k ↦ F.1.map k.op σ.val) heq
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_mono A.ambient.ι).1
    change preimageSchemeHom f (𝟙 V) A.ambient ≫ A.ambient.ι =
      (baseChangeScheme f V).homOfLE h.2 ≫ A.ambient.ι
    calc
      preimageSchemeHom f (𝟙 V) A.ambient ≫ A.ambient.ι =
          (baseChangeSchemeMap f (𝟙 V) ⁻¹ᵁ A.ambient).ι ≫
            baseChangeSchemeMap f (𝟙 V) := IsOpenImmersion.lift_fac _ _ _
      _ = (baseChangeSchemeMap f (𝟙 V) ⁻¹ᵁ A.ambient).ι := by
        rw [baseChangeSchemeMap_id, Category.comp_id]
      _ = (baseChangeScheme f V).homOfLE h.2 ≫ A.ambient.ι :=
        (Scheme.homOfLE_ι (baseChangeScheme f V) h.2).symm
  simp only [Category.comp_id, ι_colimMap_assoc, colimit.ι_pre]
  rw [hr]
  exact colimit.w (diagram f F V) (CategoryTheory.homOfLE h)

set_option backward.isDefEq.respectTransparency false in
/-- Successive restrictions induce restriction along the composite on the colimit. -/
theorem restriction_colimit_comp
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V₁ V₂ V₃ : Y.Etale} (g : V₁ ⟶ V₂) (h : V₂ ⟶ V₃) :
    colimMap (restriction f F (g ≫ h)) ≫
        colimit.pre (diagram f F V₁) (Admissible.pullbackFunctor f (g ≫ h)) =
      (colimMap (restriction f F h) ≫
          colimit.pre (diagram f F V₂) (Admissible.pullbackFunctor f h)) ≫
        (colimMap (restriction f F g) ≫
          colimit.pre (diagram f F V₁) (Admissible.pullbackFunctor f g)) := by
  apply colimit.hom_ext
  intro A
  let k : Admissible.pullback f (g ≫ h) A ≤
      Admissible.pullback f g (Admissible.pullback f h A) := by
    constructor
    · intro x hx
      change baseChangeSchemeMap f (g ≫ h) x ∈ (A.subset : Set _) at hx
      change baseChangeSchemeMap f h (baseChangeSchemeMap f g x) ∈ (A.subset : Set _)
      simpa only [baseChangeSchemeMap_comp, Scheme.Hom.comp_apply] using hx
    · intro x hx
      change baseChangeSchemeMap f h (baseChangeSchemeMap f g x) ∈ A.ambient at hx
      change baseChangeSchemeMap f (g ≫ h) x ∈ A.ambient
      simpa only [baseChangeSchemeMap_comp, Scheme.Hom.comp_apply] using hx
  have hr : (restriction f F (g ≫ h)).app A ≫
        (diagram f F V₁).map (CategoryTheory.homOfLE k) =
      (restriction f F h).app A ≫
        (restriction f F g).app (Admissible.pullback f h A) := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    change F.1.map (FiniteSupportColimit.ambientHom f k).op
        (F.1.map (preimageHom f (g ≫ h) A.ambient).op σ.val) =
      F.1.map (preimageHom f g (Admissible.pullback f h A).ambient).op
        (F.1.map (preimageHom f h A.ambient).op σ.val)
    erw [← sheaf_map_comp_apply F, ← sheaf_map_comp_apply F]
    suffices heq : FiniteSupportColimit.ambientHom f k ≫
        preimageHom f (g ≫ h) A.ambient =
      preimageHom f g (Admissible.pullback f h A).ambient ≫
        preimageHom f h A.ambient by
      exact congrArg (fun k ↦ F.1.map k.op σ.val) heq
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_mono A.ambient.ι).1
    change ((baseChangeScheme f V₁).homOfLE k.2 ≫
        preimageSchemeHom f (g ≫ h) A.ambient) ≫ A.ambient.ι =
      (preimageSchemeHom f g (baseChangeSchemeMap f h ⁻¹ᵁ A.ambient) ≫
        preimageSchemeHom f h A.ambient) ≫ A.ambient.ι
    simp only [Category.assoc, preimageSchemeHom, IsOpenImmersion.lift_fac,
      baseChangeSchemeMap_comp]
    erw [Scheme.homOfLE_ι_assoc, IsOpenImmersion.lift_fac_assoc] <;>
      simp only [Category.assoc] <;> rfl
  simp only [Category.assoc, ι_colimMap_assoc, colimit.ι_pre_assoc, colimit.ι_pre]
  erw [← Category.assoc, ← hr, Category.assoc, colimit.w]

/-- The identity sheaf morphism induces the identity on finite-support
diagrams. -/
theorem mapDiagram_id (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (V : Y.Etale) :
    mapDiagram f (𝟙 F) V = 𝟙 (diagram f F V) :=
  by
    apply NatTrans.ext
    funext A
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    rfl

theorem mapDiagram_comp
    {F G H : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : F ⟶ G) (ψ : G ⟶ H) (V : Y.Etale) :
    mapDiagram f (φ ≫ ψ) V = mapDiagram f φ V ≫ mapDiagram f ψ V := by
  apply NatTrans.ext
  funext A
  apply ConcreteCategory.hom_ext
  intro σ
  apply Subtype.ext
  rfl

/-- A finite-support pair `(Z, s)` maps to the class of `s` in the colimit of
`H_Z(F)`. -/
def ofTerm (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (t : FiniteSupportTerm f F V) :=
  (colimit.ι (diagram f F V) (Admissible.ofTerm f t)).hom
    ⟨t.sec, t.mem_sectionsSupportedIn⟩

/-- The coprojection of a finite-support pair is the colimit coprojection of its
section. -/
theorem ofTerm_eq (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (t : FiniteSupportTerm f F V) :
    ofTerm f F V t =
      (colimit.ι (diagram f F V) (Admissible.ofTerm f t))
        ⟨t.sec, t.mem_sectionsSupportedIn⟩ :=
  rfl

/-- Enlarging the support of a section does not change its class in
`f_p! F(V)`. -/
theorem ofTerm_enlargement (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (V : Y.Etale) {A B : Admissible f V} (h : A ≤ B) (σ : sections f F A) :
    (colimit.ι (diagram f F V) B) (sectionsMap f F h σ) =
      (colimit.ι (diagram f F V) A) σ := by
  exact congrArg (fun k ↦ k σ) (colimit.w (diagram f F V) (CategoryTheory.homOfLE h))

/-- Sections that agree in a common refinement have the same colimit class.
The refinement is expressed in the existing support preorder. -/
theorem colimit_eq_of_common_refinement
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V : Y.Etale} {A B C : Admissible f V} (hA : A ≤ C) (hB : B ≤ C)
    (σ : sections f F A) (τ : sections f F B)
    (heq : sectionsMap f F hA σ = sectionsMap f F hB τ) :
    colimit.ι (diagram f F V) A σ = colimit.ι (diagram f F V) B τ := by
  rw [← ofTerm_enlargement f F V hA σ, heq, ofTerm_enlargement f F V hB τ]

/-- Adding sections with the same admissible support is preserved in
`f_p! F(V)`. -/
theorem ofTerm_add (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (A : Admissible f V) (σ τ : sections f F A) :
    (colimit.ι (diagram f F V) A) (σ + τ) =
      (colimit.ι (diagram f F V) A) σ + (colimit.ι (diagram f F V) A) τ :=
  map_add _ _ _

/-- A finite formal sum maps to the corresponding linear combination in the
colimit of `H_Z(F)`. -/
def ofFormalSum (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (s : FiniteSupportFormalSum f F V) :=
  FreeAbelianGroup.lift (ofTerm f F V) s

/-- The formal-sum comparison is the induced map from the free abelian group on
admissible pairs. -/
theorem ofFormalSum_eq (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (V : Y.Etale) (s : FiniteSupportFormalSum f F V) :
    ofFormalSum f F V s = FreeAbelianGroup.lift (ofTerm f F V) s :=
  rfl

end FiniteSupport

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]

set_option backward.isDefEq.respectTransparency false in
/-- The presheaf `f_p!` of abelian groups, sending `V` to the colimit of
`H_Z(F)` over admissible locally closed subsets of `|X_V|`. -/
def lowerShriekPresheaf :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj F :=
    { obj := fun V ↦ colimit (FiniteSupport.diagram f F V.unop)
      map := fun {V W} g ↦
        colimMap (FiniteSupport.restriction f F g.unop) ≫
          colimit.pre (FiniteSupport.diagram f F W.unop)
            (FiniteSupport.Admissible.pullbackFunctor f g.unop)
      map_id V := FiniteSupport.restriction_colimit_id f F V.unop
      map_comp g h := FiniteSupport.restriction_colimit_comp f F h.unop g.unop }
  map {F G} φ :=
    { app := fun V ↦ colimMap (FiniteSupport.mapDiagram f φ V.unop)
      naturality {V W} g := by
        apply colimit.hom_ext
        intro A
        change colimit.ι _ A ≫
            (colimMap (FiniteSupport.restriction f F g.unop) ≫
              colimit.pre (FiniteSupport.diagram f F W.unop)
                (FiniteSupport.Admissible.pullbackFunctor f g.unop)) ≫
            colimMap (FiniteSupport.mapDiagram f φ W.unop) =
          colimit.ι _ A ≫ colimMap (FiniteSupport.mapDiagram f φ V.unop) ≫
            (colimMap (FiniteSupport.restriction f G g.unop) ≫
              colimit.pre (FiniteSupport.diagram f G W.unop)
                (FiniteSupport.Admissible.pullbackFunctor f g.unop))
        simp only [Category.assoc, ι_colimMap_assoc, colimit.ι_pre_assoc, colimit.ι_pre]
        erw [ι_colimMap]
        erw [← Category.assoc, ← FiniteSupport.restriction_mapDiagram, Category.assoc] }
  map_id F := by
    apply NatTrans.ext
    funext V
    change colimMap (FiniteSupport.mapDiagram f (𝟙 F) V.unop) = 𝟙 _
    rw [FiniteSupport.mapDiagram_id]
    exact (colim (J := FiniteSupport.Admissible f V.unop)
      (C := AddCommGrpCat.{u})).map_id _
  map_comp φ ψ := by
    apply NatTrans.ext
    funext V
    change colimMap (FiniteSupport.mapDiagram f (φ ≫ ψ) V.unop) = _
    rw [FiniteSupport.mapDiagram_comp]
    exact (colim (J := FiniteSupport.Admissible f V.unop)
      (C := AddCommGrpCat.{u})).map_comp _ _

/-- Evaluating the compact-support presheaf at `V` is the colimit of `H_Z(F)`
over admissible supports on `X_V`. -/
theorem lowerShriekPresheaf_obj_colimit
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale) :
    ((lowerShriekPresheaf f).obj F).obj (op V) =
      colimit (FiniteSupport.diagram f F V) :=
  rfl

/-- The compact-support presheaf restricts a supported-section generator by
pulling back its support and restricting its ambient section. -/
theorem lowerShriekPresheaf_map_ι
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V' V : Y.Etale} (g : V' ⟶ V) (A : FiniteSupport.Admissible f V)
    (σ : FiniteSupport.sections f F A) :
    ((lowerShriekPresheaf f).obj F).map g.op
        (colimit.ι (FiniteSupport.diagram f F V) A σ) =
      colimit.ι (FiniteSupport.diagram f F V')
        (FiniteSupport.Admissible.pullback f g A)
        ((FiniteSupport.restriction f F g).app A σ) :=
  ConcreteCategory.congr_hom (FiniteSupport.restriction_colimit_ι f F g A) σ

/-- Restriction of a geometric finite-support representative computes in the
same colimit; changing to a common ambient presentation can then use
`FiniteSupport.colimit_eq_of_common_refinement`. -/
theorem lowerShriekPresheaf_map_ofTerm
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V' V : Y.Etale} (g : V' ⟶ V) (t : FiniteSupportTerm f F V) :
    ((lowerShriekPresheaf f).obj F).map g.op (FiniteSupport.ofTerm f F V t) =
      colimit.ι (FiniteSupport.diagram f F V')
        (FiniteSupport.Admissible.pullback f g (FiniteSupport.Admissible.ofTerm f t))
        ((FiniteSupport.restriction f F g).app (FiniteSupport.Admissible.ofTerm f t)
          ⟨t.sec, t.mem_sectionsSupportedIn⟩) :=
  lowerShriekPresheaf_map_ι f F g (FiniteSupport.Admissible.ofTerm f t) _

end AlgebraicGeometry.Scheme.Etale

end
