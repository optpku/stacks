module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.Whiskering
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.Properties

/-!
# Compact-support direct image for étale sheaves of modules

The functor `f_!` on sheaves of `Λ`-modules, obtained by sheafifying the
colimit of supported module sections `H_Z(F)` over admissible locally closed
subsets of `|X_V|`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
variable (Λ : Type u) [Ring Λ]
variable [X.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [Y.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]

/-- The underlying abelian étale sheaf of a sheaf of `Λ`-modules. -/
def etaleModuleForget {S : Scheme.{u}}
    [S.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :
    Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  (sheafCompose S.smallEtaleTopology
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).obj F

/-- Forgetting coefficients is `sheafCompose` of `forget₂`. -/
theorem etaleModuleForget_obj {S : Scheme.{u}}
    [S.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :
    etaleModuleForget Λ F =
      (sheafCompose S.smallEtaleTopology
        (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).obj F :=
  rfl

/-- The image of a module section in the underlying abelian étale sheaf. -/
def forgetModuleSection {S : Scheme.{u}}
    [S.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) {U : S.Etale}
    (σ : F.1.obj (op U)) : (etaleModuleForget Λ F).1.obj (op U) :=
  ((forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map (𝟙 (F.1.obj (op U)))).hom σ

/-- Forgetting a module section applies `forget₂` on the identity of the section
module. -/
theorem forgetModuleSection_eq {S : Scheme.{u}}
    [S.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) {U : S.Etale}
    (σ : F.1.obj (op U)) :
    forgetModuleSection Λ F σ =
      ((forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        (𝟙 (F.1.obj (op U)))).hom σ :=
  rfl

/-- The `Λ`-submodule `H_Z(F)` of sections of an étale sheaf of modules whose
support lies in a locally closed subset `Z` that is closed in the ambient open
`U`. -/
def moduleSectionsSupportedIn
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) {W : Scheme.{u}}
    (hW : W ⟶ X) [Etale hW] (Z : LocallyCloseds W) (U : W.Opens)
    (h_subset : (Z : Set W) ⊆ U)
    (h_closed : IsClosed (U.ι ⁻¹' (Z : Set W))) :
    Submodule Λ (F.1.obj (op (mk (U.ι ≫ hW)))) where
  carrier :=
    {σ |
      U.ι ''
          (abelianSheafSectionSupport (etaleModuleForget Λ F)
            (mk (U.ι ≫ hW)) (forgetModuleSection Λ F σ) :
            Set (mk (U.ι ≫ hW)).left) ⊆
        (Z : Set W)}
  zero_mem' := sorry
  add_mem' := sorry
  smul_mem' := sorry

/-- Membership in the module-valued `H_Z(F)` is containment of the image of the
étale section support in `Z`. -/
theorem mem_moduleSectionsSupportedIn_iff
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) {W : Scheme.{u}}
    (hW : W ⟶ X) [Etale hW] (Z : LocallyCloseds W) (U : W.Opens)
    (h_subset : (Z : Set W) ⊆ U)
    (h_closed : IsClosed (U.ι ⁻¹' (Z : Set W)))
    (σ : F.1.obj (op (mk (U.ι ≫ hW)))) :
    σ ∈ moduleSectionsSupportedIn Λ F hW Z U h_subset h_closed ↔
      U.ι ''
          (abelianSheafSectionSupport (etaleModuleForget Λ F)
            (mk (U.ι ≫ hW)) (forgetModuleSection Λ F σ) :
            Set (mk (U.ι ≫ hW)).left) ⊆
        (Z : Set W) :=
  Iff.rfl

namespace FiniteSupport

/-- The module `H_Z(F)` of supported sections, as an object of `ModuleCat Λ`. -/
def moduleSections (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    {V : Y.Etale} (A : Admissible f V) : ModuleCat.{u} Λ :=
  ModuleCat.of Λ
    (moduleSectionsSupportedIn Λ F (baseChangeToSource f V) A.subset A.ambient
      A.subset_le_ambient A.isClosed_in_ambient)

/-- The compact-support module associated to an admissible support is `H_Z(F)`. -/
theorem moduleSections_eq (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    {V : Y.Etale} (A : Admissible f V) :
    moduleSections f Λ F A =
      ModuleCat.of Λ
        (moduleSectionsSupportedIn Λ F (baseChangeToSource f V) A.subset
          A.ambient A.subset_le_ambient A.isClosed_in_ambient) :=
  rfl

/-- Restriction of supported module sections along an inequality of admissible
supports. -/
def moduleSectionsMap (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    {V : Y.Etale} {A B : Admissible f V} (h : A ≤ B) :
    moduleSections f Λ F A ⟶ moduleSections f Λ F B :=
  ModuleCat.ofHom <|
    LinearMap.restrict (F.1.map (homOfLE (baseChangeToSource f V) h.2).op).hom
      (fun _ _ ↦ sorry)

/-- The diagram of `Λ`-modules `Z ↦ H_Z(F)` indexed by admissible supports on
`X_V`. -/
def moduleDiagram (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (V : Y.Etale) : Admissible f V ⥤ ModuleCat.{u} Λ where
  obj := moduleSections f Λ F
  map h := moduleSectionsMap f Λ F (leOfHom h)
  map_id := sorry
  map_comp := sorry

/-- The finite-support module diagram evaluates as `H_Z(F)` at an admissible
support. -/
theorem moduleDiagram_obj (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (V : Y.Etale) (A : Admissible f V) :
    (moduleDiagram f Λ F V).obj A = moduleSections f Λ F A :=
  rfl

/-- Restriction of supported module sections from `X_V` to `X_{V'}`. -/
def moduleRestriction (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    {V' V : Y.Etale} (g : V' ⟶ V) :
    moduleDiagram f Λ F V ⟶
      Admissible.pullbackFunctor f g ⋙ moduleDiagram f Λ F V' where
  app A :=
    ModuleCat.ofHom <|
      LinearMap.restrict (F.1.map (preimageHom f g A.ambient).op).hom
        (fun _ _ ↦ sorry)
  naturality := sorry

/-- A morphism of étale sheaves of modules induces a morphism of finite-support
module diagrams. -/
def moduleMapDiagram {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)}
    (φ : F ⟶ G) (V : Y.Etale) :
    moduleDiagram f Λ F V ⟶ moduleDiagram f Λ G V where
  app A :=
    ModuleCat.ofHom <|
      LinearMap.restrict
        (φ.hom.app (op (mk (A.ambient.ι ≫ baseChangeToSource f V)))).hom
        (fun _ _ ↦ sorry)
  naturality := sorry

/-- Forgetting coefficients on supported module sections lands in the abelian
`H_Z`. -/
def moduleSections_forget (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    {V : Y.Etale} (A : Admissible f V) :
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).obj
        (moduleSections f Λ F A) ⟶
      sections f (etaleModuleForget Λ F) A :=
  AddCommGrpCat.ofHom
    { toFun := fun
        (σ : moduleSectionsSupportedIn Λ F (baseChangeToSource f V) A.subset
            A.ambient A.subset_le_ambient A.isClosed_in_ambient) ↦
        ⟨σ.1, (mem_sectionsSupportedIn_iff (etaleModuleForget Λ F)
          (baseChangeToSource f V) A.subset A.ambient
          A.subset_le_ambient A.isClosed_in_ambient σ.1).2 σ.2⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

/-- Forgetting scalars leaves supported sections unchanged. The inverse keeps
the section and its support condition, and restores the existing module carrier. -/
def moduleSections_forgetIso (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    {V : Y.Etale} (A : Admissible f V) :
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).obj
        (moduleSections f Λ F A) ≅
      sections f (etaleModuleForget Λ F) A where
  hom := moduleSections_forget f Λ F A
  inv := AddCommGrpCat.ofHom
    { toFun := fun τ ↦
        ⟨τ.1, (mem_sectionsSupportedIn_iff (etaleModuleForget Λ F)
          (baseChangeToSource f V) A.subset A.ambient
          A.subset_le_ambient A.isClosed_in_ambient τ.1).1 τ.2⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  hom_inv_id := by ext σ; rfl
  inv_hom_id := by ext τ; rfl

/-- Forgetting coefficients is natural in admissible supports. -/
def moduleDiagram_forget (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (V : Y.Etale) :
    moduleDiagram f Λ F V ⋙ forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u} ⟶
      diagram f (etaleModuleForget Λ F) V where
  app A := moduleSections_forget f Λ F A
  naturality := by intro A B h; ext σ; rfl

/-- The supported-section isomorphisms commute with restriction of supports. -/
def moduleDiagram_forgetIso (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (V : Y.Etale) :
    moduleDiagram f Λ F V ⋙ forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u} ≅
      diagram f (etaleModuleForget Λ F) V :=
  NatIso.ofComponents (moduleSections_forgetIso f Λ F)
    (fun h ↦ (moduleDiagram_forget f Λ F V).naturality h)

end FiniteSupport

/-- The presheaf `f_{p!}` of `Λ`-modules, sending `V` to the colimit of
`H_Z(F)` over admissible locally closed subsets of `|X_V|`. -/
def lowerShriekModulePresheaf :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⥤
      Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ where
  obj F :=
    { obj := fun V ↦ colimit (FiniteSupport.moduleDiagram f Λ F V.unop)
      map := fun {V W} g ↦
        colimMap (FiniteSupport.moduleRestriction f Λ F g.unop) ≫
          colimit.pre (FiniteSupport.moduleDiagram f Λ F W.unop)
            (FiniteSupport.Admissible.pullbackFunctor f g.unop)
      map_id := sorry
      map_comp := sorry }
  map {F G} φ :=
    { app := fun V ↦ colimMap (FiniteSupport.moduleMapDiagram f Λ φ V.unop)
      naturality := sorry }
  map_id := sorry
  map_comp := sorry

/-- Evaluating the compact-support module presheaf at `V` is the colimit of
`H_Z(F)` over admissible supports on `X_V`. -/
theorem lowerShriekModulePresheaf_obj_colimit
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (V : Y.Etale) :
    ((lowerShriekModulePresheaf f Λ).obj F).obj (op V) =
      colimit (FiniteSupport.moduleDiagram f Λ F V) :=
  rfl

/-- Forgetting coefficients on the compact-support module presheaf lands in the
abelian compact-support presheaf. -/
def lowerShriekModulePresheaf_forget
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (lowerShriekModulePresheaf f Λ).obj F ⋙
        forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u} ⟶
      (lowerShriekPresheaf f).obj (etaleModuleForget Λ F) where
  app V :=
    (preservesColimitIso (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
          (FiniteSupport.moduleDiagram f Λ F V.unop)).hom ≫
      colimMap (FiniteSupport.moduleDiagram_forget f Λ F V.unop)
  naturality := sorry

/-- Forgetting scalars commutes with the colimit of supported sections. Both
directions are induced by the supported-section isomorphism. -/
def lowerShriekModulePresheaf_forgetIso
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (lowerShriekModulePresheaf f Λ).obj F ⋙
        forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u} ≅
      (lowerShriekPresheaf f).obj (etaleModuleForget Λ F) :=
  NatIso.ofComponents
    (fun V ↦
      preservesColimitIso (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
          (FiniteSupport.moduleDiagram f Λ F V.unop) ≪≫
        colim.mapIso (FiniteSupport.moduleDiagram_forgetIso f Λ F V.unop))
    (fun g ↦ (lowerShriekModulePresheaf_forget f Λ F).naturality g)

variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]

/-- The direct image with compact support `f_!` on étale sheaves of `Λ`-modules,
obtained by sheafifying the module-valued presheaf `f_{p!}`. -/
def lowerShriekModule :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⥤
      Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ) :=
  lowerShriekModulePresheaf f Λ ⋙
    presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)

/-- Evaluating `f_!` on sheaves of `Λ`-modules sheafifies the compact-support
presheaf `f_{p!}`. -/
theorem lowerShriekModule_obj
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (lowerShriekModule f Λ).obj F =
      (presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)).obj
        ((lowerShriekModulePresheaf f Λ).obj F) :=
  rfl

/-- The actual sheaf stalk germ of a compactly supported module section,
through its colimit coprojection and the sheafification unit. -/
def lowerShriekModuleSectionToStalk (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (V : Y.Etale)
    (v : (GeometricPoint.toSmallEtalePoint ybar).fiber.obj V)
    (A : FiniteSupport.Admissible f V) :
    FiniteSupport.moduleSections f Λ F A ⟶
      (GeometricPoint.toSmallEtalePoint ybar).sheafFiber.obj
        ((lowerShriekModule f Λ).obj F) :=
  colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A ≫
    (toSheafify Y.smallEtaleTopology ((lowerShriekModulePresheaf f Λ).obj F)).app (op V) ≫
    (GeometricPoint.toSmallEtalePoint ybar).toPresheafFiber V v
      ((lowerShriekModule f Λ).obj F).1

variable [Y.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]

/-- The comparison morphism from the underlying abelian sheaf of `f_! F` to the
abelian compact-support image of the underlying abelian sheaf of `F`. -/
def lowerShriekModule_forgetHom
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    etaleModuleForget Λ ((lowerShriekModule f Λ).obj F) ⟶
      (lowerShriek f).obj (etaleModuleForget Λ F) :=
  (sheafComposeNatIso Y.smallEtaleTopology
        (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
        (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ))
        (sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u})).inv.app
      ((lowerShriekModulePresheaf f Λ).obj F) ≫
    (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
      (lowerShriekModulePresheaf_forget f Λ F)

/-- Sheafifying the explicit supported-section comparison gives the forgetful
isomorphism, including its inverse. -/
def lowerShriekModule_forgetHomIso
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    etaleModuleForget Λ ((lowerShriekModule f Λ).obj F) ≅
      (lowerShriek f).obj (etaleModuleForget Λ F) :=
  (sheafComposeNatIso Y.smallEtaleTopology
        (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
        (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ))
        (sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u})).symm.app
      ((lowerShriekModulePresheaf f Λ).obj F) ≪≫
    (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).mapIso
      (lowerShriekModulePresheaf_forgetIso f Λ F)

/-- The forgetful comparison of compact-support functors is an isomorphism. -/
instance lowerShriekModule_forgetHom_isIso
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    IsIso (lowerShriekModule_forgetHom f Λ F) :=
  Iso.isIso_hom (lowerShriekModule_forgetHomIso f Λ F)

/-- Forgetting from `Λ`-modules to abelian groups intertwines the compact-support
functors. -/
def lowerShriekModule_forget
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    etaleModuleForget Λ ((lowerShriekModule f Λ).obj F) ≅
      (lowerShriek f).obj (etaleModuleForget Λ F) :=
  lowerShriekModule_forgetHomIso f Λ F

/-- The forward map of `lowerShriekModule_forget` is the constructed forgetful
comparison. -/
theorem lowerShriekModule_forget_hom
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (lowerShriekModule_forget f Λ F).hom =
      lowerShriekModule_forgetHom f Λ F :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the sheafification unit gives the unit followed by the
supported-section comparison. -/
theorem lowerShriekModule_forgetHom_unit
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    Functor.whiskerRight
        (toSheafify Y.smallEtaleTopology ((lowerShriekModulePresheaf f Λ).obj F))
        (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ≫
      (lowerShriekModule_forgetHom f Λ F).hom =
    lowerShriekModulePresheaf_forget f Λ F ≫
      toSheafify Y.smallEtaleTopology
        ((lowerShriekPresheaf f).obj (etaleModuleForget Λ F)) := by
  change (Functor.whiskerRight
      (toSheafify Y.smallEtaleTopology ((lowerShriekModulePresheaf f Λ).obj F))
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ≫
    (sheafifyComposeIso Y.smallEtaleTopology
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
      ((lowerShriekModulePresheaf f Λ).obj F)).inv) ≫
    sheafifyMap Y.smallEtaleTopology (lowerShriekModulePresheaf_forget f Λ F) = _
  rw [sheafComposeIso_inv_fac]
  exact (toSheafify_naturality Y.smallEtaleTopology
    (lowerShriekModulePresheaf_forget f Λ F)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The presheaf forgetful comparison preserves the chosen supported section. -/
theorem lowerShriekModulePresheaf_forget_coprojection
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (V : Y.Etale)
    (A : FiniteSupport.Admissible f V) :
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        (colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A) ≫
      (lowerShriekModulePresheaf_forget f Λ F).app (op V) =
    FiniteSupport.moduleSections_forget f Λ F A ≫
      colimit.ι (FiniteSupport.diagram f (etaleModuleForget Λ F) V) A := by
  change (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
      (colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A) ≫
    (preservesColimitIso (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
      (FiniteSupport.moduleDiagram f Λ F V)).hom ≫
      colimMap (FiniteSupport.moduleDiagram_forget f Λ F V) = _
  rw [← Category.assoc, ι_preservesColimitIso_hom, colimMap_eq, colimit.ι_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a supported class keeps the pulled-back support and restricted
section in the module colimit. -/
theorem lowerShriekModulePresheaf_restrict_ι
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    {V W : Y.Etale} (a : W ⟶ V) (A : FiniteSupport.Admissible f V) :
    colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A ≫
        ((lowerShriekModulePresheaf f Λ).obj F).map a.op =
      (FiniteSupport.moduleRestriction f Λ F a).app A ≫
        colimit.ι (FiniteSupport.moduleDiagram f Λ F W)
          (FiniteSupport.Admissible.pullback f a A) := by
  change colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A ≫
    colimMap (FiniteSupport.moduleRestriction f Λ F a) ≫
      colimit.pre (FiniteSupport.moduleDiagram f Λ F W)
        (FiniteSupport.Admissible.pullbackFunctor f a) = _
  rw [colimMap_eq, colimit.ι_map_assoc]
  simp
  rfl

/-- The functorial forgetful comparison of compact-support functors, assembled
from the objectwise isomorphisms `lowerShriekModule_forget`. -/
def lowerShriekModule_forgetNatTrans :
    lowerShriekModule f Λ ⋙
        sheafCompose Y.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ⟶
      sheafCompose X.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ⋙
        lowerShriek f where
  app F := (lowerShriekModule_forget f Λ F).hom
  naturality := sorry

/-- The supported-section comparison and its explicit inverse are natural in
the coefficient sheaf. -/
def lowerShriekModule_forgetNatIso :
    lowerShriekModule f Λ ⋙
        sheafCompose Y.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ≅
      sheafCompose X.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ⋙
        lowerShriek f :=
  NatIso.ofComponents (lowerShriekModule_forget f Λ)
    (fun φ ↦ (lowerShriekModule_forgetNatTrans f Λ).naturality φ)

/-- The lower forgetful comparison of compact-support functors is an
isomorphism. -/
instance lowerShriekModule_forgetNatTrans_isIso :
    IsIso (lowerShriekModule_forgetNatTrans f Λ) :=
  Iso.isIso_hom (lowerShriekModule_forgetNatIso f Λ)


/-- Forgetting module coefficients on étale sheaves is a left adjoint. The
coefficient forgetful functor preserves colimits, so the special adjoint functor
theorem supplies its right adjoint; the adjunction restricts to sheaves because
both functors preserve sheaves. -/
theorem etaleModuleForgetFunctor_isLeftAdjoint (S : Scheme.{u})
    [S.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})] :
    (sheafCompose S.smallEtaleTopology
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).IsLeftAdjoint := by
  let U := forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}
  letI : U.IsLeftAdjoint :=
    isLeftAdjoint_of_preservesColimits_of_isSeparating
      (isSeparator_separator (ModuleCat.{u} Λ)) U
  let R := U.rightAdjoint
  letI : R.IsRightAdjoint := (Adjunction.ofIsLeftAdjoint U).isRightAdjoint
  exact (Adjunction.restrictFullyFaithful
    ((Adjunction.ofIsLeftAdjoint U).whiskerRight S.Etaleᵒᵖ)
    (fullyFaithfulSheafToPresheaf S.smallEtaleTopology (ModuleCat.{u} Λ))
    (fullyFaithfulSheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u})
    (L := sheafCompose S.smallEtaleTopology U)
    (R := sheafCompose S.smallEtaleTopology R) (Iso.refl _) (Iso.refl _)).isLeftAdjoint

omit [Y.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})] in
/-- Compact-support direct image on module sheaves preserves small colimits.
The forgetful functor preserves and reflects them, and the supported-section
comparison identifies the underlying functor with abelian compact support. -/
instance lowerShriekModule_preservesColimits [LocallyOfFiniteType f] :
    PreservesColimitsOfSize.{u, u} (lowerShriekModule f Λ) := by
  let U := forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}
  letI : U.IsLeftAdjoint :=
    isLeftAdjoint_of_preservesColimits_of_isSeparating
      (isSeparator_separator (ModuleCat.{u} Λ)) U
  letI : Y.smallEtaleTopology.PreservesSheafification U :=
    Sheaf.preservesSheafification_of_adjunction Y.smallEtaleTopology
      (Adjunction.ofIsLeftAdjoint U)
  let UX := sheafCompose X.smallEtaleTopology U
  let UY := sheafCompose Y.smallEtaleTopology U
  letI : UX.IsLeftAdjoint := etaleModuleForgetFunctor_isLeftAdjoint Λ X
  letI : UY.IsLeftAdjoint := etaleModuleForgetFunctor_isLeftAdjoint Λ Y
  letI : HasColimitsOfSize.{u, u}
      (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    IsGrothendieckAbelian.hasColimits _
  letI : ReflectsColimitsOfSize.{u, u} UY :=
    reflectsColimits_of_reflectsIsomorphisms
  letI : PreservesColimitsOfSize.{u, u} UX := inferInstance
  let hAb : HasColimitsOfSize.{u, u}
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    IsGrothendieckAbelian.hasColimits _
  letI : HasCoproducts.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    fun I ↦ hAb.has_colimits_of_shape (Discrete I)
  letI : PreservesColimitsOfSize.{u, u} (lowerShriek f) :=
    preservesColimits_of_preservesCoequalizers_and_coproducts (lowerShriek f)
  letI : PreservesColimitsOfSize.{u, u} (lowerShriekModule f Λ ⋙ UY) :=
    preservesColimits_of_natIso (lowerShriekModule_forgetNatIso f Λ).symm
  exact preservesColimits_of_reflects_of_preserves (lowerShriekModule f Λ) UY


open AlgebraicGeometry.Scheme.GeometricPoint

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency false in
/-- A module germ becomes the same abelian germ after forgetting scalars. -/
theorem etaleModuleSheafGerm_forget {S : Scheme.{u}}
    [S.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
    (p : GeometricPoint S) (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))
    (V : S.Etale) (v : (toSmallEtalePoint p).fiber.obj V) :
    (toSmallEtalePoint p).toPresheafFiber V v (etaleModuleForget Λ F).1 ≫
        ((toSmallEtalePoint p).sheafFiberCompIso
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).hom.app F =
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        ((toSmallEtalePoint p).toPresheafFiber V v F.1) := by
  change (toSmallEtalePoint p).toPresheafFiber V v
      (F.1 ⋙ forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ≫
      ((toSmallEtalePoint p).presheafFiberCompIso
        (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).hom.app F.1 = _
  exact (toSmallEtalePoint p).toPresheafFiber_presheafFiberCompIso_hom_app
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) V v F.1

/-- The inverse coefficient comparison recovers the original abelian germ. -/
@[reassoc]
theorem etaleModuleSheafGerm_forget_inv {S : Scheme.{u}}
    [S.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
    (p : GeometricPoint S) (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))
    (V : S.Etale) (v : (toSmallEtalePoint p).fiber.obj V) :
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        ((toSmallEtalePoint p).toPresheafFiber V v F.1) ≫
      ((toSmallEtalePoint p).sheafFiberCompIso
        (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).inv.app F =
    (toSmallEtalePoint p).toPresheafFiber V v (etaleModuleForget Λ F).1 := by
  rw [← etaleModuleSheafGerm_forget Λ p F V v, Category.assoc,
    Iso.hom_inv_id_app]
  exact Category.comp_id _

/-- The coproduct of module stalks over the same-field geometric fibre. -/
def moduleStalkCoproduct (f : X ⟶ Y) (Λ : Type u) [Ring Λ] (ybar : GeometricPoint Y) :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⥤ ModuleCat.{u} Λ where
  obj F := ∐ fun x : Fiber f ybar ↦ (toSmallEtalePoint x.point).sheafFiber.obj F
  map φ := Limits.Sigma.map fun x : Fiber f ybar ↦ (toSmallEtalePoint x.point).sheafFiber.map φ
  map_id F := by
    apply Sigma.hom_ext
    intro x
    simp
  map_comp φ ψ := by
    apply Sigma.hom_ext
    intro x
    simp

/-- Forgetting coefficients commutes with the coproduct of geometric stalks. -/
def moduleStalkCoproductForgetIso (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).obj
        ((moduleStalkCoproduct f Λ ybar).obj F) ≅
      (abelianStalkCoproduct f ybar).obj (etaleModuleForget Λ F) :=
  PreservesCoproduct.iso (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) _ ≪≫
    Sigma.mapIso fun x : Fiber f ybar ↦
      ((toSmallEtalePoint x.point).sheafFiberCompIso
        (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).symm.app F

/-- Forgetting coefficients on the actual compact-support stalk. Both maps
come from preservation of stalk colimits and the supported-section comparison. -/
def lowerShriekModuleStalkForgetIso (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).obj
        ((toSmallEtalePoint ybar).sheafFiber.obj ((lowerShriekModule f Λ).obj F)) ≅
      (toSmallEtalePoint ybar).sheafFiber.obj
        ((lowerShriek f).obj (etaleModuleForget Λ F)) :=
  ((toSmallEtalePoint ybar).sheafFiberCompIso
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).symm.app
        ((lowerShriekModule f Λ).obj F) ≪≫
    (toSmallEtalePoint ybar).sheafFiber.mapIso (lowerShriekModule_forget f Λ F)

/-- The actual compact-support stalk comparison commutes with the unit on
module presheaf sections, before identifying any fibre summand. -/
theorem lowerShriekModuleStalkForgetIso_unit_germ (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (V : Y.Etale)
    (v : (toSmallEtalePoint ybar).fiber.obj V) :
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        ((toSheafify Y.smallEtaleTopology
          ((lowerShriekModulePresheaf f Λ).obj F)).app (op V) ≫
          (toSmallEtalePoint ybar).toPresheafFiber V v
            ((lowerShriekModule f Λ).obj F).1) ≫
      (lowerShriekModuleStalkForgetIso f Λ ybar F).hom =
    (lowerShriekModulePresheaf_forget f Λ F).app (op V) ≫
      (toSheafify Y.smallEtaleTopology
        ((lowerShriekPresheaf f).obj (etaleModuleForget Λ F))).app (op V) ≫
      (toSmallEtalePoint ybar).toPresheafFiber V v
        ((lowerShriek f).obj (etaleModuleForget Λ F)).1 := by
  simp only [Functor.map_comp, lowerShriekModuleStalkForgetIso,
    Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Category.assoc]
  erw [etaleModuleSheafGerm_forget_inv_assoc Λ ybar
    ((lowerShriekModule f Λ).obj F) V v]
  simp only [Functor.mapIso_hom]
  erw [(toSmallEtalePoint ybar).toPresheafFiber_naturality
    (lowerShriekModule_forget f Λ F).hom.hom V v]
  simp only [← Category.assoc]
  have h := NatTrans.congr_app (lowerShriekModule_forgetHom_unit f Λ F) (op V)
  exact congrArg (fun k ↦ k ≫ (toSmallEtalePoint ybar).toPresheafFiber V v
    ((lowerShriek f).obj (etaleModuleForget Λ F)).1) h

variable [LocallyOfFiniteType f]

/-- The underlying additive comparison is the existing germ-sum map, transported
through the two explicit coefficient-forgetting isomorphisms. -/
def lowerShriekModuleStalkComparisonAb (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).obj
        ((toSmallEtalePoint ybar).sheafFiber.obj ((lowerShriekModule f Λ).obj F)) ⟶
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).obj
        ((moduleStalkCoproduct f Λ ybar).obj F) :=
  (lowerShriekModuleStalkForgetIso f Λ ybar F).hom ≫
    (lowerShriekStalkIso f ybar).hom.app (etaleModuleForget Λ F) ≫
    (moduleStalkCoproductForgetIso f Λ ybar F).inv

/-- The coproduct forgetful comparison on a specified summand. -/
@[reassoc]
theorem moduleStalkCoproductForgetIso_ι (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (x : Fiber f ybar) :
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        (Sigma.ι (fun x : Fiber f ybar ↦ (toSmallEtalePoint x.point).sheafFiber.obj F) x) ≫
      (moduleStalkCoproductForgetIso f Λ ybar F).hom =
    ((toSmallEtalePoint x.point).sheafFiberCompIso
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).inv.app F ≫
      Sigma.ι (fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).sheafFiber.obj (etaleModuleForget Λ F)) x := by
  let U := forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}
  have hp : (PreservesCoproduct.iso U (fun x : Fiber f ybar ↦
      (toSmallEtalePoint x.point).sheafFiber.obj F)).hom =
      inv (sigmaComparison U (fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).sheafFiber.obj F)) := by
    simp only [← PreservesCoproduct.inv_hom, IsIso.Iso.inv_inv]
  unfold moduleStalkCoproductForgetIso
  simp only [Iso.trans_hom, ← Category.assoc]
  rw [hp, map_ι_comp_inv_sigmaComparison, Sigma.ι_mapIso_hom]
  rfl

/-- A finite sum of module germs on the fixed support chart, before imposing
the supported-section condition. -/
def moduleSupportGermSum (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : FiniteSupport.Admissible f V) :
    F.1.obj (op (supportGermEtale f A)) ⟶
      (moduleStalkCoproduct f Λ ybar).obj F :=
  ∑ x ∈ (supportGermPoints f ybar v A).attach,
    (toSmallEtalePoint x.1.point).toPresheafFiber
      (supportGermEtale f A) (supportGermLift f ybar v A x) F.1 ≫
      Sigma.ι (fun x : Fiber f ybar ↦ (toSmallEtalePoint x.point).sheafFiber.obj F) x.1

/-- The supported germ sum as an actual module-linear map. -/
def moduleSupportToCoproduct (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : FiniteSupport.Admissible f V) :
    FiniteSupport.moduleSections f Λ F A ⟶ (moduleStalkCoproduct f Λ ybar).obj F :=
  ModuleCat.ofHom (moduleSectionsSupportedIn Λ F (baseChangeToSource f V)
    A.subset A.ambient A.subset_le_ambient A.isClosed_in_ambient).subtype ≫
      moduleSupportGermSum f Λ ybar F v A

omit [Y.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
  [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
  [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
  [Y.smallEtaleTopology.PreservesSheafification
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})] in
/-- The linear comparison is the finite sum of the fixed ambient germs. -/
theorem moduleSupportToCoproduct_apply (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : FiniteSupport.Admissible f V)
    (σ : FiniteSupport.moduleSections f Λ F A) :
    (moduleSupportToCoproduct f Λ ybar F v A).hom σ =
      ∑ x ∈ (supportGermPoints f ybar v A).attach,
        (Sigma.ι (fun x : Fiber f ybar ↦
          (toSmallEtalePoint x.point).sheafFiber.obj F) x.1).hom
          (((toSmallEtalePoint x.1.point).toPresheafFiber
            (supportGermEtale f A) (supportGermLift f ybar v A x) F.1).hom σ.1) := by
  change (∑ x ∈ (supportGermPoints f ybar v A).attach,
    (toSmallEtalePoint x.1.point).toPresheafFiber
      (supportGermEtale f A) (supportGermLift f ybar v A x) F.1 ≫
      Sigma.ι (fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).sheafFiber.obj F) x.1) σ.1 = _
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  rfl

/-- The new linear germ sum has exactly the old additive germ-sum formula. -/
@[reassoc]
theorem moduleSupportToCoproduct_forget (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : FiniteSupport.Admissible f V) :
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        (moduleSupportToCoproduct f Λ ybar F v A) ≫
      (moduleStalkCoproductForgetIso f Λ ybar F).hom =
    FiniteSupport.moduleSections_forget f Λ F A ≫
      supportToCoproduct f ybar (etaleModuleForget Λ F) v A := by
  classical
  apply ConcreteCategory.hom_ext
  intro σ
  simp only [ConcreteCategory.comp_apply, supportToCoproduct_sum_germs]
  change (moduleStalkCoproductForgetIso f Λ ybar F).hom
    ((∑ x ∈ (supportGermPoints f ybar v A).attach,
      (toSmallEtalePoint x.1.point).toPresheafFiber
        (supportGermEtale f A) (supportGermLift f ybar v A x) F.1 ≫
        Sigma.ι (fun x : Fiber f ybar ↦
          (toSmallEtalePoint x.point).sheafFiber.obj F) x.1) σ.1) = _
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  let g := (toSmallEtalePoint x.1.point).toPresheafFiber
    (supportGermEtale f A) (supportGermLift f ybar v A x) F.1
  have hι := ConcreteCategory.congr_hom
    (moduleStalkCoproductForgetIso_ι f Λ ybar F x.1) (g.hom σ.1)
  change (moduleStalkCoproductForgetIso f Λ ybar F).hom
    ((Sigma.ι (fun x : Fiber f ybar ↦
      (toSmallEtalePoint x.point).sheafFiber.obj F) x.1).hom (g.hom σ.1)) =
      (Sigma.ι (fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).sheafFiber.obj (etaleModuleForget Λ F)) x.1)
        (((toSmallEtalePoint x.1.point).sheafFiberCompIso
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).inv.app F (g.hom σ.1)) at hι
  change (moduleStalkCoproductForgetIso f Λ ybar F).hom
    ((Sigma.ι (fun x : Fiber f ybar ↦
      (toSmallEtalePoint x.point).sheafFiber.obj F) x.1).hom (g.hom σ.1)) = _
  rw [hι]
  congr 1
  exact ConcreteCategory.congr_hom
    (etaleModuleSheafGerm_forget_inv Λ x.1.point F
      (supportGermEtale f A) (supportGermLift f ybar v A x)) σ.1

/-- The linear supported germ maps form a cocone over admissible supports. -/
def moduleSupportCoproductCocone (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) :
    Cocone (FiniteSupport.moduleDiagram f Λ F V) where
  pt := (moduleStalkCoproduct f Λ ybar).obj F
  ι :=
    { app := moduleSupportToCoproduct f Λ ybar F v
      naturality := by
        intro A B h
        change FiniteSupport.moduleSectionsMap f Λ F (leOfHom h) ≫
          moduleSupportToCoproduct f Λ ybar F v B =
            moduleSupportToCoproduct f Λ ybar F v A ≫ 𝟙 _
        rw [Category.comp_id]
        apply (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map_injective
        apply (cancel_mono (moduleStalkCoproductForgetIso f Λ ybar F).hom).1
        simp only [Functor.map_comp, Category.assoc, moduleSupportToCoproduct_forget]
        change (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
          (FiniteSupport.moduleSectionsMap f Λ F (leOfHom h)) ≫ _ = _
        have hc := (FiniteSupport.moduleDiagram_forget f Λ F V).naturality h
        simp only [Functor.comp_map, FiniteSupport.moduleDiagram] at hc
        erw [← Category.assoc, hc, Category.assoc, supportToCoproduct_supportMap]
        rfl }

/-- The linear comparison out of the supported-section colimit. -/
def modulePresheafToCoproduct (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) :
    ((lowerShriekModulePresheaf f Λ).obj F).obj (op V) ⟶
      (moduleStalkCoproduct f Λ ybar).obj F :=
  colimit.desc _ (moduleSupportCoproductCocone f Λ ybar F v)

/-- Forgetting the linear colimit comparison recovers the specified additive map. -/
@[reassoc]
theorem modulePresheafToCoproduct_forget (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) :
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        (modulePresheafToCoproduct f Λ ybar F v) ≫
      (moduleStalkCoproductForgetIso f Λ ybar F).hom =
    (lowerShriekModulePresheaf_forget f Λ F).app (op V) ≫
      lowerShriekPresheafToCoproduct f ybar (etaleModuleForget Λ F) v := by
  apply (isColimitOfPreserves (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
    (colimit.isColimit (FiniteSupport.moduleDiagram f Λ F V))).hom_ext
  intro A
  change (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
    (colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A) ≫
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        (modulePresheafToCoproduct f Λ ybar F v) ≫
          (moduleStalkCoproductForgetIso f Λ ybar F).hom = _
  rw [← Category.assoc, ← Functor.map_comp]
  change (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
    (colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A ≫
      colimit.desc _ (moduleSupportCoproductCocone f Λ ybar F v)) ≫ _ = _
  rw [colimit.ι_desc]
  change (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
      (moduleSupportToCoproduct f Λ ybar F v A) ≫
      (moduleStalkCoproductForgetIso f Λ ybar F).hom =
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
      (colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A) ≫
      (lowerShriekModulePresheaf_forget f Λ F).app (op V) ≫
      lowerShriekPresheafToCoproduct f ybar (etaleModuleForget Λ F) v
  rw [moduleSupportToCoproduct_forget]
  rw [← Category.assoc, lowerShriekModulePresheaf_forget_coprojection, Category.assoc]
  rw [lowerShriekPresheafToCoproduct_coprojection]

/-- The linear supported colimit comparisons respect pointed restrictions. -/
theorem modulePresheafToCoproduct_naturality (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) {V W : Y.Etale}
    (g : V ⟶ W) (v : (toSmallEtalePoint ybar).fiber.obj V) :
    ((lowerShriekModulePresheaf f Λ).obj F).map g.op ≫
      modulePresheafToCoproduct f Λ ybar F v =
    modulePresheafToCoproduct f Λ ybar F ((toSmallEtalePoint ybar).fiber.map g v) := by
  apply (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map_injective
  apply (cancel_mono (moduleStalkCoproductForgetIso f Λ ybar F).hom).1
  simp only [Functor.map_comp, Category.assoc, modulePresheafToCoproduct_forget]
  have h := (lowerShriekModulePresheaf_forget f Λ F).naturality g.op
  simp only [Functor.comp_map] at h
  rw [← Category.assoc, h, Category.assoc, lowerShriekPresheafToCoproduct_naturality]

/-- A genuine linear map on the presheaf stalk, descended from germ sums. -/
def modulePresheafStalkComparison (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (toSmallEtalePoint ybar).presheafFiber.obj ((lowerShriekModulePresheaf f Λ).obj F) ⟶
      (moduleStalkCoproduct f Λ ybar).obj F :=
  (toSmallEtalePoint ybar).presheafFiberDesc
    (fun _ v ↦ modulePresheafToCoproduct f Λ ybar F v)
    (fun _ _ g v ↦ modulePresheafToCoproduct_naturality f Λ ybar F g v)

/-- The presheaf-stalk comparison on every supported-section generator. -/
@[reassoc]
theorem modulePresheafStalkComparison_ι (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : FiniteSupport.Admissible f V) :
    colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A ≫
      (toSmallEtalePoint ybar).toPresheafFiber V v
        ((lowerShriekModulePresheaf f Λ).obj F) ≫
      modulePresheafStalkComparison f Λ ybar F =
        moduleSupportToCoproduct f Λ ybar F v A := by
  rw [modulePresheafStalkComparison,
    (toSmallEtalePoint ybar).toPresheafFiber_presheafFiberDesc
      (fun _ w ↦ modulePresheafToCoproduct f Λ ybar F w)
      (fun _ _ g w ↦ modulePresheafToCoproduct_naturality f Λ ybar F g w) V v]
  exact colimit.ι_desc (moduleSupportCoproductCocone f Λ ybar F v) A

/-- On the source presheaf stalk the original additive comparison is the
forgetful image of the explicitly descended linear comparison. -/
theorem modulePresheafStalkComparison_eq (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
      (((toSmallEtalePoint ybar).presheafToSheafCompSheafFiberIso
        (ModuleCat.{u} Λ)).inv.app ((lowerShriekModulePresheaf f Λ).obj F)) ≫
      lowerShriekModuleStalkComparisonAb f Λ ybar F =
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
      (modulePresheafStalkComparison f Λ ybar F) := by
  let p := toSmallEtalePoint ybar
  let P := (lowerShriekModulePresheaf f Λ).obj F
  let U := forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}
  apply (cancel_epi ((p.presheafFiberCompIso U).hom.app P)).1
  apply p.presheafFiber_hom_ext
  intro V v
  change (p.toPresheafFiber V v (P ⋙ U) ≫
      (p.presheafFiberCompIso U).hom.app P) ≫
        (U.map ((p.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).inv.app P) ≫
          lowerShriekModuleStalkComparisonAb f Λ ybar F) =
    (p.toPresheafFiber V v (P ⋙ U) ≫ (p.presheafFiberCompIso U).hom.app P) ≫
      U.map (modulePresheafStalkComparison f Λ ybar F)
  erw [p.toPresheafFiber_presheafFiberCompIso_hom_app U V v P]
  simp only [← U.map_comp, Category.assoc]
  let Q := (lowerShriekPresheaf f).obj (etaleModuleForget Λ F)
  let a : U.obj (p.presheafFiber.obj (sheafify Y.smallEtaleTopology P)) ⟶
      p.presheafFiber.obj (sheafify Y.smallEtaleTopology Q) :=
    (lowerShriekModuleStalkForgetIso f Λ ybar F).hom
  let b : U.obj (P.obj (op V)) ⟶ Q.obj (op V) :=
    (lowerShriekModulePresheaf_forget f Λ F).app (op V)
  let k : p.presheafFiber.obj (sheafify Y.smallEtaleTopology Q) ⟶
      (abelianStalkCoproduct f ybar).obj (etaleModuleForget Λ F) :=
    (lowerShriekStalkIso f ybar).hom.app (etaleModuleForget Λ F)
  let c : p.presheafFiber.obj Q ⟶
      (abelianStalkCoproduct f ybar).obj (etaleModuleForget Λ F) :=
    (lowerShriekPresheafStalkComparison f ybar).app (etaleModuleForget Λ F)
  have hunit : U.map ((toSheafify Y.smallEtaleTopology P).app (op V) ≫
      p.toPresheafFiber V v (sheafify Y.smallEtaleTopology P)) ≫ a =
    b ≫ (toSheafify Y.smallEtaleTopology Q).app (op V) ≫
      p.toPresheafFiber V v (sheafify Y.smallEtaleTopology Q) :=
    lowerShriekModuleStalkForgetIso_unit_germ f Λ ybar F V v
  have hc : p.presheafFiber.map (toSheafify Y.smallEtaleTopology Q) ≫ k = c := by
    change (p.presheafToSheafCompSheafFiberIso AddCommGrpCat.{u}).inv.app Q ≫
      ((p.presheafToSheafCompSheafFiberIso AddCommGrpCat.{u}).hom.app Q ≫
        (lowerShriekPresheafStalkIso f ybar).hom.app (etaleModuleForget Λ F)) = _
    rw [Iso.inv_hom_id_app_assoc]
    rfl
  have hg : p.toPresheafFiber V v Q ≫ c =
      lowerShriekPresheafToCoproduct f ybar (etaleModuleForget Λ F) v :=
    p.toPresheafFiber_presheafFiberDesc
      (fun _ w ↦ lowerShriekPresheafToCoproduct f ybar (etaleModuleForget Λ F) w)
      (fun _ _ g w ↦ lowerShriekPresheafToCoproduct_naturality
        f ybar (etaleModuleForget Λ F) g w) V v
  have hf : U.map (modulePresheafToCoproduct f Λ ybar F v) ≫
      (moduleStalkCoproductForgetIso f Λ ybar F).hom =
    b ≫ lowerShriekPresheafToCoproduct f ybar (etaleModuleForget Λ F) v :=
    modulePresheafToCoproduct_forget f Λ ybar F v
  change U.map (p.toPresheafFiber V v P ≫ p.presheafFiber.map (toSheafify _ P)) ≫
    (a ≫ k ≫ (moduleStalkCoproductForgetIso f Λ ybar F).inv) = _
  rw [p.toPresheafFiber_naturality, reassoc_of% hunit]
  erw [← p.toPresheafFiber_naturality_assoc]
  rw [reassoc_of% hc, reassoc_of% hg]
  rw [← Category.assoc, ← hf]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change U.map (modulePresheafToCoproduct f Λ ybar F v) =
    U.map (p.toPresheafFiber V v P ≫ modulePresheafStalkComparison f Λ ybar F)
  congr 1
  exact (p.toPresheafFiber_presheafFiberDesc
    (fun _ w ↦ modulePresheafToCoproduct f Λ ybar F w)
    (fun _ _ g w ↦ modulePresheafToCoproduct_naturality f Λ ybar F g w) V v).symm

/-- The original transported additive map is the forgetful image of the
explicitly constructed linear stalk map. -/
theorem lowerShriekModuleStalkComparisonAb_eq (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    lowerShriekModuleStalkComparisonAb f Λ ybar F =
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        (((toSmallEtalePoint ybar).presheafToSheafCompSheafFiberIso
          (ModuleCat.{u} Λ)).hom.app ((lowerShriekModulePresheaf f Λ).obj F) ≫
            modulePresheafStalkComparison f Λ ybar F) := by
  let U := forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}
  apply (cancel_epi (U.map
    (((toSmallEtalePoint ybar).presheafToSheafCompSheafFiberIso
      (ModuleCat.{u} Λ)).inv.app ((lowerShriekModulePresheaf f Λ).obj F)))).1
  erw [modulePresheafStalkComparison_eq, ← U.map_comp, Iso.inv_hom_id_app_assoc]

/-- Scalar compatibility of the transported germ-sum map. On a supported
section this says that each germ of `r • s` is `r` times the germ of `s`. -/
theorem lowerShriekModuleStalkComparisonAb_smul (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (r : Λ)
    (s : ((toSmallEtalePoint ybar).sheafFiber.obj ((lowerShriekModule f Λ).obj F) : ModuleCat.{u} Λ)) :
    (lowerShriekModuleStalkComparisonAb f Λ ybar F).hom (r • s) =
      HSMul.hSMul (α := Λ)
        (β := ((moduleStalkCoproduct f Λ ybar).obj F : ModuleCat.{u} Λ))
        (γ := ((moduleStalkCoproduct f Λ ybar).obj F : ModuleCat.{u} Λ))
        r ((lowerShriekModuleStalkComparisonAb f Λ ybar F).hom s) := by
  let j : (toSmallEtalePoint ybar).sheafFiber.obj ((lowerShriekModule f Λ).obj F) ⟶
      (moduleStalkCoproduct f Λ ybar).obj F :=
    ((toSmallEtalePoint ybar).presheafToSheafCompSheafFiberIso
      (ModuleCat.{u} Λ)).hom.app ((lowerShriekModulePresheaf f Λ).obj F) ≫
        modulePresheafStalkComparison f Λ ybar F
  rw [lowerShriekModuleStalkComparisonAb_eq]
  change j.hom (r • s) = r • j.hom s
  exact j.hom.map_smul r s

/-- The canonical module-linear comparison from the actual `f_!` stalk. -/
def lowerShriekModuleStalkComparison (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (toSmallEtalePoint ybar).sheafFiber.obj ((lowerShriekModule f Λ).obj F) ⟶
      (moduleStalkCoproduct f Λ ybar).obj F :=
  ModuleCat.ofHom
    { toAddHom := (lowerShriekModuleStalkComparisonAb f Λ ybar F).hom.toAddHom
      map_smul' := lowerShriekModuleStalkComparisonAb_smul f Λ ybar F }

/-- The fixed sheaf-stalk comparison is the descended linear germ sum
under the canonical sheafification-stalk identification. -/
theorem lowerShriekModuleStalkComparison_eq (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    lowerShriekModuleStalkComparison f Λ ybar F =
      ((toSmallEtalePoint ybar).presheafToSheafCompSheafFiberIso
        (ModuleCat.{u} Λ)).hom.app ((lowerShriekModulePresheaf f Λ).obj F) ≫
        modulePresheafStalkComparison f Λ ybar F := by
  apply (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map_injective
  exact lowerShriekModuleStalkComparisonAb_eq f Λ ybar F

/-- The coefficient-forgetting square commutes with the abelian comparison. -/
theorem lowerShriekModuleStalkComparison_forget (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        (lowerShriekModuleStalkComparison f Λ ybar F) ≫
        (moduleStalkCoproductForgetIso f Λ ybar F).hom =
      (lowerShriekModuleStalkForgetIso f Λ ybar F).hom ≫
        (lowerShriekStalkIso f ybar).hom.app (etaleModuleForget Λ F) := by
  change lowerShriekModuleStalkComparisonAb f Λ ybar F ≫ _ = _
  simp [lowerShriekModuleStalkComparisonAb]

/-- On presheaf stalks the module comparison is exactly the supported-section
abelian germ-sum comparison, after forgetting coefficients. -/
theorem lowerShriekModuleStalkComparison_presheaf (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    ((toSmallEtalePoint ybar).presheafToSheafCompSheafFiberIso
        AddCommGrpCat.{u}).inv.app ((lowerShriekPresheaf f).obj (etaleModuleForget Λ F)) ≫
      (lowerShriekModuleStalkForgetIso f Λ ybar F).inv ≫
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        (lowerShriekModuleStalkComparison f Λ ybar F) ≫
      (moduleStalkCoproductForgetIso f Λ ybar F).hom =
        (lowerShriekPresheafStalkComparison f ybar).app (etaleModuleForget Λ F) := by
  rw [lowerShriekModuleStalkComparison_forget]
  simp [lowerShriekStalkIso, lowerShriekPresheafStalkIso_hom]

/-- A supported-section germ, transported to the actual module stalk, is sent
to its finite sum of germs. This uses the same support and section as the
abelian comparison, rather than a formula only on the target coproduct. -/
theorem lowerShriekModuleStalkComparison_germ (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V)
    (t : FiniteSupportTerm f (etaleModuleForget Λ F) V) :
    (((toSmallEtalePoint ybar).presheafToSheafCompSheafFiberIso
        AddCommGrpCat.{u}).inv.app ((lowerShriekPresheaf f).obj (etaleModuleForget Λ F)) ≫
      (lowerShriekModuleStalkForgetIso f Λ ybar F).inv ≫
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        (lowerShriekModuleStalkComparison f Λ ybar F) ≫
      (moduleStalkCoproductForgetIso f Λ ybar F).hom)
        ((toSmallEtalePoint ybar).toPresheafFiber V v
          ((lowerShriekPresheaf f).obj (etaleModuleForget Λ F))
          (FiniteSupport.ofTerm f (etaleModuleForget Λ F) V t)) =
      supportToCoproduct f ybar (etaleModuleForget Λ F) v
        (FiniteSupport.Admissible.ofTerm f t) ⟨t.sec, t.mem_sectionsSupportedIn⟩ := by
  rw [lowerShriekModuleStalkComparison_presheaf]
  exact lowerShriekPresheafStalkComparison_germ f ybar (etaleModuleForget Λ F) v t

/-- Invertibility is detected after forgetting coefficients, using the existing
abelian stalk comparison. -/
theorem lowerShriekModuleStalkComparison_isIso (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    IsIso (lowerShriekModuleStalkComparison f Λ ybar F) := by
  let U := forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}
  haveI : IsIso (U.map (lowerShriekModuleStalkComparison f Λ ybar F)) := by
    change IsIso (lowerShriekModuleStalkComparisonAb f Λ ybar F)
    unfold lowerShriekModuleStalkComparisonAb
    infer_instance
  exact isIso_of_reflects_iso (lowerShriekModuleStalkComparison f Λ ybar F) U

/-- Both directions of the underlying additive comparison are the transported
explicit germ-sum and finite-support representative maps. -/
def lowerShriekModuleStalkComparisonAbIso (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).obj
        ((toSmallEtalePoint ybar).sheafFiber.obj ((lowerShriekModule f Λ).obj F)) ≅
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).obj
        ((moduleStalkCoproduct f Λ ybar).obj F) :=
  lowerShriekModuleStalkForgetIso f Λ ybar F ≪≫
    (lowerShriekStalkIso f ybar).app (etaleModuleForget Λ F) ≪≫
    (moduleStalkCoproductForgetIso f Λ ybar F).symm

/-- The unique inverse of the specified canonical comparison. -/
def lowerShriekModuleStalkIso (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (toSmallEtalePoint ybar).sheafFiber.obj ((lowerShriekModule f Λ).obj F) ≅
      (moduleStalkCoproduct f Λ ybar).obj F := by
  refine ModuleCat.isoMk (lowerShriekModuleStalkComparisonAbIso f Λ ybar F) ?_
  intro r
  apply ConcreteCategory.hom_ext
  intro s
  exact (lowerShriekModuleStalkComparisonAb_smul f Λ ybar F r s).symm


/-- The explicit module isomorphism has the prescribed comparison as forward map. -/
theorem lowerShriekModuleStalkIso_hom (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (lowerShriekModuleStalkIso f Λ ybar F).hom =
      lowerShriekModuleStalkComparison f Λ ybar F := rfl

/-- The inverse keeps the explicitly constructed abelian inverse; no inverse is
selected from the invertibility certificate of the module comparison. -/
theorem lowerShriekModuleStalkIso_forget_inv (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        (lowerShriekModuleStalkIso f Λ ybar F).inv =
      (moduleStalkCoproductForgetIso f Λ ybar F).hom ≫
        (lowerShriekStalkIso f ybar).inv.app (etaleModuleForget Λ F) ≫
        (lowerShriekModuleStalkForgetIso f Λ ybar F).inv := rfl



/-- Each summand of the actual module stalk becomes the corresponding abelian
stalk summand. The left side includes the inverse of the actual comparison. -/
theorem lowerShriekModuleStalkIso_summand (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (x : Fiber f ybar) :
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        (Sigma.ι (fun x : Fiber f ybar ↦
            (toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
          (lowerShriekModuleStalkIso f Λ ybar F).inv) ≫
        (lowerShriekModuleStalkForgetIso f Λ ybar F).hom =
      ((toSmallEtalePoint x.point).sheafFiberCompIso
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).inv.app F ≫
        Sigma.ι (fun x : Fiber f ybar ↦
          (toSmallEtalePoint x.point).sheafFiber.obj (etaleModuleForget Λ F)) x ≫
        (lowerShriekStalkIso f ybar).inv.app (etaleModuleForget Λ F) := by
  let U := forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}
  have h := lowerShriekModuleStalkComparison_forget f Λ ybar F
  have hi : U.map (lowerShriekModuleStalkIso f Λ ybar F).inv ≫
      (lowerShriekModuleStalkForgetIso f Λ ybar F).hom =
      (moduleStalkCoproductForgetIso f Λ ybar F).hom ≫
        (lowerShriekStalkIso f ybar).inv.app (etaleModuleForget Λ F) := by
    apply (cancel_mono ((lowerShriekStalkIso f ybar).hom.app
      (etaleModuleForget Λ F))).1
    simp only [Category.assoc]
    rw [← h]
    simp only [← Category.assoc, ← U.map_comp]
    change U.map ((lowerShriekModuleStalkIso f Λ ybar F).inv ≫
      (lowerShriekModuleStalkIso f Λ ybar F).hom) ≫ _ = _
    simp
  rw [Functor.map_comp, Category.assoc, hi, ← Category.assoc]
  simp only [← Category.assoc]
  congr 1
  change U.map (Sigma.ι (fun x : Fiber f ybar ↦
      (toSmallEtalePoint x.point).sheafFiber.obj F) x) ≫
    (PreservesCoproduct.iso U (fun x : Fiber f ybar ↦
      (toSmallEtalePoint x.point).sheafFiber.obj F)).hom ≫
    (Sigma.mapIso (fun x : Fiber f ybar ↦
      ((toSmallEtalePoint x.point).sheafFiberCompIso U).symm.app F)).hom = _
  have hp : (PreservesCoproduct.iso U (fun x : Fiber f ybar ↦
      (toSmallEtalePoint x.point).sheafFiber.obj F)).hom =
      inv (sigmaComparison U (fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).sheafFiber.obj F)) := by
    simp only [← PreservesCoproduct.inv_hom, IsIso.Iso.inv_inv]
  rw [hp, ← Category.assoc, map_ι_comp_inv_sigmaComparison, Sigma.ι_mapIso_hom]
  rfl


/-- The inverse of the actual module stalk comparison restricts to the explicit
finite-support representative map on each summand, after forgetting scalars. -/
theorem lowerShriekModuleStalkIso_summand_presheaf (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (x : Fiber f ybar) :
    ((toSmallEtalePoint x.point).sheafFiberCompIso
        (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).hom.app F ≫
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        (Sigma.ι (fun x : Fiber f ybar ↦
            (toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
          (lowerShriekModuleStalkIso f Λ ybar F).inv) ≫
      (lowerShriekModuleStalkForgetIso f Λ ybar F).hom =
    stalkToLowerShriekPresheafFiber f ybar (etaleModuleForget Λ F) x ≫
      ((toSmallEtalePoint ybar).presheafToSheafCompSheafFiberIso
        AddCommGrpCat.{u}).inv.app
          ((lowerShriekPresheaf f).obj (etaleModuleForget Λ F)) := by
  rw [lowerShriekModuleStalkIso_summand]
  simp only [Iso.hom_inv_id_app_assoc]
  simp [lowerShriekStalkIso, lowerShriekPresheafStalkIso, Category.assoc,
    lowerShriekPresheafStalkComparisonInv_ι]

/-- On a germ, the actual module stalk summand is represented by the canonical
finite-support term. The equality includes the sheafification comparison. -/
theorem lowerShriekModuleStalkIso_summand_germ (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (x : Fiber f ybar)
    (U : X.Etale) (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : (etaleModuleForget Λ F).1.obj (op U)) :
    (((toSmallEtalePoint x.point).sheafFiberCompIso
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).hom.app F ≫
        (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
          (Sigma.ι (fun x : Fiber f ybar ↦
              (toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
            (lowerShriekModuleStalkIso f Λ ybar F).inv) ≫
        (lowerShriekModuleStalkForgetIso f Λ ybar F).hom)
      ((toSmallEtalePoint x.point).toPresheafFiber U u
        (etaleModuleForget Λ F).1 s) =
    (((toSmallEtalePoint ybar).presheafToSheafCompSheafFiberIso
          AddCommGrpCat.{u}).inv.app
        ((lowerShriekPresheaf f).obj (etaleModuleForget Λ F)))
      ((toSmallEtalePoint ybar).toPresheafFiber
        (inverseBaseEtale f ybar x U u) (inverseBaseLift f ybar x U u)
        ((lowerShriekPresheaf f).obj (etaleModuleForget Λ F))
        (FiniteSupport.ofTerm f (etaleModuleForget Λ F) _
          (inverseSupportTerm f ybar (etaleModuleForget Λ F) x U u s))) := by
  rw [lowerShriekModuleStalkIso_summand_presheaf]
  simp only [ConcreteCategory.comp_apply]
  congr 1
  exact stalkToLowerShriekPresheafFiber_germ f ybar (etaleModuleForget Λ F) x U u s


namespace FiniteSupport

/-- The module section of the existing inverse support representative, obtained
by the supported-section coefficient isomorphism. -/
def inverseModuleSection (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (x : Fiber f ybar)
    (U : X.Etale) (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) :
    moduleSections f Λ F (Admissible.ofTerm f
      (inverseSupportTerm f ybar (etaleModuleForget Λ F) x U u s)) :=
  (moduleSections_forgetIso f Λ F _).inv
    ⟨(inverseSupportTerm f ybar (etaleModuleForget Λ F) x U u s).sec,
      (inverseSupportTerm f ybar (etaleModuleForget Λ F) x U u s).mem_sectionsSupportedIn⟩

/-- Replace the coefficient section of a support term, keeping its actual
finite subscheme, immersion and ambient open. -/
def moduleTermOfSection
    {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)}
    (H : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) {V : Y.Etale}
    (t : FiniteSupportTerm f (etaleModuleForget Λ F) V)
    (σ : moduleSections f Λ H (Admissible.ofTerm f t)) :
    FiniteSupportTerm f (etaleModuleForget Λ H) V :=
  @FiniteSupportTerm.of X Y f (etaleModuleForget Λ H) V
    t.subscheme t.ι t.ι_isImmersion t.toBase_isFinite t.ambient
    t.range_subset_ambient t.isClosed_in_ambient
    ((moduleSections_forget f Λ H (Admissible.ofTerm f t)).hom σ).1
    ((moduleSections_forget f Λ H (Admissible.ofTerm f t)).hom σ).2

/-- Replacing the section leaves the admissible support unchanged. -/
theorem moduleTermOfSection_admissible
    {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)}
    (H : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) {V : Y.Etale}
    (t : FiniteSupportTerm f (etaleModuleForget Λ F) V)
    (σ : moduleSections f Λ H (Admissible.ofTerm f t)) :
    Admissible.ofTerm f (moduleTermOfSection f Λ H t σ) = Admissible.ofTerm f t := rfl

end FiniteSupport

/-- A single fibre summand in the actual module stalk is the sheafified germ
of its explicit supported module representative. -/
theorem lowerShriekModuleStalkIso_summand_module_germ (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (x : Fiber f ybar)
    (U : X.Etale) (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) :
    (Sigma.ι (fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
        (lowerShriekModuleStalkIso f Λ ybar F).inv).hom
      (((toSmallEtalePoint x.point).toPresheafFiber U u F.1).hom s) =
    ((toSmallEtalePoint ybar).toPresheafFiber
      (inverseBaseEtale f ybar x U u) (inverseBaseLift f ybar x U u)
      ((lowerShriekModule f Λ).obj F).1).hom
      (((toSheafify Y.smallEtaleTopology ((lowerShriekModulePresheaf f Λ).obj F)).app
        (op (inverseBaseEtale f ybar x U u))).hom
        ((colimit.ι (FiniteSupport.moduleDiagram f Λ F
          (inverseBaseEtale f ybar x U u)) (FiniteSupport.Admissible.ofTerm f
            (inverseSupportTerm f ybar (etaleModuleForget Λ F) x U u s))).hom
          (FiniteSupport.inverseModuleSection f Λ ybar F x U u s))) := by
  let V := inverseBaseEtale f ybar x U u
  let v := inverseBaseLift f ybar x U u
  let t := inverseSupportTerm f ybar (etaleModuleForget Λ F) x U u s
  let A := FiniteSupport.Admissible.ofTerm f t
  let σ := FiniteSupport.inverseModuleSection f Λ ybar F x U u s
  apply (ConcreteCategory.bijective_of_isIso
    (lowerShriekModuleStalkForgetIso f Λ ybar F).hom).1
  have hxg := ConcreteCategory.congr_hom
    (etaleModuleSheafGerm_forget Λ x.point F U u) s
  have hs := lowerShriekModuleStalkIso_summand_germ f Λ ybar F x U u s
  simp only [ConcreteCategory.comp_apply] at hxg hs
  erw [hxg] at hs
  have hunit := ConcreteCategory.congr_hom
    (lowerShriekModuleStalkForgetIso_unit_germ f Λ ybar F V v)
    ((colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A).hom σ)
  have hc := ConcreteCategory.congr_hom
    (lowerShriekModulePresheaf_forget_coprojection f Λ F V A) σ
  change (lowerShriekModulePresheaf_forget f Λ F).app (op V)
      ((colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A).hom σ) =
    FiniteSupport.ofTerm f (etaleModuleForget Λ F) V t at hc
  simp only [ConcreteCategory.comp_apply] at hunit
  erw [hc] at hunit
  have hab := ConcreteCategory.congr_hom
    ((toSmallEtalePoint ybar).toPresheafFiber_naturality
      (toSheafify Y.smallEtaleTopology
        ((lowerShriekPresheaf f).obj (etaleModuleForget Λ F))) V v)
    (FiniteSupport.ofTerm f (etaleModuleForget Λ F) V t)
  change (((toSmallEtalePoint ybar).presheafToSheafCompSheafFiberIso
      AddCommGrpCat.{u}).inv.app ((lowerShriekPresheaf f).obj (etaleModuleForget Λ F)))
      ((toSmallEtalePoint ybar).toPresheafFiber V v
        ((lowerShriekPresheaf f).obj (etaleModuleForget Λ F))
        (FiniteSupport.ofTerm f (etaleModuleForget Λ F) V t)) = _ at hab
  exact hs.trans (hab.trans hunit.symm)


/-- The same actual summand germ may be computed on any pointed refinement of
its inverse support chart. -/
theorem lowerShriekModuleStalkIso_summand_module_germ_refinement
    (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (x : Fiber f ybar)
    (U : X.Etale) (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) (W : Y.Etale)
    (w : (toSmallEtalePoint ybar).fiber.obj W)
    (a : W ⟶ inverseBaseEtale f ybar x U u)
    (ha : (toSmallEtalePoint ybar).fiber.map a w = inverseBaseLift f ybar x U u) :
    let A := FiniteSupport.Admissible.ofTerm f
      (inverseSupportTerm f ybar (etaleModuleForget Λ F) x U u s)
    let σ := FiniteSupport.inverseModuleSection f Λ ybar F x U u s
    (Sigma.ι (fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
        (lowerShriekModuleStalkIso f Λ ybar F).inv).hom
      (((toSmallEtalePoint x.point).toPresheafFiber U u F.1).hom s) =
    ((toSmallEtalePoint ybar).toPresheafFiber W w
      ((lowerShriekModule f Λ).obj F).1).hom
      (((toSheafify Y.smallEtaleTopology ((lowerShriekModulePresheaf f Λ).obj F)).app
        (op W)).hom
        ((colimit.ι (FiniteSupport.moduleDiagram f Λ F W)
          (FiniteSupport.Admissible.pullback f a A)).hom
          (((FiniteSupport.moduleRestriction f Λ F a).app A).hom σ))) := by
  let V := inverseBaseEtale f ybar x U u
  let P := (lowerShriekModulePresheaf f Λ).obj F
  let A := FiniteSupport.Admissible.ofTerm f
    (inverseSupportTerm f ybar (etaleModuleForget Λ F) x U u s)
  let σ := FiniteSupport.inverseModuleSection f Λ ybar F x U u s
  let z := (colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A).hom σ
  have he := ConcreteCategory.congr_hom
    ((toSheafify Y.smallEtaleTopology P).naturality a.op) z
  have hw := (toSmallEtalePoint ybar).toPresheafFiber_w_apply a w
    ((lowerShriekModule f Λ).obj F).1
    (((toSheafify Y.smallEtaleTopology P).app (op V)).hom z)
  rw [ha] at hw
  have hc := ConcreteCategory.congr_hom
    (lowerShriekModulePresheaf_restrict_ι f Λ F a A) σ
  change (P.map a.op).hom z =
    (colimit.ι (FiniteSupport.moduleDiagram f Λ F W)
      (FiniteSupport.Admissible.pullback f a A)).hom
      (((FiniteSupport.moduleRestriction f Λ F a).app A).hom σ) at hc
  simp only [ConcreteCategory.comp_apply] at he
  have he' := congrArg
    (((toSmallEtalePoint ybar).toPresheafFiber W w
      ((lowerShriekModule f Λ).obj F).1).hom) he
  have h := he'.trans hw
  erw [hc] at h
  exact (lowerShriekModuleStalkIso_summand_module_germ f Λ ybar F x U u s).trans h.symm


/-- The original supported-term germ formula computes the module comparison
on the native actual sheaf stalk germ. -/
theorem lowerShriekModuleStalkComparison_section_germ (ybar : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V)
    (t : FiniteSupportTerm f (etaleModuleForget Λ F) V) :
    let A := FiniteSupport.Admissible.ofTerm f t
    let σ := (FiniteSupport.moduleSections_forgetIso f Λ F A).inv
      ⟨t.sec, t.mem_sectionsSupportedIn⟩
    ((forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        (lowerShriekModuleStalkComparison f Λ ybar F) ≫
        (moduleStalkCoproductForgetIso f Λ ybar F).hom)
      ((lowerShriekModuleSectionToStalk f Λ ybar F V v A).hom σ) =
    supportToCoproduct f ybar (etaleModuleForget Λ F) v A
      ⟨t.sec, t.mem_sectionsSupportedIn⟩ := by
  let A := FiniteSupport.Admissible.ofTerm f t
  let σ := (FiniteSupport.moduleSections_forgetIso f Λ F A).inv
    ⟨t.sec, t.mem_sectionsSupportedIn⟩
  let z := (toSmallEtalePoint ybar).toPresheafFiber V v
    ((lowerShriekPresheaf f).obj (etaleModuleForget Λ F))
    (FiniteSupport.ofTerm f (etaleModuleForget Λ F) V t)
  let j := ((toSmallEtalePoint ybar).presheafToSheafCompSheafFiberIso
    AddCommGrpCat.{u}).inv.app ((lowerShriekPresheaf f).obj (etaleModuleForget Λ F))
  have hunit := ConcreteCategory.congr_hom
    (lowerShriekModuleStalkForgetIso_unit_germ f Λ ybar F V v)
    ((colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A).hom σ)
  have hc := ConcreteCategory.congr_hom
    (lowerShriekModulePresheaf_forget_coprojection f Λ F V A) σ
  change (lowerShriekModulePresheaf_forget f Λ F).app (op V)
      ((colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A).hom σ) =
    FiniteSupport.ofTerm f (etaleModuleForget Λ F) V t at hc
  simp only [ConcreteCategory.comp_apply] at hunit
  erw [hc] at hunit
  have hab := ConcreteCategory.congr_hom
    ((toSmallEtalePoint ybar).toPresheafFiber_naturality
      (toSheafify Y.smallEtaleTopology
        ((lowerShriekPresheaf f).obj (etaleModuleForget Λ F))) V v)
    (FiniteSupport.ofTerm f (etaleModuleForget Λ F) V t)
  change j z = _ at hab
  have hj : (lowerShriekModuleStalkForgetIso f Λ ybar F).hom
      ((lowerShriekModuleSectionToStalk f Λ ybar F V v A).hom σ) = j z :=
    hunit.trans hab.symm
  have hx : (lowerShriekModuleSectionToStalk f Λ ybar F V v A).hom σ =
      (lowerShriekModuleStalkForgetIso f Λ ybar F).inv (j z) := by
    apply (ConcreteCategory.bijective_of_isIso
      (lowerShriekModuleStalkForgetIso f Λ ybar F).hom).1
    exact hj.trans (ConcreteCategory.congr_hom
      (lowerShriekModuleStalkForgetIso f Λ ybar F).inv_hom_id (j z)).symm
  dsimp only
  erw [hx]
  have h := lowerShriekModuleStalkComparison_germ f Λ ybar F v t
  simp only [ConcreteCategory.comp_apply] at h
  dsimp only [j, z]
  exact h



end AlgebraicGeometry.Scheme.Etale

end
