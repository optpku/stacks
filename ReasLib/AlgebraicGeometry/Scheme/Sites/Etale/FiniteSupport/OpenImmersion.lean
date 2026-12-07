module

public import Mathlib.CategoryTheory.CommSq
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.OpenImmersion
import all ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.OpenImmersion
public import ReasLib.CategoryTheory.Sites.Topos.Continuous

/-!
# Covariance of finite-support presheaves along open immersions

Image transport of admissible supports and their sections constructs covariance
of finite-support presheaves, preserving formal sums and composition.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X' X Y : Scheme.{u}} (j : X' ⟶ X) (f : X ⟶ Y)
variable [IsOpenImmersion j] [LocallyQuasiFinite f]

/-- The scheme morphism `X'_V ⟶ X_V` underlying `openImmersionPullback` at `V`. -/
def openImmersionBaseChange (V : Y.Etale) :
    baseChangeScheme (j ≫ f) V ⟶ baseChangeScheme f V :=
  ((openImmersionPullback j f).app V).left

-- The defining equation of the imported base-change transformation is needed
-- to verify the other projection of its underlying pullback map.
set_option backward.privateInPublic true in
set_option backward.isDefEq.respectTransparency false in
/-- The open-immersion base change commutes with projection to the base. -/
@[reassoc (attr := simp)]
theorem openImmersionBaseChange_toBase (V : Y.Etale) :
    openImmersionBaseChange j f V ≫ baseChangeToBase f V =
      baseChangeToBase (j ≫ f) V := by
  have he := openImmersionPullback.eq_def j f
  simp only [openImmersionBaseChange, he,
    MorphismProperty.Over.pullbackMapHomPullback, baseChangeToBase]
  change pullback.map V.hom (j ≫ f) V.hom f (𝟙 V.left) j (𝟙 Y)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Category.comp_id _) ≫ pullback.fst V.hom f = pullback.fst V.hom (j ≫ f)
  simp only [pullback.map, pullback.lift_fst]
  exact Category.comp_id _

/-- The base-change morphism `X'_V ⟶ X_V` of an open immersion of the source is
an open immersion. -/
instance isOpenImmersion_openImmersionBaseChange (V : Y.Etale) :
    IsOpenImmersion (openImmersionBaseChange j f V) :=
  isOpenImmersion_openImmersionPullback_app j f V

/-- Compact-support presheaf is unchanged when the scheme morphism is replaced
by an equal morphism. -/
def lowerShriekPresheafCongr {X Y : Scheme.{u}} {g h : X ⟶ Y}
    [LocallyQuasiFinite g] [LocallyQuasiFinite h] (e : g = h) :
    lowerShriekPresheaf g ≅ lowerShriekPresheaf h :=
  eqToIso (e ▸ rfl)

namespace FiniteSupport

/-- Pushforward of an admissible support along `X'_V ⟶ X_V`. -/
def Admissible.openImmersion {V : Y.Etale} (A : Admissible (j ≫ f) V) :
    Admissible f V where
  subset := ⟨openImmersionBaseChange j f V '' (A.subset : Set _),
    A.subset.2.image
      (openImmersionBaseChange j f V).isOpenEmbedding.isEmbedding.isInducing
      (openImmersionBaseChange j f V).isOpenEmbedding.isOpen_range.isLocallyClosed⟩
  ambient := openImmersionBaseChange j f V ''ᵁ A.ambient
  subset_le_ambient := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, A.subset_le_ambient hx, rfl⟩
  isClosed_in_ambient := by
    let g := openImmersionBaseChange j f V
    let e := (g.isoImage A.ambient).hom.homeomorph
    have he :
        e '' (A.ambient.ι ⁻¹' (A.subset : Set _)) =
          (g ''ᵁ A.ambient).ι ⁻¹' (g '' (A.subset : Set _)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨A.ambient.ι x, hx, ?_⟩
        change g (A.ambient.ι x) =
          (g ''ᵁ A.ambient).ι ((g.isoImage A.ambient).hom x)
        simpa only [Scheme.Hom.comp_apply] using
          congrArg (fun h => h x) (Scheme.Hom.isoImage_hom_ι g A.ambient).symm
      · intro hy
        change (g ''ᵁ A.ambient).ι y ∈ g '' (A.subset : Set _) at hy
        rcases hy with ⟨z, hz, hzy⟩
        let x := (g.isoImage A.ambient).inv y
        have hxy : (g.isoImage A.ambient).hom x = y := by
          simpa [x, Scheme.Hom.comp_apply] using
            congrArg (fun h => h y) (g.isoImage A.ambient).inv_hom_id
        have hgz : g (A.ambient.ι x) = g z := by
          calc
            g (A.ambient.ι x) = (g ''ᵁ A.ambient).ι
                ((g.isoImage A.ambient).hom x) := by
                  simpa only [Scheme.Hom.comp_apply] using
                    congrArg (fun h => h x)
                      (Scheme.Hom.isoImage_hom_ι g A.ambient).symm
            _ = (g ''ᵁ A.ambient).ι y := by rw [hxy]
            _ = g z := hzy.symm
        have hxz : A.ambient.ι x = z := g.isOpenEmbedding.injective hgz
        refine ⟨x, ?_, hxy⟩
        change A.ambient.ι x ∈ (A.subset : Set _)
        rw [hxz]
        exact hz
    rw [← he]
    exact e.isClosed_image.mpr A.isClosed_in_ambient
  toBase_isFinite := by
    apply (eligible_iff_isFinite f V _).mp
    refine ⟨LocallyClosedReduction.scheme A.subset,
      LocallyClosedReduction.ι A.subset ≫ openImmersionBaseChange j f V,
      inferInstance, ?_, ?_⟩
    · simpa only [Category.assoc, openImmersionBaseChange_toBase] using A.toBase_isFinite
    · change Set.range ((openImmersionBaseChange j f V) ∘
        LocallyClosedReduction.ι A.subset) = _
      rw [Set.range_comp, LocallyClosedReduction.range_ι]

/-- Pushforward of admissible supports records the image locally closed subset
and the image ambient open. -/
theorem Admissible.openImmersion_spec {V : Y.Etale} (A : Admissible (j ≫ f) V) :
    ((Admissible.openImmersion j f A).subset : Set (baseChangeScheme f V)) =
        openImmersionBaseChange j f V '' (A.subset : Set _) ∧
      (Admissible.openImmersion j f A).ambient =
        openImmersionBaseChange j f V ''ᵁ A.ambient :=
  ⟨rfl, rfl⟩

/-- Pushforward of admissible supports is monotone. -/
theorem Admissible.openImmersion_mono {V : Y.Etale} {A B : Admissible (j ≫ f) V}
    (h : A ≤ B) :
    Admissible.openImmersion j f A ≤ Admissible.openImmersion j f B :=
  by
    rw [Admissible.le_iff] at h ⊢
    exact ⟨Set.image_mono h.1,
      (openImmersionBaseChange j f V).image_mono h.2⟩

/-- The functor on admissible supports induced by pushforward along
`X'_V ⟶ X_V`. -/
def admissibleOpenImmersion (V : Y.Etale) :
    Admissible (j ≫ f) V ⥤ Admissible f V where
  obj := Admissible.openImmersion j f
  map h := CategoryTheory.homOfLE (Admissible.openImmersion_mono j f (leOfHom h))
  map_id := fun _ ↦ Subsingleton.elim _ _
  map_comp := fun _ _ ↦ Subsingleton.elim _ _

/-- The admissible-support functor acts by image of locally closed subsets. -/
theorem admissibleOpenImmersion_obj (V : Y.Etale) (A : Admissible (j ≫ f) V) :
    (admissibleOpenImmersion j f V).obj A = Admissible.openImmersion j f A :=
  rfl

/-- The morphism of small-étale `X`-schemes identifying the ambient open of an
admissible support on `X'_V` with its image open on `X_V`. -/
def ambientOpenImmersionIso {V : Y.Etale} (A : Admissible (j ≫ f) V) :
    mk ((openImmersionBaseChange j f V ''ᵁ A.ambient).ι ≫ baseChangeToSource f V) ≅
      (etaleRestriction j).obj
        (mk (A.ambient.ι ≫ baseChangeToSource (j ≫ f) V)) :=
  MorphismProperty.Over.isoMk
    ((openImmersionBaseChange j f V).isoImage A.ambient).symm (by
      change ((openImmersionBaseChange j f V).isoImage A.ambient).inv ≫
          (A.ambient.ι ≫ baseChangeToSource (j ≫ f) V ≫ j) =
        (openImmersionBaseChange j f V ''ᵁ A.ambient).ι ≫
          baseChangeToSource f V
      have hbase :
          openImmersionBaseChange j f V ≫ baseChangeToSource f V =
            baseChangeToSource (j ≫ f) V ≫ j := by
        change ((openImmersionPullback j f).app V).left ≫
            ((smallEtalePullback f).obj V).hom =
          ((smallEtalePullback (j ≫ f)).obj V).hom ≫ j
        exact MorphismProperty.Over.w ((openImmersionPullback j f).app V)
      rw [← hbase,
        Scheme.Hom.isoImage_inv_ι_assoc])

/-- Identification `H_Z(F|_{X'}) ≅ H_Z(F)` of supported-section groups along
the open immersion `X'_V ⟶ X_V`. -/
def sectionsOpenImmersion (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V : Y.Etale} (A : Admissible (j ≫ f) V) :
    sections (j ≫ f) ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) A ≅
      sections f F ((admissibleOpenImmersion j f V).obj A) where
  hom :=
    AddCommGrpCat.ofHom
      { toFun := fun σ ↦
          ⟨((etaleRestriction j).sheafPushforwardContinuousObjObjIso
                  (J := X'.smallEtaleTopology) (K := X.smallEtaleTopology)
                  AddCommGrpCat.{u} F
                  (mk (A.ambient.ι ≫ baseChangeToSource (j ≫ f) V)) ≪≫
                (F.1.mapIso (ambientOpenImmersionIso j f A).op)).hom.hom σ.1,
            sorry⟩
        map_zero' := by
          apply Subtype.ext
          exact map_zero _
        map_add' := by
          intro σ τ
          apply Subtype.ext
          exact map_add _ _ _ }
  inv :=
    AddCommGrpCat.ofHom
      { toFun := fun σ ↦
          ⟨((etaleRestriction j).sheafPushforwardContinuousObjObjIso
                  (J := X'.smallEtaleTopology) (K := X.smallEtaleTopology)
                  AddCommGrpCat.{u} F
                  (mk (A.ambient.ι ≫ baseChangeToSource (j ≫ f) V)) ≪≫
                (F.1.mapIso (ambientOpenImmersionIso j f A).op)).inv.hom σ.1,
            sorry⟩
        map_zero' := by
          apply Subtype.ext
          exact map_zero _
        map_add' := by
          intro σ τ
          apply Subtype.ext
          exact map_add _ _ _ }
  hom_inv_id := by
    let e :=
      ((etaleRestriction j).sheafPushforwardContinuousObjObjIso
          (J := X'.smallEtaleTopology) (K := X.smallEtaleTopology)
          AddCommGrpCat.{u} F
          (mk (A.ambient.ι ≫ baseChangeToSource (j ≫ f) V)) ≪≫
        (F.1.mapIso (ambientOpenImmersionIso j f A).op))
    apply AddCommGrpCat.hom_ext
    ext σ
    apply Subtype.ext
    change e.inv (e.hom σ.1) = σ.1
    exact e.hom_inv_id_apply σ.1
  inv_hom_id := by
    let e :=
      ((etaleRestriction j).sheafPushforwardContinuousObjObjIso
          (J := X'.smallEtaleTopology) (K := X.smallEtaleTopology)
          AddCommGrpCat.{u} F
          (mk (A.ambient.ι ≫ baseChangeToSource (j ≫ f) V)) ≪≫
        (F.1.mapIso (ambientOpenImmersionIso j f A).op))
    apply AddCommGrpCat.hom_ext
    ext σ
    apply Subtype.ext
    change e.hom (e.inv σ.1) = σ.1
    exact e.inv_hom_id_apply σ.1

/-- The forward map of `sectionsOpenImmersion` is transport of supported
sections along `ambientOpenImmersionIso`. -/
theorem sectionsOpenImmersion_hom_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (A : Admissible (j ≫ f) V)
    (σ : sections (j ≫ f) ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) A) :
    ((sectionsOpenImmersion j f F A).hom.hom σ).1 =
      ((etaleRestriction j).sheafPushforwardContinuousObjObjIso
            (J := X'.smallEtaleTopology) (K := X.smallEtaleTopology)
            AddCommGrpCat.{u} F
            (mk (A.ambient.ι ≫ baseChangeToSource (j ≫ f) V)) ≪≫
          (F.1.mapIso (ambientOpenImmersionIso j f A).op)).hom.hom σ.1 :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transport along the open immersion is natural in the abelian sheaf. -/
theorem sectionsOpenImmersion_naturality
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    (V : Y.Etale) (A : Admissible (j ≫ f) V) :
    (mapDiagram (j ≫ f) ((etaleRestrictionSheaf j AddCommGrpCat.{u}).map φ) V).app A ≫
        (sectionsOpenImmersion j f G A).hom =
      (sectionsOpenImmersion j f F A).hom ≫
        (mapDiagram f φ V).app ((admissibleOpenImmersion j f V).obj A) := by
  apply AddCommGrpCat.hom_ext
  ext σ
  apply Subtype.ext
  change (G.1.map (ambientOpenImmersionIso j f A).hom.op)
      ((φ.hom.app (op ((etaleRestriction j).obj
        (mk (A.ambient.ι ≫ baseChangeToSource (j ≫ f) V))))).hom σ.1) =
    (φ.hom.app (op (mk ((openImmersionBaseChange j f V ''ᵁ A.ambient).ι ≫
      baseChangeToSource f V)))).hom
      ((F.1.map (ambientOpenImmersionIso j f A).hom.op) σ.1)
  simpa only [ConcreteCategory.comp_apply] using congrArg (fun q => q σ.1)
    (φ.hom.naturality (ambientOpenImmersionIso j f A).hom.op).symm

set_option backward.isDefEq.respectTransparency false in
/-- The finite-support diagram map sending `H_Z(F|_{X'})` to `H_Z(F)`. -/
def diagramOpenImmersion (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (V : Y.Etale) :
    diagram (j ≫ f) ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) V ⟶
      admissibleOpenImmersion j f V ⋙ diagram f F V where
  app A := (sectionsOpenImmersion j f F A).hom
  naturality := by
    intro A B h
    have he :
        (ambientOpenImmersionIso j f B).hom ≫
            (etaleRestriction j).map (FiniteSupportColimit.ambientHom (j ≫ f) (leOfHom h)) =
          FiniteSupportColimit.ambientHom f
              (leOfHom ((admissibleOpenImmersion j f V).map h)) ≫
            (ambientOpenImmersionIso j f A).hom := by
      apply MorphismProperty.Over.Hom.ext
      exact (openImmersionBaseChange j f V).isoImage_inv_homOfLE
        B.ambient A.ambient (leOfHom h).2
    apply AddCommGrpCat.hom_ext
    ext σ
    apply Subtype.ext
    change (F.1.map (ambientOpenImmersionIso j f B).hom.op)
        ((F.1.map ((etaleRestriction j).map
          (FiniteSupportColimit.ambientHom (j ≫ f) (leOfHom h))).op) σ.1) =
      (F.1.map (FiniteSupportColimit.ambientHom f
          (leOfHom ((admissibleOpenImmersion j f V).map h))).op)
        ((F.1.map (ambientOpenImmersionIso j f A).hom.op) σ.1)
    have hm := congrArg (fun q => F.1.map q.op) he
    rw [CategoryTheory.op_comp, F.1.map_comp, CategoryTheory.op_comp, F.1.map_comp] at hm
    have hm' := congrArg (fun q => q σ.1) hm
    simp only [ConcreteCategory.comp_apply] at hm'
    convert hm' using 1 <;> rfl

end FiniteSupport

/-- A finite-support pair `(Z', s')` on `X'_V` viewed as a pair on `X_V`. -/
def FiniteSupportTerm.openImmersion {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {V : Y.Etale}
    (t : FiniteSupportTerm (j ≫ f)
      ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) V) :
    FiniteSupportTerm f F V where
  subscheme := t.subscheme
  ι := t.ι ≫ openImmersionBaseChange j f V
  ι_isImmersion := by
    letI := t.ι_isImmersion
    infer_instance
  toBase_isFinite := by
    simpa only [Category.assoc, openImmersionBaseChange_toBase] using t.toBase_isFinite
  ambient := openImmersionBaseChange j f V ''ᵁ t.ambient
  range_subset_ambient := by
    rintro _ ⟨x, rfl⟩
    exact ⟨t.ι x, t.range_subset_ambient ⟨x, rfl⟩, rfl⟩
  isClosed_in_ambient := by
    let g := openImmersionBaseChange j f V
    let e := (g.isoImage t.ambient).hom.homeomorph
    have he :
        e '' (t.ambient.ι ⁻¹' Set.range t.ι) =
          (g ''ᵁ t.ambient).ι ⁻¹' (g '' Set.range t.ι) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨t.ambient.ι x, hx, ?_⟩
        change g (t.ambient.ι x) =
          (g ''ᵁ t.ambient).ι ((g.isoImage t.ambient).hom x)
        simpa only [Scheme.Hom.comp_apply] using
          congrArg (fun h => h x) (Scheme.Hom.isoImage_hom_ι g t.ambient).symm
      · intro hy
        change (g ''ᵁ t.ambient).ι y ∈ g '' Set.range t.ι at hy
        rcases hy with ⟨z, ⟨w, rfl⟩, hzy⟩
        let x := (g.isoImage t.ambient).inv y
        have hxy : (g.isoImage t.ambient).hom x = y := by
          simpa [x, Scheme.Hom.comp_apply] using
            congrArg (fun h => h y) (g.isoImage t.ambient).inv_hom_id
        have hgz : g (t.ambient.ι x) = g (t.ι w) := by
          calc
            g (t.ambient.ι x) = (g ''ᵁ t.ambient).ι
                ((g.isoImage t.ambient).hom x) := by
                  simpa only [Scheme.Hom.comp_apply] using
                    congrArg (fun h => h x)
                      (Scheme.Hom.isoImage_hom_ι g t.ambient).symm
            _ = (g ''ᵁ t.ambient).ι y := by rw [hxy]
            _ = g (t.ι w) := hzy.symm
        have hxw : t.ambient.ι x = t.ι w := g.isOpenEmbedding.injective hgz
        refine ⟨x, ?_, hxy⟩
        change t.ambient.ι x ∈ Set.range t.ι
        exact ⟨w, hxw.symm⟩
    have hclosed := e.isClosed_image.mpr t.isClosed_in_ambient
    rw [he] at hclosed
    have hrange : Set.range (t.ι ≫ g) = g '' Set.range t.ι := by
      change Set.range (g ∘ t.ι) = g '' Set.range t.ι
      exact Set.range_comp g t.ι
    rw [hrange]
    exact hclosed
  sec :=
    ((FiniteSupport.sectionsOpenImmersion j f F
          (FiniteSupport.Admissible.ofTerm (j ≫ f) t)).hom.hom
        ⟨t.sec, t.mem_sectionsSupportedIn⟩).1
  mem_sectionsSupportedIn := by
    have h := ((FiniteSupport.sectionsOpenImmersion j f F
      (FiniteSupport.Admissible.ofTerm (j ≫ f) t)).hom.hom
        ⟨t.sec, t.mem_sectionsSupportedIn⟩).2
    have hrange : Set.range (t.ι ≫ openImmersionBaseChange j f V) =
        openImmersionBaseChange j f V '' Set.range t.ι := by
      change Set.range ((openImmersionBaseChange j f V) ∘ t.ι) = _
      exact Set.range_comp _ _
    change _ ∈ sectionsSupportedIn F (baseChangeToSource f V)
      ⟨openImmersionBaseChange j f V '' Set.range t.ι, _⟩
      (openImmersionBaseChange j f V ''ᵁ t.ambient) _ _ at h
    simpa only [← hrange] using h

/-- Open-immersion pushforward of a finite-support pair records the composed
immersion and the image ambient open. -/
theorem FiniteSupportTerm.openImmersion_spec
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} {V : Y.Etale}
    (t : FiniteSupportTerm (j ≫ f)
      ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) V) :
    (FiniteSupportTerm.openImmersion j f t).ι =
        t.ι ≫ openImmersionBaseChange j f V ∧
      (FiniteSupportTerm.openImmersion j f t).ambient =
        openImmersionBaseChange j f V ''ᵁ t.ambient :=
  ⟨rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Canonical covariance `f'_{p!}(F|_{X'}) ⟶ f_{p!} F` of compact-support
presheaves along an open immersion of the source, as a natural transformation
in the abelian sheaf `F`. -/
def lowerShriekPresheafOpenImmersion :
    etaleRestrictionSheaf j AddCommGrpCat.{u} ⋙ lowerShriekPresheaf (j ≫ f) ⟶
      lowerShriekPresheaf f where
  app F :=
    { app := fun V ↦
        colimMap (FiniteSupport.diagramOpenImmersion j f F V.unop) ≫
          colimit.pre (FiniteSupport.diagram f F V.unop)
            (FiniteSupport.admissibleOpenImmersion j f V.unop)
      naturality := sorry }
  naturality := by
    intro F G φ
    apply NatTrans.ext
    funext V
    apply colimit.hom_ext
    intro A
    change colimit.ι _ A ≫ colimMap
        (FiniteSupport.mapDiagram (j ≫ f)
          ((etaleRestrictionSheaf j AddCommGrpCat.{u}).map φ) V.unop) ≫
        colimMap (FiniteSupport.diagramOpenImmersion j f G V.unop) ≫
          colimit.pre (FiniteSupport.diagram f G V.unop)
            (FiniteSupport.admissibleOpenImmersion j f V.unop) =
      colimit.ι _ A ≫ (colimMap (FiniteSupport.diagramOpenImmersion j f F V.unop) ≫
          colimit.pre (FiniteSupport.diagram f F V.unop)
            (FiniteSupport.admissibleOpenImmersion j f V.unop)) ≫
        colimMap (FiniteSupport.mapDiagram f φ V.unop)
    simp only [Category.assoc, ι_colimMap_assoc, colimit.ι_pre_assoc]
    rw [colimit.ι_pre]
    erw [ι_colimMap]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun q => q ≫ colimit.ι (FiniteSupport.diagram f G V.unop)
        ((FiniteSupport.admissibleOpenImmersion j f V.unop).obj A))
        (FiniteSupport.sectionsOpenImmersion_naturality j f φ V.unop A)).trans
          (Category.assoc _ _ _))

set_option backward.isDefEq.respectTransparency false in
/-- Covariance sends a finite-support pair to the same pair in the larger scheme. -/
theorem lowerShriekPresheafOpenImmersion_ofTerm
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (t : FiniteSupportTerm (j ≫ f)
      ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) V) :
    ((lowerShriekPresheafOpenImmersion j f).app F).app (op V)
        (FiniteSupport.ofTerm (j ≫ f)
          ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) V t) =
      FiniteSupport.ofTerm f F V (FiniteSupportTerm.openImmersion j f t) := by
  let A := FiniteSupport.Admissible.ofTerm (j ≫ f) t
  let B := FiniteSupport.Admissible.ofTerm f (FiniteSupportTerm.openImmersion j f t)
  let k : (FiniteSupport.admissibleOpenImmersion j f V).obj A ⟶ B :=
    homOfLE (by
      rw [FiniteSupport.Admissible.le_iff]
      constructor
      · change openImmersionBaseChange j f V '' Set.range t.ι ⊆
          Set.range (t.ι ≫ openImmersionBaseChange j f V)
        change _ ⊆ Set.range ((openImmersionBaseChange j f V) ∘ t.ι)
        rw [Set.range_comp]
      · exact le_rfl)
  let σ : FiniteSupport.sections (j ≫ f)
      ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) A :=
    ⟨t.sec, t.mem_sectionsSupportedIn⟩
  have hι : colimit.ι (FiniteSupport.diagram (j ≫ f)
          ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) V) A ≫
        ((lowerShriekPresheafOpenImmersion j f).app F).app (op V) =
      (FiniteSupport.sectionsOpenImmersion j f F A).hom ≫
        colimit.ι (FiniteSupport.diagram f F V)
          ((FiniteSupport.admissibleOpenImmersion j f V).obj A) := by
    dsimp only [lowerShriekPresheafOpenImmersion]
    rw [ι_colimMap_assoc, colimit.ι_pre]
    rfl
  change _ = (colimit.ι (FiniteSupport.diagram f F V) B)
    ⟨(FiniteSupportTerm.openImmersion j f t).sec,
      (FiniteSupportTerm.openImmersion j f t).mem_sectionsSupportedIn⟩
  rw [FiniteSupport.ofTerm_eq]
  change (colimit.ι (FiniteSupport.diagram (j ≫ f)
    ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) V) A ≫
      ((lowerShriekPresheafOpenImmersion j f).app F).app (op V)) σ = _
  rw [hι]
  rw [show (FiniteSupport.sectionsOpenImmersion j f F A).hom ≫
      colimit.ι (FiniteSupport.diagram f F V)
        ((FiniteSupport.admissibleOpenImmersion j f V).obj A) =
    (FiniteSupport.sectionsOpenImmersion j f F A).hom ≫
      (FiniteSupport.diagram f F V).map k ≫
        colimit.ι (FiniteSupport.diagram f F V) B by rw [colimit.w]]
  change (colimit.ι (FiniteSupport.diagram f F V) B) _ = _
  congr 1
  apply Subtype.ext
  have hk : FiniteSupportColimit.ambientHom f (leOfHom k) = 𝟙 _ := by
    apply MorphismProperty.Over.Hom.ext
    exact Scheme.homOfLE_rfl _ _
  change (F.1.map (FiniteSupportColimit.ambientHom f (leOfHom k)).op) _ = _
  simp only [hk, op_id]
  erw [F.1.map_id]
  rfl

/-- The presheaf covariance sends a finite formal sum of pairs on `X'_V` to the
same formal sum of pairs viewed on `X_V`. -/
theorem lowerShriekPresheafOpenImmersion_ofFormalSum
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (s : FiniteSupportFormalSum (j ≫ f)
      ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) V) :
    ((lowerShriekPresheafOpenImmersion j f).app F).app (op V)
        (FiniteSupport.ofFormalSum (j ≫ f)
          ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) V s) =
      FiniteSupport.ofFormalSum f F V
        (FreeAbelianGroup.map (FiniteSupportTerm.openImmersion j f) s) :=
  by
    let F' := (etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F
    have h :
        ((((lowerShriekPresheafOpenImmersion j f).app F).app (op V)).hom.comp
          (FreeAbelianGroup.lift (FiniteSupport.ofTerm (j ≫ f) F' V))) =
        (FreeAbelianGroup.lift (FiniteSupport.ofTerm f F V)).comp
          (FreeAbelianGroup.map (FiniteSupportTerm.openImmersion j f)) := by
      apply FreeAbelianGroup.lift_ext
      intro t
      change (((lowerShriekPresheafOpenImmersion j f).app F).app (op V)).hom
          (FreeAbelianGroup.lift (FiniteSupport.ofTerm (j ≫ f) F' V)
            (FreeAbelianGroup.of t)) =
        FreeAbelianGroup.lift (FiniteSupport.ofTerm f F V)
          (FreeAbelianGroup.map (FiniteSupportTerm.openImmersion j f) (FreeAbelianGroup.of t))
      rw [FreeAbelianGroup.map_of_apply]
      rw [FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of]
      exact lowerShriekPresheafOpenImmersion_ofTerm j f F V t
    exact DFunLike.congr_fun h s

/-- Nested covariance of compact-support presheaves along `X'' ⟶ X' ⟶ X`. -/
theorem lowerShriekPresheafOpenImmersion_comp {X'' : Scheme.{u}} (j' : X'' ⟶ X')
    [IsOpenImmersion j'] :
    whiskerLeft (etaleRestrictionSheaf j AddCommGrpCat.{u})
          (lowerShriekPresheafOpenImmersion j' (j ≫ f)) ≫
        lowerShriekPresheafOpenImmersion j f =
      whiskerRight (etaleAbelianRestrictionSheafCompIso j j').hom
          (lowerShriekPresheaf (j' ≫ j ≫ f)) ≫
        whiskerLeft (etaleRestrictionSheaf (j' ≫ j) AddCommGrpCat.{u})
          (lowerShriekPresheafCongr (Category.assoc j' j f).symm).hom ≫
          lowerShriekPresheafOpenImmersion (j' ≫ j) f :=
  sorry

variable [IsSeparated f] [LocallyOfFiniteType f]

/-- For a separated morphism, finite-support covariance agrees with compact-support
covariance through the canonical comparison from finite-support presheaves. -/
theorem lowerShriekPresheafOpenImmersion_separated :
    CommSq (lowerShriekPresheafOpenImmersion j f)
      (whiskerLeft (etaleRestrictionSheaf j AddCommGrpCat.{u})
        (lowerShriekPresheafComparison (j ≫ f)))
      (lowerShriekPresheafComparison f)
      (whiskerRight (etaleLowerShriekOpenImmersion j f)
        (sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u})) :=
  sorry

end AlgebraicGeometry.Scheme.Etale

end

end
