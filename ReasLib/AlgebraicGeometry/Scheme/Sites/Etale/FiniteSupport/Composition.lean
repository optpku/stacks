module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.Composition

/-!
# Transport of finite-support data along a composition identification

For composable scheme morphisms `f' : X ⟶ Y'` and `g : Y' ⟶ Y`, the site
isomorphism `smallEtalePullbackCompIso f' g` identifies `X_V` with `X_{V'}`.
Admissible locally closed supports finite over `V` transport to admissible
supports finite over `V'`, using separatedness of `g` for finiteness of
`Z → V'`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y' Y : Scheme.{u}} (f' : X ⟶ Y') (g : Y' ⟶ Y)
variable [LocallyQuasiFinite f'] [LocallyQuasiFinite (f' ≫ g)]
variable [IsSeparated g]

/-- The scheme morphism `X_V ⟶ X_{V'}` underlying the inverse of
`smallEtalePullbackCompIso f' g` at an étale `Y`-scheme `V`. -/
def compSchemeMap (V : Y.Etale) :
    baseChangeScheme (f' ≫ g) V ⟶
      baseChangeScheme f' ((smallEtalePullback g).obj V) :=
  ((smallEtalePullbackCompIso f' g).inv.app V).left

/-- `compSchemeMap` is the underlying morphism of
`(smallEtalePullbackCompIso f' g).inv` at `V`. -/
theorem compSchemeMap_eq (V : Y.Etale) :
    compSchemeMap f' g V = ((smallEtalePullbackCompIso f' g).inv.app V).left :=
  rfl

/-- The composition identification `X_V ⟶ X_{V'}` is an open immersion. -/
instance isOpenImmersion_compSchemeMap (V : Y.Etale) :
    IsOpenImmersion (compSchemeMap f' g V) :=
  by
    change IsOpenImmersion ((smallEtalePullbackCompIso f' g).inv.app V).left
    infer_instance

@[reassoc]
theorem compSchemeMap_toBase (V : Y.Etale) :
    compSchemeMap f' g V ≫ baseChangeToBase f' ((smallEtalePullback g).obj V) ≫
        pullback.fst V.hom g =
      baseChangeToBase (f' ≫ g) V := by
  change
    ((MorphismProperty.Over.pullbackComp (P := @Etale)
      (Q := (⊤ : MorphismProperty Scheme)) f' g).hom.app V).left ≫
        pullback.fst (pullback.snd V.hom g) f' ≫ pullback.fst V.hom g =
      pullback.fst V.hom (f' ≫ g)
  exact MorphismProperty.Over.pullbackComp_left_fst_fst
    (P := @Etale) (Q := (⊤ : MorphismProperty Scheme)) f' g V

theorem compSchemeMap_toSource (V : Y.Etale) :
    compSchemeMap f' g V ≫
        baseChangeToSource f' ((smallEtalePullback g).obj V) =
      baseChangeToSource (f' ≫ g) V := by
  exact MorphismProperty.Over.w ((smallEtalePullbackCompIso f' g).inv.app V)

namespace FiniteSupport

/-- Transport of an admissible support along `X_V ≅ X_{V'}`. -/
def Admissible.comp {V : Y.Etale} (A : Admissible (f' ≫ g) V) :
    Admissible f' ((smallEtalePullback g).obj V) where
  subset := ⟨compSchemeMap f' g V '' (A.subset : Set _),
    A.subset.2.image
      (compSchemeMap f' g V).isOpenEmbedding.isEmbedding.isInducing
      (compSchemeMap f' g V).isOpenEmbedding.isOpen_range.isLocallyClosed⟩
  ambient := compSchemeMap f' g V ''ᵁ A.ambient
  subset_le_ambient := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, A.subset_le_ambient hx, rfl⟩
  isClosed_in_ambient := by
    let k := compSchemeMap f' g V
    let e := (k.isoImage A.ambient).hom.homeomorph
    have he :
        e '' (A.ambient.ι ⁻¹' (A.subset : Set _)) =
          (k ''ᵁ A.ambient).ι ⁻¹' (k '' (A.subset : Set _)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨A.ambient.ι x, hx, ?_⟩
        change k (A.ambient.ι x) =
          (k ''ᵁ A.ambient).ι ((k.isoImage A.ambient).hom x)
        simpa only [Scheme.Hom.comp_apply] using
          congrArg (fun h => h x) (Scheme.Hom.isoImage_hom_ι k A.ambient).symm
      · intro hy
        change (k ''ᵁ A.ambient).ι y ∈ k '' (A.subset : Set _) at hy
        rcases hy with ⟨z, hz, hzy⟩
        let x := (k.isoImage A.ambient).inv y
        have hxy : (k.isoImage A.ambient).hom x = y := by
          simpa [x, Scheme.Hom.comp_apply] using
            congrArg (fun h => h y) (k.isoImage A.ambient).inv_hom_id
        have hkz : k (A.ambient.ι x) = k z := by
          calc
            k (A.ambient.ι x) = (k ''ᵁ A.ambient).ι
                ((k.isoImage A.ambient).hom x) := by
                  simpa only [Scheme.Hom.comp_apply] using
                    congrArg (fun h => h x)
                      (Scheme.Hom.isoImage_hom_ι k A.ambient).symm
            _ = (k ''ᵁ A.ambient).ι y := by rw [hxy]
            _ = k z := hzy.symm
        have hxz : A.ambient.ι x = z := k.isOpenEmbedding.injective hkz
        refine ⟨x, ?_, hxy⟩
        change A.ambient.ι x ∈ (A.subset : Set _)
        rw [hxz]
        exact hz
    rw [← he]
    exact e.isClosed_image.mpr A.isClosed_in_ambient
  toBase_isFinite := by
    apply (eligible_iff_isFinite f' ((smallEtalePullback g).obj V) _).mp
    refine ⟨LocallyClosedReduction.scheme A.subset,
      LocallyClosedReduction.ι A.subset ≫ compSchemeMap f' g V,
      inferInstance, ?_, ?_⟩
    · letI : IsSeparated (pullback.fst V.hom g) := by
        exact MorphismProperty.pullback_fst V.hom g (inferInstance : IsSeparated g)
      letI : IsFinite
          (((LocallyClosedReduction.ι A.subset ≫ compSchemeMap f' g V) ≫
            baseChangeToBase f' ((smallEtalePullback g).obj V)) ≫
              pullback.fst V.hom g) := by
        have h := A.toBase_isFinite
        rw [← compSchemeMap_toBase f' g V] at h
        exact h
      exact @IsFinite.of_comp _ _ _
        ((LocallyClosedReduction.ι A.subset ≫ compSchemeMap f' g V) ≫
          baseChangeToBase f' ((smallEtalePullback g).obj V))
        (pullback.fst V.hom g) inferInstance
        (MorphismProperty.pullback_fst V.hom g (inferInstance : IsSeparated g))
    · change Set.range (compSchemeMap f' g V ∘ LocallyClosedReduction.ι A.subset) = _
      rw [Set.range_comp, LocallyClosedReduction.range_ι]

/-- Transport of admissible supports records the image locally closed subset
and the image ambient open along `compSchemeMap`. -/
theorem Admissible.comp_spec {V : Y.Etale} (A : Admissible (f' ≫ g) V) :
    ((Admissible.comp f' g A).subset :
        Set (baseChangeScheme f' ((smallEtalePullback g).obj V))) =
      compSchemeMap f' g V '' (A.subset : Set _) ∧
      (Admissible.comp f' g A).ambient = compSchemeMap f' g V ''ᵁ A.ambient :=
  ⟨rfl, rfl⟩

/-- Transport of admissible supports along `X_V ≅ X_{V'}` is monotone. -/
theorem Admissible.comp_mono {V : Y.Etale} {A B : Admissible (f' ≫ g) V}
    (h : A ≤ B) :
    Admissible.comp f' g A ≤ Admissible.comp f' g B :=
  by
    rw [Admissible.le_iff] at h ⊢
    exact ⟨Set.image_mono h.1,
      (compSchemeMap f' g V).image_mono h.2⟩

/-- The functor on admissible supports induced by transport along
`X_V ≅ X_{V'}`. -/
def Admissible.compFunctor (V : Y.Etale) :
    Admissible (f' ≫ g) V ⥤ Admissible f' ((smallEtalePullback g).obj V) where
  obj := Admissible.comp f' g
  map h := CategoryTheory.homOfLE (Admissible.comp_mono f' g (leOfHom h))
  map_id := fun _ ↦ Subsingleton.elim _ _
  map_comp := fun _ _ ↦ Subsingleton.elim _ _

/-- The composition functor acts by `Admissible.comp`. -/
theorem Admissible.compFunctor_obj (V : Y.Etale) (A : Admissible (f' ≫ g) V) :
    (Admissible.compFunctor f' g V).obj A = Admissible.comp f' g A :=
  rfl

/-- The scheme isomorphism from the ambient open of an admissible support on
`X_V` to its image open on `X_{V'}`. -/
def ambientCompSchemeIso {V : Y.Etale} (A : Admissible (f' ≫ g) V) :
    A.ambient.toScheme ≅ (Admissible.comp f' g A).ambient.toScheme :=
  (compSchemeMap f' g V).isoImage A.ambient

/-- The isomorphism of small-étale `X`-schemes identifying the ambient open of
an admissible support on `X_V` with its image open on `X_{V'}`. -/
def ambientCompIso {V : Y.Etale} (A : Admissible (f' ≫ g) V) :
    mk (A.ambient.ι ≫ baseChangeToSource (f' ≫ g) V) ≅
      mk ((Admissible.comp f' g A).ambient.ι ≫
        baseChangeToSource f' ((smallEtalePullback g).obj V)) :=
  MorphismProperty.Over.isoMk (ambientCompSchemeIso f' g A) (by
    change ((compSchemeMap f' g V).isoImage A.ambient).hom ≫
        ((compSchemeMap f' g V ''ᵁ A.ambient).ι ≫
          baseChangeToSource f' ((smallEtalePullback g).obj V)) =
      A.ambient.ι ≫ baseChangeToSource (f' ≫ g) V
    rw [← Category.assoc]
    rw [Scheme.Hom.isoImage_hom_ι]
    rw [Category.assoc, compSchemeMap_toSource])

/-- The underlying scheme isomorphism of `ambientCompIso` is the open-image
isomorphism of `compSchemeMap`. -/
theorem ambientCompIso_hom_left {V : Y.Etale} (A : Admissible (f' ≫ g) V) :
    (ambientCompIso f' g A).hom.left = (ambientCompSchemeIso f' g A).hom :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along the inverse ambient identification transports the support
condition to the image support. -/
theorem sectionsComp_mem (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V : Y.Etale} (A : Admissible (f' ≫ g) V)
    (σ : sections (f' ≫ g) F A) :
    (F.1.mapIso (ambientCompIso f' g A).symm.op).hom.hom σ.1 ∈
      sectionsSupportedIn F (baseChangeToSource f' ((smallEtalePullback g).obj V))
        (Admissible.comp f' g A).subset (Admissible.comp f' g A).ambient
        (Admissible.comp f' g A).subset_le_ambient
        (Admissible.comp f' g A).isClosed_in_ambient := by
  apply (mem_sections f' F (Admissible.comp f' g A) _).2
  rintro _ ⟨y, hy, rfl⟩
  have hx := abelianSheafSectionSupport_restrict_subset F
    (ambientCompIso f' g A).inv σ.1 hy
  have hs := (mem_sections (f' ≫ g) F A σ.1).1 σ.2
    ⟨_, hx, rfl⟩
  refine ⟨A.ambient.ι ((ambientCompIso f' g A).inv.left y), hs, ?_⟩
  have he : (ambientCompSchemeIso f' g A).inv ≫ A.ambient.ι ≫
      compSchemeMap f' g V = (Admissible.comp f' g A).ambient.ι := by
    exact Scheme.Hom.isoImage_inv_ι (compSchemeMap f' g V) A.ambient
  exact congrArg (fun h => h y) he

/-- Transport of supported sections `H_Z(F)` along `X_V ≅ X_{V'}`. -/
def sectionsComp (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V : Y.Etale} (A : Admissible (f' ≫ g) V) :
    sections (f' ≫ g) F A ⟶ sections f' F (Admissible.comp f' g A) :=
  AddCommGrpCat.ofHom
    { toFun := fun σ ↦
        ⟨(F.1.mapIso (ambientCompIso f' g A).symm.op).hom.hom σ.1, sectionsComp_mem f' g F A σ⟩
      map_zero' := by
        apply Subtype.ext
        exact map_zero _
      map_add' := by
        intro σ τ
        apply Subtype.ext
        exact map_add _ _ _ }

/-- Transport of supported sections acts by the inverse of `ambientCompIso`. -/
theorem sectionsComp_apply (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V : Y.Etale} (A : Admissible (f' ≫ g) V)
    (σ : sections (f' ≫ g) F A) :
    ((sectionsComp f' g F A).hom σ).1 =
      (F.1.mapIso (ambientCompIso f' g A).symm.op).hom.hom σ.1 :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The finite-support diagram map sending `H_Z(F)` on `X_V` to `H_Z(F)` on
`X_{V'}`. -/
def diagramComp (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (V : Y.Etale) :
    diagram (f' ≫ g) F V ⟶
      Admissible.compFunctor f' g V ⋙
        diagram f' F ((smallEtalePullback g).obj V) where
  app A := sectionsComp f' g F A
  naturality := by
    intro A B h
    have hc :
        (ambientCompIso f' g B).inv ≫
          FiniteSupportColimit.ambientHom (f' ≫ g) (leOfHom h) =
        FiniteSupportColimit.ambientHom f'
            (Admissible.comp_mono f' g (leOfHom h)) ≫
          (ambientCompIso f' g A).inv := by
      apply MorphismProperty.Over.Hom.ext
      exact Scheme.Hom.isoImage_inv_homOfLE (compSchemeMap f' g V)
        B.ambient A.ambient ((Admissible.le_iff (f' ≫ g) A B).1 (leOfHom h)).2
    have hh := congrArg (fun k => F.1.map k.op) hc
    simp only [op_comp, Functor.map_comp] at hh
    ext σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom hh σ.1

end FiniteSupport

/-- A finite-support pair `(Z, s)` on `X_V` viewed as a pair on `X_{V'}`. -/
def FiniteSupportTerm.comp {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {V : Y.Etale} (t : FiniteSupportTerm (f' ≫ g) F V) :
    FiniteSupportTerm f' F ((smallEtalePullback g).obj V) where
  subscheme := t.subscheme
  ι := t.ι ≫ compSchemeMap f' g V
  ι_isImmersion := by
    letI := t.ι_isImmersion
    infer_instance
  toBase_isFinite := by
    letI : IsSeparated (pullback.fst V.hom g) := by
      exact MorphismProperty.pullback_fst V.hom g (inferInstance : IsSeparated g)
    letI : IsFinite
        (((t.ι ≫ compSchemeMap f' g V) ≫
          baseChangeToBase f' ((smallEtalePullback g).obj V)) ≫
            pullback.fst V.hom g) := by
      have h := t.toBase_isFinite
      rw [← compSchemeMap_toBase f' g V] at h
      exact h
    exact @IsFinite.of_comp _ _ _
      ((t.ι ≫ compSchemeMap f' g V) ≫
        baseChangeToBase f' ((smallEtalePullback g).obj V))
      (pullback.fst V.hom g) inferInstance
      (MorphismProperty.pullback_fst V.hom g (inferInstance : IsSeparated g))
  ambient := compSchemeMap f' g V ''ᵁ t.ambient
  range_subset_ambient := by
    rintro _ ⟨x, rfl⟩
    exact ⟨t.ι x, t.range_subset_ambient ⟨x, rfl⟩, rfl⟩
  isClosed_in_ambient := by
    let k := compSchemeMap f' g V
    let e := (k.isoImage t.ambient).hom.homeomorph
    have he :
        e '' (t.ambient.ι ⁻¹' Set.range t.ι) =
          (k ''ᵁ t.ambient).ι ⁻¹' (k '' Set.range t.ι) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨t.ambient.ι x, hx, ?_⟩
        change k (t.ambient.ι x) =
          (k ''ᵁ t.ambient).ι ((k.isoImage t.ambient).hom x)
        simpa only [Scheme.Hom.comp_apply] using
          congrArg (fun h => h x) (Scheme.Hom.isoImage_hom_ι k t.ambient).symm
      · intro hy
        change (k ''ᵁ t.ambient).ι y ∈ k '' Set.range t.ι at hy
        rcases hy with ⟨z, ⟨w, rfl⟩, hzy⟩
        let x := (k.isoImage t.ambient).inv y
        have hxy : (k.isoImage t.ambient).hom x = y := by
          simpa [x, Scheme.Hom.comp_apply] using
            congrArg (fun h => h y) (k.isoImage t.ambient).inv_hom_id
        have hkz : k (t.ambient.ι x) = k (t.ι w) := by
          calc
            k (t.ambient.ι x) = (k ''ᵁ t.ambient).ι
                ((k.isoImage t.ambient).hom x) := by
                  simpa only [Scheme.Hom.comp_apply] using
                    congrArg (fun h => h x)
                      (Scheme.Hom.isoImage_hom_ι k t.ambient).symm
            _ = (k ''ᵁ t.ambient).ι y := by rw [hxy]
            _ = k (t.ι w) := hzy.symm
        have hxw : t.ambient.ι x = t.ι w := k.isOpenEmbedding.injective hkz
        refine ⟨x, ?_, hxy⟩
        change t.ambient.ι x ∈ Set.range t.ι
        exact ⟨w, hxw.symm⟩
    have hclosed := e.isClosed_image.mpr t.isClosed_in_ambient
    rw [he] at hclosed
    have hrange : Set.range (t.ι ≫ k) = k '' Set.range t.ι := by
      change Set.range (k ∘ t.ι) = _
      exact Set.range_comp k t.ι
    rw [hrange]
    exact hclosed
  sec :=
    ((FiniteSupport.sectionsComp f' g F
          (FiniteSupport.Admissible.ofTerm (f' ≫ g) t)).hom
        ⟨t.sec, t.mem_sectionsSupportedIn⟩).1
  mem_sectionsSupportedIn := by
    have h := ((FiniteSupport.sectionsComp f' g F
      (FiniteSupport.Admissible.ofTerm (f' ≫ g) t)).hom
        ⟨t.sec, t.mem_sectionsSupportedIn⟩).2
    have hrange : Set.range (t.ι ≫ compSchemeMap f' g V) =
        compSchemeMap f' g V '' Set.range t.ι := by
      change Set.range ((compSchemeMap f' g V) ∘ t.ι) = _
      exact Set.range_comp _ _
    change _ ∈ sectionsSupportedIn F (baseChangeToSource f' ((smallEtalePullback g).obj V))
      ⟨compSchemeMap f' g V '' Set.range t.ι, _⟩
      (compSchemeMap f' g V ''ᵁ t.ambient) _ _ at h
    simpa only [← hrange] using h

/-- Composition transport of a finite-support pair records the composed
immersion and the image ambient open. -/
theorem FiniteSupportTerm.comp_spec
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} {V : Y.Etale}
    (t : FiniteSupportTerm (f' ≫ g) F V) :
    (FiniteSupportTerm.comp f' g t).ι = t.ι ≫ compSchemeMap f' g V ∧
      (FiniteSupportTerm.comp f' g t).ambient =
        compSchemeMap f' g V ''ᵁ t.ambient :=
  ⟨rfl, rfl⟩

end AlgebraicGeometry.Scheme.Etale

end
