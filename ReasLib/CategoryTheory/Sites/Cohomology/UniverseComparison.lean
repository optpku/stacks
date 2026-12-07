module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.UniverseLift
public import ReasLib.CategoryTheory.Sites.Cohomology.Terminal
public import ReasLib.CategoryTheory.Sites.Cohomology.Zero
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.ULift
public import ReasLib.CategoryTheory.Sites.Cech.Cofinal.Surjectivity

/-!
# Faithful changes of coefficient universe

The site is fixed throughout. Coefficient lifting retains every original
section and restriction map, and commutes with continuous restriction and
localization. `cohomology` uses coefficients large enough for the site.
`originalCohomology` instead uses the original coefficient category and
enlarges only the output universe. The all-degree comparisons invert the specified exact lifting maps. Their
named invertibility obligations are distinct from the sectionwise construction;
no equivalence of the entire coefficient categories is asserted.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

universe u v w z v' w'

namespace CategoryTheory.Sheaf.CoefficientUniverse

variable {C : Type v} [Category.{w} C] (J : GrothendieckTopology C)

/-- Change only the coefficient universe of a sheaf of sets. -/
abbrev types : Sheaf J (Type u) ⥤ Sheaf J (Type (max u z)) :=
  sheafCompose J uliftFunctor.{z, u}

/-- The comparison has actual preimages on morphisms. -/
def typesFullyFaithful : (types.{u, v, w, z} J).FullyFaithful :=
  fullyFaithfulSheafCompose J fullyFaithfulULiftFunctor

/-- Lifting sets preserves the original section type by an explicit equivalence. -/
def typesSectionEquiv (F : Sheaf J (Type u)) (V : Cᵒᵖ) :
    ((types.{u, v, w, z} J).obj F).obj.obj V ≃ F.obj.obj V :=
  Equiv.ulift

@[simp]
theorem typesSectionEquiv_restriction (F : Sheaf J (Type u))
    {V W : Cᵒᵖ} (f : V ⟶ W)
    (x : ((types.{u, v, w, z} J).obj F).obj.obj V) :
    typesSectionEquiv J F W (((types.{u, v, w, z} J).obj F).obj.map f x) =
      F.obj.map f (typesSectionEquiv J F V x) := rfl

/-- Coefficient lifting of abelian sheaves. -/
abbrev abelian : Sheaf J AddCommGrpCat.{u} ⥤
    Sheaf J AddCommGrpCat.{max u z} :=
  sheafCompose J AddCommGrpCat.uliftFunctor.{z, u}

/-- No morphisms are lost or added by the coefficient comparison. -/
def abelianFullyFaithful : (abelian.{u, v, w, z} J).FullyFaithful :=
  fullyFaithfulSheafCompose J AddCommGrpCat.uliftFunctorFullyFaithful

/-- The additive section comparison is the ordinary `ULift.down`. -/
def abelianSectionEquiv (F : Sheaf J AddCommGrpCat.{u}) (V : Cᵒᵖ) :
    ((abelian.{u, v, w, z} J).obj F).obj.obj V ≃+ F.obj.obj V :=
  AddEquiv.ulift

@[simp]
theorem abelianSectionEquiv_restriction (F : Sheaf J AddCommGrpCat.{u})
    {V W : Cᵒᵖ} (f : V ⟶ W)
    (x : ((abelian.{u, v, w, z} J).obj F).obj.obj V) :
    abelianSectionEquiv J F W
        (((abelian.{u, v, w, z} J).obj F).obj.map f x) =
      F.obj.map f (abelianSectionEquiv J F V x) := rfl

variable {D : Type v'} [Category.{w'} D]
    (G : C ⥤ D) (K : GrothendieckTopology D) [G.IsContinuous J K]

/-- Restriction and set coefficient lifting commute by the associator of
the actual presheaf functors. -/
def typesRestrictionIso :
    types.{u, v', w', z} K ⋙
        G.sheafPushforwardContinuous (Type (max u z)) J K ≅
      G.sheafPushforwardContinuous (Type u) J K ⋙ types.{u, v, w, z} J :=
  NatIso.ofComponents (fun F =>
    (fullyFaithfulSheafToPresheaf J _).preimageIso
      (Functor.associator G.op F.obj uliftFunctor).symm)
    (by intro F F' f; ext V x; rfl)

/-- Restriction and additive coefficient lifting commute with explicit
identity maps on lifted sections. -/
def abelianRestrictionIso :
    abelian.{u, v', w', z} K ⋙
        G.sheafPushforwardContinuous AddCommGrpCat.{max u z} J K ≅
      G.sheafPushforwardContinuous AddCommGrpCat.{u} J K ⋙
        abelian.{u, v, w, z} J :=
  NatIso.ofComponents (fun F =>
    (fullyFaithfulSheafToPresheaf J _).preimageIso
      (Functor.associator G.op F.obj AddCommGrpCat.uliftFunctor).symm)
    (by intro F F' f; ext V x; rfl)

/-- Localization also preserves the original coefficient comparison. -/
def abelianOverIso (F : Sheaf J AddCommGrpCat.{u}) (x : C) :
    ((abelian.{u, v, w, z} J).obj F).over x ≅
      (abelian.{u, max v w, w, z} (J.over x)).obj (F.over x) :=
  (abelianRestrictionIso.{u, max v w, w, z, v, w}
    (J.over x) (Over.forget x) J).app F

/-- Mathlib supplies Ext in the universe bounding the fixed site's objects
and arrows. This is a theorem, so it installs no global choice of Ext universe. -/
theorem hasExt : HasExt.{max v w}
    (Sheaf J AddCommGrpCat.{max v w}) := by
  letI : IsGrothendieckAbelian.{max v w}
      (Sheaf J AddCommGrpCat.{max v w}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall J _
  exact hasExt_of_enoughInjectives _

/-- Cohomology of an original sheaf, using its faithful coefficient lift.
Only coefficients are enlarged; the site and the given sheaf are retained. -/
def cohomology {E : Type (u + 1)} [Category.{u} E]
    (K : GrothendieckTopology E) (F : Sheaf K AddCommGrpCat.{u})
    (p : ℕ) : AddCommGrpCat.{u + 1} := by
  letI : HasExt.{u + 1} (Sheaf K AddCommGrpCat.{u + 1}) := hasExt K
  exact (Sheaf.functorH.{u + 1, u + 1, u, u + 1} K p).obj
    ((abelian.{u, u + 1, u, u + 1} K).obj F)

section OriginalCoefficients

variable {E : Type (u + 1)} [Category.{u} E]
  (K : GrothendieckTopology E) [HasSheafify K AddCommGrpCat.{u}]

/-- Ext for the original coefficient category, with output in `u + 1`.
This uses the standard localization of cochain complexes at quasi-isomorphisms,
not injectives in the lifted coefficient category. It does not assert
`HasExt.{u}` or select a small representative using an unproved size bound. -/
theorem originalHasExt : HasExt.{u + 1} (Sheaf K AddCommGrpCat.{u}) :=
  HasExt.standard _

/-- Ext of the given original sheaves. Only the output universe is enlarged;
neither input sheaf nor its ambient abelian category is changed. -/
def originalExt (F G : Sheaf K AddCommGrpCat.{u}) (p : ℕ) :
    AddCommGrpCat.{u + 1} := by
  letI := originalHasExt K
  exact AddCommGrpCat.of (Abelian.Ext.{u + 1} F G p)

/-- Global cohomology in the original coefficient category, using its
standard derived localization and the original constant integer sheaf.
This is distinct from `cohomology`, which lifts coefficients first. -/
def originalCohomology (F : Sheaf K AddCommGrpCat.{u}) (p : ℕ) :
    AddCommGrpCat.{u + 1} := by
  letI := originalHasExt K
  exact (Sheaf.functorH.{u + 1, u, u, u + 1} K p).obj F

/-- Original-coefficient cohomology on any specified slice, in all degrees.
The slice sheafification hypothesis is explicit; no global Ext hypothesis
or choice of a replacement slice object is used. -/
def originalCohomologyOver (F : Sheaf K AddCommGrpCat.{u}) (x : E)
    [HasSheafify (K.over x) AddCommGrpCat.{u}] (p : ℕ) :
    AddCommGrpCat.{u + 1} :=
  originalCohomology (K.over x) (F.over x) p

/-- When the smaller Ext endpoint is available, both output universes
represent the same morphisms in the standard derived category. This changes
the output universe only, and is not a coefficient-lifting comparison. -/
def originalExtUniverseEquiv [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    (F G : Sheaf K AddCommGrpCat.{u}) (p : ℕ) :
    originalExt K F G p ≃+ Abelian.Ext.{u} F G p := by
  letI := originalHasExt K
  letI := HasDerivedCategory.standard (Sheaf K AddCommGrpCat.{u})
  exact Abelian.Ext.homAddEquiv.trans Abelian.Ext.homAddEquiv.symm

/-- In particular, the original global endpoint agrees with the usual
smaller-output `Sheaf.H` whenever that endpoint has independently been supplied. -/
def originalCohomologyUniverseEquiv [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    (F : Sheaf K AddCommGrpCat.{u}) (p : ℕ) :
    originalCohomology K F p ≃+ Sheaf.H.{u} F p :=
  originalExtUniverseEquiv K _ F p

/-- The same output-universe comparison on any specified original slice.
Both the sheafification and the smaller Ext input concern only this slice. -/
def originalCohomologyOverUniverseEquiv (F : Sheaf K AddCommGrpCat.{u}) (x : E)
    [HasSheafify (K.over x) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf (K.over x) AddCommGrpCat.{u})] (p : ℕ) :
    originalCohomologyOver K F x p ≃+ Sheaf.H.{u} (F.over x) p :=
  originalCohomologyUniverseEquiv (K.over x) (F.over x) p

/-- The sectionwise universe lift is additive on the actual sheaf morphisms. -/
def abelianHomEquiv (F G : Sheaf K AddCommGrpCat.{u}) :
    (F ⟶ G) ≃+
      ((abelian.{u, u + 1, u, u + 1} K).obj F ⟶
        (abelian.{u, u + 1, u, u + 1} K).obj G) where
  toEquiv := (abelianFullyFaithful K).homEquiv
  map_add' f g := by ext V x; rfl

/-- Coefficient lifting is additive on the actual section maps. -/
instance abelianAdditive : (abelian.{u, u + 1, u, u + 1} K).Additive where
  map_add := by intros; ext V x; rfl

/-- Limits are computed on presheaves and coefficient lifting preserves
limits of abelian groups. This supplies the left exactness input without any
size or injective-resolution hypothesis. -/
instance abelianPreservesFiniteLimits :
    PreservesFiniteLimits (abelian.{u, u + 1, u, u + 1} K) := by
  letI : PreservesFiniteLimits
      (abelian.{u, u + 1, u, u + 1} K ⋙ sheafToPresheaf K AddCommGrpCat.{u + 1}) := by
    change PreservesFiniteLimits
      (sheafToPresheaf K AddCommGrpCat.{u} ⋙
        (Functor.whiskeringRight Eᵒᵖ AddCommGrpCat.{u} AddCommGrpCat.{u + 1}).obj
          AddCommGrpCat.uliftFunctor.{u + 1, u})
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (sheafToPresheaf K AddCommGrpCat.{u + 1})

/-- The forward comparison in every degree, induced by applying coefficient
lifting to cochain complexes and localizing at quasi-isomorphisms.

Preservation of finite colimits remains an explicit input; left exactness
is supplied above. Full faithfulness alone does not prove this map invertible. Both Ext outputs are in `u + 1`, while the
source category still has the original coefficients. -/
def originalExtLiftMap
    [PreservesFiniteColimits (abelian.{u, u + 1, u, u + 1} K)]
    (F G : Sheaf K AddCommGrpCat.{u}) (p : ℕ) :
    originalExt K F G p →+
      (letI := hasExt K
       Abelian.Ext.{u + 1}
         ((abelian.{u, u + 1, u, u + 1} K).obj F)
         ((abelian.{u, u + 1, u, u + 1} K).obj G) p) := by
  letI := originalHasExt K
  letI := hasExt K
  exact (abelian.{u, u + 1, u, u + 1} K).mapExtAddHom F G p

/-- The derived forward map lifts the given morphism in degree zero. -/
@[simp]
theorem originalExtLiftMap_mk₀
    [PreservesFiniteColimits (abelian.{u, u + 1, u, u + 1} K)]
    {F G : Sheaf K AddCommGrpCat.{u}} (f : F ⟶ G) :
    letI := originalHasExt K
    letI := hasExt K
    originalExtLiftMap K F G 0 (Abelian.Ext.mk₀ f) =
      Abelian.Ext.mk₀ ((abelian.{u, u + 1, u, u + 1} K).map f) := by
  letI := originalHasExt K
  letI := hasExt K
  exact Abelian.Ext.mapExactFunctor_mk₀ _ f

/-- The degree-zero Ext comparison is constructed from actual maps and
their `ULift.down` preimages. Full faithfulness is used only in degree zero. -/
def originalExtZeroEquiv (F G : Sheaf K AddCommGrpCat.{u}) :
    originalExt K F G 0 ≃+
      (letI := hasExt K
       Abelian.Ext.{u + 1}
         ((abelian.{u, u + 1, u, u + 1} K).obj F)
         ((abelian.{u, u + 1, u, u + 1} K).obj G) 0) := by
  letI := originalHasExt K
  letI := hasExt K
  exact Abelian.Ext.addEquiv₀.trans
    ((abelianHomEquiv K F G).trans Abelian.Ext.addEquiv₀.symm)

/-- On a degree-zero class, the comparison is exactly the lifted morphism. -/
@[simp]
theorem originalExtZeroEquiv_mk₀ {F G : Sheaf K AddCommGrpCat.{u}} (f : F ⟶ G) :
    letI := originalHasExt K
    letI := hasExt K
    originalExtZeroEquiv K F G (Abelian.Ext.mk₀ f) =
      Abelian.Ext.mk₀ ((abelian.{u, u + 1, u, u + 1} K).map f) := by
  letI := originalHasExt K
  letI := hasExt K
  change Abelian.Ext.addEquiv₀.symm
    ((abelianHomEquiv K F G) (Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ f))) = _
  rw [show Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ f) = f from
    Abelian.Ext.addEquiv₀.apply_symm_apply f]
  rfl

/-- The all-degree forward map agrees with the independently constructed
sectionwise equivalence in degree zero. -/
theorem originalExtLiftMap_zero
    [PreservesFiniteColimits (abelian.{u, u + 1, u, u + 1} K)]
    (F G : Sheaf K AddCommGrpCat.{u}) (e : originalExt K F G 0) :
    originalExtLiftMap K F G 0 e = originalExtZeroEquiv K F G e := by
  letI := originalHasExt K
  obtain ⟨f, rfl⟩ := (Abelian.Ext.mk₀_bijective F G).surjective e
  simp only [originalExtLiftMap_mk₀, originalExtZeroEquiv_mk₀]

/-- Degree-zero global comparison when a terminal object is specified.
Both endpoints are identified with their actual sections at that object. -/
def originalCohomologyZeroEquiv (F : Sheaf K AddCommGrpCat.{u})
    {T : E} (hT : IsTerminal T) :
    originalCohomology K F 0 ≃+ cohomology K F 0 := by
  letI := originalHasExt K
  letI := hasExt K
  exact (Sheaf.H.equiv₀ F hT).trans
    ((abelianSectionEquiv K F (op T)).symm.trans
      (Sheaf.H.equiv₀ ((abelian.{u, u + 1, u, u + 1} K).obj F) hT).symm)

/-- On every specified slice there is a terminal object, so the degree-zero
comparison needs no terminal-object assumption on the original site. -/
def originalCohomologyOverZeroEquiv (F : Sheaf K AddCommGrpCat.{u}) (x : E)
    [HasSheafify (K.over x) AddCommGrpCat.{u}] :
    originalCohomologyOver K F x 0 ≃+
      cohomology (K.over x) (F.over x) 0 :=
  originalCohomologyZeroEquiv (K.over x) (F.over x) Over.mkIdTerminal

end OriginalCoefficients

section GlobalLift

variable {E : Type (u + 1)} [Category.{u} E]
    (K : GrothendieckTopology E)

/-- Sectionwise universe lifting preserves finite colimits of sheaves. This
is an exactness obligation, separate from full faithfulness. -/
theorem abelianPreservesFiniteColimits
    [HasSheafify K AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u + 1}] :
    PreservesFiniteColimits (abelian.{u, u + 1, u, u + 1} K) := by
  let L := abelian.{u, u + 1, u, u + 1} K
  letI : L.PreservesEpimorphisms :=
    { preserves := fun f hf ↦ by
        letI := hf
        letI : Sheaf.IsLocallySurjective f := Sheaf.Cech.isLocallySurjective_of_epi f
        letI : Sheaf.IsLocallySurjective (L.map f) :=
          { imageSieve_mem := fun s ↦ by
              apply K.superset_covering _ (Presheaf.imageSieve_mem K f.hom s.down)
              rintro V i ⟨t, ht⟩
              exact ⟨ULift.up t, congrArg ULift.up ht⟩ }
        exact Sheaf.epi_of_isLocallySurjective (L.map f) }
  letI := Functor.preservesHomology_of_preservesEpis_and_kernels L
  exact Functor.preservesFiniteColimits_of_preservesHomology L

variable [HasSheafify K AddCommGrpCat.{u}]
    [HasSheafify K AddCommGrpCat.{u + 1}]
    [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    [HasExt.{u + 2} (Sheaf K AddCommGrpCat.{u + 1})]

/-- The map from the large constant integer sheaf to the lift of the original
one. It is specified by the lifted universal section at the terminal object.
The inverse equivalences here are the proved degree-zero Hom/section adjunctions. -/
def globalLiftGenerator {T : E} (hT : IsTerminal T) :
    (constantIntegerSheaf.{u + 1, u, u + 1} K) ⟶
      (abelian.{u, u + 1, u, u + 1} K).obj
        (constantIntegerSheaf.{u + 1, u, u} K : Sheaf K AddCommGrpCat.{u}) := by
  let A : Sheaf K AddCommGrpCat.{u} := constantIntegerSheaf.{u + 1, u, u} K
  let B := (abelian.{u, u + 1, u, u + 1} K).obj A
  let x : A.obj.obj (op T) :=
    Sheaf.H.equiv₀.{u, u, u, u + 1} A hT (Abelian.Ext.mk₀ (𝟙 _))
  exact Abelian.Ext.homEquiv₀
    ((Sheaf.H.equiv₀.{u + 2, u + 1, u, u + 1} B hT).symm (ULift.up.{u + 1} x))

/-- The generator map is normalized by the actual lifted universal section. -/
theorem globalLiftGenerator_sections {T : E} (hT : IsTerminal T) :
    Sheaf.H.equiv₀.{u + 2, u + 1, u, u + 1}
        ((abelian.{u, u + 1, u, u + 1} K).obj
          (constantIntegerSheaf.{u + 1, u, u} K)) hT
        (Abelian.Ext.mk₀ (globalLiftGenerator K hT)) =
      ULift.up.{u + 1} (Sheaf.H.equiv₀.{u, u, u, u + 1}
        (constantIntegerSheaf.{u + 1, u, u} K) hT (Abelian.Ext.mk₀ (𝟙 _))) := by
  simp only [globalLiftGenerator, Abelian.Ext.mk₀_homEquiv₀_apply,
    AddEquiv.apply_symm_apply]
  rfl

/-- Actual coefficient-lifting map on global cohomology. It applies the exact
lift to Ext, then precomposes by the specified integer-generator map. Only the
source carrier is lifted; no inverse of a higher Ext comparison is used. -/
def globalLiftMap {T : E} (hT : IsTerminal T) (q : ℕ) :
    Sheaf.functorH.{u, u, u, u + 1} K q ⋙ AddCommGrpCat.uliftFunctor.{u + 2, u} ⟶
      abelian.{u, u + 1, u, u + 1} K ⋙ Sheaf.functorH.{u + 2, u + 1, u, u + 1} K q := by
  letI := abelianPreservesFiniteColimits K
  refine { app := ?_, naturality := ?_ }
  · intro F
    exact AddCommGrpCat.ofHom
      (((Abelian.Ext.mk₀ (globalLiftGenerator K hT)).precomp _ (zero_add q)).comp
        (((abelian.{u, u + 1, u, u + 1} K).mapExtAddHom _ F q).comp
          AddEquiv.ulift.toAddMonoidHom))
  · intro F G f
    ext x
    change (Abelian.Ext.mk₀ (globalLiftGenerator K hT)).comp
        ((x.down.comp (Abelian.Ext.mk₀ f) (add_zero q)).mapExactFunctor _) (zero_add q) =
      ((Abelian.Ext.mk₀ (globalLiftGenerator K hT)).comp
        (x.down.mapExactFunctor _) (zero_add q)).comp
          (Abelian.Ext.mk₀ ((abelian.{u, u + 1, u, u + 1} K).map f)) (add_zero q)
    rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀]
    simp only [Abelian.Ext.comp_assoc_of_third_deg_zero]

/-- In degree zero the lifting map is the lifted original morphism preceded
by the specified integer-generator comparison. -/
theorem globalLiftMap_mk₀ {T : E} (hT : IsTerminal T)
    {F : Sheaf K AddCommGrpCat.{u}}
    (f : constantIntegerSheaf.{u + 1, u, u} K ⟶ F) :
    (globalLiftMap K hT 0).app F (ULift.up (Abelian.Ext.mk₀ f)) =
      Abelian.Ext.mk₀ (globalLiftGenerator K hT ≫
        (abelian.{u, u + 1, u, u + 1} K).map f) := by
  letI := abelianPreservesFiniteColimits K
  change (Abelian.Ext.mk₀ (globalLiftGenerator K hT)).comp
    ((Abelian.Ext.mk₀ f).mapExactFunctor (abelian.{u, u + 1, u, u + 1} K)) (zero_add 0) = _
  rw [Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mk₀_comp_mk₀]

/-- The coefficient lift carries degree-zero classes to the lifts of their
actual sections at the terminal object. -/
theorem globalLiftMap_sections {T : E} (hT : IsTerminal T)
    (F : Sheaf K AddCommGrpCat.{u}) (x : Sheaf.H.{u} F 0) :
    Sheaf.H.equiv₀ ((abelian.{u, u + 1, u, u + 1} K).obj F) hT
        ((globalLiftMap K hT 0).app F (ULift.up x)) =
      ULift.up (Sheaf.H.equiv₀ F hT x) := by
  obtain ⟨f, rfl⟩ := (Abelian.Ext.mk₀_bijective _ F).surjective x
  rw [globalLiftMap_mk₀]
  have h := (Sheaf.H.equiv₀_naturality hT
    ((abelian.{u, u + 1, u, u + 1} K).map f)
    (Abelian.Ext.mk₀ (globalLiftGenerator K hT))).symm
  rw [Sheaf.H.map_apply, Abelian.Ext.mk₀_comp_mk₀, globalLiftGenerator_sections] at h
  exact h.trans (congrArg ULift.up (by
    change f.hom.app (op T)
      (Sheaf.H.equiv₀ (constantIntegerSheaf.{u + 1, u, u} K) hT
        (Abelian.Ext.mk₀ (𝟙 _))) = Sheaf.H.equiv₀ F hT (Abelian.Ext.mk₀ f)
    simpa only [Sheaf.H.map_apply, Abelian.Ext.mk₀_comp_mk₀, Category.id_comp] using
      (Sheaf.H.equiv₀_naturality hT f (Abelian.Ext.mk₀ (𝟙 _)))))

end GlobalLift

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- The terminal-representable/integer comparison preserves the actual
section in degree zero. -/
theorem globalTerminalComparison_sections {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}] [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
    (T : C) (hT : IsTerminal T) (F : Sheaf J AddCommGrpCat.{u}) (x : F.H' 0 T) :
    Sheaf.H.equiv₀ F hT
      (((Abelian.extFunctor 0).mapIso
        (Iso.op (GrothendieckTopology.FreeAbelianYoneda.terminalIsoInteger J T hT).symm)).hom.app F x) =
      Sheaf.cohomologyZeroEquivSections J F T x := by
  obtain ⟨f, rfl⟩ := (Abelian.Ext.mk₀_bijective _ F).surjective x
  change Sheaf.H.equiv₀ F hT
    ((Abelian.Ext.mk₀ (GrothendieckTopology.FreeAbelianYoneda.terminalIsoInteger J T hT).inv).comp
      (Abelian.Ext.mk₀ f) (zero_add 0)) = _
  rw [Abelian.Ext.mk₀_comp_mk₀]
  have h0 {A B : Sheaf J AddCommGrpCat.{u}} (g : A ⟶ B) :
      Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ g) = g :=
    Abelian.Ext.addEquiv₀.apply_symm_apply g
  change AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((constantSheafAdj J AddCommGrpCat.{u} hT).homAddEquiv _ F
        (Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀
          ((GrothendieckTopology.FreeAbelianYoneda.terminalIsoInteger J T hT).inv ≫ f)))) =
    GrothendieckTopology.FreeAbelianYoneda.homAddEquiv J T F
      (Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ f))
  rw [h0, h0]
  change AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((constantSheafAdj J AddCommGrpCat.{u} hT).homEquiv _ F
        ((GrothendieckTopology.FreeAbelianYoneda.terminalIsoInteger J T hT).inv ≫ f)) =
    ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ F f).app (op T)
      (FreeAbelianGroup.of (𝟙 T))
  rw [constantSheafAdj]
  erw [Adjunction.comp_homEquiv]
  change ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ F
    ((GrothendieckTopology.FreeAbelianYoneda.terminalIsoInteger J T hT).inv ≫ f)).app
      (op T) (ULift.up (1 : ℤ)) = _
  simp only [GrothendieckTopology.FreeAbelianYoneda.terminalIsoInteger,
    GrothendieckTopology.freeAbelianTerminalIsoInteger, Iso.trans_inv, Functor.mapIso_inv,
    constantSheaf, Functor.comp_map]
  erw [← Functor.map_comp, ← Functor.map_comp]
  erw [(sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv_naturality_left]
  have hfree : freePUnitIsoInteger.{u}.inv (ULift.up (1 : ℤ)) =
      FreeAbelianGroup.of (PUnit.unit : PUnit.{u + 1}) := by
    change (FreeAbelianGroup.equivFinsupp PUnit).symm
      ((Finsupp.uniqueAddEquiv PUnit.unit).symm (1 : ℤ)) = _
    apply (FreeAbelianGroup.equivFinsupp PUnit).injective
    simp only [AddEquiv.apply_symm_apply]
    apply Finsupp.ext
    intro p
    cases p
    simp [FreeAbelianGroup.equivFinsupp]
  change (((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ F f).app (op T))
    (FreeAbelianGroup.map ((Presheaf.yonedaTerminalIso T hT).inv.app (op T))
      (freePUnitIsoInteger.{u}.inv (ULift.up (1 : ℤ)))) = _
  rw [hfree, FreeAbelianGroup.map_of_apply]
  exact congrArg (fun g ↦
    (((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ F f).app (op T))
      (FreeAbelianGroup.of g)) (hT.hom_ext _ _)


section OriginalRestriction

variable {E B : Type (u + 1)} [Category.{u} E] [Category.{u} B]
  (K : GrothendieckTopology E) (J : GrothendieckTopology B)
  [HasSheafify K AddCommGrpCat.{u}] [HasSheafify J AddCommGrpCat.{u}]
  (G : B ⥤ E) [G.IsContinuous J K]

omit [HasSheafify K AddCommGrpCat.{u}] [HasSheafify J AddCommGrpCat.{u}] in
/-- Continuous restriction is additive on the actual component maps. -/
theorem originalRestrictionAdditive :
    (G.sheafPushforwardContinuous AddCommGrpCat.{u} J K).Additive where
  map_add := by intros; ext V x; rfl

omit [HasSheafify K AddCommGrpCat.{u}] in
/-- Limits of sheaves are computed on their underlying presheaves. -/
theorem originalRestrictionPreservesFiniteLimits :
    PreservesFiniteLimits (G.sheafPushforwardContinuous AddCommGrpCat.{u} J K) := by
  let R := G.sheafPushforwardContinuous AddCommGrpCat.{u} J K
  letI : PreservesFiniteLimits (R ⋙ sheafToPresheaf J AddCommGrpCat.{u}) := by
    change PreservesFiniteLimits (sheafToPresheaf K AddCommGrpCat.{u} ⋙
      (Functor.whiskeringLeft Bᵒᵖ Eᵒᵖ AddCommGrpCat.{u}).obj G.op)
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves R
    (sheafToPresheaf J AddCommGrpCat.{u})

/-- Cocontinuity makes restriction exact: local lifts of sections remain
local lifts after pulling back a covering sieve. No Kan extension in the
original coefficient universe is assumed. -/
theorem originalRestrictionPreservesFiniteColimits [G.IsCocontinuous J K] :
    PreservesFiniteColimits (G.sheafPushforwardContinuous AddCommGrpCat.{u} J K) := by
  let R := G.sheafPushforwardContinuous AddCommGrpCat.{u} J K
  letI := originalRestrictionAdditive K J G
  letI := originalRestrictionPreservesFiniteLimits K J G
  letI : R.PreservesEpimorphisms :=
    { preserves := fun f hf ↦ by
        letI := hf
        letI : Sheaf.IsLocallySurjective f := Sheaf.Cech.isLocallySurjective_of_epi f
        letI : Sheaf.IsLocallySurjective (R.map f) :=
          { imageSieve_mem := fun s ↦
              G.cover_lift J K (Presheaf.imageSieve_mem K f.hom s) }
        exact Sheaf.epi_of_isLocallySurjective (R.map f) }
  letI := Functor.preservesHomology_of_preservesEpis_and_kernels R
  exact Functor.preservesFiniteColimits_of_preservesHomology R

/-- The integer comparison is the sheafification of the restricted unit of
the original constant presheaf. Its direction is fixed before any inversion. -/
def originalRestrictionInteger :
    constantIntegerSheaf.{u + 1, u, u} J ⟶
      (G.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj
        (constantIntegerSheaf.{u + 1, u, u} K) :=
  ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ _).symm
    (Functor.whiskerLeft G.op
      (toSheafify K ((Functor.const Eᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)))))

/-- The canonical global restriction map in every degree, with original
coefficients on both sites and only the Ext output enlarged. -/
def originalRestrictionMap [G.IsCocontinuous J K]
    (F : Sheaf K AddCommGrpCat.{u}) (p : ℕ) :
    originalCohomology K F p ⟶ originalCohomology J
      ((G.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj F) p := by
  letI := originalHasExt K
  letI := originalHasExt J
  letI := originalRestrictionAdditive K J G
  letI := originalRestrictionPreservesFiniteLimits K J G
  letI := originalRestrictionPreservesFiniteColimits K J G
  exact AddCommGrpCat.ofHom
    (((Abelian.Ext.mk₀ (originalRestrictionInteger K J G)).precomp _ (zero_add p)).comp
      ((G.sheafPushforwardContinuous AddCommGrpCat.{u} J K).mapExtAddHom _ F p))

/-- In degree zero the global comparison is the restricted morphism
preceded by the specified integer-generator map. -/
@[simp]
theorem originalRestrictionMap_mk₀ [G.IsCocontinuous J K]
    (F : Sheaf K AddCommGrpCat.{u}) (f : constantIntegerSheaf.{u + 1, u, u} K ⟶ F) :
    letI := originalHasExt K
    letI := originalHasExt J
    originalRestrictionMap K J G F 0 (Abelian.Ext.mk₀ f) =
      Abelian.Ext.mk₀ (originalRestrictionInteger K J G ≫
        (G.sheafPushforwardContinuous AddCommGrpCat.{u} J K).map f) := by
  letI := originalHasExt K
  letI := originalHasExt J
  letI := originalRestrictionAdditive K J G
  letI := originalRestrictionPreservesFiniteLimits K J G
  letI := originalRestrictionPreservesFiniteColimits K J G
  change (Abelian.Ext.mk₀ (originalRestrictionInteger K J G)).comp
    ((Abelian.Ext.mk₀ f).mapExactFunctor
      (G.sheafPushforwardContinuous AddCommGrpCat.{u} J K)) (zero_add 0) = _
  rw [Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mk₀_comp_mk₀]

/-- Naturality of the actual global restriction maps in the original coefficient. -/
theorem originalRestrictionMap_naturality [G.IsCocontinuous J K]
    {F F' : Sheaf K AddCommGrpCat.{u}} (f : F ⟶ F') (p : ℕ) :
    letI := originalHasExt K
    letI := originalHasExt J
    (Sheaf.functorH K p).map f ≫ originalRestrictionMap K J G F' p =
      originalRestrictionMap K J G F p ≫ (Sheaf.functorH J p).map
        ((G.sheafPushforwardContinuous AddCommGrpCat.{u} J K).map f) := by
  letI := originalHasExt K
  letI := originalHasExt J
  letI := originalRestrictionAdditive K J G
  letI := originalRestrictionPreservesFiniteLimits K J G
  letI := originalRestrictionPreservesFiniteColimits K J G
  ext x
  change (Abelian.Ext.mk₀ (originalRestrictionInteger K J G)).comp
      ((x.comp (Abelian.Ext.mk₀ f) (add_zero p)).mapExactFunctor _) (zero_add p) =
    ((Abelian.Ext.mk₀ (originalRestrictionInteger K J G)).comp
      (x.mapExactFunctor _) (zero_add p)).comp
        (Abelian.Ext.mk₀ ((G.sheafPushforwardContinuous AddCommGrpCat.{u} J K).map f))
        (add_zero p)
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀]
  simp only [Abelian.Ext.comp_assoc_of_third_deg_zero]

/-- Object cohomology before restriction, in the standard `u + 1` output
universe. This is literally `F.H'`, not a replacement slice model. -/
def originalObjectCohomology (F : Sheaf K AddCommGrpCat.{u}) (x : E) (p : ℕ) :
    AddCommGrpCat.{u + 1} := by
  letI := originalHasExt K
  exact F.H' p x

/-- Changing only the Ext output universe recovers the existing `H'` endpoint. -/
def originalObjectCohomologyUniverseEquiv
    [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
    (F : Sheaf K AddCommGrpCat.{u}) (x : E) (p : ℕ) :
    originalObjectCohomology K F x p ≃+ F.H' p x :=
  originalExtUniverseEquiv K _ F p

/-- The slice generator is determined by the identity section of the free
abelian Yoneda sheaf at the specified image object. -/
def originalObjectRestrictionInteger (x : B)
    [HasSheafify (J.over x) AddCommGrpCat.{u}] :
    constantIntegerSheaf.{u + 1, u, u} (J.over x) ⟶
      (((G.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj
        (GrothendieckTopology.FreeAbelianYoneda.obj K (G.obj x))).over x) := by
  letI := originalHasExt (J.over x)
  let A := GrothendieckTopology.FreeAbelianYoneda.obj K (G.obj x)
  exact Abelian.Ext.homEquiv₀
    ((Sheaf.H.equiv₀
      (((G.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj A).over x)
      Over.mkIdTerminal).symm
        (GrothendieckTopology.FreeAbelianYoneda.homAddEquiv K (G.obj x) A (𝟙 A)))

/-- Restriction from the literal `H'` endpoint to the specified target slice.
The exact functor is restriction along `G` followed by `Over.forget x`. -/
def originalObjectRestrictionMap [G.IsCocontinuous J K]
    (F : Sheaf K AddCommGrpCat.{u}) (x : B)
    [HasSheafify (J.over x) AddCommGrpCat.{u}] (p : ℕ) :
    originalObjectCohomology K F (G.obj x) p ⟶
      originalCohomologyOver J
        ((G.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj F) x p := by
  letI := originalHasExt K
  letI := originalHasExt (J.over x)
  let R := G.sheafPushforwardContinuous AddCommGrpCat.{u} J K
  let Q := (Over.forget x).sheafPushforwardContinuous AddCommGrpCat.{u} (J.over x) J
  letI := originalRestrictionAdditive K J G
  letI := originalRestrictionAdditive J (J.over x) (Over.forget x)
  letI := originalRestrictionPreservesFiniteLimits K J G
  letI := originalRestrictionPreservesFiniteLimits J (J.over x) (Over.forget x)
  letI := originalRestrictionPreservesFiniteColimits K J G
  letI := originalRestrictionPreservesFiniteColimits J (J.over x) (Over.forget x)
  exact AddCommGrpCat.ofHom
    (((Abelian.Ext.mk₀ (originalObjectRestrictionInteger K J G x)).precomp _ (zero_add p)).comp
      ((R ⋙ Q).mapExtAddHom _ F p))

/-- The canonical localization map identifies object cohomology and slice
cohomology. This obligation concerns this particular map, not an arbitrary iso. -/
theorem originalObjectRestrictionMap_id_isIso
    (F : Sheaf K AddCommGrpCat.{u}) (x : E)
    [HasSheafify (K.over x) AddCommGrpCat.{u}] (p : ℕ) :
    IsIso (originalObjectRestrictionMap K K (𝟭 E) F x p) := by
  sorry

/-- The specified slice comparison, obtained by inverting only the canonical
localization map above. -/
def originalObjectSliceIso (F : Sheaf K AddCommGrpCat.{u}) (x : E)
    [HasSheafify (K.over x) AddCommGrpCat.{u}] (p : ℕ) :
    originalObjectCohomology K F x p ≅ originalCohomologyOver K F x p := by
  let f : originalObjectCohomology K F x p ⟶ originalCohomologyOver K F x p :=
    originalObjectRestrictionMap K K (𝟭 E) F x p
  letI : IsIso f := originalObjectRestrictionMap_id_isIso K F x p
  exact asIso f

end OriginalRestriction

section OriginalLiftComparison

variable {E : Type (u + 1)} [Category.{u} E] (K : GrothendieckTopology E)
  [HasSheafify K AddCommGrpCat.{u}]

/-- Invertibility of the specified exact coefficient-lifting map on Ext.
This is the all-degree extension comparison, separate from full faithfulness. -/
theorem originalExtLiftMap_isIso (F G : Sheaf K AddCommGrpCat.{u}) (p : ℕ) :
    letI := abelianPreservesFiniteColimits K
    IsIso (AddCommGrpCat.ofHom (originalExtLiftMap K F G p)) := by
  sorry

/-- All-degree Ext comparison; the inverse is uniquely determined by the
already specified forward map. -/
def originalExtLiftIso (F G : Sheaf K AddCommGrpCat.{u}) (p : ℕ) :
    originalExt K F G p ≅
      (letI := hasExt K
       AddCommGrpCat.of (Abelian.Ext.{u + 1}
         ((abelian.{u, u + 1, u, u + 1} K).obj F)
         ((abelian.{u, u + 1, u, u + 1} K).obj G) p)) := by
  letI := abelianPreservesFiniteColimits K
  let f : originalExt K F G p ⟶
      (letI := hasExt K
       AddCommGrpCat.of (Abelian.Ext.{u + 1}
         ((abelian.{u, u + 1, u, u + 1} K).obj F)
         ((abelian.{u, u + 1, u, u + 1} K).obj G) p)) :=
    AddCommGrpCat.ofHom (originalExtLiftMap K F G p)
  letI : IsIso f := originalExtLiftMap_isIso K F G p
  exact asIso f

/-- The all-degree Ext iso retains the original forward map in degree zero. -/
theorem originalExtLiftIso_zero (F G : Sheaf K AddCommGrpCat.{u})
    (e : originalExt K F G 0) :
    (originalExtLiftIso K F G 0).hom e = originalExtZeroEquiv K F G e := by
  letI := abelianPreservesFiniteColimits K
  exact originalExtLiftMap_zero K F G e

/-- The large integer generator maps to the double lift of the original
integer generator, followed by the lifted original sheafification unit. -/
def originalLiftInteger :
    constantIntegerSheaf.{u + 1, u, u + 1} K ⟶
      (abelian.{u, u + 1, u, u + 1} K).obj
        (constantIntegerSheaf.{u + 1, u, u} K : Sheaf K AddCommGrpCat.{u}) := by
  let P := (Functor.const Eᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  let i : ULift.{u + 1} ℤ ≃+ ULift.{u + 1} (ULift.{u} ℤ) :=
    (AddEquiv.ulift.trans (AddEquiv.ulift.symm : ℤ ≃+ ULift.{u} ℤ)).trans
      AddEquiv.ulift.symm
  let j : AddCommGrpCat.of (ULift.{u + 1} ℤ) ⟶
      AddCommGrpCat.uliftFunctor.{u + 1, u}.obj (AddCommGrpCat.of (ULift.{u} ℤ)) :=
    AddCommGrpCat.ofHom i.toAddMonoidHom
  exact ((sheafificationAdjunction K AddCommGrpCat.{u + 1}).homEquiv _ _).symm
    ((Functor.const Eᵒᵖ).map j ≫
      (Functor.constComp Eᵒᵖ (AddCommGrpCat.of (ULift.{u} ℤ))
        AddCommGrpCat.uliftFunctor.{u + 1, u}).inv ≫
      Functor.whiskerRight (toSheafify K P) AddCommGrpCat.uliftFunctor.{u + 1, u})

/-- The global lift comparison uses the actual map on Ext and the integer
comparison; it needs no chosen terminal object and no small `HasExt` instance. -/
def originalCohomologyLiftMap (F : Sheaf K AddCommGrpCat.{u}) (p : ℕ) :
    originalCohomology K F p ⟶ cohomology K F p := by
  letI := originalHasExt K
  letI := hasExt K
  letI := abelianPreservesFiniteColimits K
  exact AddCommGrpCat.ofHom
    (((Abelian.Ext.mk₀ (originalLiftInteger K)).precomp _ (zero_add p)).comp
      (originalExtLiftMap K _ F p))

/-- Invertibility of the specified global coefficient comparison. -/
theorem originalCohomologyLiftMap_isIso (F : Sheaf K AddCommGrpCat.{u}) (p : ℕ) :
    IsIso (originalCohomologyLiftMap K F p) := by
  sorry

/-- All-degree original/lifted global comparison with output in `u + 1`. -/
def originalCohomologyLiftIso (F : Sheaf K AddCommGrpCat.{u}) (p : ℕ) :
    originalCohomology K F p ≅ cohomology K F p := by
  letI := originalCohomologyLiftMap_isIso K F p
  exact asIso (originalCohomologyLiftMap K F p)

/-- The same comparison on the actual specified slice. -/
def originalCohomologyOverLiftIso (F : Sheaf K AddCommGrpCat.{u}) (x : E)
    [HasSheafify (K.over x) AddCommGrpCat.{u}] (p : ℕ) :
    originalCohomologyOver K F x p ≅ cohomology (K.over x) (F.over x) p :=
  originalCohomologyLiftIso (K.over x) (F.over x) p

end OriginalLiftComparison

end CategoryTheory.Sheaf.CoefficientUniverse

namespace SheafOfModules.UniverseLift

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}

set_option backward.isDefEq.respectTransparency false in
/-- The existing module coefficient lift is fully faithful: its preimage
applies `ULift.down` to the given linear maps, rather than selecting a morphism
from an existence assertion. -/
def fullyFaithful (R : Sheaf J RingCat.{u}) : (functor R).FullyFaithful where
  preimage {M N} f :=
    { val :=
        { app V := ModuleCat.ofHom
            { toFun := fun x => (f.val.app V (ULift.up x)).down
              map_add' := fun x y =>
                congrArg ULift.down ((f.val.app V).hom.map_add (ULift.up x) (ULift.up y))
              map_smul' := fun r x =>
                congrArg ULift.down
                  (map_smul (f.val.app V).hom
                    (show (ring R).obj.obj V from ULift.up r) (ULift.up x)) }
          naturality := by
            intro V W g
            ext x
            exact congrArg (fun k => (k.hom (ULift.up x)).down) (f.val.naturality g) } }
  map_preimage f := by ext V x; cases x; rfl
  preimage_map f := by ext V x; rfl

/-- The module preimage acts on sections by the specified lowering function. -/
@[simp]
theorem fullyFaithful_preimage_app (R : Sheaf J RingCat.{u})
    {M N : SheafOfModules.{u} R} (f : (functor R).obj M ⟶ (functor R).obj N)
    (V : Cᵒᵖ) (x : M.val.obj V) :
    ((fullyFaithful R).preimage f).val.app V x =
      (f.val.app V (ULift.up x)).down := rfl

/-- Forgetting the lifted scalar action recovers precisely the additive
coefficient comparison already used for cohomology. -/
def toSheafIso (R : Sheaf J RingCat.{u}) :
    functor R ⋙ toSheaf (ring R) ≅
      toSheaf R ⋙ CategoryTheory.Sheaf.CoefficientUniverse.abelian.{u, u + 1, u, u + 1} J :=
  NatIso.ofComponents (fun M =>
    (fullyFaithfulSheafToPresheaf J _).preimageIso
      (NatIso.ofComponents (fun V => Iso.refl _) (by intro V W f; rfl)))
    (by intro M N f; ext V x; rfl)

/-- Computing cohomology after lifting a module agrees with the endpoint
defined from its original additive sheaf. This uses the explicit coefficient
square; no derived equivalence is selected from an invertibility assertion. -/
def cohomologyIso (R : Sheaf J RingCat.{u}) (M : SheafOfModules.{u} R) (p : ℕ) :
    letI : HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1}) :=
      CategoryTheory.Sheaf.CoefficientUniverse.hasExt J
    CategoryTheory.Sheaf.CoefficientUniverse.cohomology J ((toSheaf R).obj M) p ≅
      (CategoryTheory.Sheaf.functorH.{u + 1, u + 1, u, u + 1} J p).obj
        ((toSheaf (ring R)).obj ((functor R).obj M)) := by
  letI : HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1}) :=
    CategoryTheory.Sheaf.CoefficientUniverse.hasExt J
  exact (CategoryTheory.Sheaf.functorH.{u + 1, u + 1, u, u + 1} J p).mapIso
    ((toSheafIso R).app M).symm

/-- Original module cohomology compares with the actual lifted module, not
merely with an unnamed additive coefficient model. -/
def originalCohomologyIso (R : Sheaf J RingCat.{u})
    [HasSheafify J AddCommGrpCat.{u}] (M : SheafOfModules.{u} R) (p : ℕ) :
    letI : HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1}) :=
      CategoryTheory.Sheaf.CoefficientUniverse.hasExt J
    CategoryTheory.Sheaf.CoefficientUniverse.originalCohomology J ((toSheaf R).obj M) p ≅
      (CategoryTheory.Sheaf.functorH.{u + 1, u + 1, u, u + 1} J p).obj
        ((toSheaf (ring R)).obj ((functor R).obj M)) :=
  CategoryTheory.Sheaf.CoefficientUniverse.originalCohomologyLiftIso J
    ((toSheaf R).obj M) p ≪≫ cohomologyIso R M p

end SheafOfModules.UniverseLift
