module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GeneratedSubobject
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.ColimitWitness

/-!
# Explicit generators and presentations of generated module-sheaf subobjects

The section is constructed in the wide pullback defining the intersection.  In particular,
the generator of a generated subobject does not require an unproved membership lemma.
On a small site, free local module sheaves give an epimorphic presentation of the generated
subobject. A formula killing its kernel descends by the cokernel universal property.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w z t

namespace SheafOfModules.Subobject

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}} {M : SheafOfModules.{z} R}
variable [LocallySmall.{z} (SheafOfModules.{z} R)]
variable [WellPowered.{z} (SheafOfModules.{z} R)]

/-- The coherent family consisting of a section and its unique lifts to all members of an
intersection. The inverses used here are the section-image equivalences of monomorphisms. -/
noncomputable def sInfSectionFamily (A : Set (CategoryTheory.Subobject M))
    (U : Cᵒᵖ) (s : M.val.obj U) (hs : ∀ G ∈ A, s ∈ sections G U) :
    ((CategoryTheory.Subobject.wideCospan A ⋙ evaluation R U) ⋙
      CategoryTheory.forget (ModuleCat (R.obj.obj U))).sections := by
  refine ⟨(fun j => ?_), ?_⟩
  · cases j with
    | none => exact s
    | some j =>
      exact (sectionsIso ((equivShrink (CategoryTheory.Subobject M)).symm j) U).inv
        ⟨s, hs _ (by
          rcases j with ⟨_, G, hG, rfl⟩
          simpa using hG)⟩
  · intro j j' f
    cases f with
    | id j => rfl
    | term j =>
      exact LinearEquiv.ofInjective_symm_apply _ _

/-- A section lying in each member of an intersection, lifted using the defining wide
pullback and preservation of limits by evaluation. -/
noncomputable def sInfSection (A : Set (CategoryTheory.Subobject M))
    (U : Cᵒᵖ) (s : M.val.obj U) (hs : ∀ G ∈ A, s ∈ sections G U) :
    (CategoryTheory.Subobject.sInf A : SheafOfModules.{z} R).val.obj U :=
  ((CategoryTheory.Subobject.underlyingIso
    (CategoryTheory.Subobject.widePullbackι A)).inv.val.app U)
      ((Types.isLimitEquivSections
        (isLimitOfPreserves
          (evaluation R U ⋙ CategoryTheory.forget (ModuleCat (R.obj.obj U)))
          (limit.isLimit (CategoryTheory.Subobject.wideCospan A)))).symm
        (sInfSectionFamily A U s hs))

/-- The intersection section maps to the specified ambient section. -/
@[simp] theorem sInfSection_arrow (A : Set (CategoryTheory.Subobject M))
    (U : Cᵒᵖ) (s : M.val.obj U) (hs : ∀ G ∈ A, s ∈ sections G U) :
    inclusionApp (CategoryTheory.Subobject.sInf A) U (sInfSection A U s hs) = s := by
  let x := (Types.isLimitEquivSections
    (isLimitOfPreserves
      (evaluation R U ⋙ CategoryTheory.forget (ModuleCat (R.obj.obj U)))
      (limit.isLimit (CategoryTheory.Subobject.wideCospan A)))).symm
        (sInfSectionFamily A U s hs)
  change ((CategoryTheory.Subobject.sInf A).arrow.val.app U)
    (((CategoryTheory.Subobject.underlyingIso
      (CategoryTheory.Subobject.widePullbackι A)).inv.val.app U) x) = s
  change (((CategoryTheory.Subobject.underlyingIso
    (CategoryTheory.Subobject.widePullbackι A)).inv ≫
      (CategoryTheory.Subobject.mk
        (CategoryTheory.Subobject.widePullbackι A)).arrow).val.app U) x = s
  rw [CategoryTheory.Subobject.underlyingIso_arrow]
  exact Types.isLimitEquivSections_symm_apply
    (isLimitOfPreserves
      (evaluation R U ⋙ CategoryTheory.forget (ModuleCat (R.obj.obj U)))
      (limit.isLimit (CategoryTheory.Subobject.wideCospan A)))
    (sInfSectionFamily A U s hs) none

namespace generatedBySections

/-- The specified generator, explicitly lifted to the intersection defining the generated
subobject. -/
noncomputable def generator {I : Type t} (M : SheafOfModules.{z} R)
    (U : I → C) (s : ∀ i, M.val.obj (op (U i))) (i : I) :
    (generatedBySections M U s : SheafOfModules.{z} R).val.obj (op (U i)) :=
  sInfSection {G | containsSections G U s} (op (U i)) (s i)
    (fun _ hG => hG i)

/-- The explicit lift recovers its prescribed generator under the inclusion. -/
@[simp] theorem generator_arrow {I : Type t} (M : SheafOfModules.{z} R)
    (U : I → C) (s : ∀ i, M.val.obj (op (U i))) (i : I) :
    inclusionApp (generatedBySections M U s) (op (U i)) (generator M U s i) = s i :=
  sInfSection_arrow _ _ _ _

end generatedBySections

namespace generatedBySections

section Presentation

variable {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
variable {𝒪 : Sheaf K RingCat.{u}}
variable [HasSheafify K AddCommGrpCat.{u}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The free module sheaf representing sections over one site object. -/
noncomputable abbrev localFree (U : D) : SheafOfModules.{u} 𝒪 :=
  (PresheafOfModules.sheafification (𝟙 𝒪.obj)).obj
    ((PresheafOfModules.free 𝒪.obj).obj (yoneda.obj U))

/-- The free-Yoneda and sheafification adjunctions, in the form needed for local generators. -/
noncomputable def localFreeEquiv {N : SheafOfModules.{u} 𝒪} {U : D} :
    (localFree U ⟶ N) ≃ N.val.obj (op U) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 𝒪.obj)).trans
    PresheafOfModules.freeYonedaEquiv

/-- Evaluation of a map from a free local summand commutes with postcomposition. -/
theorem localFreeEquiv_comp {N P : SheafOfModules.{u} 𝒪} {U : D}
    (a : localFree U ⟶ N) (b : N ⟶ P) :
    localFreeEquiv (a ≫ b) = (b.val.app (op U)) (localFreeEquiv a) := rfl

variable {I : Type u}

/-- The free sheaf on a family of local generators, retaining their supporting objects. -/
noncomputable abbrev presentationSource (U : I → D) : SheafOfModules.{u} 𝒪 :=
  ∐ (fun i => localFree (𝒪 := 𝒪) (U i))

/-- Extend prescribed local sections to the free sheaf on their supporting objects. -/
noncomputable def fromGenerators {N : SheafOfModules.{u} 𝒪} (U : I → D)
    (t : ∀ i, N.val.obj (op (U i))) : presentationSource U ⟶ N :=
  Sigma.desc (fun i => localFreeEquiv.symm (t i))

@[simp] theorem fromGenerators_generator {N : SheafOfModules.{u} 𝒪} (U : I → D)
    (t : ∀ i, N.val.obj (op (U i))) (i : I) :
    localFreeEquiv (Sigma.ι (fun i => localFree (𝒪 := 𝒪) (U i)) i ≫
      fromGenerators U t) = t i := by
  rw [fromGenerators, Sigma.ι_desc]
  exact localFreeEquiv.apply_symm_apply _

variable (N : SheafOfModules.{u} 𝒪) (U : I → D)
variable (s : ∀ i, N.val.obj (op (U i)))
variable [LocallySmall.{u} (SheafOfModules.{u} 𝒪)]
variable [WellPowered.{u} (SheafOfModules.{u} 𝒪)]

/-- The canonical presentation of the generated subobject by its local generators. -/
noncomputable def presentation : presentationSource U ⟶
    (generatedBySections N U s : SheafOfModules.{u} 𝒪) :=
  fromGenerators U (generator N U s)

@[simp] theorem presentation_generator (i : I) :
    localFreeEquiv (Sigma.ι (fun i => localFree (𝒪 := 𝒪) (U i)) i ≫
      presentation N U s) = generator N U s i :=
  fromGenerators_generator _ _ _

/-- The displayed local generators generate the whole target of the presentation. -/
instance presentation_epi : Epi (presentation N U s) := by
  let G := generatedBySections N U s
  let a := presentation N U s
  let b := a ≫ G.arrow
  have hb : imageSubobject b = G := by
    apply le_antisymm
    · exact imageSubobject_le b a rfl
    · change CategoryTheory.Subobject.sInf {H | containsSections H U s} ≤ imageSubobject b
      apply CategoryTheory.Subobject.sInf_le
      intro i
      refine ⟨localFreeEquiv
        (Sigma.ι (fun i => localFree (𝒪 := 𝒪) (U i)) i ≫
          factorThruImageSubobject b), ?_⟩
      change ((imageSubobject b).arrow.val.app (op (U i)))
        (localFreeEquiv _) = s i
      rw [← localFreeEquiv_comp, Category.assoc, imageSubobject_arrow_comp]
      change localFreeEquiv
        (Sigma.ι (fun i => localFree (𝒪 := 𝒪) (U i)) i ≫
          (presentation N U s ≫ G.arrow)) = s i
      rw [← Category.assoc, localFreeEquiv_comp, presentation_generator]
      exact generator_arrow N U s i
  haveI : IsIso (CategoryTheory.Subobject.ofLE (imageSubobject b) G hb.le) := by
    have he : ∀ (H : CategoryTheory.Subobject N) (e : H = G),
        IsIso (CategoryTheory.Subobject.ofLE H G e.le) := by
      intro H e
      subst H
      rw [CategoryTheory.Subobject.ofLE_refl]
      infer_instance
    exact he _ hb
  have hfac : factorThruImageSubobject b ≫
      CategoryTheory.Subobject.ofLE (imageSubobject b) G hb.le = a := by
    apply (cancel_mono G.arrow).mp
    rw [Category.assoc, CategoryTheory.Subobject.ofLE_arrow, imageSubobject_arrow_comp]
  change Epi a
  rw [← hfac]
  infer_instance

/-- Maps from a generated subobject are determined by their values on the local generators. -/
theorem hom_ext {P : SheafOfModules.{u} 𝒪}
    {a b : (generatedBySections N U s : SheafOfModules.{u} 𝒪) ⟶ P}
    (h : ∀ i, (a.val.app (op (U i))) (generator N U s i) =
      (b.val.app (op (U i))) (generator N U s i)) : a = b := by
  apply (cancel_epi (presentation N U s)).mp
  apply Sigma.hom_ext
  intro i
  apply localFreeEquiv.injective
  let q := Sigma.ι (fun i => localFree (𝒪 := 𝒪) (U i)) i ≫ presentation N U s
  change localFreeEquiv (q ≫ a) = localFreeEquiv (q ≫ b)
  rw [localFreeEquiv_comp q a, localFreeEquiv_comp q b]
  simpa only [q, presentation_generator] using h i

/-- Descent of a prescribed generator formula through the canonical cokernel presentation.
The only compatibility input is the equation saying that the formula kills the relations. -/
noncomputable def desc {P : SheafOfModules.{u} 𝒪}
    (t : ∀ i, P.val.obj (op (U i)))
    (h : kernel.ι (presentation N U s) ≫ fromGenerators U t = 0) :
    (generatedBySections N U s : SheafOfModules.{u} 𝒪) ⟶ P :=
  Abelian.epiDesc (presentation N U s) (fromGenerators U t) h

/-- The descended map has exactly the specified value at each generator. -/
@[simp] theorem desc_generator {P : SheafOfModules.{u} 𝒪}
    (t : ∀ i, P.val.obj (op (U i)))
    (h : kernel.ι (presentation N U s) ≫ fromGenerators U t = 0) (i : I) :
    ((desc N U s t h).val.app (op (U i))) (generator N U s i) = t i := by
  rw [← presentation_generator N U s i, ← localFreeEquiv_comp, Category.assoc]
  simp only [desc, Abelian.comp_epiDesc, fromGenerators_generator]

end Presentation

end generatedBySections

end SheafOfModules.Subobject

namespace SheafOfModules.Subobject.generatedBySections

section TensorPresentation

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.MonoidalCategory SheafOfModules.RingedSite
open scoped TensorProduct

variable {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
variable [K.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [HasSheafify K AddCommGrpCat.{u}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable (O : Sheaf K CommRingCat.{u})

/-- Extend a natural formula on two free local generators, by linearity in both arguments.
No preimages of sections of either generated subobject are selected. -/
noncomputable def freePairMap {P : ringedSiteModuleCategory K O} (U V : D)
    (t : ∀ W : D, (W ⟶ U) → (W ⟶ V) → P.val.obj (op W))
    (ht : ∀ {W W' : D} (a : W' ⟶ W) (b : W ⟶ U) (c : W ⟶ V),
      P.val.map a.op (t W b c) = t W' (a ≫ b) (a ≫ c)) :
    PresheafOfModules.Monoidal.tensorObj
        ((PresheafOfModules.free (ringSheaf K O).obj).obj (yoneda.obj U))
        ((PresheafOfModules.free (ringSheaf K O).obj).obj (yoneda.obj V)) ⟶ P.val where
  app W := (Functor.Monoidal.μIso (ModuleCat.free (O.obj.obj W))
      (W.unop ⟶ U) (W.unop ⟶ V)).hom ≫
    ModuleCat.freeDesc (TypeCat.ofHom fun bc ↦ t W.unop bc.1 bc.2)
  naturality {W W'} a := by
    apply (cancel_epi (Functor.Monoidal.μIso (ModuleCat.free (O.obj.obj W))
      (W.unop ⟶ U) (W.unop ⟶ V)).inv).mp
    apply ModuleCat.free_hom_ext
    intro bc
    simp only [ModuleCat.comp_apply, Functor.Monoidal.μIso_inv,
      Functor.Monoidal.μIso_hom, ModuleCat.free_δ_freeMk]
    simp only [ModuleCat.free_μ_freeMk_tmul_freeMk]
    change
      ModuleCat.freeDesc (TypeCat.ofHom fun bc ↦ t W'.unop bc.1 bc.2)
        ((Functor.LaxMonoidal.μ (ModuleCat.free (O.obj.obj W')) _ _)
          ((PresheafOfModules.Monoidal.tensorObj
            ((PresheafOfModules.free (ringSheaf K O).obj).obj (yoneda.obj U))
            ((PresheafOfModules.free (ringSheaf K O).obj).obj (yoneda.obj V))).map a
              (ModuleCat.freeMk bc.1 ⊗ₜ ModuleCat.freeMk bc.2))) =
        P.val.map a
          (ModuleCat.freeDesc (TypeCat.ofHom fun bc ↦ t W.unop bc.1 bc.2)
            (ModuleCat.freeMk (bc.1, bc.2)))
    have hm (T : D) (b : W.unop ⟶ T) :
        ((PresheafOfModules.free (ringSheaf K O).obj).obj (yoneda.obj T)).map a
            (ModuleCat.freeMk b) = ModuleCat.freeMk (a.unop ≫ b) :=
      ModuleCat.freeDesc_apply _ _
    erw [PresheafOfModules.Monoidal.tensorObj_map_tmul, hm U bc.1, hm V bc.2,
      ModuleCat.free_μ_freeMk_tmul_freeMk, ModuleCat.freeDesc_apply,
      ModuleCat.freeDesc_apply]
    exact (ht a.unop bc.1 bc.2).symm

/-- The free-pair map evaluates to the prescribed formula on basis tensors. -/
@[simp]
theorem freePairMap_mk {P : ringedSiteModuleCategory K O} (U V : D)
    (t : ∀ W : D, (W ⟶ U) → (W ⟶ V) → P.val.obj (op W))
    (ht : ∀ {W W' : D} (a : W' ⟶ W) (b : W ⟶ U) (c : W ⟶ V),
      P.val.map a.op (t W b c) = t W' (a ≫ b) (a ≫ c))
    (W : D) (b : W ⟶ U) (c : W ⟶ V) :
    (freePairMap O U V t ht).app (op W)
      (ModuleCat.freeMk b ⊗ₜ[O.obj.obj (op W)] ModuleCat.freeMk c) = t W b c := by
  change ModuleCat.freeDesc _
    ((Functor.LaxMonoidal.μ (ModuleCat.free (O.obj.obj (op W))) _ _)
      (ModuleCat.freeMk b ⊗ₜ ModuleCat.freeMk c)) = _
  rw [ModuleCat.free_μ_freeMk_tmul_freeMk]
  exact ModuleCat.freeDesc_apply (R := O.obj.obj (op W)) _ (b, c)

/-- The corresponding map from the tensor product of free local module sheaves. -/
noncomputable def localFreePairMap {P : ringedSiteModuleCategory K O} (U V : D)
    (t : ∀ W : D, (W ⟶ U) → (W ⟶ V) → P.val.obj (op W))
    (ht : ∀ {W W' : D} (a : W' ⟶ W) (b : W ⟶ U) (c : W ⟶ V),
      P.val.map a.op (t W b c) = t W' (a ≫ b) (a ≫ c)) :
    tensorObj (localFree (𝒪 := ringSheaf K O) U)
      (localFree (𝒪 := ringSheaf K O) V) ⟶ P :=
  (ModuleSheafification.tensorIso O _ _).hom ≫
    ModuleSheafification.tensorLift O P (freePairMap O U V t ht)

/-- A coproduct-preservation certificate constructed from the actual reflective
sheafification colimit witnesses, independently of the admitted tensor-exactness instances. -/
theorem tensorRightPreservesShape {L : Type u} [SmallCategory L]
    (G : ringedSiteModuleCategory K O) : PreservesColimitsOfShape L (tensorRight G) where
  preservesColimit {F} :=
    { preserves := fun {c} hc ↦ ⟨by
        let A := PresheafOfModules.sheafification (𝟙 (ringSheaf K O).obj)
        let B := SheafOfModules.forget (ringSheaf K O) ⋙
          PresheafOfModules.restrictScalars (𝟙 (ringSheaf K O).obj)
        let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf K O).obj)
        let T := tensorRight (B.obj G)
        letI : PreservesColimitsOfSize.{u, u} T :=
          inferInstanceAs (PreservesColimitsOfSize.{u, u}
            (tensorRight (B.obj G) : PresheafOfModules.{u} (O.obj ⋙ forget₂ _ _) ⥤ _))
        exact adj.reflectiveMapColimitWitness (asIso adj.counit) T (tensorRight G)
          (Tensor.rightComparison G) (fun h ↦ isColimitOfPreserves T h) hc⟩ }

/-- Extend a family of maps on pairs of free summands to the tensor of their coproducts.
The comparisons here are the proven coproduct universal properties of tensor functors. -/
noncomputable def fromTensorGenerators {I L : Type u} (U : I → D) (V : L → D)
    {P : ringedSiteModuleCategory K O}
    (b : ∀ i j, tensorObj (localFree (𝒪 := ringSheaf K O) (U i))
      (localFree (𝒪 := ringSheaf K O) (V j)) ⟶ P) :
    tensorObj (presentationSource (𝒪 := ringSheaf K O) U)
      (presentationSource (𝒪 := ringSheaf K O) V) ⟶ P := by
  -- Supply the diagram-level certificates: otherwise a braided-tensor instance can
  -- bypass the proven shape-level certificate during typeclass search.
  letI : PreservesColimit
      (Discrete.functor fun i ↦ localFree (𝒪 := ringSheaf K O) (U i))
      (tensorRight (presentationSource (𝒪 := ringSheaf K O) V)) :=
    (tensorRightPreservesShape O _).preservesColimit
  letI (i : I) : PreservesColimit
      (Discrete.functor fun j ↦ localFree (𝒪 := ringSheaf K O) (V j))
      (tensorRight (localFree (𝒪 := ringSheaf K O) (U i))) :=
    (tensorRightPreservesShape O _).preservesColimit
  letI (i : I) : PreservesColimit
      (Discrete.functor fun j ↦ localFree (𝒪 := ringSheaf K O) (V j))
      (tensorLeft (localFree (𝒪 := ringSheaf K O) (U i))) :=
    preservesColimit_of_natIso _ (BraidedCategory.tensorLeftIsoTensorRight _).symm
  exact
    (PreservesCoproduct.iso (tensorRight (presentationSource (𝒪 := ringSheaf K O) V))
      (fun i ↦ localFree (𝒪 := ringSheaf K O) (U i))).hom ≫
      Sigma.desc (fun i ↦
        (PreservesCoproduct.iso (tensorLeft (localFree (𝒪 := ringSheaf K O) (U i)))
          (fun j ↦ localFree (𝒪 := ringSheaf K O) (V j))).hom ≫ Sigma.desc (b i))

/-- On each pair of coproduct summands the bilinear extension is the supplied map. -/
@[reassoc (attr := simp)]
theorem fromTensorGenerators_ι {I L : Type u} (U : I → D) (V : L → D)
    {P : ringedSiteModuleCategory K O}
    (b : ∀ i j, tensorObj (localFree (𝒪 := ringSheaf K O) (U i))
      (localFree (𝒪 := ringSheaf K O) (V j)) ⟶ P) (i : I) (j : L) :
    tensorHom (Sigma.ι (fun i ↦ localFree (𝒪 := ringSheaf K O) (U i)) i)
        (Sigma.ι (fun j ↦ localFree (𝒪 := ringSheaf K O) (V j)) j) ≫
      fromTensorGenerators O U V b = b i j := by
  letI : PreservesColimit
      (Discrete.functor fun i ↦ localFree (𝒪 := ringSheaf K O) (U i))
      (tensorRight (presentationSource (𝒪 := ringSheaf K O) V)) :=
    (tensorRightPreservesShape O _).preservesColimit
  letI (i : I) : PreservesColimit
      (Discrete.functor fun j ↦ localFree (𝒪 := ringSheaf K O) (V j))
      (tensorRight (localFree (𝒪 := ringSheaf K O) (U i))) :=
    (tensorRightPreservesShape O _).preservesColimit
  letI (i : I) : PreservesColimit
      (Discrete.functor fun j ↦ localFree (𝒪 := ringSheaf K O) (V j))
      (tensorLeft (localFree (𝒪 := ringSheaf K O) (U i))) :=
    preservesColimit_of_natIso _ (BraidedCategory.tensorLeftIsoTensorRight _).symm
  have hcop {A : Type u} (a : A → ringedSiteModuleCategory.{u, u, u, u} K O)
      (F : ringedSiteModuleCategory.{u, u, u, u} K O ⥤
        ringedSiteModuleCategory.{u, u, u, u} K O)
      [HasCoproduct a] [HasCoproduct (fun k ↦ F.obj (a k))]
      [PreservesColimit (Discrete.functor a) F] (k : A) :
      F.map (Sigma.ι a k) ≫ (PreservesCoproduct.iso F a).hom =
        Sigma.ι (fun k ↦ F.obj (a k)) k := by
    rw [← ι_comp_sigmaComparison, ← PreservesCoproduct.inv_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  unfold fromTensorGenerators
  rw [tensorHom_def', Category.assoc]
  change (tensorLeft (localFree (𝒪 := ringSheaf K O) (U i))).map
      (Sigma.ι (fun j ↦ localFree (𝒪 := ringSheaf K O) (V j)) j) ≫
    (tensorRight (presentationSource (𝒪 := ringSheaf K O) V)).map
      (Sigma.ι (fun i ↦ localFree (𝒪 := ringSheaf K O) (U i)) i) ≫
      _ = _
  simp only [Category.assoc, reassoc_of% (hcop (fun i ↦ localFree (𝒪 := ringSheaf K O) (U i))
      (tensorRight (presentationSource (𝒪 := ringSheaf K O) V)) i), Sigma.ι_desc,
    reassoc_of% (hcop (fun j ↦ localFree (𝒪 := ringSheaf K O) (V j))
      (tensorLeft (localFree (𝒪 := ringSheaf K O) (U i))) j)]

variable {I L : Type u} (N M : ringedSiteModuleCategory K O) (U : I → D) (V : L → D)
variable (s : ∀ i, N.val.obj (op (U i))) (t : ∀ j, M.val.obj (op (V j)))
variable [LocallySmall.{u} (ringedSiteModuleCategory K O)]
variable [WellPowered.{u} (ringedSiteModuleCategory K O)]

/-- Tensoring the two canonical presentations gives an epimorphic presentation. -/
noncomputable abbrev tensorPresentation :=
  tensorHom (presentation N U s) (presentation M V t)

instance tensorPresentation_epi : Epi (tensorPresentation O N M U V s t) := by
  let A := presentationSource (𝒪 := ringSheaf K O) V
  let B := (generatedBySections N U s : ringedSiteModuleCategory K O)
  letI : (tensorRight A).PreservesEpimorphisms :=
    { preserves := fun h _ ↦ by
        letI : PreservesColimit (span h h) (tensorRight A) :=
          (Tensor.rightPreservesFiniteColimits A).preservesFiniteColimits
            WalkingSpan |>.preservesColimit
        exact preserves_epi_of_preservesColimit _ h }
  letI : (tensorRight B).PreservesEpimorphisms :=
    { preserves := fun h _ ↦ by
        letI : PreservesColimit (span h h) (tensorRight B) :=
          (Tensor.rightPreservesFiniteColimits B).preservesFiniteColimits
            WalkingSpan |>.preservesColimit
        exact preserves_epi_of_preservesColimit _ h }
  letI : (tensorLeft B).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms.of_iso (BraidedCategory.tensorLeftIsoTensorRight B).symm
  haveI : Epi ((tensorRight A).map (presentation N U s)) := Functor.map_epi _ _
  haveI : Epi ((tensorLeft B).map (presentation M V t)) := Functor.map_epi _ _
  unfold tensorPresentation
  rw [tensorHom_def]
  change Epi ((tensorRight A).map (presentation N U s) ≫
    (tensorLeft B).map (presentation M V t))
  infer_instance

/-- Descend an explicit bilinear formula. The relation equation is a well-definedness law,
not an existence or invertibility certificate from which unknown data is extracted. -/
noncomputable def tensorDesc {P : ringedSiteModuleCategory K O}
    (b : tensorObj (presentationSource (𝒪 := ringSheaf K O) U)
      (presentationSource (𝒪 := ringSheaf K O) V) ⟶ P)
    (h : kernel.ι (tensorPresentation O N M U V s t) ≫ b = 0) :
    tensorObj (generatedBySections N U s : ringedSiteModuleCategory K O)
      (generatedBySections M V t : ringedSiteModuleCategory K O) ⟶ P :=
  Abelian.epiDesc (tensorPresentation O N M U V s t) b h

@[reassoc (attr := simp)]
theorem tensorPresentation_tensorDesc {P : ringedSiteModuleCategory K O}
    (b : tensorObj (presentationSource (𝒪 := ringSheaf K O) U)
      (presentationSource (𝒪 := ringSheaf K O) V) ⟶ P)
    (h : kernel.ι (tensorPresentation O N M U V s t) ≫ b = 0) :
    tensorPresentation O N M U V s t ≫ tensorDesc O N M U V s t b h = b :=
  Abelian.comp_epiDesc _ _ _

/-- The descended map still has the prescribed value on each pair of free local summands. -/
@[reassoc]
theorem tensorDesc_ι {P : ringedSiteModuleCategory K O}
    (b : ∀ i j, tensorObj (localFree (𝒪 := ringSheaf K O) (U i))
      (localFree (𝒪 := ringSheaf K O) (V j)) ⟶ P)
    (h : kernel.ι (tensorPresentation O N M U V s t) ≫
      fromTensorGenerators O U V b = 0) (i : I) (j : L) :
    tensorHom
        (Sigma.ι (fun i ↦ localFree (𝒪 := ringSheaf K O) (U i)) i ≫
          presentation N U s)
        (Sigma.ι (fun j ↦ localFree (𝒪 := ringSheaf K O) (V j)) j ≫
          presentation M V t) ≫
      tensorDesc O N M U V s t (fromTensorGenerators O U V b) h = b i j := by
  rw [← tensorHom_comp_tensorHom, Category.assoc]
  rw [show tensorHom (presentation N U s) (presentation M V t) =
    tensorPresentation O N M U V s t from rfl,
    tensorPresentation_tensorDesc, fromTensorGenerators_ι]

/-- Maps out of the tensor of generated subobjects are determined by their presentations. -/
theorem tensorPresentation_hom_ext {P : ringedSiteModuleCategory K O}
    {a b : tensorObj (generatedBySections N U s : ringedSiteModuleCategory K O)
      (generatedBySections M V t : ringedSiteModuleCategory K O) ⟶ P}
    (h : tensorPresentation O N M U V s t ≫ a =
      tensorPresentation O N M U V s t ≫ b) : a = b :=
  (cancel_epi (tensorPresentation O N M U V s t)).mp h

end TensorPresentation

end SheafOfModules.Subobject.generatedBySections
