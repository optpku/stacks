module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exactness of sheaves of abelian groups

This leaf relates categorical kernels, cokernels, monomorphisms, epimorphisms, and exact short
complexes of abelian sheaves to the corresponding local or sectionwise descriptions.  The
categorical `ShortComplex.Exact` interface remains the primary owner; local lifting is exposed as
a reusable predicate and an `iff`, rather than being buried in a chapter proof.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace Sheaf

variable {F G : Sheaf J AddCommGrpCat.{w}} (φ : F ⟶ G)

/-- Lemma 18.3.1 (03CN) (3): a morphism of abelian sheaves is monic exactly when
all of its maps on sections are injective. -/
@[stacks 03CN "sectionwise injectivity"]
theorem mono_iff_app_injective :
    Mono φ ↔ ∀ U : C, Function.Injective (φ.hom.app (op U)) := sorry

variable [HasSheafify J AddCommGrpCat.{w}]

/-- Lemma 18.3.1 (03CN) (4): the cokernel sheaf is the sheafification of the
cokernel of the underlying abelian-presheaf morphism. -/
@[stacks 03CN "cokernel"]
noncomputable def cokernelSheafificationIso :
    cokernel φ ≅
      (presheafToSheaf J AddCommGrpCat.{w}).obj
        (cokernel ((sheafToPresheaf J AddCommGrpCat.{w}).map φ)) :=
  (cokernel.mapIso φ
      ((presheafToSheaf J AddCommGrpCat.{w}).map
        ((sheafToPresheaf J AddCommGrpCat.{w}).map φ))
      ((sheafificationNatIso J AddCommGrpCat.{w}).app F)
      ((sheafificationNatIso J AddCommGrpCat.{w}).app G)
      ((sheafificationNatIso J AddCommGrpCat.{w}).hom.naturality φ)) ≪≫
    (PreservesCokernel.iso (presheafToSheaf J AddCommGrpCat.{w})
      ((sheafToPresheaf J AddCommGrpCat.{w}).map φ)).symm

end Sheaf

namespace ShortComplex

set_option backward.isDefEq.respectTransparency false in
/-- A contracting identity gives exactness in a category with kernels and cokernels.
Both homology objects vanish by explicit splittings; no abelian-category hypothesis is
needed. -/
theorem exact_of_contracting_identity
    {D : Type*} [Category* D] [Preadditive D] [HasKernels D] [HasCokernels D]
    (S : ShortComplex D) (r : S.X₂ ⟶ S.X₁) (s : S.X₃ ⟶ S.X₂)
    (h : r ≫ S.f + S.g ≫ s = 𝟙 S.X₂) : S.Exact := by
  let e := kernel.lift S.g S.f S.zero
  have he : (kernel.ι S.g ≫ r) ≫ e = 𝟙 _ := by
    apply (cancel_mono (kernel.ι S.g)).mp
    have hh := congrArg (fun k ↦ kernel.ι S.g ≫ k) h
    simpa only [Preadditive.comp_add, Category.assoc, kernel.condition_assoc,
      zero_comp, add_zero, Category.comp_id, Category.id_comp, e,
      kernel.lift_ι] using hh
  letI : IsSplitEpi e := ⟨⟨⟨kernel.ι S.g ≫ r, he⟩⟩⟩
  let d := cokernel.desc S.f S.g S.zero
  have hd : d ≫ (s ≫ cokernel.π S.f) = 𝟙 _ := by
    apply (cancel_epi (cokernel.π S.f)).mp
    have hh := congrArg (fun k ↦ k ≫ cokernel.π S.f) h
    simpa only [Preadditive.add_comp, Category.assoc, cokernel.condition,
      comp_zero, zero_add, Category.id_comp, Category.comp_id, d,
      cokernel.π_desc_assoc] using hh
  letI : IsSplitMono d := ⟨⟨⟨s ≫ cokernel.π S.f, hd⟩⟩⟩
  let l := LeftHomologyData.ofHasKernelOfHasCokernel S
  let q := RightHomologyData.ofHasCokernelOfHasKernel S
  have hl : IsZero l.H := isZero_cokernel_of_epi e
  have hq : IsZero q.H := isZero_kernel_of_mono d
  letI : IsIso (leftRightHomologyComparison' l q) := hl.isIso hq _
  exact ⟨HomologyData.ofIsIsoLeftRightHomologyComparison' l q, hl⟩

/-- The sectionwise local lifting condition for a short complex of abelian sheaves. -/
@[stacks 03CN "local lifting condition"]
def IsSectionwiseLocallyExact
    (S : ShortComplex (Sheaf J AddCommGrpCat.{w})) : Prop :=
  ∀ (U : C) (s : S.X₂.obj.obj (Opposite.op U)),
    S.g.hom.app (Opposite.op U) s = 0 →
    ∃ T : J.Cover U, ∀ I : T.Arrow,
      ∃ t : S.X₁.obj.obj (Opposite.op I.Y),
        S.f.hom.app (Opposite.op I.Y) t = S.X₂.obj.map I.f.op s

set_option backward.isDefEq.respectTransparency false in
private theorem exists_kernel_section
    {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) (U : C)
    (s : F.obj.obj (Opposite.op U)) (hs : f.hom.app (Opposite.op U) s = 0) :
    ∃ t : (kernel f).obj.obj (Opposite.op U), (kernel.ι f).hom.app (Opposite.op U) t = s := by
  let E := sheafToPresheaf J AddCommGrpCat.{w} ⋙
    (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (Opposite.op U)
  let x : AddCommGrpCat.of (E.map f).hom.ker := ⟨s, hs⟩
  refine ⟨(PreservesKernel.iso E f).inv ((AddCommGrpCat.kernelIsoKer (E.map f)).inv x), ?_⟩
  change ((AddCommGrpCat.kernelIsoKer (E.map f)).inv ≫
    (PreservesKernel.iso E f).inv ≫ E.map (kernel.ι f)) x = s
  rw [PreservesKernel.iso_inv_ι, AddCommGrpCat.kernelIsoKer_inv_comp_ι]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Local lifting of cycles is local surjectivity onto the actual kernel sheaf. This
identification uses only limits of sheaves, with no sheafification hypothesis. -/
theorem isSectionwiseLocallyExact_iff_isLocallySurjective_kernel_lift
    (S : ShortComplex (Sheaf J AddCommGrpCat.{w})) :
    S.IsSectionwiseLocallyExact ↔
      Sheaf.IsLocallySurjective (kernel.lift S.g S.f S.zero) := by
  let k := kernel.lift S.g S.f S.zero
  let ι := kernel.ι S.g
  have hk (U : Cᵒᵖ) (t : S.X₁.obj.obj U) :
      ι.hom.app U (k.hom.app U t) = S.f.hom.app U t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (sheafToPresheaf J AddCommGrpCat.{w}).map (kernel.lift_ι S.g S.f S.zero)) U) t
  constructor
  · intro h
    constructor
    intro U x
    have hx : S.g.hom.app (Opposite.op U) (ι.hom.app (Opposite.op U) x) = 0 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (sheafToPresheaf J AddCommGrpCat.{w}).map (kernel.condition S.g)) (Opposite.op U)) x
    obtain ⟨T, hT⟩ := h U (ι.hom.app (Opposite.op U) x) hx
    apply J.superset_covering _ T.property
    intro V f hf
    obtain ⟨t, ht⟩ := hT ⟨V, f, hf⟩
    refine ⟨t, ?_⟩
    let E := sheafToPresheaf J AddCommGrpCat.{w} ⋙
      (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (Opposite.op V)
    haveI : Mono (E.map (kernel.ι S.g)) :=
      mono_of_isLimit_fork (isLimitOfHasKernelOfPreservesLimit E S.g)
    apply (AddCommGrpCat.mono_iff_injective (E.map (kernel.ι S.g))).mp inferInstance
    exact (hk _ t).trans (ht.trans (NatTrans.naturality_apply ι.hom f.op x).symm)
  · intro h U s hs
    letI := h
    obtain ⟨x, hx⟩ := exists_kernel_section S.g U s hs
    let T : J.Cover U := ⟨Presheaf.imageSieve k.hom x, Presheaf.imageSieve_mem J k.hom x⟩
    refine ⟨T, ?_⟩
    intro I
    obtain ⟨t, ht⟩ := I.hf
    refine ⟨t, ?_⟩
    rw [← hk, ht]
    exact (NatTrans.naturality_apply ι.hom I.f.op x).trans
      (congrArg (S.X₂.obj.map I.f.op) hx)

/-- Local lifting of cycles implies categorical exactness whenever the short complex has
homology. In particular, the argument does not assume left exact sheafification. -/
theorem exact_of_isSectionwiseLocallyExact
    [J.HasSheafCompose (forget AddCommGrpCat.{w})]
    (S : ShortComplex (Sheaf J AddCommGrpCat.{w})) [S.HasHomology]
    (h : S.IsSectionwiseLocallyExact) : S.Exact := by
  letI := (isSectionwiseLocallyExact_iff_isLocallySurjective_kernel_lift S).mp h
  exact (S.exact_iff_epi_kernel_lift).mpr inferInstance

section WeakSheafification

set_option backward.isDefEq.respectTransparency false in
private def localImageSubgroup {F G : Sheaf J AddCommGrpCat.{w}}
    (f : F ⟶ G) (U : Cᵒᵖ) : AddSubgroup (G.obj.obj U) where
  carrier := {s | Presheaf.imageSieve f.hom s ∈ J U.unop}
  zero_mem' := by
    apply J.superset_covering _ (J.top_mem U.unop)
    intro V i _
    exact ⟨0, by simp⟩
  add_mem' {x y} hx hy := by
    apply J.superset_covering _ (J.intersection_covering hx hy)
    rintro V i ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨a + b, by simp only [map_add, ha, hb]⟩
  neg_mem' {x} hx := by
    apply J.superset_covering _ hx
    rintro V i ⟨a, ha⟩
    exact ⟨-a, by simp only [map_neg, ha]⟩

set_option backward.isDefEq.respectTransparency false in
private def localImagePresheaf {F G : Sheaf J AddCommGrpCat.{w}}
    (f : F ⟶ G) : Cᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj U := AddCommGrpCat.of (localImageSubgroup f U)
  map {U V} i := AddCommGrpCat.ofHom
    { toFun := fun s => ⟨G.obj.map i s, by
        change Presheaf.imageSieve f.hom (G.obj.map i s) ∈ J V.unop
        exact (Presheaf.pullback_imageSieve f.hom (s : G.obj.obj U) i.unop) ▸
          J.pullback_stable i.unop s.property⟩
      map_zero' := Subtype.ext (map_zero (G.obj.map i).hom)
      map_add' := fun x y =>
        Subtype.ext (map_add (G.obj.map i).hom (x : G.obj.obj U) (y : G.obj.obj U)) }
  map_id U := ConcreteCategory.hom_ext _ _ fun s =>
    Subtype.ext (ConcreteCategory.congr_hom (G.obj.map_id U) s)
  map_comp i j := ConcreteCategory.hom_ext _ _ fun s =>
    Subtype.ext (ConcreteCategory.congr_hom (G.obj.map_comp i j) s)

set_option backward.isDefEq.respectTransparency false in
private theorem localImagePresheaf_isSheaf {F G : Sheaf J AddCommGrpCat.{w}}
    (f : F ⟶ G) : Presheaf.IsSheaf J (localImagePresheaf f) := by
  apply Presheaf.isSheaf_of_isSheaf_comp J _ (forget AddCommGrpCat.{w})
  change Presheaf.IsSheaf J
    (((Subfunctor.range (Functor.whiskerRight f.hom (forget AddCommGrpCat.{w}))).sheafify J).toFunctor)
  rw [isSheaf_iff_isSheaf_of_type]
  apply Subfunctor.sheafify_isSheaf
  exact (isSheaf_iff_isSheaf_of_type J _).mp
    ((sheafCompose J (forget AddCommGrpCat.{w})).obj G).property

set_option backward.isDefEq.respectTransparency false in
/-- The local image is formed inside the target, so it stays in the coefficient
universe even when the site has larger object and morphism universes. -/
private def localImage {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) :
    Sheaf J AddCommGrpCat.{w} :=
  ⟨localImagePresheaf f, localImagePresheaf_isSheaf f⟩

set_option backward.isDefEq.respectTransparency false in
private def localImageι {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) :
    localImage f ⟶ G :=
  ⟨{ app U := AddCommGrpCat.ofHom (localImageSubgroup f U).subtype
     naturality _ _ _ := rfl }⟩

set_option backward.isDefEq.respectTransparency false in
private def toLocalImage {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) :
    F ⟶ localImage f :=
  ⟨{ app U := AddCommGrpCat.ofHom
       { toFun := fun s => ⟨f.hom.app U s, by
           change Presheaf.imageSieve f.hom (f.hom.app U s) ∈ J U.unop
           rw [Presheaf.imageSieve_app]
           exact J.top_mem U.unop⟩
         map_zero' := Subtype.ext (map_zero (f.hom.app U).hom)
         map_add' := fun x y => Subtype.ext (map_add (f.hom.app U).hom x y) }
     naturality _ _ i := ConcreteCategory.hom_ext _ _ fun s =>
       Subtype.ext (NatTrans.naturality_apply f.hom i s) }⟩

set_option backward.isDefEq.respectTransparency false in
private theorem toLocalImage_ι {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) :
    toLocalImage f ≫ localImageι f = f := by
  ext U s
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem localImageι_mono {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) :
    Mono (localImageι f) := by
  apply (sheafToPresheaf J AddCommGrpCat.{w}).mono_of_mono_map
  haveI (U : Cᵒᵖ) : Mono ((localImageι f).hom.app U) :=
    (AddCommGrpCat.mono_iff_injective _).mpr Subtype.val_injective
  exact NatTrans.mono_of_mono_app (localImageι f).hom

set_option backward.isDefEq.respectTransparency false in
private theorem toLocalImage_isLocallySurjective {F G : Sheaf J AddCommGrpCat.{w}}
    (f : F ⟶ G) : Sheaf.IsLocallySurjective (toLocalImage f) := by
  constructor
  intro U s
  apply J.superset_covering _ s.property
  rintro V i ⟨t, ht⟩
  exact ⟨t, Subtype.ext ht⟩

variable [HasWeakSheafify J AddCommGrpCat.{w}]

set_option backward.isDefEq.respectTransparency false in
/-- Cokernel projections are locally surjective without left exact
sheafification. Their local-image inclusion splits by the cokernel property. -/
theorem isLocallySurjective_cokernel_π_weak
    {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) :
    Sheaf.IsLocallySurjective (cokernel.π f) := by
  let p := toLocalImage (cokernel.π f)
  let i := localImageι (cokernel.π f)
  haveI : Mono i := localImageι_mono _
  have hpi : p ≫ i = cokernel.π f := toLocalImage_ι _
  have hp : f ≫ p = 0 := by
    apply (cancel_mono i).mp
    rw [Category.assoc, hpi, cokernel.condition, zero_comp]
  let r := cokernel.desc f p hp
  have hri : r ≫ i = 𝟙 _ := by
    apply (cancel_epi (cokernel.π f)).mp
    simp only [← Category.assoc, cokernel.π_desc, Category.comp_id, r, hpi]
  letI : IsSplitEpi i := ⟨⟨⟨r, hri⟩⟩⟩
  letI : IsIso i := isIso_of_mono_of_isSplitEpi i
  letI : Sheaf.IsLocallySurjective p := toLocalImage_isLocallySurjective _
  rw [← hpi]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Local lifting kills left homology using only the cokernel of the locally
surjective kernel lift. No compatibility of left and right homology is used. -/
theorem isZero_leftHomology_of_isSectionwiseLocallyExact
    (S : ShortComplex (Sheaf J AddCommGrpCat.{w}))
    (h : S.IsSectionwiseLocallyExact) : IsZero S.leftHomology := by
  letI := (isSectionwiseLocallyExact_iff_isLocallySurjective_kernel_lift S).mp h
  exact (isZero_cokernel_of_epi (kernel.lift S.g S.f S.zero)).of_iso
    S.leftHomologyIsoCokernelLift

set_option backward.isDefEq.respectTransparency false in
/-- Local lifting gives quotient separation without assuming that left and
right homology are already compatible. -/
theorem mono_cokernelDesc_of_isSectionwiseLocallyExact_weak
    (S : ShortComplex (Sheaf J AddCommGrpCat.{w}))
    (h : S.IsSectionwiseLocallyExact) : Mono (cokernel.desc S.f S.g S.zero) := by
  let q := cokernel.π S.f
  let d := cokernel.desc S.f S.g S.zero
  haveI : Sheaf.IsLocallySurjective q := isLocallySurjective_cokernel_π_weak S.f
  have hcycle (U : C) (s : S.X₂.obj.obj (Opposite.op U))
      (hs : S.g.hom.app (Opposite.op U) s = 0) : q.hom.app (Opposite.op U) s = 0 := by
    obtain ⟨T, hT⟩ := h U s hs
    apply (cokernel S.f).isSeparated _ _ T.property
    intro V i hi
    obtain ⟨t, ht⟩ := hT ⟨V, i, hi⟩
    rw [map_zero, ← NatTrans.naturality_apply q.hom i.op, ← ht]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (sheafToPresheaf J AddCommGrpCat.{w}).map (cokernel.condition S.f))
        (Opposite.op V)) t
  haveI : Sheaf.IsLocallyInjective d := by
    apply (Sheaf.isLocallyInjective_iff_injective d).mpr
    intro U x y hxy
    apply (cokernel S.f).isSeparated _ _
      (J.intersection_covering (Presheaf.imageSieve_mem J q.hom x)
        (Presheaf.imageSieve_mem J q.hom y))
    rintro V i ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [← ha, ← hb]
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hcycle
    rw [map_sub, sub_eq_zero]
    have hd (t : S.X₂.obj.obj (Opposite.op V)) :
        d.hom.app (Opposite.op V) (q.hom.app (Opposite.op V) t) = S.g.hom.app (Opposite.op V) t :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (sheafToPresheaf J AddCommGrpCat.{w}).map
          (cokernel.π_desc S.f S.g S.zero)) (Opposite.op V)) t
    rw [← hd a, ← hd b, ha, hb,
      NatTrans.naturality_apply d.hom i.op x,
      NatTrans.naturality_apply d.hom i.op y, hxy]
  exact Sheaf.mono_of_isLocallyInjective d

set_option backward.isDefEq.respectTransparency false in
/-- Local quotient separation kills right homology. -/
theorem isZero_rightHomology_of_isSectionwiseLocallyExact
    (S : ShortComplex (Sheaf J AddCommGrpCat.{w}))
    (h : S.IsSectionwiseLocallyExact) : IsZero S.rightHomology := by
  letI := mono_cokernelDesc_of_isSectionwiseLocallyExact_weak S h
  exact (isZero_kernel_of_mono (cokernel.desc S.f S.g S.zero)).of_iso
    S.rightHomologyIsoKernelDesc

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison for a locally exact complex is invertible. Its
inverse is the zero morphism between the two vanishing homology objects. -/
theorem isIso_leftRightHomologyComparison_of_isSectionwiseLocallyExact
    (S : ShortComplex (Sheaf J AddCommGrpCat.{w}))
    (h : S.IsSectionwiseLocallyExact) : IsIso S.leftRightHomologyComparison := by
  have hl := isZero_leftHomology_of_isSectionwiseLocallyExact S h
  have hr := isZero_rightHomology_of_isSectionwiseLocallyExact S h
  exact ⟨⟨0, hl.eq_of_src _ _, hr.eq_of_src _ _⟩⟩

/-- Homology data for a locally exact complex under weak sheafification. The
forward map is the canonical comparison and the inverse is explicitly zero;
no inverse or homology data is selected from an existence proof. -/
noncomputable def homologyDataOfIsSectionwiseLocallyExact
    (S : ShortComplex (Sheaf J AddCommGrpCat.{w}))
    (h : S.IsSectionwiseLocallyExact) : S.HomologyData where
  left := S.leftHomologyData
  right := S.rightHomologyData
  iso :=
    { hom := S.leftRightHomologyComparison
      inv := 0
      hom_inv_id := (isZero_leftHomology_of_isSectionwiseLocallyExact S h).eq_of_src _ _
      inv_hom_id := (isZero_rightHomology_of_isSectionwiseLocallyExact S h).eq_of_src _ _ }
  comm := S.π_leftRightHomologyComparison_ι

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem homologyDataOfIsSectionwiseLocallyExact_iso_hom
    (S : ShortComplex (Sheaf J AddCommGrpCat.{w}))
    (h : S.IsSectionwiseLocallyExact) :
    (S.homologyDataOfIsSectionwiseLocallyExact h).iso.hom =
      S.leftRightHomologyComparison := rfl

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem homologyDataOfIsSectionwiseLocallyExact_iso_inv
    (S : ShortComplex (Sheaf J AddCommGrpCat.{w}))
    (h : S.IsSectionwiseLocallyExact) :
    (S.homologyDataOfIsSectionwiseLocallyExact h).iso.inv = 0 := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Local lifting implies exactness under weak sheafification, without a
`HasHomology` hypothesis. The old homology-based and strong APIs remain available. -/
theorem exact_of_isSectionwiseLocallyExact_weak
    (S : ShortComplex (Sheaf J AddCommGrpCat.{w}))
    (h : S.IsSectionwiseLocallyExact) : S.Exact := by
  exact ⟨homologyDataOfIsSectionwiseLocallyExact S h,
    isZero_leftHomology_of_isSectionwiseLocallyExact S h⟩

end WeakSheafification

variable [HasSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [J.HasSheafCompose (forget AddCommGrpCat.{w})]

/-- Exactness is equivalent to local surjectivity of the canonical morphism to the kernel. -/
@[stacks 03CN "kernel-lift criterion"]
theorem exact_iff_isLocallySurjective_kernel_lift
    (S : ShortComplex (Sheaf J AddCommGrpCat.{w})) :
    S.Exact ↔ Sheaf.IsLocallySurjective (kernel.lift S.g S.f S.zero) := by
  rw [S.exact_iff_epi_kernel_lift, Sheaf.isLocallySurjective_iff_epi']

/-- Lemma 18.3.1 (03CN) (6): a short complex of abelian sheaves is exact exactly when it satisfies
the sectionwise local lifting condition. -/
@[stacks 03CN "local exactness"]
theorem exact_iff_locally_surjective_sections
    (S : ShortComplex (Sheaf J AddCommGrpCat.{w})) :
    S.Exact ↔ S.IsSectionwiseLocallyExact := by
  rw [isSectionwiseLocallyExact_iff_isLocallySurjective_kernel_lift,
    exact_iff_isLocallySurjective_kernel_lift]

end ShortComplex

end CategoryTheory
