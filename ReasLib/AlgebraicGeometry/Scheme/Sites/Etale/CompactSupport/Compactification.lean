module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Category.Grp.Zero
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SupportExcision
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CompactSupport
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CompactSupport.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero.OpenImmersion

/-!
# Compactification of compactly supported global étale sections

For an open immersion into a scheme proper over a field, extension by zero
identifies compactly supported global sections with global sections on the
proper target.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]
variable {X Xbar : SchemeOverField k} (j : X ⟶ Xbar)
variable [IsOpenImmersion j.left] [IsProper Xbar.hom]
variable [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
variable [∀ F : X.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction j.left).op.HasLeftKanExtension F]
variable [HasWeakSheafify Xbar.left.smallEtaleTopology AddCommGrpCat.{u}]

/-- The canonical additive comparison `H^0_c(X, F) →+ H^0_c(X̄, j_! F)` obtained
by transporting along the restriction identification `(j_! F)|_X ≅ F` and then
applying covariance of compactly supported global sections along `j`. -/
def globalSectionsCompactSupportCompactify
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    globalSectionsCompactSupportSubgroup X F →+
      globalSectionsCompactSupportSubgroup Xbar
        ((abelianExtensionByZero j.left).obj F) :=
  (globalSectionsCompactSupportOpenImmersion j
      ((abelianExtensionByZero j.left).obj F)).comp
    (globalSectionsCompactSupportMapIso X
      (@CategoryTheory.asIso _ _ _ _
        ((abelianExtensionByZero_adjunction j.left).unit.app F)
        (abelianExtensionByZero_unit_isIso_of_isOpenImmersion j.left F)))

/-- The compactification comparison is covariance along `j` after transport
along the restriction identification `(j_! F)|_X ≅ F`. -/
theorem globalSectionsCompactSupportCompactify_comp
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    globalSectionsCompactSupportCompactify j F =
      (globalSectionsCompactSupportOpenImmersion j
          ((abelianExtensionByZero j.left).obj F)).comp
        (globalSectionsCompactSupportMapIso X
          (@CategoryTheory.asIso _ _ _ _
        ((abelianExtensionByZero_adjunction j.left).unit.app F)
        (abelianExtensionByZero_unit_isIso_of_isOpenImmersion j.left F))) :=
  rfl

/-- The compactification comparison acts by covariance on the transported
compactly supported section. -/
theorem globalSectionsCompactSupportCompactify_apply
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup X F) :
    globalSectionsCompactSupportCompactify j F σ =
      globalSectionsCompactSupportOpenImmersion j
          ((abelianExtensionByZero j.left).obj F)
        (globalSectionsCompactSupportMapIso X
          (@CategoryTheory.asIso _ _ _ _
        ((abelianExtensionByZero_adjunction j.left).unit.app F)
        (abelianExtensionByZero_unit_isIso_of_isOpenImmersion j.left F)) σ) :=
  rfl

/-- Restrict a global section of `j_! F` to the open and then identify the
restriction with `F` using the inverse of the extension-by-zero unit.
The unit isomorphism is the separate, named proof obligation
`abelianExtensionByZero_unit_isIso_of_isOpenImmersion`. -/
def globalSectionsCompactSupportCompactifyRestriction
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    ((abelianExtensionByZero j.left).obj F).obj.obj
        (op (globalEtale Xbar.left)) →+
      F.obj.obj (op (globalEtale X.left)) :=
  (((@CategoryTheory.asIso _ _ _ _
      ((abelianExtensionByZero_adjunction j.left).unit.app F)
      (abelianExtensionByZero_unit_isIso_of_isOpenImmersion j.left F)).inv.hom.app
        (op (globalEtale X.left))).hom).comp
    ((((abelianExtensionByZero j.left).obj F).obj.map
      (globalEtaleOpenImmersion j).op).hom)

/-- Restricting the extension of a compactly supported section recovers its
underlying section, by the covariance restriction formula and the unit identity. -/
theorem globalSectionsCompactSupportCompactifyRestriction_compactify
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup X F) :
    globalSectionsCompactSupportCompactifyRestriction j F
      (globalSectionsCompactSupportCompactify j F σ).val = σ.val := by
  let e := @CategoryTheory.asIso _ _ _ _
    ((abelianExtensionByZero_adjunction j.left).unit.app F)
    (abelianExtensionByZero_unit_isIso_of_isOpenImmersion j.left F)
  change (e.inv.hom.app (op (globalEtale X.left)))
    ((((abelianExtensionByZero j.left).obj F).obj.map (globalEtaleOpenImmersion j).op)
      (extendGlobalCompactSupportSection j ((abelianExtensionByZero j.left).obj F)
        (globalSectionsCompactSupportMapIso X e σ))) = σ.val
  rw [globalSectionsCompactSupportOpenImmersion_restrict]
  change (e.inv.hom.app (op (globalEtale X.left)))
    ((e.hom.hom.app (op (globalEtale X.left))) σ.val) = σ.val
  have h := congrArg (fun f : F ⟶ F => f.hom.app (op (globalEtale X.left))) e.hom_inv_id
  exact ConcreteCategory.congr_hom h σ.val

omit [IsProper Xbar.hom] [IsSeparated X.hom] [LocallyOfFiniteType X.hom] in
/-- Every global section of extension by zero is supported in the open image:
its geometric germ outside that image belongs to a zero stalk. -/
theorem globalSectionsCompactSupportCompactify_support_subset
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : ((abelianExtensionByZero j.left).obj F).obj.obj
      (op (globalEtale Xbar.left))) :
    (abelianSheafSectionSupport ((abelianExtensionByZero j.left).obj F)
      (globalEtale Xbar.left) σ : Set (globalEtale Xbar.left).left) ⊆ Set.range j.left := by
  intro x hx
  by_contra hn
  let Ω := AlgebraicClosure (Xbar.left.residueField x)
  let f := (Scheme.SpecToEquivOfField Ω Xbar.left).symm
    ⟨x, CommRingCat.ofHom (algebraMap (Xbar.left.residueField x) Ω)⟩
  let xbar : GeometricPoint Xbar.left := GeometricPoint.of Ω f
  letI := xbar.field
  letI := xbar.isAlgClosed
  have himage : xbar.image = x := by
    change f default = x
    simp [f]
  have hz := abelianExtensionByZero_stalk_isZero_of_not_mem_opensRange
    j.left F xbar (by
      change xbar.image ∉ (j.left.opensRange : Set Xbar.left)
      rw [himage, Scheme.Hom.coe_opensRange]
      exact hn)
  haveI : Subsingleton (((geometricStalkPoint (globalEtale Xbar.left) xbar).presheafFiber :
      (Xbar.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u}).obj
      ((abelianExtensionByZero j.left).obj F).obj) := by
    have he : geometricStalkPoint (globalEtale Xbar.left) xbar =
        xbar.toSmallEtalePoint := by
      change Scheme.pointSmallEtale (xbar.hom ≫ (globalEtale Xbar.left).hom) =
        Scheme.pointSmallEtale xbar.hom
      rw [show (globalEtale Xbar.left).hom = 𝟙 Xbar.left from rfl, Category.comp_id]
    rw [he]
    exact AddCommGrpCat.subsingleton_of_isZero hz
  exact ((mem_abelianSheafSectionSupport_iff _ _ σ xbar).mp (himage.symm ▸ hx))
    (Subsingleton.elim _ _)

omit [IsSeparated X.hom]
    [∀ F : X.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (etaleRestriction j.left).op.HasLeftKanExtension F]
    [HasWeakSheafify Xbar.left.smallEtaleTopology AddCommGrpCat.{u}] in
/-- A closed subset contained in an open immersion has proper inverse image
when the target is proper. The pullback of its reduced support projects
isomorphically to that support. -/
theorem compactify_isProperOver_preimage
    (Z : TopologicalSpace.Closeds Xbar.left)
    (hZ : (Z : Set Xbar.left) ⊆ Set.range j.left) :
    ClosedSubset.IsProperOver X.hom (Z.preimage j.left.continuous) := by
  let T := ClosedSubschemeStructure.reduced Z
  haveI : IsIso (CategoryTheory.Limits.pullback.snd j.left T.ι) := by
    apply (isIso_iff_isOpenImmersion_and_surjective _).mpr
    refine ⟨inferInstance, ⟨?_⟩⟩
    intro z
    apply (IsOpenImmersion.range_pullbackSnd j.left T.ι).ge
    exact hZ ((Scheme.IdealSheafData.range_vanishingIdeal_subschemeι Z).le ⟨z, rfl⟩)
  haveI : IsProper ((T.comap j.left).ι ≫ X.hom) := by
    rw [← T.comapIso_hom_fst j.left, Category.assoc]
    have he : CategoryTheory.Limits.pullback.fst j.left T.ι ≫ X.hom =
        CategoryTheory.Limits.pullback.snd j.left T.ι ≫ T.ι ≫ Xbar.hom := by
      rw [← j.w, ← Category.assoc, CategoryTheory.Limits.pullback.condition,
        Category.assoc]
    rw [he]
    infer_instance
  have h : ∃ T' : ClosedSubschemeStructure (Z.preimage j.left.continuous),
      IsProper (T'.ι ≫ X.hom) := ⟨T.comap j.left, inferInstance⟩
  exact ((ClosedSubset.isProperOver_tfae X.hom
    (Z.preimage j.left.continuous)).out 1 0).mp h

omit [IsProper Xbar.hom] [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [∀ F : X.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (etaleRestriction j.left).op.HasLeftKanExtension F]
    [HasWeakSheafify Xbar.left.smallEtaleTopology AddCommGrpCat.{u}] in
private theorem compactify_restriction_support
    (G : Sheaf Xbar.left.smallEtaleTopology AddCommGrpCat.{u})
    (s : ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj G).obj.obj
      (op (globalEtale X.left))) :
    abelianSheafSectionSupport ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj G)
        (globalEtale X.left) s =
      abelianSheafSectionSupport G ((etaleRestriction j.left).obj (globalEtale X.left)) s := by
  rfl

omit [IsProper Xbar.hom] [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [∀ F : X.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (etaleRestriction j.left).op.HasLeftKanExtension F]
    [HasWeakSheafify Xbar.left.smallEtaleTopology AddCommGrpCat.{u}] in
private theorem compactify_chart_left : (globalEtaleOpenImmersion j).left = j.left := by
  let f : X.left ⟶ Xbar.left := (globalEtaleOpenImmersion j).left
  have h : f ≫ 𝟙 Xbar.left = 𝟙 X.left ≫ j.left := (globalEtaleOpenImmersion j).w
  exact (Category.comp_id f).symm.trans (h.trans (Category.id_comp j.left))

omit [IsProper Xbar.hom] in
/-- The restriction has proper support: the original closed support is
contained in the open, hence remains proper there, and inverse-unit transport
can only decrease it. -/
theorem hasCompactSupport_globalSectionsCompactSupportCompactifyRestriction
    [IsProper Xbar.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : ((abelianExtensionByZero j.left).obj F).obj.obj
      (op (globalEtale Xbar.left))) :
    HasCompactSupport F (globalSectionsCompactSupportCompactifyRestriction j F σ) := by
  let G := (abelianExtensionByZero j.left).obj F
  let e := @CategoryTheory.asIso _ _ _ _
    ((abelianExtensionByZero_adjunction j.left).unit.app F)
    (abelianExtensionByZero_unit_isIso_of_isOpenImmersion j.left F)
  let Z := abelianSheafSectionSupport G (globalEtale Xbar.left) σ
  letI : ClosedSubset.IsProperOver X.hom (Z.preimage j.left.continuous) :=
    compactify_isProperOver_preimage j Z
    (globalSectionsCompactSupportCompactify_support_subset j F σ)
  apply ClosedSubset.IsProperOver.mono (Z := Z.preimage j.left.continuous)
  change abelianSheafSectionSupport F (globalEtale X.left)
    (e.inv.hom.app (op (globalEtale X.left))
      (G.obj.map (globalEtaleOpenImmersion j).op σ)) ≤ _
  intro x hx
  have hm := (abelianSheafSectionSupport_map_subset e.inv (globalEtale X.left) _) hx
  have hb := (compactify_restriction_support j G _).le hm
  have hr := abelianSheafSectionSupport_restrict_subset G (globalEtaleOpenImmersion j) σ hb
  change j.left x ∈ Z
  rw [← compactify_chart_left j]
  exact hr

/-- The inverse compactification map is restriction of the actual section,
with compact support supplied only as a proof. -/
def globalSectionsCompactSupportCompactifyInverse
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    globalSectionsCompactSupportSubgroup Xbar
        ((abelianExtensionByZero j.left).obj F) →+
      globalSectionsCompactSupportSubgroup X F :=
  ((globalSectionsCompactSupportCompactifyRestriction j F).comp
      (globalSectionsCompactSupportSubgroup Xbar
        ((abelianExtensionByZero j.left).obj F)).subtype).codRestrict
    (globalSectionsCompactSupportSubgroup X F)
    (fun σ => hasCompactSupport_globalSectionsCompactSupportCompactifyRestriction j F σ.val)

/-- On the underlying section, the inverse is precisely restriction followed
by the inverse unit; the support proof does not affect its value. -/
theorem globalSectionsCompactSupportCompactifyInverse_apply
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup Xbar
      ((abelianExtensionByZero j.left).obj F)) :
    (globalSectionsCompactSupportCompactifyInverse j F σ).val =
      globalSectionsCompactSupportCompactifyRestriction j F σ.val := rfl

/-- Restriction recovers a compactly supported section on the open. -/
theorem globalSectionsCompactSupportCompactify_leftInverse
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.LeftInverse (globalSectionsCompactSupportCompactifyInverse j F)
      (globalSectionsCompactSupportCompactify j F) := by
  intro σ
  exact Subtype.ext (globalSectionsCompactSupportCompactifyRestriction_compactify j F σ)

/-- Sections supported in the range of an étale chart are determined there.
This uses the chart together with the common vanishing open as a sheaf cover. -/
private theorem compactify_supportedSection_ext
    {S : Scheme.{u}} (G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    {U V : S.Etale} (φ : V ⟶ U) (s t : G.obj.obj (op U))
    (hs : s ∈ abelianSheafSectionsSupportedIn G U (Set.range φ.left))
    (ht : t ∈ abelianSheafSectionsSupportedIn G U (Set.range φ.left))
    (h : G.obj.map φ.op s = G.obj.map φ.op t) : s = t := by
  rw [mem_abelianSheafSectionsSupportedIn_iff] at hs ht
  let W := largestVanishingOpen G U s ⊓ largestVanishingOpen G U t
  let V₀ : S.Etale := mk (W.ι ≫ U.hom)
  let ψ : V₀ ⟶ U := MorphismProperty.Over.homMk W.ι
  let obj : Bool → S.Etale := fun b => if b then V else V₀
  let f : (b : Bool) → obj b ⟶ U := fun b => by
    cases b
    · exact ψ
    · exact φ
  have hc : Sieve.ofArrows obj f ∈ S.smallEtaleTopology U := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ Set.range φ.left
    · obtain ⟨y, rfl⟩ := hx
      exact Set.mem_iUnion.mpr ⟨true, y, rfl⟩
    · have hxW : x ∈ W := by
        constructor
        · by_contra hn
          exact hx (hs hn)
        · by_contra hn
          exact hx (ht hn)
      exact Set.mem_iUnion.mpr ⟨false, ⟨x, hxW⟩, rfl⟩
  have hz (r : G.obj.obj (op U)) (hr : W ≤ largestVanishingOpen G U r) :
      G.obj.map ψ.op r = 0 := by
    apply (restrict_eq_zero_iff_image_subset G U r _
      (largestVanishingOpen_spec G U r) (le_largestVanishingOpen G U r) ψ).mpr
    rintro _ ⟨x, rfl⟩
    exact hr x.property
  let e (r : G.obj.obj (op U)) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ G.obj.obj (op U) :=
    AddCommGrpCat.ofHom
      { toFun := fun n => n.down • r
        map_zero' := zero_zsmul _
        map_add' := fun _ _ => add_zsmul _ _ _ }
  have he : e s = e t := by
    apply G.property.hom_ext_ofArrows f hc
    intro b
    ext n
    change (G.obj.map (f b).op).hom (n.down • s) =
      (G.obj.map (f b).op).hom (n.down • t)
    simp only [map_zsmul]
    cases b
    · change n.down • G.obj.map ψ.op s = n.down • G.obj.map ψ.op t
      rw [hz s inf_le_left, hz t inf_le_right]
    · change n.down • G.obj.map φ.op s = n.down • G.obj.map φ.op t
      rw [h]
  have hv := ConcreteCategory.congr_hom he (ULift.up 1)
  change (1 : ℤ) • s = (1 : ℤ) • t at hv
  simpa only [one_zsmul] using hv

/-- Re-extension recovers a section of `j_! F`: both sections are supported
in the open, and their restrictions agree by the unit identity. -/
theorem globalSectionsCompactSupportCompactify_rightInverse
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.RightInverse (globalSectionsCompactSupportCompactifyInverse j F)
      (globalSectionsCompactSupportCompactify j F) := by
  intro σ
  apply Subtype.ext
  let G := (abelianExtensionByZero j.left).obj F
  let e := @CategoryTheory.asIso _ _ _ _
    ((abelianExtensionByZero_adjunction j.left).unit.app F)
    (abelianExtensionByZero_unit_isIso_of_isOpenImmersion j.left F)
  apply compactify_supportedSection_ext G (globalEtaleOpenImmersion j)
  · rw [mem_abelianSheafSectionsSupportedIn_iff, compactify_chart_left]
    exact globalSectionsCompactSupportCompactify_support_subset j F _
  · rw [mem_abelianSheafSectionsSupportedIn_iff, compactify_chart_left]
    exact globalSectionsCompactSupportCompactify_support_subset j F _
  change G.obj.map (globalEtaleOpenImmersion j).op
    (extendGlobalCompactSupportSection j G
      (globalSectionsCompactSupportMapIso X e
        (globalSectionsCompactSupportCompactifyInverse j F σ))) =
    G.obj.map (globalEtaleOpenImmersion j).op σ.val
  rw [globalSectionsCompactSupportOpenImmersion_restrict]
  change (e.hom.hom.app (op (globalEtale X.left)))
    ((e.inv.hom.app (op (globalEtale X.left)))
      (G.obj.map (globalEtaleOpenImmersion j).op σ.val)) = _
  have h := congrArg (fun f => f.hom.app (op (globalEtale X.left))) e.inv_hom_id
  exact ConcreteCategory.congr_hom h _

/-- The compactification comparison is injective by its actual restriction inverse. -/
theorem globalSectionsCompactSupportCompactify_injective
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Injective (globalSectionsCompactSupportCompactify j F) :=
  (globalSectionsCompactSupportCompactify_leftInverse j F).injective

/-- The compactification comparison is bijective by the two actual inverse laws. -/
theorem globalSectionsCompactSupportCompactify_bijective
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Bijective (globalSectionsCompactSupportCompactify j F) :=
  ⟨globalSectionsCompactSupportCompactify_injective j F,
    (globalSectionsCompactSupportCompactify_rightInverse j F).surjective⟩

/-- Extension by zero along an open immersion into a proper scheme induces a
canonical additive equivalence on compactly supported global étale sections. -/
def globalSectionsCompactSupportCompactifyEquiv
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    globalSectionsCompactSupportSubgroup X F ≃+
      globalSectionsCompactSupportSubgroup Xbar
        ((abelianExtensionByZero j.left).obj F) :=
  { toFun := globalSectionsCompactSupportCompactify j F
    invFun := globalSectionsCompactSupportCompactifyInverse j F
    left_inv := globalSectionsCompactSupportCompactify_leftInverse j F
    right_inv := globalSectionsCompactSupportCompactify_rightInverse j F
    map_add' := (globalSectionsCompactSupportCompactify j F).map_add }

/-- The underlying additive map of
`globalSectionsCompactSupportCompactifyEquiv` is the compactification
comparison. -/
theorem globalSectionsCompactSupportCompactifyEquiv_apply
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup X F) :
    globalSectionsCompactSupportCompactifyEquiv j F σ =
      globalSectionsCompactSupportCompactify j F σ :=
  rfl

/-- The inverse equivalence computes by restriction of sections. -/
theorem globalSectionsCompactSupportCompactifyEquiv_symm_apply
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup Xbar
      ((abelianExtensionByZero j.left).obj F)) :
    (globalSectionsCompactSupportCompactifyEquiv j F).symm σ =
      globalSectionsCompactSupportCompactifyInverse j F σ := rfl

/-- Extension by zero along an open immersion into a proper scheme identifies
compactly supported global étale sections on the source with all global
sections on the target. -/
def globalSectionsCompactSupportCompactifyGlobalEquiv
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    globalSectionsCompactSupportSubgroup X F ≃+
      ((abelianExtensionByZero j.left).obj F).obj.obj
        (op (globalEtale Xbar.left)) :=
  (globalSectionsCompactSupportCompactifyEquiv j F).trans
    { toFun := (globalSectionsCompactSupportSubgroup Xbar
          ((abelianExtensionByZero j.left).obj F)).subtype
      invFun := fun σ => ⟨σ, hasCompactSupport_of_isProper _ σ⟩
      left_inv := fun σ => Subtype.ext rfl
      right_inv := fun σ => rfl
      map_add' := fun _ _ => rfl }

/-- The underlying map of `globalSectionsCompactSupportCompactifyGlobalEquiv`
is the compactification comparison followed by the inclusion of compactly
supported sections into all global sections. -/
theorem globalSectionsCompactSupportCompactifyGlobalEquiv_apply
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup X F) :
    globalSectionsCompactSupportCompactifyGlobalEquiv j F σ =
      (globalSectionsCompactSupportSubgroup Xbar
          ((abelianExtensionByZero j.left).obj F)).subtype
        (globalSectionsCompactSupportCompactify j F σ) :=
  rfl

/-- A proper closed support contained in an open stays proper on that open.
Properness of the ambient scheme is unnecessary. -/
theorem isProperOver_preimage_open_of_support_subset
    {U V S : Scheme.{u}} (i : U ⟶ V) (a : U ⟶ S) (b : V ⟶ S)
    [IsOpenImmersion i] [LocallyOfFiniteType a] [LocallyOfFiniteType b]
    (hi : i ≫ b = a) (Z : TopologicalSpace.Closeds V)
    [ClosedSubset.IsProperOver b Z] (hZ : (Z : Set V) ⊆ Set.range i) :
    ClosedSubset.IsProperOver a (Z.preimage i.continuous) := by
  let T := ClosedSubschemeStructure.reduced Z
  haveI : IsIso (CategoryTheory.Limits.pullback.snd i T.ι) := by
    apply (isIso_iff_isOpenImmersion_and_surjective _).mpr
    refine ⟨inferInstance, ⟨?_⟩⟩
    intro z
    apply (IsOpenImmersion.range_pullbackSnd i T.ι).ge
    exact hZ ((Scheme.IdealSheafData.range_vanishingIdeal_subschemeι Z).le ⟨z, rfl⟩)
  haveI : IsProper ((T.comap i).ι ≫ a) := by
    rw [← T.comapIso_hom_fst i, Category.assoc]
    have he : CategoryTheory.Limits.pullback.fst i T.ι ≫ a =
        CategoryTheory.Limits.pullback.snd i T.ι ≫ T.ι ≫ b := by
      rw [← hi, ← Category.assoc, CategoryTheory.Limits.pullback.condition,
        Category.assoc]
    rw [he]
    infer_instance
  have h : ∃ T' : ClosedSubschemeStructure (Z.preimage i.continuous),
      IsProper (T'.ι ≫ a) := ⟨T.comap i, inferInstance⟩
  exact ((ClosedSubset.isProperOver_tfae a
    (Z.preimage i.continuous)).out 1 0).mp h

section SupportedOpenRestriction

variable {A B : SchemeOverField k} (i : A ⟶ B) [IsOpenImmersion i.left]
    [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    [IsSeparated B.hom] [LocallyOfFiniteType B.hom]

/-- A compactly supported section whose support lies in an open is the
extension of a compactly supported section on that open. The witness is its
actual restriction, with proper support inherited from the original support. -/
theorem globalSectionsCompactSupportOpenImmersion_exists_of_support_subset
    (G : Sheaf B.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup B G)
    (hσ : (abelianSheafSectionSupport G (globalEtale B.left) σ.val :
        Set (globalEtale B.left).left) ⊆
      Set.range i.left) :
    ∃ τ, globalSectionsCompactSupportOpenImmersion i G τ = σ := by
  let Z := abelianSheafSectionSupport G (globalEtale B.left) σ.val
  letI : ClosedSubset.IsProperOver B.hom Z := σ.property
  letI := isProperOver_preimage_open_of_support_subset i.left A.hom B.hom i.w Z hσ
  have hchart : (globalEtaleOpenImmersion i).left = i.left := by
    let g : A.left ⟶ B.left := (globalEtaleOpenImmersion i).left
    have h : g ≫ 𝟙 B.left = 𝟙 A.left ≫ i.left := (globalEtaleOpenImmersion i).w
    exact (Category.comp_id g).symm.trans (h.trans (Category.id_comp i.left))
  letI : IsOpenImmersion (globalEtaleOpenImmersion i).left := by
    rw [hchart]
    infer_instance
  have hs : HasCompactSupport
      ((etaleRestrictionSheaf i.left AddCommGrpCat.{u}).obj G)
      (G.obj.map (globalEtaleOpenImmersion i).op σ.val) := by
    apply ClosedSubset.IsProperOver.mono (Z := Z.preimage i.left.continuous)
    intro x hx
    have hr := abelianSheafSectionSupport_restrict_subset G
      (globalEtaleOpenImmersion i) σ.val hx
    change i.left x ∈ Z
    rw [← hchart]
    exact hr
  let τ : globalSectionsCompactSupportSubgroup A
      ((etaleRestrictionSheaf i.left AddCommGrpCat.{u}).obj G) :=
    ⟨G.obj.map (globalEtaleOpenImmersion i).op σ.val, hs⟩
  refine ⟨τ, Subtype.ext ?_⟩
  apply supportedSection_ext_of_isOpenImmersion G (globalEtaleOpenImmersion i)
  · rw [hchart]
    exact globalSectionsCompactSupportOpenImmersion_mem_image i G τ
  · rw [mem_abelianSheafSectionsSupportedIn_iff, hchart]
    exact hσ
  exact globalSectionsCompactSupportOpenImmersion_restrict i G τ

end SupportedOpenRestriction


/-- Transporting compactly supported sections through a coefficient isomorphism
and its inverse cancels, without unfolding either coefficient sheaf. -/
theorem globalSectionsCompactSupportMapIso_symm_apply
    (S : SchemeOverField k) [IsSeparated S.hom] [LocallyOfFiniteType S.hom]
    {F G : Sheaf S.left.smallEtaleTopology AddCommGrpCat.{u}} (e : F ≅ G)
    (σ : globalSectionsCompactSupportSubgroup S G) :
    globalSectionsCompactSupportMapIso S e
      (globalSectionsCompactSupportMapIso S e.symm σ) = σ := by
  apply Subtype.ext
  simp only [globalSectionsCompactSupportMapIso_apply, Iso.symm_hom]
  exact ConcreteCategory.congr_hom
    (congrArg (fun α : G ⟶ G => α.hom.app (op (globalEtale S.left)))
      e.inv_hom_id) σ.val

/-- A compact subset of a scheme is contained in a quasi-compact open.
The open is the union of a finite subcover by affine opens. -/
theorem compactSubset_exists_quasiCompactOpen {S : Scheme.{u}}
    (K : Set S) (hK : IsCompact K) :
    ∃ W : S.Opens, IsCompact (W : Set S) ∧ K ⊆ W := by
  classical
  have hcov : K ⊆ ⋃ U : S.affineOpens, (U : Set S) := by
    rw [← TopologicalSpace.Opens.coe_iSup, iSup_affineOpens_eq_top]
    exact Set.subset_univ _
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun U : S.affineOpens => (U : Set S)) (fun U => U.1.isOpen) hcov
  refine ⟨⨆ U ∈ t, (U : S.Opens), ?_, ?_⟩
  · simpa only [TopologicalSpace.Opens.coe_iSup] using
      t.isCompact_biUnion (fun U _ => U.2.isCompact)
  · simpa only [TopologicalSpace.Opens.coe_iSup] using ht

/-- Proper closed support over a quasi-compact base is quasi-compact. -/
theorem properSupport_isCompact {S T : Scheme.{u}} (g : S ⟶ T)
    [LocallyOfFiniteType g] [CompactSpace T] (Z : TopologicalSpace.Closeds S)
    [ClosedSubset.IsProperOver g Z] : IsCompact (Z : Set S) := by
  let C := ClosedSubschemeStructure.reduced Z
  letI : CompactSpace C.subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (C.ι ≫ g)
  have hc : IsCompact (Set.range C.ι) := isCompact_range C.ι.continuous
  exact (Scheme.IdealSheafData.range_vanishingIdeal_subschemeι Z) ▸ hc

end AlgebraicGeometry.Scheme.Etale

end
