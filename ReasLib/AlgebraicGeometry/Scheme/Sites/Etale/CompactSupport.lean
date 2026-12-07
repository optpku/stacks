module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Proper
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Proper.FiniteUnion
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianSupport
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk.Pullback

/-!
# Compactly supported global étale sections

Underived `H^0_c(X, F)` is the set of global small-étale sections whose
support is proper over the base field.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {k : Type u} [Field k] {X : SchemeOverField k}

/-- A global étale section has compact support when its étale section support is
proper over the base field. -/
def HasCompactSupport [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : F.obj.obj (op (globalEtale X.left))) : Prop :=
  ClosedSubset.IsProperOver X.hom
    (abelianSheafSectionSupport F (globalEtale X.left) σ)

/-- Compact support of a global étale section is properness of its étale section
support over the base field. -/
theorem hasCompactSupport_iff [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : F.obj.obj (op (globalEtale X.left))) :
    HasCompactSupport F σ ↔
      ClosedSubset.IsProperOver X.hom
        (abelianSheafSectionSupport F (globalEtale X.left) σ) := Iff.rfl

/-- The set `H^0_c(X, F) ⊂ H^0(X, F)` of global étale sections with compact
support. -/
def globalSectionsCompactSupport [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    Set (F.obj.obj (op (globalEtale X.left))) :=
  {σ | HasCompactSupport F σ}

/-- Membership in compactly supported global étale sections is compact support of
the section. -/
theorem mem_globalSectionsCompactSupport_iff
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : F.obj.obj (op (globalEtale X.left))) :
    σ ∈ globalSectionsCompactSupport F ↔ HasCompactSupport F σ := Iff.rfl

/-- Pullback of a local section with proper support to a scheme over a field
has compact support whenever its domain square is cartesian. The map is the
actual inverse-image unit followed by restriction. -/
theorem hasCompactSupport_sectionPullback
    [IsSeparated X.hom] [hX : LocallyOfFiniteType X.hom]
    {S B : Scheme.{u}} (g : X.left ⟶ S)
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (U : S.Etale)
    (a : globalEtale X.left ⟶ (smallEtalePullback g).obj U)
    (q : U.left ⟶ B) [hq : LocallyOfFiniteType q] (b : Spec (.of k) ⟶ B)
    (sq : IsPullback (a.left ≫ pullback.fst U.hom g) X.hom q b)
    (σ : F.obj.obj (op U))
    (hσ : ClosedSubset.IsProperOver q (abelianSheafSectionSupport F U σ)) :
    HasCompactSupport ((Hom.etaleAbelianSheafPullback g).obj F)
      (abelianSheafSectionPullback g F U (globalEtale X.left) a σ) := by
  have hpre := @ClosedSubset.IsProperOver.preimage _ _ _ _ _ _ _ _ sq
    hq (abelianSheafSectionSupport F U σ) hσ
  exact @ClosedSubset.IsProperOver.mono _ _ _ hX _ _
    (abelianSheafSectionSupport_pullback_subset g F U (globalEtale X.left) a σ) hpre

/-- Every global étale section of an abelian sheaf on a scheme proper over a field
has compact support. -/
theorem hasCompactSupport_of_isProper [IsProper X.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : F.obj.obj (op (globalEtale X.left))) :
    HasCompactSupport F σ := by
  change IsProper
    ((Scheme.IdealSheafData.vanishingIdeal
      (abelianSheafSectionSupport F (globalEtale X.left) σ)).subschemeι ≫ X.hom)
  let I := Scheme.IdealSheafData.vanishingIdeal
    (abelianSheafSectionSupport F (globalEtale X.left) σ)
  have hI : IsProper I.subschemeι := by
    infer_instance
  exact MorphismProperty.comp_mem @IsProper _ _ hI (inferInstance : IsProper X.hom)

/-- The compactly supported global sections of an abelian étale sheaf on a scheme
proper over a field are all its global sections. -/
theorem globalSectionsCompactSupport_eq_univ [IsProper X.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    globalSectionsCompactSupport F = Set.univ := by
  ext σ
  simp only [Set.mem_univ, iff_true]
  exact hasCompactSupport_of_isProper F σ

set_option backward.isDefEq.respectTransparency false in
/-- The zero global étale section has compact support. -/
theorem hasCompactSupport_zero [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    HasCompactSupport F 0 := by
  have hzero : abelianSheafSectionSupport F (globalEtale X.left) 0 = ⊥ := by
    have hv : vanishesOn F (globalEtale X.left) 0 ⊤ := by
      unfold vanishesOn
      exact map_zero _
    have htop := le_largestVanishingOpen F (globalEtale X.left) 0 ⊤ hv
    apply le_bot_iff.mp
    intro x hx
    exact False.elim (hx (htop (by trivial)))
  change ClosedSubset.IsProperOver X.hom _
  rw [hzero]
  simpa only [iSup_of_empty] using ClosedSubset.IsProperOver.iSup X.hom
    (fun _ : PEmpty.{u + 1} => (⊥ : TopologicalSpace.Closeds X.left))
    (fun i => i.elim)

/-- The sum of two compactly supported global étale sections has compact support. -/
theorem hasCompactSupport_add [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    {σ τ : F.obj.obj (op (globalEtale X.left))}
    (hσ : HasCompactSupport F σ) (hτ : HasCompactSupport F τ) :
    HasCompactSupport F (σ + τ) := by
  let Z : ULift.{u} Bool → TopologicalSpace.Closeds X.left := fun i =>
    if i.down then abelianSheafSectionSupport F (globalEtale X.left) σ
    else abelianSheafSectionSupport F (globalEtale X.left) τ
  have hproper : ClosedSubset.IsProperOver X.hom (iSup Z) :=
    ClosedSubset.IsProperOver.iSup X.hom Z (by
      rintro ⟨b⟩
      cases b
      · exact hτ
      · exact hσ)
  apply @ClosedSubset.IsProperOver.mono _ _ X.hom
    (inferInstance : LocallyOfFiniteType X.hom) _ (iSup Z) _ hproper
  intro x hx
  rcases abelianSheafSectionSupport_add_subset F (globalEtale X.left) σ τ hx with h | h
  · exact (le_iSup Z ⟨true⟩) h
  · exact (le_iSup Z ⟨false⟩) h

set_option backward.isDefEq.respectTransparency false in
/-- The negative of a compactly supported global étale section has compact support. -/
theorem hasCompactSupport_neg [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    {σ : F.obj.obj (op (globalEtale X.left))} (hσ : HasCompactSupport F σ) :
    HasCompactSupport F (-σ) := by
  have hvan (τ : F.obj.obj (op (globalEtale X.left))) :
      largestVanishingOpen F (globalEtale X.left) τ ≤
        largestVanishingOpen F (globalEtale X.left) (-τ) := by
    apply le_largestVanishingOpen
    let W := largestVanishingOpen F (globalEtale X.left) τ
    let ψ : Scheme.Etale.mk (W.ι ≫ (globalEtale X.left).hom) ⟶
        globalEtale X.left := MorphismProperty.Over.homMk W.ι
    have hz : (F.obj.map ψ.op).hom τ = 0 :=
      largestVanishingOpen_spec F (globalEtale X.left) τ
    change (F.obj.map ψ.op).hom (-τ) = 0
    rw [map_neg, hz, neg_zero]
  have heq : largestVanishingOpen F (globalEtale X.left) (-σ) =
      largestVanishingOpen F (globalEtale X.left) σ :=
    le_antisymm (by simpa only [neg_neg] using hvan (-σ)) (hvan σ)
  change ClosedSubset.IsProperOver X.hom
    (TopologicalSpace.Opens.compl (largestVanishingOpen F (globalEtale X.left) (-σ)))
  rw [heq]
  exact hσ

/-- The additive subgroup `H^0_c(X, F)` of global étale sections with compact
support. -/
def globalSectionsCompactSupportSubgroup (X : SchemeOverField k)
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    AddSubgroup (F.obj.obj (op (globalEtale X.left))) where
  carrier := globalSectionsCompactSupport F
  zero_mem' := hasCompactSupport_zero F
  add_mem' := fun hσ hτ => hasCompactSupport_add F hσ hτ
  neg_mem' := fun hσ => hasCompactSupport_neg F hσ

/-- Membership in the compactly supported global-section subgroup is compact
support of the section. -/
theorem mem_globalSectionsCompactSupportSubgroup_iff (X : SchemeOverField k)
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : F.obj.obj (op (globalEtale X.left))) :
    σ ∈ globalSectionsCompactSupportSubgroup X F ↔ HasCompactSupport F σ :=
  Iff.rfl

/-- A sheaf isomorphism preserves compact support of global étale sections. -/
private theorem mem_globalSectionsCompactSupportSubgroup_mapIso (X : SchemeOverField k)
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    {F G : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}} (α : F ≅ G)
    (σ : globalSectionsCompactSupportSubgroup X F) :
    (α.hom.hom.app (op (globalEtale X.left)))
        ((globalSectionsCompactSupportSubgroup X F).subtype σ) ∈
      globalSectionsCompactSupportSubgroup X G :=
  by
    change HasCompactSupport G
      (α.hom.hom.app (op (globalEtale X.left)) σ.val)
    change ClosedSubset.IsProperOver X.hom
      (abelianSheafSectionSupport G (globalEtale X.left)
        (α.hom.hom.app (op (globalEtale X.left)) σ.val))
    exact @ClosedSubset.IsProperOver.mono _ _ X.hom
      (inferInstance : LocallyOfFiniteType X.hom) _ _
      (abelianSheafSectionSupport_map_subset α.hom (globalEtale X.left) σ.val)
      σ.property

/-- The map on compactly supported global sections induced by an isomorphism of
abelian étale sheaves. -/
def globalSectionsCompactSupportMapIso (X : SchemeOverField k)
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    {F G : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}} (α : F ≅ G) :
    globalSectionsCompactSupportSubgroup X F →+
      globalSectionsCompactSupportSubgroup X G :=
  (((α.hom.hom.app (op (globalEtale X.left))).hom.comp
        (globalSectionsCompactSupportSubgroup X F).subtype).codRestrict
    (globalSectionsCompactSupportSubgroup X G)
    (by exact mem_globalSectionsCompactSupportSubgroup_mapIso X α))

/-- Transport of a compactly supported section evaluates by the sheaf isomorphism. -/
theorem globalSectionsCompactSupportMapIso_apply (X : SchemeOverField k)
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    {F G : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}} (α : F ≅ G)
    (σ : globalSectionsCompactSupportSubgroup X F) :
    (globalSectionsCompactSupportMapIso X α σ).val =
      α.hom.hom.app (op (globalEtale X.left)) σ.val := rfl

/-- The inclusion of compactly supported global étale sections into all global
sections is bijective when the scheme is proper over the base field. -/
theorem globalSectionsCompactSupportSubgroup_subtype_bijective
    {k : Type u} [Field k] {X : SchemeOverField k} [IsProper X.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Bijective (globalSectionsCompactSupportSubgroup X F).subtype := by
  constructor
  · intro a b h
    exact SetLike.coe_eq_coe.mp h
  · intro σ
    refine ⟨⟨σ, ?_⟩, rfl⟩
    exact hasCompactSupport_of_isProper F σ


/-- Restrict an explicit additive map to specified additive subgroups. -/
def geometricFiberBaseChangeRestrictAddHom {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (S : AddSubgroup M) (T : AddSubgroup N) (f : M →+ N)
    (h : ∀ σ : S, f σ.val ∈ T) : S →+ T :=
  (f.comp S.subtype).codRestrict T h

/-- The restriction keeps the value of the original explicit additive map. -/
theorem geometricFiberBaseChangeRestrictAddHom_apply {M N : Type*}
    [AddCommGroup M] [AddCommGroup N]
    (S : AddSubgroup M) (T : AddSubgroup N) (f : M →+ N)
    (h : ∀ σ : S, f σ.val ∈ T) (σ : S) :
    (geometricFiberBaseChangeRestrictAddHom S T f h σ).val = f σ.val := rfl


section GeometricFiberBaseChange

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {A B A' B' : Scheme.{u}}
variable (f : A ⟶ B) (g : B' ⟶ B) (f' : A' ⟶ B') (g' : A' ⟶ A)
variable (h_cart : IsPullback g' f' f g) (ybar' : GeometricPoint B')

include f g f' g' h_cart ybar'

local notation "e" => Hom.geometricFiberBaseChangeIso f g f' g' h_cart ybar'
local notation "Xo" => Over.mk (Hom.geometricFiberToPoint f (ybar'.map g))
local notation "Xn" => Over.mk (Hom.geometricFiberToPoint f' ybar')
local notation "Fo" => Hom.etaleAbelianSheafPullback (Hom.geometricFiberToX f (ybar'.map g))
local notation "Fn" => Hom.etaleAbelianSheafPullback (Hom.geometricFiberToX f' ybar')

/-- Pullback of global sections along the specified cartesian geometric-fibre
comparison, followed by the canonical comparison of restricted sheaves. -/
def geometricFiberBaseChangeSections
    (F : Sheaf A.smallEtaleTopology AddCommGrpCat.{u}) :
    ((Fo).obj F).obj.obj (op (globalEtale (Xo).left)) ⟶
      ((Fn).obj ((Hom.etaleAbelianSheafPullback g').obj F)).obj.obj
        (op (globalEtale (Xn).left)) :=
  abelianSheafSectionPullback (e).hom ((Fo).obj F)
      (globalEtale (Xo).left) (globalEtale (Xn).left)
      (globalEtalePullbackIso (e).hom).inv ≫
    (geometricFiberBaseChangeSheafIso f g f' g' h_cart ybar' F).hom.hom.app
      (op (globalEtale (Xn).left))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the transported global section is computed by pulling back
along the same specified comparison over the chosen étale object. -/
theorem geometricFiberBaseChangeSections_restrict
    (F : Sheaf A.smallEtaleTopology AddCommGrpCat.{u})
    (V : (Hom.geometricFiber f' ybar').Etale) (r : V ⟶ globalEtale (Xn).left) :
    geometricFiberBaseChangeSections f g f' g' h_cart ybar' F ≫
        ((Fn).obj ((Hom.etaleAbelianSheafPullback g').obj F)).obj.map r.op =
      abelianSheafSectionPullback (e).hom ((Fo).obj F)
          (globalEtale (Xo).left) V (r ≫ (globalEtalePullbackIso (e).hom).inv) ≫
        (geometricFiberBaseChangeSheafIso f g f' g' h_cart ybar' F).hom.hom.app
          (op V) := by
  let α := (geometricFiberBaseChangeSheafIso f g f' g' h_cart ybar' F).hom
  have hn := α.hom.naturality r.op
  unfold geometricFiberBaseChangeSections
  rw [Category.assoc, ← hn]
  simp only [abelianSheafSectionPullback, op_comp, Functor.map_comp, Category.assoc]
  rfl

/-- The canonical map from the new global étale object projects to the specified
comparison of geometric fibres. -/
theorem geometricFiberBaseChangeGlobalEtale_fst :
    (globalEtalePullbackIso (e).hom).inv.left ≫
      pullback.fst (𝟙 (Xo).left) (e).hom = (e).hom := by
  let a := (globalEtalePullbackIso (e).hom).inv
  have hw : a.left ≫ pullback.snd (𝟙 (Xo).left) (e).hom = 𝟙 (Xn).left := a.w
  calc
    a.left ≫ pullback.fst (𝟙 (Xo).left) (e).hom =
        a.left ≫ pullback.snd (𝟙 (Xo).left) (e).hom ≫ (e).hom := by
      rw [← pullback.condition]; simp
    _ = (e).hom := (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t => t ≫ (e).hom) hw).trans (Category.id_comp _))

/-- The specified fibre comparison is cartesian over the unchanged base field,
with the actual global étale pullback map as its top arrow. -/
theorem geometricFiberBaseChangeSupportSquare :
    IsPullback ((globalEtalePullbackIso (e).hom).inv.left ≫
      pullback.fst (𝟙 (Xo).left) (e).hom) (Xn).hom (Xo).hom (𝟙 _) := by
  rw [geometricFiberBaseChangeGlobalEtale_fst f g f' g' h_cart ybar']
  exact IsPullback.of_horiz_isIso ⟨
    (Hom.geometricFiberBaseChangeIso_hom_toPoint f g f' g' h_cart ybar').trans
      (Category.comp_id _).symm⟩

variable [hso : IsSeparated (Hom.geometricFiberToPoint f (ybar'.map g))]
variable [hfo : LocallyOfFiniteType (Hom.geometricFiberToPoint f (ybar'.map g))]
variable [hsn : IsSeparated (Hom.geometricFiberToPoint f' ybar')]
variable [hfn : LocallyOfFiniteType (Hom.geometricFiberToPoint f' ybar')]

include hso hfo hsn hfn

local instance geometricFiberBaseChangeSource_isSeparated : IsSeparated (Xo).hom := hso
local instance geometricFiberBaseChangeSource_locallyOfFiniteType :
    LocallyOfFiniteType (Xo).hom := hfo
local instance geometricFiberBaseChangeTarget_isSeparated : IsSeparated (Xn).hom := hsn
local instance geometricFiberBaseChangeTarget_locallyOfFiniteType :
    LocallyOfFiniteType (Xn).hom := hfn

set_option maxHeartbeats 2000000 in
/-- The specified fibre comparison preserves proper support over the unchanged
source field of the geometric point. -/
theorem hasCompactSupport_geometricFiberBaseChangeSections
    (F : Sheaf A.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup (Xo) ((Fo).obj F)) :
    HasCompactSupport (X := (Xn)) ((Fn).obj ((Hom.etaleAbelianSheafPullback g').obj F))
      (geometricFiberBaseChangeSections f g f' g' h_cart ybar' F σ.val) := by
  let α := geometricFiberBaseChangeSheafIso f g f' g' h_cart ybar' F
  have hpre : HasCompactSupport (X := Xn)
      ((Hom.etaleAbelianSheafPullback (e).hom).obj ((Fo).obj F))
      (abelianSheafSectionPullback (e).hom ((Fo).obj F)
        (globalEtale (Xo).left) (globalEtale (Xn).left)
        (globalEtalePullbackIso (e).hom).inv σ.val) := by
    apply hasCompactSupport_sectionPullback (X := Xn) (k := ybar'.K)
      (g := (e).hom) ((Fo).obj F) (globalEtale (Xo).left)
      (globalEtalePullbackIso (e).hom).inv (Xo).hom (𝟙 _)
      (geometricFiberBaseChangeSupportSquare f g f' g' h_cart ybar') σ.val σ.property
  have hmap := mem_globalSectionsCompactSupportSubgroup_mapIso Xn α
    ⟨abelianSheafSectionPullback (e).hom ((Fo).obj F)
      (globalEtale (Xo).left) (globalEtale (Xn).left)
      (globalEtalePullbackIso (e).hom).inv σ.val, hpre⟩
  have hmap' := (mem_globalSectionsCompactSupportSubgroup_iff Xn
    ((Hom.etaleAbelianSheafPullback (Hom.geometricFiberToX f' ybar')).obj
      ((Hom.etaleAbelianSheafPullback g').obj F)) _).mp hmap
  exact hmap'

/-- The canonical additive map on compactly supported sections for this cartesian
square. Its underlying map is pullback along the specified fibre comparison. -/
def geometricFiberBaseChangeCompactSupportMap
    (F : Sheaf A.smallEtaleTopology AddCommGrpCat.{u}) :
    globalSectionsCompactSupportSubgroup (Xo) ((Fo).obj F) →+
      globalSectionsCompactSupportSubgroup (Xn)
        ((Fn).obj ((Hom.etaleAbelianSheafPullback g').obj F)) :=
  geometricFiberBaseChangeRestrictAddHom
    (globalSectionsCompactSupportSubgroup (Xo) ((Fo).obj F))
    (globalSectionsCompactSupportSubgroup (Xn)
      ((Fn).obj ((Hom.etaleAbelianSheafPullback g').obj F)))
    (geometricFiberBaseChangeSections f g f' g' h_cart ybar' F).hom
    (hasCompactSupport_geometricFiberBaseChangeSections f g f' g' h_cart ybar' F)

set_option maxHeartbeats 2000000 in
/-- The compact-support restriction has the prescribed underlying section map.
This calculation is useful when comparing the stalk map with the geometric
fibre transport: the inclusion of compactly supported sections simply forgets
the support certificate. -/
theorem geometricFiberBaseChangeCompactSupportMap_apply
    (F : Sheaf A.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup (Xo) ((Fo).obj F)) :
    (geometricFiberBaseChangeCompactSupportMap f g f' g' h_cart ybar' F σ).val =
      geometricFiberBaseChangeSections f g f' g' h_cart ybar' F σ.val := by
  exact geometricFiberBaseChangeRestrictAddHom_apply
    (globalSectionsCompactSupportSubgroup (Xo) ((Fo).obj F))
    (globalSectionsCompactSupportSubgroup (Xn)
      ((Fn).obj ((Hom.etaleAbelianSheafPullback g').obj F)))
    (geometricFiberBaseChangeSections f g f' g' h_cart ybar' F).hom
    (hasCompactSupport_geometricFiberBaseChangeSections f g f' g' h_cart ybar' F) σ

set_option maxHeartbeats 2000000 in
/-- After the canonical inclusion into all sections, the compact-support
transport is the prescribed geometric-fibre section map. -/
theorem geometricFiberBaseChangeCompactSupportMap_subtype_apply
    (F : Sheaf A.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup (Xo) ((Fo).obj F)) :
    (globalSectionsCompactSupportSubgroup (Xn)
      ((Fn).obj ((Hom.etaleAbelianSheafPullback g').obj F))).subtype
        (geometricFiberBaseChangeCompactSupportMap f g f' g' h_cart ybar' F σ) =
      geometricFiberBaseChangeSections f g f' g' h_cart ybar' F σ.val := by
  exact geometricFiberBaseChangeCompactSupportMap_apply f g f' g' h_cart ybar' F σ


end GeometricFiberBaseChange

end AlgebraicGeometry.Scheme.Etale

end
