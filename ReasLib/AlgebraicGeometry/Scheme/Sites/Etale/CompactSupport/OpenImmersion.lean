module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Proper.Mapping
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CompactSupport
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.OpenImmersion
import all ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.OpenImmersion

/-!
# Covariance of compactly supported global étale sections along open immersions

For a separated scheme `X` locally of finite type over a field `k` and an abelian
étale sheaf `F`, an open immersion `j : X' ⟶ X` over `k` induces an injective
additive map `H^0_c(X', F|_{X'}) →+ H^0_c(X, F)` by unique extension of properly
supported sections as in `extendSupportedAlongOpen`. These maps assemble into a
covariant functor on Zariski opens of `X`.
-/

public section

open CategoryTheory
open CategoryTheory.Functor
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]

/-- The morphism of small étale identity objects `X'_étale ⟶ X_étale` induced by
an open immersion over `k`. -/
def globalEtaleOpenImmersion {X X' : SchemeOverField k} (j : X' ⟶ X)
    [IsOpenImmersion j.left] :
    (etaleRestriction j.left).obj (globalEtale X'.left) ⟶ globalEtale X.left :=
  MorphismProperty.Over.homMk j.left

/-- The reduced closed-subscheme structure on the support of a compactly
supported global section of `F|_{X'}`. -/
private def globalCompactSupportSectionStructure {X X' : SchemeOverField k}
    [IsSeparated X'.hom] [LocallyOfFiniteType X'.hom] (j : X' ⟶ X)
    [IsOpenImmersion j.left] (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup X'
      ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F)) :
    ClosedSubschemeStructure
      (abelianSheafSectionSupport
        ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F)
        (globalEtale X'.left)
        ((globalSectionsCompactSupportSubgroup X'
            ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F)).subtype σ)) :=
  ClosedSubschemeStructure.reduced _

/-- The reduced support of a compactly supported global section is a closed
immersion into `X'`. -/
private theorem isClosedImmersion_globalCompactSupportSectionStructure_ι
    {X X' : SchemeOverField k} [IsSeparated X'.hom] [LocallyOfFiniteType X'.hom]
    (j : X' ⟶ X) [IsOpenImmersion j.left]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup X'
      ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F)) :
    IsClosedImmersion (globalCompactSupportSectionStructure j F σ).ι :=
  inferInstanceAs
    (IsClosedImmersion (globalCompactSupportSectionStructure j F σ).ideal.subschemeι)

/-- The support of a compactly supported global section of `F|_{X'}` remains a
closed immersion after composing with `j.left`. -/
private theorem isClosedImmersion_support_globalOpenImmersion {X X' : SchemeOverField k}
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X'.hom] [LocallyOfFiniteType X'.hom] (j : X' ⟶ X)
    [IsOpenImmersion j.left] (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup X'
      ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F)) :
    IsClosedImmersion
      ((globalCompactSupportSectionStructure j F σ).ι ≫
        (globalEtaleOpenImmersion j).left) :=
  by
    let T := globalCompactSupportSectionStructure j F σ
    letI : IsClosedImmersion T.ι :=
      isClosedImmersion_globalCompactSupportSectionStructure_ι j F σ
    letI : IsProper (T.ι ≫ X'.hom) := σ.property
    have he : (T.ι ≫ j.left) ≫ X.hom = T.ι ≫ X'.hom := by
      exact (Category.assoc _ _ _).trans (congrArg (fun f => T.ι ≫ f) j.w)
    letI : IsProper ((T.ι ≫ j.left) ≫ X.hom) := by rw [he]; infer_instance
    letI : IsProper (T.ι ≫ j.left) := IsProper.of_comp _ X.hom
    exact IsClosedImmersion.of_isPreimmersion (T.ι ≫ j.left)
      (T.ι ≫ j.left).isClosedMap.isClosed_range

/-- A compactly supported global section of `F|_{X'}` is supported in the image
of its reduced support subscheme, as a section of `F` on the image of `X'` in
`X.Etale`. -/
private theorem globalCompactSupportSections_mem_supportedIn {X X' : SchemeOverField k}
    [IsSeparated X'.hom] [LocallyOfFiniteType X'.hom] (j : X' ⟶ X)
    [IsOpenImmersion j.left] (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup X'
      ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F)) :
    ((globalSectionsCompactSupportSubgroup X'
          ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F)).subtype σ) ∈
      abelianSheafSectionsSupportedIn F
        ((etaleRestriction j.left).obj (globalEtale X'.left))
        (Set.range (globalCompactSupportSectionStructure j F σ).ι) :=
  by
    apply (mem_abelianSheafSectionsSupportedIn_iff F _ _ _).mpr
    rw [show Set.range (globalCompactSupportSectionStructure j F σ).ι = _ from
      (Scheme.IdealSheafData.range_subschemeι _).trans
        (congrArg (fun Z : TopologicalSpace.Closeds X'.left => (Z : Set X'.left))
          (globalCompactSupportSectionStructure j F σ).support_eq)]
    exact Set.Subset.rfl

/-- The unique extension of a compactly supported global section of `F|_{X'}` to
a global section of `F` on `X`, via `extendSupportedAlongOpen`. -/
def extendGlobalCompactSupportSection {X X' : SchemeOverField k}
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X'.hom] [LocallyOfFiniteType X'.hom] (j : X' ⟶ X)
    [IsOpenImmersion j.left] (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup X'
      ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F)) :
    F.obj.obj (op (globalEtale X.left)) :=
  (@extendSupportedAlongOpen _ F _ _ (globalEtaleOpenImmersion j) _
      (globalCompactSupportSectionStructure j F σ).ι
      (isClosedImmersion_globalCompactSupportSectionStructure_ι j F σ)
      (isClosedImmersion_support_globalOpenImmersion j F σ)
      ⟨(globalSectionsCompactSupportSubgroup X'
            ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F)).subtype σ,
        globalCompactSupportSections_mem_supportedIn j F σ⟩).val

/-- The extended section is supported inside the open image. -/
private theorem extendGlobalCompactSupportSection_mem_image {X X' : SchemeOverField k}
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X'.hom] [LocallyOfFiniteType X'.hom] (j : X' ⟶ X)
    [IsOpenImmersion j.left] (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup X'
      ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F)) :
    extendGlobalCompactSupportSection j F σ ∈
      abelianSheafSectionsSupportedIn F (globalEtale X.left) (Set.range j.left) := by
  have hp := (@extendSupportedAlongOpen _ F _ _ (globalEtaleOpenImmersion j) _
      (globalCompactSupportSectionStructure j F σ).ι
      (isClosedImmersion_globalCompactSupportSectionStructure_ι j F σ)
      (isClosedImmersion_support_globalOpenImmersion j F σ)
      ⟨σ.val, globalCompactSupportSections_mem_supportedIn j F σ⟩).property
  apply (mem_abelianSheafSectionsSupportedIn_iff F _ _ _).mpr
  intro x hx
  obtain ⟨z, rfl⟩ := (mem_abelianSheafSectionsSupportedIn_iff F _ _ _).mp hp hx
  exact ⟨(globalCompactSupportSectionStructure j F σ).ι z, rfl⟩

/-- The unique extension of a compactly supported global section along an open
immersion still has compact support. -/
theorem hasCompactSupport_extendGlobalCompactSupportSection {X X' : SchemeOverField k}
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X'.hom] [LocallyOfFiniteType X'.hom] (j : X' ⟶ X)
    [IsOpenImmersion j.left] (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup X'
      ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F)) :
    HasCompactSupport F (extendGlobalCompactSupportSection j F σ) :=
  by
    let Z : TopologicalSpace.Closeds X'.left := abelianSheafSectionSupport
      ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F)
      (globalEtale X'.left) σ.val
    letI : ClosedSubset.IsProperOver X'.hom Z := σ.property
    have hp := ClosedSubset.IsProperOver.image_of_isSeparated
      X'.hom X.hom j.left j.w Z
    letI := hp
    apply ClosedSubset.IsProperOver.mono (Z :=
      ⟨j.left '' (Z : Set X'.left),
        ClosedSubset.image_isClosed_of_isSeparated X'.hom X.hom j.left j.w Z⟩)
    have hs := (@extendSupportedAlongOpen _ F _ _ (globalEtaleOpenImmersion j) _
      (globalCompactSupportSectionStructure j F σ).ι
      (isClosedImmersion_globalCompactSupportSectionStructure_ι j F σ)
      (isClosedImmersion_support_globalOpenImmersion j F σ)
      ⟨σ.val, globalCompactSupportSections_mem_supportedIn j F σ⟩).property
    intro x hx
    obtain ⟨z, rfl⟩ := (mem_abelianSheafSectionsSupportedIn_iff F _ _ _).mp hs hx
    refine ⟨(globalCompactSupportSectionStructure j F σ).ι z, ?_, rfl⟩
    exact ((Scheme.IdealSheafData.range_subschemeι _).trans
      (congrArg (fun Z : TopologicalSpace.Closeds X'.left => (Z : Set X'.left))
        (globalCompactSupportSectionStructure j F σ).support_eq)).le ⟨z, rfl⟩

/-- Restriction of the extended global section along the open immersion recovers
the original compactly supported section. -/
theorem globalSectionsCompactSupportOpenImmersion_restrict {X X' : SchemeOverField k}
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X'.hom] [LocallyOfFiniteType X'.hom] (j : X' ⟶ X)
    [IsOpenImmersion j.left] (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup X'
      ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F)) :
    F.obj.map (globalEtaleOpenImmersion j).op
        (extendGlobalCompactSupportSection j F σ) =
      (globalSectionsCompactSupportSubgroup X'
          ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F)).subtype σ :=
  by
    letI := isClosedImmersion_globalCompactSupportSectionStructure_ι j F σ
    apply extendSupportedAlongOpen_restrict
    ext x
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, j.left.isOpenEmbedding.injective hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩

/-- Extension by zero sends the zero compactly supported section to zero. -/
private theorem extendGlobalCompactSupportSection_zero {X X' : SchemeOverField k}
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X'.hom] [LocallyOfFiniteType X'.hom] (j : X' ⟶ X)
    [IsOpenImmersion j.left] (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    extendGlobalCompactSupportSection j F 0 = 0 := by
  letI : IsOpenImmersion (globalEtaleOpenImmersion j).left :=
    inferInstanceAs (IsOpenImmersion j.left)
  apply supportedSection_ext_of_isOpenImmersion F (globalEtaleOpenImmersion j)
    _ _ (extendGlobalCompactSupportSection_mem_image j F 0)
    (abelianSheafSectionsSupportedIn F _ _).zero_mem
  rw [globalSectionsCompactSupportOpenImmersion_restrict]
  exact (map_zero (F.1.map (globalEtaleOpenImmersion j).op).hom).symm

/-- Extension by zero preserves addition of compactly supported sections. -/
private theorem extendGlobalCompactSupportSection_add {X X' : SchemeOverField k}
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X'.hom] [LocallyOfFiniteType X'.hom] (j : X' ⟶ X)
    [IsOpenImmersion j.left] (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ τ : globalSectionsCompactSupportSubgroup X'
      ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F)) :
    extendGlobalCompactSupportSection j F (σ + τ) =
      extendGlobalCompactSupportSection j F σ + extendGlobalCompactSupportSection j F τ := by
  letI : IsOpenImmersion (globalEtaleOpenImmersion j).left :=
    inferInstanceAs (IsOpenImmersion j.left)
  apply supportedSection_ext_of_isOpenImmersion F (globalEtaleOpenImmersion j)
    _ _ (extendGlobalCompactSupportSection_mem_image j F (σ + τ))
    ((abelianSheafSectionsSupportedIn F _ _).add_mem
      (extendGlobalCompactSupportSection_mem_image j F σ)
      (extendGlobalCompactSupportSection_mem_image j F τ))
  rw [_root_.map_add, globalSectionsCompactSupportOpenImmersion_restrict,
    globalSectionsCompactSupportOpenImmersion_restrict,
    globalSectionsCompactSupportOpenImmersion_restrict]
  rfl

/-- Canonical covariance `H^0_c(X', F|_{X'}) →+ H^0_c(X, F)` along an open
immersion of separated locally finite-type `k`-schemes. -/
@[expose] def globalSectionsCompactSupportOpenImmersion {X X' : SchemeOverField k}
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X'.hom] [LocallyOfFiniteType X'.hom] (j : X' ⟶ X)
    [IsOpenImmersion j.left] (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    globalSectionsCompactSupportSubgroup X'
        ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F) →+
      globalSectionsCompactSupportSubgroup X F where
  toFun σ :=
    ⟨extendGlobalCompactSupportSection j F σ,
      (mem_globalSectionsCompactSupportSubgroup_iff X F
          (extendGlobalCompactSupportSection j F σ)).mpr
        (hasCompactSupport_extendGlobalCompactSupportSection j F σ)⟩
  map_zero' := by exact Subtype.ext (extendGlobalCompactSupportSection_zero j F)
  map_add' := by
    intro σ τ
    exact Subtype.ext (extendGlobalCompactSupportSection_add j F σ τ)

/-- The covariance map acts by unique extension of properly supported sections. -/
theorem globalSectionsCompactSupportOpenImmersion_apply {X X' : SchemeOverField k}
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X'.hom] [LocallyOfFiniteType X'.hom] (j : X' ⟶ X)
    [IsOpenImmersion j.left] (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup X'
      ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F)) :
    (globalSectionsCompactSupportOpenImmersion j F σ).val =
      extendGlobalCompactSupportSection j F σ :=
  rfl

/-- Extension of a compactly supported global section is supported in the
open image. This is the support property of the actual unique extension. -/
theorem globalSectionsCompactSupportOpenImmersion_mem_image {X X' : SchemeOverField k}
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X'.hom] [LocallyOfFiniteType X'.hom] (j : X' ⟶ X)
    [IsOpenImmersion j.left] (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup X'
      ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F)) :
    (globalSectionsCompactSupportOpenImmersion j F σ).val ∈
      abelianSheafSectionsSupportedIn F (globalEtale X.left) (Set.range j.left) := by
  exact extendGlobalCompactSupportSection_mem_image j F σ

/-- The covariance map `H^0_c(X', F|_{X'}) ⟶ H^0_c(X, F)` is injective. -/
theorem globalSectionsCompactSupportOpenImmersion_injective {X X' : SchemeOverField k}
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X'.hom] [LocallyOfFiniteType X'.hom] (j : X' ⟶ X)
    [IsOpenImmersion j.left] (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Injective (globalSectionsCompactSupportOpenImmersion j F) :=
  by
    intro σ τ h
    apply Subtype.ext
    have hv := congrArg (fun s => F.obj.map (globalEtaleOpenImmersion j).op s.val) h
    change F.obj.map (globalEtaleOpenImmersion j).op
        (extendGlobalCompactSupportSection j F σ) =
      F.obj.map (globalEtaleOpenImmersion j).op
        (extendGlobalCompactSupportSection j F τ) at hv
    rw [globalSectionsCompactSupportOpenImmersion_restrict,
      globalSectionsCompactSupportOpenImmersion_restrict] at hv
    change σ.val = τ.val at hv
    exact hv

/-- Covariance along the identity open immersion is the identity. -/
theorem globalSectionsCompactSupportOpenImmersion_id (X : SchemeOverField k)
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    globalSectionsCompactSupportOpenImmersion (𝟙 X) F =
      AddMonoidHom.id (globalSectionsCompactSupportSubgroup X F) :=
  by
    apply AddMonoidHom.ext
    intro σ
    apply Subtype.ext
    change extendGlobalCompactSupportSection (𝟙 X) F σ = σ.val
    have h := globalSectionsCompactSupportOpenImmersion_restrict (𝟙 X) F σ
    have he : globalEtaleOpenImmersion (𝟙 X) = 𝟙 (globalEtale X.left) := by
      apply MorphismProperty.Over.Hom.ext
      rfl
    rw [he] at h
    have hi := ConcreteCategory.congr_hom (F.obj.map_id (op (globalEtale X.left)))
      (extendGlobalCompactSupportSection (𝟙 X) F σ)
    exact hi.symm.trans h

/-- Restriction of abelian small-étale sheaves along equal étale morphisms is
isomorphic. -/
private def etaleRestrictionSheafCongr {U X : Scheme.{u}} {f g : U ⟶ X}
    [Etale f] [Etale g] (e : f = g) :
    etaleRestrictionSheaf f AddCommGrpCat.{u} ≅
      etaleRestrictionSheaf g AddCommGrpCat.{u} :=
  eqToIso (e ▸ rfl)

/-- The underlying scheme morphism of a composite open immersion over `k` is an
open immersion. -/
instance isOpenImmersion_comp_over_left {X X' X'' : SchemeOverField k}
    (j : X' ⟶ X) (j' : X'' ⟶ X')
    [IsOpenImmersion j.left] [IsOpenImmersion j'.left] :
    IsOpenImmersion (j' ≫ j).left :=
  inferInstanceAs (IsOpenImmersion (j'.left ≫ j.left))

/-- Covariance along nested open immersions `X'' ⟶ X' ⟶ X` is the composite of
the two covariance maps, after identifying the two-step restriction of `F` with
restriction along the composite. -/
theorem globalSectionsCompactSupportOpenImmersion_comp {X X' X'' : SchemeOverField k}
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X'.hom] [LocallyOfFiniteType X'.hom]
    [IsSeparated X''.hom] [LocallyOfFiniteType X''.hom]
    (j : X' ⟶ X) (j' : X'' ⟶ X') [IsOpenImmersion j.left] [IsOpenImmersion j'.left]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    (globalSectionsCompactSupportOpenImmersion j F).comp
        ((globalSectionsCompactSupportOpenImmersion j'
            ((etaleRestrictionSheaf j.left AddCommGrpCat.{u}).obj F)).comp
          (globalSectionsCompactSupportMapIso X''
            ((etaleAbelianRestrictionSheafCompIso j.left j'.left).symm.app F))) =
      globalSectionsCompactSupportOpenImmersion (j' ≫ j) F :=
  sorry

/-- Restriction of `F` to `U` identifies with restriction to `V` followed by
restriction along `X.homOfLE h`. -/
def etaleRestrictionSheaf_opensLe {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {U V : X.Opens} (h : U ≤ V) :
    (etaleRestrictionSheaf U.ι AddCommGrpCat.{u}).obj F ≅
      (etaleRestrictionSheaf (X.homOfLE h) AddCommGrpCat.{u}).obj
        ((etaleRestrictionSheaf V.ι AddCommGrpCat.{u}).obj F) :=
  (etaleRestrictionSheafCongr (X.homOfLE_ι h).symm).app F ≪≫
    (etaleAbelianRestrictionSheafCompIso V.ι (X.homOfLE h)).symm.app F

/-- Covariance of compactly supported global sections along an inclusion of
Zariski opens of `X`. -/
def globalSectionsCompactSupportOpensHom {X : SchemeOverField k}
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) {U V : X.left.Opens}
    (h : U ≤ V) :
    globalSectionsCompactSupportSubgroup (SchemeOverField.restrictOpen X U)
        ((etaleRestrictionSheaf U.ι AddCommGrpCat.{u}).obj F) →+
      globalSectionsCompactSupportSubgroup (SchemeOverField.restrictOpen X V)
        ((etaleRestrictionSheaf V.ι AddCommGrpCat.{u}).obj F) :=
  (globalSectionsCompactSupportOpenImmersion (SchemeOverField.restrictOpenHom X h)
      ((etaleRestrictionSheaf V.ι AddCommGrpCat.{u}).obj F)).comp
    (globalSectionsCompactSupportMapIso (SchemeOverField.restrictOpen X U)
      (etaleRestrictionSheaf_opensLe F h))

/-- Covariance of compactly supported global sections along the open immersion of
a Zariski open subscheme of `X`. -/
abbrev globalSectionsCompactSupportOpens {X : SchemeOverField k}
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) (U : X.left.Opens) :
    globalSectionsCompactSupportSubgroup (SchemeOverField.restrictOpen X U)
        ((etaleRestrictionSheaf U.ι AddCommGrpCat.{u}).obj F) →+
      globalSectionsCompactSupportSubgroup X F :=
  globalSectionsCompactSupportOpenImmersion (SchemeOverField.restrictOpenι X U) F

set_option maxHeartbeats 2000000 in
/-- Identity covariance is compatible with the canonical transport of restriction
along a morphism equal to the identity. -/
private theorem compactSupport_identity_restriction_transport
    (Y : Scheme.{u}) (Z : SchemeOverField k)
    [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom]
    (i : Z.left ⟶ Y) [IsOpenImmersion i]
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
    (j : Z ⟶ Z) [IsOpenImmersion j.left]
    (hj : j = 𝟙 Z) (hi : j.left ≫ i = i) :
    (globalSectionsCompactSupportOpenImmersion j
        ((etaleRestrictionSheaf i AddCommGrpCat.{u}).obj F)).comp
      (globalSectionsCompactSupportMapIso Z
        ((etaleRestrictionSheafCongr hi.symm).app F ≪≫
          (etaleAbelianRestrictionSheafCompIso i j.left).symm.app F)) =
      AddMonoidHom.id (globalSectionsCompactSupportSubgroup Z
        ((etaleRestrictionSheaf i AddCommGrpCat.{u}).obj F)) := by
  subst j
  have hm : globalSectionsCompactSupportMapIso Z
      ((etaleRestrictionSheafCongr hi.symm).app F ≪≫
        (etaleAbelianRestrictionSheafCompIso i (𝟙 Z.left)).symm.app F) =
      AddMonoidHom.id (globalSectionsCompactSupportSubgroup Z
        ((etaleRestrictionSheaf i AddCommGrpCat.{u}).obj F)) := by
    apply AddMonoidHom.ext
    intro σ
    apply Subtype.ext
    change F.obj.map (𝟙 (op ((etaleRestriction i).obj (globalEtale Z.left)))) σ.val = σ.val
    exact ConcreteCategory.congr_hom
      (F.obj.map_id (op ((etaleRestriction i).obj (globalEtale Z.left)))) σ.val
  have hc := congrArg
    (fun f => (globalSectionsCompactSupportOpenImmersion (𝟙 Z)
      ((etaleRestrictionSheaf i AddCommGrpCat.{u}).obj F)).comp f) hm
  exact hc.trans ((AddMonoidHom.comp_id _).trans
    (globalSectionsCompactSupportOpenImmersion_id Z
      ((etaleRestrictionSheaf i AddCommGrpCat.{u}).obj F)))


/-- Covariance for the identity inclusion of a Zariski open is the identity. -/
private theorem globalSectionsCompactSupportOpensHom_id {X : SchemeOverField k}
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    (U : X.left.Opens) :
    globalSectionsCompactSupportOpensHom F (show U ≤ U from le_rfl) =
      AddMonoidHom.id (globalSectionsCompactSupportSubgroup (SchemeOverField.restrictOpen X U)
        ((etaleRestrictionSheaf U.ι AddCommGrpCat.{u}).obj F)) := by
  exact compactSupport_identity_restriction_transport X.left
    (SchemeOverField.restrictOpen X U) U.ι F
    (SchemeOverField.restrictOpenHom X (show U ≤ U from le_rfl))
    (by
      apply CategoryTheory.Over.OverMorphism.ext
      exact Scheme.homOfLE_rfl _ _)
    (X.left.homOfLE_ι (show U ≤ U from le_rfl))

/-- Covariance for a composite inclusion of Zariski opens is the composite map. -/
private theorem globalSectionsCompactSupportOpensHom_comp {X : SchemeOverField k}
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})
    {U V W : X.left.Opens} (h : U ≤ V) (h' : V ≤ W) :
    globalSectionsCompactSupportOpensHom F (h.trans h') =
      (globalSectionsCompactSupportOpensHom F h').comp
        (globalSectionsCompactSupportOpensHom F h) := by
  sorry

/-- The assignment `U ↦ H^0_c(U, F|_U)` on Zariski opens of `X`, with covariance
maps along open inclusions, as a covariant functor to abelian groups. -/
def globalSectionsCompactSupportCopresheaf {X : SchemeOverField k}
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    X.left.Opens ⥤ AddCommGrpCat.{u} where
  obj U :=
    AddCommGrpCat.of
      (globalSectionsCompactSupportSubgroup (SchemeOverField.restrictOpen X U)
        ((etaleRestrictionSheaf U.ι AddCommGrpCat.{u}).obj F))
  map {_ _} h :=
    AddCommGrpCat.ofHom (globalSectionsCompactSupportOpensHom F (leOfHom h))
  map_id U := congrArg AddCommGrpCat.ofHom (globalSectionsCompactSupportOpensHom_id F U)
  map_comp f g := congrArg AddCommGrpCat.ofHom
    (globalSectionsCompactSupportOpensHom_comp F (leOfHom f) (leOfHom g))

end AlgebraicGeometry.Scheme.Etale

end
