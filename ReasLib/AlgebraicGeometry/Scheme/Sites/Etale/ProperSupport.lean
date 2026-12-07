module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Proper.Descent
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianSupport
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback

/-!
# Sections with proper support on the small étale site

For a locally finite-type scheme morphism, sections of the abelian small-étale
direct image whose supports are proper over the base form additive subgroups
and a subfunctor satisfying the sheaf condition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Etale

/-- A section of the abelian étale direct image has proper support over a base object
when its closed section support on the étale base change is proper over that object. -/
def HasProperSupport {X Y : Scheme.{u}} (f : X ⟶ Y) [hf : LocallyOfFiniteType f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : F.obj.obj (op ((smallEtalePullback f).obj V))) : Prop :=
  @ClosedSubset.IsProperOver _ _ (pullback.fst V.hom f)
    (MorphismProperty.pullback_fst (P := @LocallyOfFiniteType) V.hom f hf)
    (abelianSheafSectionSupport F ((smallEtalePullback f).obj V) σ)

/-- Proper support of a pushforward section is properness of its étale section
support over the base. -/
theorem hasProperSupport_iff {X Y : Scheme.{u}} (f : X ⟶ Y) [hf : LocallyOfFiniteType f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : F.obj.obj (op ((smallEtalePullback f).obj V))) :
    HasProperSupport f F V σ ↔
      @ClosedSubset.IsProperOver _ _ (pullback.fst V.hom f)
    (MorphismProperty.pullback_fst (P := @LocallyOfFiniteType) V.hom f hf)
        (abelianSheafSectionSupport F ((smallEtalePullback f).obj V) σ) := Iff.rfl

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

/-- The zero section of an abelian étale direct image has proper support. -/
theorem zero_mem_properSupportSections (V : Y.Etale) :
    HasProperSupport f F V 0 := sorry

/-- Properly supported sections of an abelian étale direct image are closed under addition. -/
theorem add_mem_properSupportSections (V : Y.Etale)
    {σ τ : (((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).obj F).1.obj (op V)}
    (hσ : HasProperSupport f F V σ) (hτ : HasProperSupport f F V τ) :
    HasProperSupport f F V (σ + τ) := sorry

/-- Properly supported sections of an abelian étale direct image are closed under negation. -/
theorem neg_mem_properSupportSections (V : Y.Etale)
    {σ : (((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).obj F).1.obj (op V)}
    (hσ : HasProperSupport f F V σ) :
    HasProperSupport f F V (-σ) := sorry

/-- The additive subgroup of sections of the abelian étale direct image having support
proper over a given étale object of the base. -/
def properSupportSections (V : Y.Etale) :
    AddSubgroup ((((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).obj F).1.obj (op V)) where
  carrier := {σ | HasProperSupport f F V σ}
  zero_mem' := zero_mem_properSupportSections f F V
  add_mem' := fun hσ hτ => add_mem_properSupportSections f F V hσ hτ
  neg_mem' := fun hσ => neg_mem_properSupportSections f F V hσ

/-- Membership in the proper-support subgroup is the proper-support condition. -/
theorem mem_properSupportSections_iff (V : Y.Etale)
    (σ : (((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).obj F).1.obj (op V)) :
    σ ∈ properSupportSections f F V ↔ HasProperSupport f F V σ := Iff.rfl

/-- Pullback of an actual direct-image section preserves proper support in a
cartesian square of its domains over the base objects. -/
theorem HasProperSupport.pullback
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) [hf : LocallyOfFiniteType f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (g' : X' ⟶ X) (f' : X' ⟶ Y') [hf' : LocallyOfFiniteType f']
    (V : Y.Etale) (V' : Y'.Etale)
    (a : (smallEtalePullback f').obj V' ⟶
      (smallEtalePullback g').obj ((smallEtalePullback f).obj V))
    (b : V'.left ⟶ V.left)
    (sq : IsPullback
      (a.left ≫ pullback.fst ((smallEtalePullback f).obj V).hom g')
      (pullback.fst V'.hom f') (pullback.fst V.hom f) b)
    {σ : F.obj.obj (op ((smallEtalePullback f).obj V))}
    (hσ : HasProperSupport f F V σ) :
    HasProperSupport f' ((Hom.etaleAbelianSheafPullback g').obj F) V'
      (abelianSheafSectionPullback g' F _ _ a σ) := by
  have hV : LocallyOfFiniteType (pullback.fst V.hom f) :=
    MorphismProperty.pullback_fst (P := @LocallyOfFiniteType) V.hom f hf
  have hV' : LocallyOfFiniteType (pullback.fst V'.hom f') :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq hV
  have hpre := @ClosedSubset.IsProperOver.preimage _ _ _ _ _ _ _ _ sq hV
    (abelianSheafSectionSupport F ((smallEtalePullback f).obj V) σ) hσ
  exact @ClosedSubset.IsProperOver.mono _ _ _ hV' _ _
    (abelianSheafSectionSupport_pullback_subset g' F _ _ a σ) hpre

/-- The map on properly supported sections is the actual unit-and-restriction
map with codomain restricted to the proper-support subgroup. -/
def properSupportSectionsPullback
    {X' Y' : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ Y')
    [LocallyOfFiniteType f'] (V : Y.Etale) (V' : Y'.Etale)
    (a : (smallEtalePullback f').obj V' ⟶
      (smallEtalePullback g').obj ((smallEtalePullback f).obj V))
    (b : V'.left ⟶ V.left)
    (sq : IsPullback
      (a.left ≫ pullback.fst ((smallEtalePullback f).obj V).hom g')
      (pullback.fst V'.hom f') (pullback.fst V.hom f) b) :
    properSupportSections f F V →+
      properSupportSections f' ((Hom.etaleAbelianSheafPullback g').obj F) V' :=
  (((abelianSheafSectionPullback g' F _ _ a).hom.comp
      (properSupportSections f F V).subtype).codRestrict _
    (fun σ => HasProperSupport.pullback f F g' f' V V' a b sq σ.property))

/-- Forgetting proper support recovers the original section pullback. -/
@[simp]
theorem properSupportSectionsPullback_apply
    {X' Y' : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ Y')
    [LocallyOfFiniteType f'] (V : Y.Etale) (V' : Y'.Etale)
    (a : (smallEtalePullback f').obj V' ⟶
      (smallEtalePullback g').obj ((smallEtalePullback f).obj V))
    (b : V'.left ⟶ V.left)
    (sq : IsPullback
      (a.left ≫ pullback.fst ((smallEtalePullback f).obj V).hom g')
      (pullback.fst V'.hom f') (pullback.fst V.hom f) b)
    (σ : properSupportSections f F V) :
    (properSupportSectionsPullback f F g' f' V V' a b sq σ).val =
      abelianSheafSectionPullback g' F _ _ a σ.val := rfl

/-- Restriction of a properly supported direct-image section along an étale base morphism
again has proper support. -/
theorem properSupportSubfunctor_map {V W : Y.Etaleᵒᵖ} (g : V ⟶ W)
    (σ : (((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).obj F).1.obj V)
    (hσ : HasProperSupport f F V.unop σ) :
    HasProperSupport f F W.unop
      ((((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
        Y.smallEtaleTopology X.smallEtaleTopology).obj F).1.map g σ) := sorry

/-- The subfunctor of the type-valued abelian étale direct image consisting of sections
whose closed supports are proper over the base. -/
def properSupportSubfunctor :
    Subfunctor (((((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).obj F).obj) ⋙
        CategoryTheory.forget AddCommGrpCat) where
  obj W := {σ | HasProperSupport f F W.unop σ}
  map := fun g σ hσ => properSupportSubfunctor_map f F g σ hσ

/-- Objectwise, the proper-support subfunctor consists precisely of sections with proper
support over the corresponding object of the étale base. -/
theorem properSupportSubfunctor_obj (V : Y.Etale) :
    (properSupportSubfunctor f F).obj (op V) =
      {σ | HasProperSupport f F V σ} := rfl

/-- Membership in the proper-support subfunctor agrees with membership in the additive
subgroup of properly supported sections. -/
theorem mem_properSupportSubfunctor_obj_iff (V : Y.Etale)
    (σ : (((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).obj F).1.obj (op V)) :
    σ ∈ (properSupportSubfunctor f F).obj (op V) ↔
      σ ∈ properSupportSections f F V := Iff.rfl

/-- Sections of an abelian étale direct image with support proper over the base form a
sheaf on the small étale site; no separatedness assumption on the morphism is needed. -/
theorem isSheaf_properSupportSubfunctor :
    Presieve.IsSheaf Y.smallEtaleTopology (properSupportSubfunctor f F).toFunctor := sorry

/-- Proper support descends along an explicitly supplied fpqc covering family.

This interface exposes the geometric descent step independently of the sheaf
criterion used for arbitrary étale covering sieves.  In particular, the
hypotheses require properness of the inverse image of the actual section
support, so no representative or arbitrary choice of a covering is hidden in
the data. -/
theorem HasProperSupport.of_fpqcCovering
    {X Y : Scheme.{u}} (f : X ⟶ Y) [hf : LocallyOfFiniteType f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : F.obj.obj (op ((smallEtalePullback f).obj V)))
    {ι : Type v} (family : ι → Over V.left)
    (hfamily : Scheme.FpqcCovering family)
    (hproper : ∀ i : ι,
      @ClosedSubset.IsProperOver _ _
        (pullback.snd (pullback.fst V.hom f) (family i).hom)
        (MorphismProperty.pullback_snd (P := @LocallyOfFiniteType)
          (pullback.fst V.hom f) (family i).hom
          (MorphismProperty.pullback_fst (P := @LocallyOfFiniteType) V.hom f hf))
        ((abelianSheafSectionSupport F ((smallEtalePullback f).obj V) σ).preimage
          (pullback.fst (pullback.fst V.hom f) (family i).hom).continuous)) :
    HasProperSupport f F V σ := by
  letI : LocallyOfFiniteType (pullback.fst V.hom f) :=
    MorphismProperty.pullback_fst (P := @LocallyOfFiniteType) V.hom f hf
  change @ClosedSubset.IsProperOver _ _ (pullback.fst V.hom f)
    (MorphismProperty.pullback_fst (P := @LocallyOfFiniteType) V.hom f hf)
    (abelianSheafSectionSupport F ((smallEtalePullback f).obj V) σ)
  exact ClosedSubset.IsProperOver.of_fpqcCovering
    (pullback.fst V.hom f)
    (abelianSheafSectionSupport F ((smallEtalePullback f).obj V) σ)
    family hfamily hproper

/-- Proper support descends from an étale covering sieve. -/
theorem HasProperSupport.of_cover
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : F.obj.obj (op ((smallEtalePullback f).obj V)))
    (R : Sieve V) (hR : R ∈ Y.smallEtaleTopology V)
    (hσ : ∀ (W : Y.Etale) (a : W ⟶ V), R a →
      HasProperSupport f F W (F.obj.map ((smallEtalePullback f).map a).op σ)) :
    HasProperSupport f F V σ := by
  let G := ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
    Y.smallEtaleTopology X.smallEtaleTopology).obj F
  letI : PreservesLimitsOfSize.{u, u + 1} (CategoryTheory.forget AddCommGrpCat.{u}) :=
    AddCommGrpCat.forget_preservesLimitsOfSize
  have hG : Presieve.IsSheaf Y.smallEtaleTopology
      (G.obj ⋙ CategoryTheory.forget AddCommGrpCat.{u}) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      (Presheaf.isSheaf_comp_of_isSheaf _ _
        (CategoryTheory.forget AddCommGrpCat.{u}) G.property)
  apply ((properSupportSubfunctor f F).isSheaf_iff hG).mp
    (isSheaf_properSupportSubfunctor f F) (op V) σ
  exact Y.smallEtaleTopology.superset_covering (fun W a ha => hσ W a ha) hR

end AlgebraicGeometry.Scheme.Etale

end
