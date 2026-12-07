module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Functor.RegularEpi
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import ReasLib.CategoryTheory.Adjunction.EpiMono
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally surjective morphisms of sheaves

This leaf provides functorial and pullback API for local surjectivity of
`Type`-valued sheaves.  It is deliberately separate from any particular
morphism-of-topoi presentation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe uC uD uE uA vC vD vE vA wJ wK wM wA

namespace CategoryTheory

namespace Sheaf

set_option backward.isDefEq.respectTransparency false in
/-- Local surjectivity makes a morphism of sheaves a regular epimorphism,
without requiring sheafification for all presheaves in the coefficient universe.
The descent map is first defined on the presheaf image and then extended to its
sheafification inside the target sheaf. -/
theorem isRegularEpi_of_locallySurjective_kernelPair
    {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
    {X Y : Sheaf J (Type wJ)} (f : X ⟶ Y) (hf : IsLocallySurjective f) :
    IsRegularEpi f := by
  letI := hf
  apply IsRegularEpi.of_epi_of_exists
  intro Z g hg
  let P := sheafToPresheaf J (Type wJ)
  have hk := (IsKernelPair.of_hasPullback f).map P
  have hk' : IsKernelPair (Subfunctor.toRange f.hom)
      (P.map (pullback.fst f f)) (P.map (pullback.snd f f)) :=
    IsKernelPair.cancel_right_of_mono
      (f₂ := (Subfunctor.range f.hom).ι) (by
        simpa only [Subfunctor.toRange_ι, P, ObjectProperty.ι_map, IsKernelPair] using hk)
  letI := IsRegularEpiCategory.regularEpiOfEpi (Subfunctor.toRange f.hom)
  obtain ⟨d, hd⟩ := IsRegularEpi.exists_of_isKernelPair
    (Subfunctor.toRange f.hom) hk' g.hom (by
      simpa only [P, ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom]
        using P.congr_map hg)
  let hZ := (isSheaf_iff_isSheaf_of_type J Z.obj).1 Z.property
  let l : image f ⟶ Z := ⟨(Subfunctor.range f.hom).sheafifyLift d hZ⟩
  have hl : toImage f ≫ l = g := by
    apply (fullyFaithfulSheafToPresheaf J (Type wJ)).map_injective
    change Subfunctor.toRange f.hom ≫
      Subfunctor.homOfLe ((Subfunctor.range f.hom).le_sheafify J) ≫
      (Subfunctor.range f.hom).sheafifyLift d hZ = g.hom
    rw [Subfunctor.to_sheafifyLift]
    exact hd
  haveI : IsIso (imageι f) := (isLocallySurjective_iff_isIso f).1 hf
  refine ⟨inv (imageι f) ≫ l, ?_⟩
  calc
    f ≫ inv (imageι f) ≫ l =
        (toImage f ≫ imageι f) ≫ inv (imageι f) ≫ l :=
      congrArg (fun k : X ⟶ Y => k ≫ inv (imageι f) ≫ l) (toImage_ι f).symm
    _ = toImage f ≫ l := by simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    _ = g := hl

end Sheaf

namespace Functor

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- A functor between categories of type-valued sheaves preserves locally
surjective morphisms.  The source witness is an explicit argument so the API
can be used without introducing a local instance. -/
class PreservesLocallySurjective
    (F : Sheaf J (Type wJ) ⥤ Sheaf K (Type wK)) : Prop where
  /-- Locally surjective maps remain locally surjective after applying `F`. -/
  map {X Y : Sheaf J (Type wJ)} (f : X ⟶ Y) :
    Sheaf.IsLocallySurjective f → Sheaf.IsLocallySurjective (F.map f)

/-- Apply a functorial local-surjectivity preservation witness to an explicit
locally surjective map. -/
theorem map_isLocallySurjective
    (F : Sheaf J (Type wJ) ⥤ Sheaf K (Type wK))
    (hF : F.PreservesLocallySurjective)
    {X Y : Sheaf J (Type wJ)} (f : X ⟶ Y)
    (hf : Sheaf.IsLocallySurjective f) :
    Sheaf.IsLocallySurjective (F.map f) := by
  exact hF.map f hf

/-- Typeclass-facing local-surjectivity preservation for a mapped sheaf
morphism. -/
instance map_isLocallySurjective_of_preservesLocallySurjective
    (F : Sheaf J (Type wJ) ⥤ Sheaf K (Type wK))
    [F.PreservesLocallySurjective]
    {X Y : Sheaf J (Type wJ)} (f : X ⟶ Y)
    [Sheaf.IsLocallySurjective f] :
    Sheaf.IsLocallySurjective (F.map f) := by
  exact map_isLocallySurjective F inferInstance f inferInstance

/-- Composite functors preserve locally surjective morphisms when each factor
does. -/
instance preservesLocallySurjective_comp
    {E : Type uE} [Category.{vE} E] {M : GrothendieckTopology E}
    (F : Sheaf J (Type wJ) ⥤ Sheaf K (Type wK))
    (G : Sheaf K (Type wK) ⥤ Sheaf M (Type wM))
    [F.PreservesLocallySurjective] [G.PreservesLocallySurjective] :
    (F ⋙ G).PreservesLocallySurjective := by
  constructor
  intro X Y f hf
  exact map_isLocallySurjective G inferInstance (F.map f)
    (map_isLocallySurjective F inferInstance f hf)

/-- On type-valued sheaves, preserving epimorphisms is equivalent to
preserving locally surjective morphisms once both sheaf categories have
sheafification. -/
theorem preservesEpimorphisms_iff_preservesLocallySurjective
    (F : Sheaf J (Type wJ) ⥤ Sheaf K (Type wK))
    [HasSheafify J (Type wJ)] [HasSheafify K (Type wK)] :
    F.PreservesEpimorphisms ↔ F.PreservesLocallySurjective := by
  constructor
  · intro hF
    letI := hF
    constructor
    intro X Y f hf
    letI := hf
    exact (Sheaf.isLocallySurjective_iff_epi (F.map f)).2 inferInstance
  · intro hF
    constructor
    intro X Y f hf
    have hf' := (Sheaf.isLocallySurjective_iff_epi f).2 hf
    letI := hF.map f hf'
    infer_instance

/-- A functor between type-valued sheaf categories which preserves pushouts
preserves locally surjective morphisms when its target has sheafification. -/
theorem preservesLocallySurjective_of_preservesPushouts
    (F : Sheaf J (Type wJ) ⥤ Sheaf K (Type wK))
    [HasSheafify K (Type wK)]
    (h_pushouts : PreservesColimitsOfShape WalkingSpan F) :
    F.PreservesLocallySurjective := by
  letI := h_pushouts
  constructor
  intro X Y f hf
  letI := hf
  exact (Sheaf.isLocallySurjective_iff_epi (F.map f)).2 inferInstance

/-- A functor between type-valued sheaf categories which preserves
coequalizers preserves locally surjective morphisms when its target has
sheafification. -/
theorem preservesLocallySurjective_of_preservesCoequalizers
    (F : Sheaf J (Type wJ) ⥤ Sheaf K (Type wK))
    [HasSheafify K (Type wK)]
    (h_coequalizers : PreservesColimitsOfShape WalkingParallelPair F) :
    F.PreservesLocallySurjective := by
  letI := h_coequalizers
  constructor
  intro X Y f hf
  letI := Sheaf.isRegularEpi_of_locallySurjective_kernelPair f hf
  have hc := isColimitCoforkMapOfIsColimit F pullback.condition
    (isColimitCoforkOfEffectiveEpi f (pullback.cone f f) (pullback.isLimit f f))
  haveI : Epi (F.map f) := epi_of_isColimit_cofork hc
  exact (Sheaf.isLocallySurjective_iff_epi (F.map f)).2 inferInstance

end Functor

namespace Adjunction

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {L : Sheaf J (Type wJ) ⥤ Sheaf K (Type wK)}
variable {R : Sheaf K (Type wK) ⥤ Sheaf J (Type wJ)}

/-- For an adjunction between type-valued sheaf categories, locally
surjective counit components are equivalent to the right adjoint reflecting
epimorphisms.  No left-exactness hypothesis is needed. -/
theorem counit_isLocallySurjective_iff_reflectsEpimorphisms
    (adj : L ⊣ R)
    [HasSheafify K (Type wK)] :
    (∀ F : Sheaf K (Type wK), Sheaf.IsLocallySurjective (adj.counit.app F)) ↔
      R.ReflectsEpimorphisms := by
  constructor
  · intro h
    letI : ∀ X, Epi (adj.counit.app X) := fun X =>
      (Sheaf.isLocallySurjective_iff_epi _).1 (h X)
    letI := adj.faithful_R_of_epi_counit_app
    infer_instance
  · intro h X
    apply (Sheaf.isLocallySurjective_iff_epi _).2
    apply h.reflects
    exact (show SplitEpi (R.map (adj.counit.app X)) from
      { section_ := adj.unit.app (R.obj X)
        id := adj.right_triangle_components X }).epi

end Adjunction

namespace Sheaf

variable {C : Type uC} [Category.{vC} C]
variable {J : GrothendieckTopology C}

/-- The second projection of a pullback of a locally surjective morphism of
type-valued sheaves is locally surjective. -/
theorem isLocallySurjective_pullback_snd
    {A B Z : Sheaf J (Type wJ)} (f : A ⟶ Z) (g : B ⟶ Z)
    (hf : IsLocallySurjective f) :
    IsLocallySurjective (pullback.snd f g) := by
  constructor
  intro U s
  apply J.superset_covering _ (hf.imageSieve_mem (g.hom.app _ s))
  intro V i hi
  obtain ⟨t, ht⟩ := hi
  let ev := sheafToPresheaf J (Type wJ) ⋙
    (evaluation Cᵒᵖ (Type wJ)).obj (Opposite.op V)
  have hpb := (IsPullback.of_hasPullback f g).map ev
  obtain ⟨z, _, hz⟩ := Types.exists_of_isPullback hpb t (B.obj.map i.op s)
    (ht.trans (NatTrans.naturality_apply g.hom i.op s).symm)
  exact ⟨z, hz⟩

/-- Typeclass-facing form of `isLocallySurjective_pullback_snd`. -/
instance pullback_snd_isLocallySurjective
    {A B Z : Sheaf J (Type wJ)} (f : A ⟶ Z) (g : B ⟶ Z)
    [IsLocallySurjective f] :
    IsLocallySurjective (pullback.snd f g) := by
  exact isLocallySurjective_pullback_snd f g inferInstance

section KernelPair

variable {F G : Sheaf J (Type wJ)} {φ : F ⟶ G}

/-- An explicitly locally surjective morphism of type-valued sheaves carries
explicit effective-epimorphism evidence in a regular-epi sheaf category. This
is not an instance. -/
theorem IsLocallySurjective.effectiveEpi
    [IsRegularEpiCategory (Sheaf J (Type wJ))]
    (hφ : IsLocallySurjective φ) :
    EffectiveEpi φ := by
  letI := hφ
  exact (regularEpiOfEpi φ).effectiveEpi

/-- The kernel-pair cofork of an explicitly locally surjective morphism of
type-valued sheaves is a coequalizer in a regular-epi sheaf category. -/
noncomputable def IsLocallySurjective.isColimitCofork
    [IsRegularEpiCategory (Sheaf J (Type wJ))]
    (hφ : IsLocallySurjective φ) :
    IsColimit (Cofork.ofπ φ pullback.condition) :=
  @isColimitCoforkOfEffectiveEpi _ _ _ _ φ
    ((@regularEpiOfEpi _ _ _ _ _ φ
      (@epi_of_isLocallySurjective' _ _ _ _ _ φ hφ)).effectiveEpi)
    (pullback.cone φ φ) (pullback.isLimit φ φ)

end KernelPair

section CoefficientForget

variable {A : Type uA} [Category.{vA} A]
variable {FA : A → A → Type*} {CA : A → Type wA}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{wA} A FA]

/-- Forgetting the coefficients of a locally surjective sheaf morphism preserves local
surjectivity. -/
@[stacks 04DB "coefficient forgetting"]
theorem isLocallySurjective_sheafCompose_map
    [J.HasSheafCompose (forget A)]
    {X Y : Sheaf J A} (f : X ⟶ Y)
    (hf : IsLocallySurjective f) :
    IsLocallySurjective ((sheafCompose J (forget A)).map f) := by
  letI := hf
  infer_instance

/-- The canonical coefficient-forgetting functor on sheaves preserves epimorphisms whenever
epimorphisms are detected by local surjectivity. -/
@[stacks 04DB "forgetful epimorphisms"]
noncomputable instance sheafCompose_preservesEpimorphisms
    [ConcreteCategory.HasFunctorialSurjectiveInjectiveFactorization A]
    [J.WEqualsLocallyBijective A] [HasSheafify J A]
    [J.HasSheafCompose (forget A)] [Balanced (Sheaf J A)] :
    (sheafCompose J (forget A)).PreservesEpimorphisms := by
  constructor
  intro X Y f hf
  have hf' : IsLocallySurjective f := (isLocallySurjective_iff_epi' A f).2 hf
  letI := isLocallySurjective_sheafCompose_map f hf'
  infer_instance

end CoefficientForget

end Sheaf

end CategoryTheory
