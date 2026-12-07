module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Presentation
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of globally presented module sheaves

This file records the source-independent preservation of freeness, global generation, and global
presentations by a pullback of module sheaves.  The concrete transported generators and
presentations reuse Mathlib's `GeneratingSections.map` and `Presentation.map`; the only additional
input is that the pullback carries the unit module to the unit module.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe uC vC wE wL

namespace SheafOfModules.PullbackExactness

variable {A : Type uC} [Category.{vC} A] (T : GrothendieckTopology A)

/-- Forget additive structure and lift carriers to a universe containing the site. -/
abbrev largeForget : AddCommGrpCat.{wE} ⥤ Type (max wE wL) :=
  CategoryTheory.forget AddCommGrpCat.{wE} ⋙ uliftFunctor.{wL, wE}

private theorem largeType_plus_injective (P : Aᵒᵖ ⥤ Type (max uC vC wE)) :
    Presheaf.IsLocallyInjective T (T.toPlus P) := by
  constructor
  intro X x y h
  rw [GrothendieckTopology.Plus.toPlus_eq_mk,
    GrothendieckTopology.Plus.toPlus_eq_mk,
    GrothendieckTopology.Plus.eq_mk_iff_exists] at h
  obtain ⟨V, h₁, h₂, eq⟩ := h
  exact T.superset_covering
    (fun Y f hf ↦ congr_fun (congrArg Subtype.val eq) ⟨Y, f, hf⟩) V.2

private theorem largeType_plus_surjective (P : Aᵒᵖ ⥤ Type (max uC vC wE)) :
    Presheaf.IsLocallySurjective T (T.toPlus P) := by
  constructor
  intro X s
  obtain ⟨V, x, rfl⟩ := GrothendieckTopology.Plus.exists_rep s
  refine T.superset_covering ?_ V.2
  intro Y f hf
  exact ⟨x ⟨Y, f, hf⟩, GrothendieckTopology.Plus.toPlus_apply V x ⟨Y, f, hf⟩⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem largeType_unit_bijective (P : Aᵒᵖ ⥤ Type (max uC vC wE)) :
    Presheaf.IsLocallyInjective T (toSheafify T P) ∧
      Presheaf.IsLocallySurjective T (toSheafify T P) := by
  letI : Presheaf.IsLocallyInjective T (T.toPlus P) := largeType_plus_injective T P
  letI : Presheaf.IsLocallyInjective T (T.toPlus (T.plusObj P)) :=
    largeType_plus_injective T (T.plusObj P)
  letI : Presheaf.IsLocallySurjective T (T.toPlus P) := largeType_plus_surjective T P
  letI : Presheaf.IsLocallySurjective T (T.toPlus (T.plusObj P)) :=
    largeType_plus_surjective T (T.plusObj P)
  haveI : Presheaf.IsLocallyInjective T (T.toSheafify P) := by
    dsimp only [GrothendieckTopology.toSheafify]
    rw [GrothendieckTopology.plusMap_toPlus]
    infer_instance
  haveI : Presheaf.IsLocallySurjective T (T.toSheafify P) := by
    dsimp only [GrothendieckTopology.toSheafify]
    rw [GrothendieckTopology.plusMap_toPlus]
    infer_instance
  rw [← toSheafify_plusPlusIsoSheafify_hom T (Type (max uC vC wE)) P]
  constructor <;> infer_instance

private theorem largeType_W : T.WEqualsLocallyBijective (Type (max uC vC wE)) := by
  letI : ∀ P : Aᵒᵖ ⥤ Type (max uC vC wE),
      Presheaf.IsLocallyInjective T (toSheafify T P) :=
    fun P ↦ (largeType_unit_bijective T P).1
  letI : ∀ P : Aᵒᵖ ⥤ Type (max uC vC wE),
      Presheaf.IsLocallySurjective T (toSheafify T P) :=
    fun P ↦ (largeType_unit_bijective T P).2
  exact GrothendieckTopology.WEqualsLocallyBijective.mk' T _

/-- Locally bijective additive presheaf maps remain so after the literal universe lift.
Consequently the large forgetful functor preserves the given sheafification localization. -/
theorem largeForget_preservesSheafification
    [T.WEqualsLocallyBijective AddCommGrpCat.{wE}] :
    T.PreservesSheafification largeForget.{wE, max uC vC} := by
  constructor
  intro P Q f hf
  letI : Presheaf.IsLocallyInjective T f := hf.isLocallyInjective
  letI : Presheaf.IsLocallySurjective T f := hf.isLocallySurjective
  let g := Functor.whiskerRight f largeForget.{wE, max uC vC}
  haveI : Presheaf.IsLocallyInjective T g := by
    constructor
    intro X x y h
    have h' : f.app X x.down = f.app X y.down := congrArg ULift.down h
    apply T.superset_covering _ (Presheaf.equalizerSieve_mem T f x.down y.down h')
    intro Y a ha
    exact ULift.ext _ _ ha
  haveI : Presheaf.IsLocallySurjective T g := by
    constructor
    intro X y
    apply T.superset_covering _ (Presheaf.imageSieve_mem T f y.down)
    rintro Y a ⟨x, hx⟩
    exact ⟨ULift.up x, ULift.ext _ _ hx⟩
  letI := largeType_W.{uC, vC, wE} T
  exact T.W_of_isLocallyBijective g

/-- Weak additive sheafification is left exact when its units are locally bijective.
The proof compares the existing reflector with type-valued sheafification in a larger
universe, where the concrete left-exact sheafification construction is available. -/
theorem hasSheafify_of_weak
    [HasWeakSheafify T AddCommGrpCat.{wE}]
    [T.WEqualsLocallyBijective AddCommGrpCat.{wE}] :
    HasSheafify T AddCommGrpCat.{wE} := by
  letI : HasSheafify T (Type (max uC vC wE)) :=
    HasSheafify.mk' T _ (plusPlusAdjunction T (Type (max uC vC wE)))
  let V := largeForget.{wE, max uC vC}
  letI : PreservesLimitsOfSize.{vC, max uC vC} V := by
    dsimp [V, largeForget]
    infer_instance
  letI : PreservesFiniteLimits V := by
    dsimp [V, largeForget]
    infer_instance
  letI : V.ReflectsIsomorphisms := by
    dsimp [V, largeForget]
    infer_instance
  letI : T.PreservesSheafification V := largeForget_preservesSheafification T
  haveI : PreservesFiniteLimits (sheafCompose T V ⋙
      sheafToPresheaf T (Type (max uC vC wE))) := by
    change PreservesFiniteLimits
      (sheafToPresheaf T AddCommGrpCat.{wE} ⋙
        (Functor.whiskeringRight Aᵒᵖ AddCommGrpCat.{wE} (Type (max uC vC wE))).obj V)
    infer_instance
  haveI : PreservesFiniteLimits (sheafCompose T V) :=
    preservesFiniteLimits_of_reflects_of_preserves _
      (sheafToPresheaf T (Type (max uC vC wE)))
  haveI : ReflectsFiniteLimits (sheafCompose T V) :=
    ⟨fun _ _ _ ↦ reflectsLimitsOfShape_of_reflectsIsomorphisms⟩
  haveI : PreservesFiniteLimits
      ((Functor.whiskeringRight Aᵒᵖ AddCommGrpCat.{wE} (Type (max uC vC wE))).obj V) :=
    inferInstance
  haveI : PreservesFiniteLimits
      ((Functor.whiskeringRight Aᵒᵖ AddCommGrpCat.{wE} (Type (max uC vC wE))).obj V ⋙
        presheafToSheaf T (Type (max uC vC wE))) := comp_preservesFiniteLimits _ _
  let e := sheafComposeNatIso T V
    (sheafificationAdjunction T AddCommGrpCat.{wE})
    (sheafificationAdjunction T (Type (max uC vC wE)))
  haveI : PreservesFiniteLimits
      (presheafToSheaf T AddCommGrpCat.{wE} ⋙ sheafCompose T V) :=
    preservesFiniteLimits_of_natIso e
  exact ⟨inferInstance,
    preservesFiniteLimits_of_reflects_of_preserves
      (presheafToSheaf T AddCommGrpCat.{wE}) (sheafCompose T V)⟩

end SheafOfModules.PullbackExactness

section StandardPullback

universe u₁ u₂ v₁ v₂ u

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {F : C ⥤ D} [F.IsContinuous J K]
variable {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify K AddCommGrpCat.{u}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable (f : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
variable [(pushforward f).IsRightAdjoint]

/-- The pullback of a free module sheaf is canonically free on the same indexing type whenever
the pullback comparison on unit modules is invertible. -/
@[stacks 03DF "free comparison"]
noncomputable def pullbackFreeIso [IsIso (pullbackObjUnitToUnit f)] (I : Type u) :
    (pullback f).obj (free I : SheafOfModules S) ≅ (free I : SheafOfModules R) :=
  letI := PullbackExactness.hasSheafify_of_weak K
  (mapFreeIso (pullback f) I (asIso (pullbackObjUnitToUnit f)).symm).symm

/-- A family of global generators transported through pullback. -/
@[stacks 03DF "transported generators"]
noncomputable def GeneratingSections.pullback
    [IsIso (pullbackObjUnitToUnit f)] {ℱ : SheafOfModules S}
    (σ : ℱ.GeneratingSections) :
    ((pullback f).obj ℱ).GeneratingSections :=
  letI := PullbackExactness.hasSheafify_of_weak K
  σ.map (SheafOfModules.pullback f) (asIso (pullbackObjUnitToUnit f)).symm

section Presentation

/-- A global presentation transported through pullback using Mathlib's functorial presentation
construction.  The concrete map is built after deriving the required strong sheafification
instances from the weak, locally-bijective hypotheses. -/
@[stacks 03DF "transported presentation"]
noncomputable def Presentation.pullback
    [IsIso (pullbackObjUnitToUnit f)] {ℱ : SheafOfModules S} (P : ℱ.Presentation) :
    ((SheafOfModules.pullback f).obj ℱ).Presentation :=
  letI := PullbackExactness.hasSheafify_of_weak J
  letI := PullbackExactness.hasSheafify_of_weak K
  P.map (SheafOfModules.pullback f) (asIso (pullbackObjUnitToUnit f)).symm

/-- Pullback preserves finiteness of the concrete transported global presentation. -/
@[stacks 03DF "finite transported presentation"]
instance Presentation.pullback_isFinite
    [IsIso (pullbackObjUnitToUnit f)] {ℱ : SheafOfModules S}
    (P : ℱ.Presentation) [P.IsFinite] :
    (P.pullback f).IsFinite := by
  letI := PullbackExactness.hasSheafify_of_weak K
  dsimp [Presentation.pullback]
  infer_instance

end Presentation

/-- Lemma 18.17.2 (1): pullback preserves free module sheaves. -/
@[stacks 03DF "(1)"]
instance pullback_isFree [IsIso (pullbackObjUnitToUnit f)]
    (ℱ : SheafOfModules S) [IsFree ℱ] :
    IsFree ((pullback f).obj ℱ) := by
  obtain ⟨I, ⟨e⟩⟩ := (inferInstance : IsFree ℱ).exists_iso_free
  exact ⟨⟨I, ⟨(pullback f).mapIso e ≪≫ pullbackFreeIso f I⟩⟩⟩

/-- Lemma 18.17.2 (2): pullback preserves finite free module sheaves. -/
@[stacks 03DF "(2)"]
instance pullback_isFiniteFree [IsIso (pullbackObjUnitToUnit f)]
    (ℱ : SheafOfModules S) [IsFiniteFree ℱ] :
    IsFiniteFree ((pullback f).obj ℱ) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := (inferInstance : IsFiniteFree ℱ).exists_iso_free
  exact ⟨⟨I, hI, ⟨(pullback f).mapIso e ≪≫ pullbackFreeIso f I⟩⟩⟩

/-- Lemma 18.17.2 (3): pullback preserves global generation. -/
@[stacks 03DF "(3)"]
instance pullback_isGloballyGenerated [IsIso (pullbackObjUnitToUnit f)]
    (ℱ : SheafOfModules S) [IsGloballyGenerated ℱ] :
    IsGloballyGenerated ((pullback f).obj ℱ) := by
  obtain ⟨σ⟩ := (inferInstance : IsGloballyGenerated ℱ)
  exact ⟨σ.pullback f⟩

/-- Lemma 18.17.2 (4): pullback preserves generation by a fixed number of global sections. -/
@[stacks 03DF "(4)"]
instance pullback_isGeneratedBy [IsIso (pullbackObjUnitToUnit f)]
    (ℱ : SheafOfModules S) (r : ℕ) [IsGeneratedBy ℱ r] :
    IsGeneratedBy ((pullback f).obj ℱ) r := by
  obtain ⟨π, hπ⟩ := (inferInstance : IsGeneratedBy ℱ r).exists_epi
  letI := hπ
  refine ⟨⟨(pullbackFreeIso f (ULift.{u} (Fin r))).inv ≫ (pullback f).map π, ?_⟩⟩
  infer_instance

/-- Lemma 18.17.2 (5): pullback preserves finite global generation. -/
@[stacks 03DF "(5)"]
instance pullback_isFiniteGloballyGenerated [IsIso (pullbackObjUnitToUnit f)]
    (ℱ : SheafOfModules S) [IsFiniteGloballyGenerated ℱ] :
    IsFiniteGloballyGenerated ((pullback f).obj ℱ) := by
  obtain ⟨r, hr⟩ := (inferInstance : IsFiniteGloballyGenerated ℱ).exists_num
  letI := hr
  exact ⟨⟨r, inferInstance⟩⟩

/-- Lemma 18.17.2 (6): pullback preserves the existence of a global presentation. -/
@[stacks 03DF "(6)"]
instance pullback_hasGlobalPresentation [IsIso (pullbackObjUnitToUnit f)]
    (ℱ : SheafOfModules S) [HasGlobalPresentation ℱ] :
    HasGlobalPresentation ((pullback f).obj ℱ) := by
  letI := PullbackExactness.hasSheafify_of_weak J
  letI := PullbackExactness.hasSheafify_of_weak K
  obtain ⟨P⟩ := (inferInstance : HasGlobalPresentation ℱ)
  exact ⟨P.pullback f⟩

/-- Lemma 18.17.2 (7): pullback preserves the existence of a finite global presentation. -/
@[stacks 03DF "(7)"]
instance pullback_hasFiniteGlobalPresentation [IsIso (pullbackObjUnitToUnit f)]
    (ℱ : SheafOfModules S) [HasFiniteGlobalPresentation ℱ] :
    HasFiniteGlobalPresentation ((pullback f).obj ℱ) := by
  letI := PullbackExactness.hasSheafify_of_weak J
  letI := PullbackExactness.hasSheafify_of_weak K
  obtain ⟨⟨P, hP⟩⟩ := (inferInstance : HasFiniteGlobalPresentation ℱ)
  letI := hP
  exact ⟨⟨P.pullback f, inferInstance⟩⟩

end SheafOfModules

end StandardPullback

section WeakPresentationPullback

universe u₁ v₁ u₂ v₂ w

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {F : D ⥤ C} [F.IsContinuous K J]
variable {R : Sheaf J RingCat.{w}} {S : Sheaf K RingCat.{w}}

section PartialPresentationPullback

variable (f : S ⟶ (F.sheafPushforwardContinuous RingCat.{w} K J).obj R) [F.Final]

/-- The canonical unit map corepresents pullback of the unit, without assuming that a full
module pullback functor exists. The bijectivity certificate is proved from finality. -/
theorem unitPullbackHom_bijective (N : SheafOfModules.{w} R) :
    Function.Bijective (fun g : unit R ⟶ N ↦
      unitToPushforwardObjUnit f ≫ (pushforward f).map g) := by
  rw [← ((pushforward f).obj N).unitHomEquiv.bijective.of_comp_iff']
  convert (bijective_pushforwardSections f N).comp N.unitHomEquiv.bijective using 1
  ext g : 1
  exact (pushforwardSections_unitHomEquiv f g).symm

/-- The actual corepresentation at the unit, normalized by the canonical scalar map. -/
noncomputable def unitPullbackCorepresentable :
    (pushforward.{w} f ⋙ coyoneda.obj (.op (unit S))).CorepresentableBy (unit R) where
  homEquiv {N} := Equiv.ofBijective _ (unitPullbackHom_bijective f N)
  homEquiv_comp {N N'} h g := by
    change unitToPushforwardObjUnit f ≫ (pushforward f).map (g ≫ h) =
      (unitToPushforwardObjUnit f ≫ (pushforward f).map g) ≫ (pushforward f).map h
    rw [Functor.map_comp, Category.assoc]

/-- The unit corepresentation uses the specified scalar map as its forward Hom map. -/
@[simp]
theorem unitPullbackCorepresentable_homEquiv {N : SheafOfModules.{w} R} (g : unit R ⟶ N) :
    (unitPullbackCorepresentable f).homEquiv g =
      unitToPushforwardObjUnit f ≫ (pushforward f).map g := rfl

variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify K AddCommGrpCat.{w}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Coproducts of the explicit unit corepresentation provide partial pullback on free modules. -/
theorem partialPullback_defined_free (I : Type w) :
    (pushforward.{w} f).leftAdjointObjIsDefined (free (R := S) I) :=
  Functor.leftAdjointObjIsDefined_of_isColimit
    (isColimitFreeCofan (R := S) I) (fun _ ↦ (unitPullbackCorepresentable f).isCorepresentable)

variable {M : SheafOfModules.{w} S} (P : M.Presentation)

/-- A given presentation proves existence of its partial pullback through its cokernel
cofork. This certificate has no dependency on an admitted existence theorem. -/
theorem Presentation.partialPullback_defined (P : M.Presentation) :
    (pushforward.{w} f).leftAdjointObjIsDefined M := by
  letI := PullbackExactness.hasSheafify_of_weak K
  apply Functor.leftAdjointObjIsDefined_of_isColimit P.isColimit
  rintro (_ | _)
  · exact partialPullback_defined_free f P.relations.I
  · exact partialPullback_defined_free f P.generators.I

/-- The canonical partial pullback of a presented module, using Mathlib's partial adjoint
and the proved corepresentability certificate. -/
noncomputable def Presentation.partialPullback : SheafOfModules.{w} R :=
  (pushforward f).partialLeftAdjointObj ⟨M, P.partialPullback_defined f⟩

/-- The full Hom equivalence characterizing this partial pullback. -/
noncomputable def Presentation.partialPullbackHomEquiv (N : SheafOfModules.{w} R) :
    (P.partialPullback f ⟶ N) ≃ (M ⟶ (pushforward f).obj N) :=
  (pushforward f).partialLeftAdjointHomEquiv
    (X := ⟨M, P.partialPullback_defined f⟩)

/-- The object selected by corepresentability is independent of the presentation witnessing
its existence, by proof irrelevance of Mathlib's `IsCorepresentable` certificate. -/
theorem Presentation.partialPullback_independent (Q : M.Presentation) :
    P.partialPullback f = Q.partialPullback f := rfl

/-- The partial pullback acts on morphisms by Mathlib's canonical partial adjoint. -/
noncomputable def Presentation.partialPullbackMap {N : SheafOfModules.{w} S}
    (Q : N.Presentation) (a : M ⟶ N) : P.partialPullback f ⟶ Q.partialPullback f :=
  (pushforward f).partialLeftAdjointMap
    (X := ⟨M, P.partialPullback_defined f⟩)
    (Y := ⟨N, Q.partialPullback_defined f⟩) ⟨a⟩

@[simp]
theorem Presentation.partialPullbackMap_id :
    P.partialPullbackMap f P (𝟙 M) = 𝟙 _ :=
  (pushforward f).partialLeftAdjoint.map_id _

@[reassoc]
theorem Presentation.partialPullbackMap_comp {N L : SheafOfModules.{w} S}
    (Q : N.Presentation) (T : L.Presentation) (a : M ⟶ N) (b : N ⟶ L) :
    P.partialPullbackMap f T (a ≫ b) =
      P.partialPullbackMap f Q a ≫ Q.partialPullbackMap f T b :=
  (pushforward f).partialLeftAdjoint.map_comp _ _

set_option backward.isDefEq.respectTransparency false in
/-- The free-module Hom comparison is obtained by applying the proved unit comparison to
each summand. Its inverse uses that same equivalence, without choosing lifts of sections. -/
noncomputable def freePullbackHomEquiv (I : Type w) (N : SheafOfModules.{w} R) :
    (free (R := R) I ⟶ N) ≃ (free (R := S) I ⟶ (pushforward f).obj N) where
  toFun g := Cofan.IsColimit.desc (isColimitFreeCofan I)
    (fun i ↦ (unitPullbackCorepresentable f).homEquiv (ιFree i ≫ g))
  invFun g := Cofan.IsColimit.desc (isColimitFreeCofan I)
    (fun i ↦ (unitPullbackCorepresentable f).homEquiv.symm (ιFree i ≫ g))
  left_inv g := by
    apply Cofan.IsColimit.hom_ext (isColimitFreeCofan I)
    intro i
    simp only [← freeCofan_inj, Cofan.IsColimit.fac, Equiv.symm_apply_apply]
  right_inv g := by
    apply Cofan.IsColimit.hom_ext (isColimitFreeCofan I)
    intro i
    simp only [← freeCofan_inj, Cofan.IsColimit.fac, Equiv.apply_symm_apply]

/-- The free comparison on a summand is the specified unit comparison. -/
@[reassoc (attr := simp)]
theorem ιFree_freePullbackHomEquiv {I : Type w} {N : SheafOfModules.{w} R}
    (g : free (R := R) I ⟶ N) (i : I) :
    ιFree i ≫ freePullbackHomEquiv f I N g =
      (unitPullbackCorepresentable f).homEquiv (ιFree i ≫ g) := by
  exact Cofan.IsColimit.fac (isColimitFreeCofan I) _ i

set_option backward.isDefEq.respectTransparency false in
/-- Naturality in the target of the free-module comparison. -/
theorem freePullbackHomEquiv_comp {I : Type w} {N N' : SheafOfModules.{w} R}
    (g : free (R := R) I ⟶ N) (h : N ⟶ N') :
    freePullbackHomEquiv f I N' (g ≫ h) =
      freePullbackHomEquiv f I N g ≫ (pushforward f).map h := by
  apply Cofan.IsColimit.hom_ext (isColimitFreeCofan I)
  intro i
  change ιFree i ≫ freePullbackHomEquiv f I N' (g ≫ h) =
    ιFree i ≫ (freePullbackHomEquiv f I N g ≫ (pushforward f).map h)
  calc
    _ = (unitPullbackCorepresentable f).homEquiv (ιFree i ≫ (g ≫ h)) :=
      ιFree_freePullbackHomEquiv f (g ≫ h) i
    _ = (unitPullbackCorepresentable f).homEquiv (ιFree i ≫ g) ≫
        (pushforward f).map h := by
      simp only [unitPullbackCorepresentable_homEquiv, Functor.map_comp, Category.assoc]
    _ = (ιFree i ≫ freePullbackHomEquiv f I N g) ≫ (pushforward f).map h :=
      congrArg (fun k ↦ k ≫ (pushforward f).map h)
        (ιFree_freePullbackHomEquiv f g i).symm
    _ = _ := Category.assoc _ _ _

/-- The free comparison is normalized by its value on the identity. -/
theorem freePullbackHomEquiv_eq {I : Type w} {N : SheafOfModules.{w} R}
    (g : free (R := R) I ⟶ N) :
    freePullbackHomEquiv f I N g =
      freePullbackHomEquiv f I (free I) (𝟙 _) ≫ (pushforward f).map g := by
  simpa only [Category.id_comp] using
    freePullbackHomEquiv_comp f (𝟙 (free (R := R) I)) g

omit [F.Final] [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}] in
private theorem pushforward_map_zero {N N' : SheafOfModules.{w} R} :
    (pushforward f).map (0 : N ⟶ N') = 0 := by
  ext X
  rfl

/-- The comparison sends the zero map to zero. -/
@[simp]
theorem freePullbackHomEquiv_zero (I : Type w) (N : SheafOfModules.{w} R) :
    freePullbackHomEquiv f I N 0 = 0 := by
  rw [freePullbackHomEquiv_eq, pushforward_map_zero, comp_zero]

/-- Relations on the partial pullback are the transpose of the original relation matrix. -/
noncomputable def Presentation.partialPullbackRelationMap :
    free (R := R) P.relations.I ⟶ free (R := R) P.generators.I :=
  (freePullbackHomEquiv f _ _).symm
    ((P.relations.π ≫ kernel.ι P.generators.π) ≫
      freePullbackHomEquiv f _ (free (R := R) P.generators.I) (𝟙 _))

/-- The partial pullback generators are the transpose of the original generators followed
by the actual corepresentation unit. -/
noncomputable def Presentation.partialPullbackGeneratorMap :
    free (R := R) P.generators.I ⟶ P.partialPullback f :=
  (freePullbackHomEquiv f _ _).symm
    (P.generators.π ≫ P.partialPullbackHomEquiv f _ (𝟙 _))

/-- Naturality of the partial-pullback Hom equivalence. -/
theorem Presentation.partialPullbackHomEquiv_comp
    {N N' : SheafOfModules.{w} R} (g : P.partialPullback f ⟶ N) (h : N ⟶ N') :
    P.partialPullbackHomEquiv f N' (g ≫ h) =
      P.partialPullbackHomEquiv f N g ≫ (pushforward f).map h :=
  (pushforward f).partialLeftAdjointHomEquiv_comp
    (X := ⟨M, P.partialPullback_defined f⟩) g h

/-- The partial-pullback Hom equivalence is normalized by its actual unit. -/
theorem Presentation.partialPullbackHomEquiv_eq
    {N : SheafOfModules.{w} R} (g : P.partialPullback f ⟶ N) :
    P.partialPullbackHomEquiv f N g =
      P.partialPullbackHomEquiv f _ (𝟙 _) ≫ (pushforward f).map g := by
  simpa only [Category.id_comp] using
    P.partialPullbackHomEquiv_comp f (𝟙 (P.partialPullback f)) g

/-- Transposition commutes with the specified relation matrix. -/
theorem Presentation.partialPullbackRelationMap_homEquiv
    {N : SheafOfModules.{w} R} (g : free (R := R) P.generators.I ⟶ N) :
    freePullbackHomEquiv f _ N (P.partialPullbackRelationMap f ≫ g) =
      (P.relations.π ≫ kernel.ι P.generators.π) ≫ freePullbackHomEquiv f _ N g := by
  rw [freePullbackHomEquiv_comp]
  simp only [Presentation.partialPullbackRelationMap, Equiv.apply_symm_apply,
    Category.assoc]
  rw [← freePullbackHomEquiv_eq]

/-- Transposition commutes with the specified generator map. -/
theorem Presentation.partialPullbackGeneratorMap_homEquiv
    {N : SheafOfModules.{w} R} (g : P.partialPullback f ⟶ N) :
    freePullbackHomEquiv f _ N (P.partialPullbackGeneratorMap f ≫ g) =
      P.generators.π ≫ P.partialPullbackHomEquiv f N g := by
  rw [freePullbackHomEquiv_comp]
  simp only [Presentation.partialPullbackGeneratorMap, Equiv.apply_symm_apply,
    Category.assoc]
  rw [← P.partialPullbackHomEquiv_eq f]

/-- The specified partial-pullback relations vanish under its generator map. -/
@[reassoc (attr := simp)]
theorem Presentation.partialPullbackRelationMap_comp :
    P.partialPullbackRelationMap f ≫ P.partialPullbackGeneratorMap f = 0 := by
  apply (freePullbackHomEquiv f _ _).injective
  rw [P.partialPullbackRelationMap_homEquiv f]
  simp only [Presentation.partialPullbackGeneratorMap, Equiv.apply_symm_apply,
    freePullbackHomEquiv_zero, Category.assoc, kernel.condition_assoc, comp_zero, zero_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The explicit relation and generator maps exhibit the partial pullback as the cokernel
of the transposed relation matrix. The desc is the original cokernel desc, transposed back. -/
noncomputable def Presentation.partialPullbackCoforkIsColimit :
    IsColimit (CokernelCofork.ofπ (P.partialPullbackGeneratorMap f)
      (P.partialPullbackRelationMap_comp f)) := by
  letI := PullbackExactness.hasSheafify_of_weak K
  let desc (s : CokernelCofork (P.partialPullbackRelationMap f)) :
      P.partialPullback f ⟶ s.pt :=
    (P.partialPullbackHomEquiv f s.pt).symm
      (P.isColimit.desc (CokernelCofork.ofπ (freePullbackHomEquiv f _ s.pt s.π) (by
        rw [← P.partialPullbackRelationMap_homEquiv f,
          CokernelCofork.condition, freePullbackHomEquiv_zero])))
  refine Cofork.IsColimit.mk _ desc ?_ ?_
  · intro s
    change P.partialPullbackGeneratorMap f ≫ desc s = s.π
    apply (freePullbackHomEquiv f _ s.pt).injective
    rw [P.partialPullbackGeneratorMap_homEquiv f]
    simp only [desc, Equiv.apply_symm_apply]
    exact P.isColimit.fac _ WalkingParallelPair.one
  · intro s m hm
    change P.partialPullback f ⟶ s.pt at m
    change P.partialPullbackGeneratorMap f ≫ m = s.π at hm
    apply (P.partialPullbackHomEquiv f s.pt).injective
    apply Cofork.IsColimit.hom_ext P.isColimit
    change P.generators.π ≫ _ = P.generators.π ≫ _
    rw [← P.partialPullbackGeneratorMap_homEquiv f, hm]
    simp only [desc, Equiv.apply_symm_apply]
    symm
    exact P.isColimit.fac _ WalkingParallelPair.one

/-- Actual presentation data on the partial pullback, with the same generators and
relations. Both maps and the cokernel desc are specified above; no full adjoint is assumed. -/
noncomputable def Presentation.partialPullbackPresentation : (P.partialPullback f).Presentation := by
  letI := PullbackExactness.hasSheafify_of_weak J
  exact presentationOfIsCokernelFree (P.partialPullbackRelationMap f)
    (P.partialPullbackGeneratorMap f) (P.partialPullbackRelationMap_comp f)
    (P.partialPullbackCoforkIsColimit f)

/-- Partial pullback retains the original generator indexing type. -/
@[simp]
theorem Presentation.partialPullbackPresentation_generators_I :
    (P.partialPullbackPresentation f).generators.I = P.generators.I := rfl

/-- Partial pullback retains the original relation indexing type. -/
@[simp]
theorem Presentation.partialPullbackPresentation_relations_I :
    (P.partialPullbackPresentation f).relations.I = P.relations.I := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The generator map of the resulting presentation is the specified transposed map. -/
@[simp]
theorem Presentation.partialPullbackPresentation_generators_π :
    (P.partialPullbackPresentation f).generators.π = P.partialPullbackGeneratorMap f := by
  letI := PullbackExactness.hasSheafify_of_weak J
  exact generatorsOfIsCokernelFree_π (P.partialPullbackRelationMap f)
    (P.partialPullbackGeneratorMap f) (P.partialPullbackRelationMap_comp f)
    (P.partialPullbackCoforkIsColimit f)

end PartialPresentationPullback

section PresentationPullback

open CategoryTheory.Limits

variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify K AddCommGrpCat.{w}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (f : S ⟶ (F.sheafPushforwardContinuous RingCat.{w} K J).obj R)
variable [(pushforward f).IsRightAdjoint] [F.Final]
variable {M : SheafOfModules.{w} S} (P : M.Presentation)

/-- The epimorphism of generators obtained by pulling back a given presentation.
The free-module comparison is the proved canonical comparison from `PullbackFree`. -/
noncomputable def Presentation.pullbackGeneratorMap :
    free (R := R) P.generators.I ⟶ (SheafOfModules.pullback f).obj M :=
  (pullbackObjFreeIso f P.generators.I).inv ≫ (SheafOfModules.pullback f).map P.generators.π

/-- The pulled-back generator map is epic because left adjoints preserve epimorphisms. -/
instance Presentation.pullbackGeneratorMap_epi : Epi (P.pullbackGeneratorMap f) := by
  dsimp [Presentation.pullbackGeneratorMap]
  infer_instance

/-- Each free generator is carried to the pullback of the corresponding original section. -/
@[reassoc (attr := simp)]
theorem Presentation.pullbackGeneratorMap_ιFree (i : P.generators.I) :
    pullbackObjUnitToUnit f ≫ ιFree i ≫ P.pullbackGeneratorMap f =
      (SheafOfModules.pullback f).map (ιFree i ≫ P.generators.π) := by
  rw [← Category.assoc, ← pullback_map_ιFree_comp_pullbackObjFreeIso_hom f i]
  simp only [Presentation.pullbackGeneratorMap, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp]

/-- The actual sections that generate the pulled-back module. -/
noncomputable def Presentation.pullbackGeneratingSections :
    ((SheafOfModules.pullback f).obj M).GeneratingSections where
  I := P.generators.I
  s := freeHomEquiv _ (P.pullbackGeneratorMap f)
  epi := by
    rw [Equiv.symm_apply_apply]
    infer_instance

/-- The sections retain the specified pulled-back generator morphism. -/
@[simp]
theorem Presentation.pullbackGeneratingSections_π :
    (P.pullbackGeneratingSections f).π = P.pullbackGeneratorMap f :=
  Equiv.symm_apply_apply _ _

/-- The relations morphism is obtained by applying pullback to the given relations and
kernel inclusion, then using the canonical free-module comparisons on both sides. -/
noncomputable def Presentation.pullbackRelationMap :
    free (R := R) P.relations.I ⟶ free (R := R) P.generators.I :=
  (pullbackObjFreeIso f P.relations.I).inv ≫
    (SheafOfModules.pullback f).map (P.relations.π ≫ kernel.ι P.generators.π) ≫
      (pullbackObjFreeIso f P.generators.I).hom

/-- The specified pulled-back relations vanish under the specified generator map. -/
@[reassoc (attr := simp)]
theorem Presentation.pullbackRelationMap_comp :
    P.pullbackRelationMap f ≫ (P.pullbackGeneratingSections f).π = 0 := by
  simp [Presentation.pullbackRelationMap, Presentation.pullbackGeneratorMap,
    Category.assoc, ← Functor.map_comp]

/-- The relations lift to the actual kernel of the pulled-back generator map. -/
noncomputable def Presentation.pullbackRelationLift :
    free (R := R) P.relations.I ⟶ kernel (P.pullbackGeneratingSections f).π :=
  kernel.lift _ (P.pullbackRelationMap f) (P.pullbackRelationMap_comp f)

/-- The kernel lift has the prescribed relations map as its composite with the inclusion. -/
@[reassoc (attr := simp)]
theorem Presentation.pullbackRelationLift_ι :
    P.pullbackRelationLift f ≫ kernel.ι (P.pullbackGeneratingSections f).π =
      P.pullbackRelationMap f :=
  kernel.lift_ι _ _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The explicitly transported generators and relations form the actual cokernel cofork.
The local strong sheafification instances here are derived from the given weak ones. -/
noncomputable def Presentation.pullbackCoforkIsColimit :
    IsColimit (CokernelCofork.ofπ (P.pullbackGeneratingSections f).π
      (P.pullbackRelationMap_comp f)) := by
  letI := PullbackExactness.hasSheafify_of_weak J
  letI := PullbackExactness.hasSheafify_of_weak K
  refine IsColimit.equivOfNatIsoOfIso
    (parallelPairIsoMk (pullbackObjFreeIso f P.relations.I)
      (pullbackObjFreeIso f P.generators.I)
      (by simp [Presentation.pullbackRelationMap, Category.assoc]) (by simp)) _ _ ?_
        (isColimitOfPreserves (SheafOfModules.pullback f) P.isColimit)
  exact Cocone.ext (Iso.refl _) (by
    rintro (_ | _)
    <;> simp [Presentation.pullbackGeneratorMap, Presentation.pullbackRelationMap,
      ← Functor.map_comp, Category.assoc])

set_option backward.isDefEq.respectTransparency false in
/-- Right exactness of pullback says that the explicitly specified relation lifts generate
this kernel. This follows from the constructed cokernel cofork and Mathlib's kernel-image
factorization in the target module category. -/
theorem Presentation.pullbackRelationLift_epi :
    Epi (P.pullbackRelationLift f) := by
  letI := PullbackExactness.hasSheafify_of_weak J
  letI := PullbackExactness.hasSheafify_of_weak K
  let r := P.pullbackRelationMap f
  let g := P.pullbackGeneratorMap f
  have h : r ≫ g = 0 := by
    simpa only [r, g, Presentation.pullbackGeneratingSections_π] using
      P.pullbackRelationMap_comp f
  let H : IsColimit (CokernelCofork.ofπ g h) := by
    simpa only [r, g, Presentation.pullbackGeneratingSections_π] using
      P.pullbackCoforkIsColimit f
  have h_epi : Epi (relationsOfIsCokernelFree r g h H).π := inferInstance
  simpa only [relationsOfIsCokernelFree, GeneratingSections.π, Equiv.symm_apply_apply,
    Presentation.pullbackRelationLift, Presentation.pullbackGeneratingSections,
    generatorsOfIsCokernelFree, r, g] using h_epi

/-- Pull a presentation back using its actual generator and relation maps, with the
relation epimorphism proved from the transported cokernel cofork. -/
noncomputable def Presentation.pullbackOfFinal : ((SheafOfModules.pullback f).obj M).Presentation where
  generators := P.pullbackGeneratingSections f
  relations :=
    { I := P.relations.I
      s := freeHomEquiv _ (P.pullbackRelationLift f)
      epi := by
        rw [Equiv.symm_apply_apply]
        exact P.pullbackRelationLift_epi f }

/-- Pullback retains the indexing type of the given generators. -/
@[simp]
theorem Presentation.pullbackOfFinal_generators_I :
    (P.pullbackOfFinal f).generators.I = P.generators.I := rfl

/-- Pullback retains the indexing type of the given relations. -/
@[simp]
theorem Presentation.pullbackOfFinal_relations_I :
    (P.pullbackOfFinal f).relations.I = P.relations.I := rfl

/-- The presentation's generators are computed by the canonical free-module comparison. -/
@[simp]
theorem Presentation.pullbackOfFinal_generators_π :
    (P.pullbackOfFinal f).generators.π = P.pullbackGeneratorMap f :=
  P.pullbackGeneratingSections_π f

/-- The presentation's relations are the explicitly constructed kernel lifts. -/
@[simp]
theorem Presentation.pullbackOfFinal_relations_π :
    (P.pullbackOfFinal f).relations.π = P.pullbackRelationLift f :=
  Equiv.symm_apply_apply _ _

end PresentationPullback

end SheafOfModules

end WeakPresentationPullback
