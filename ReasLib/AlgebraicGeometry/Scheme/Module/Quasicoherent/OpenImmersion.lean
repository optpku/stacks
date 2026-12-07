module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteType.Affine
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteType.Descent
public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Quasi-coherent modules and open immersions
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {A : Type u} [CommRing A]
variable {U X : Scheme.{u}}

/-- Restricting the affine reconstruction morphism for the pushforward of a module along an
open immersion, followed by the restriction-pushforward counit. -/
noncomputable def tildeGlobalSectionsRestrictMap
    (j : U ⟶ Spec (.of A)) [IsOpenImmersion j]
    (ℱ : U.Modules) :
    (tilde ((moduleSpecΓFunctor (R := CommRingCat.of A)).obj ((pushforward j).obj ℱ))).restrict j ⟶
      ℱ :=
  (restrictFunctor j).map
      (fromTildeΓ (R := CommRingCat.of A) (M := (pushforward j).obj ℱ)) ≫
    (restrictAdjunction j).counit.app ℱ

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- For a quasi-compact open immersion into an affine scheme, the restricted affine
reconstruction morphism of a quasi-coherent module is an isomorphism. -/
instance isIso_tildeGlobalSectionsRestrictMap
    (j : U ⟶ Spec (.of A)) [IsOpenImmersion j] [QuasiCompact j]
    (ℱ : U.Modules) [ℱ.IsQuasicoherent] :
    IsIso (tildeGlobalSectionsRestrictMap j ℱ) := by
  letI : ((pushforward j).obj ℱ).IsQuasicoherent :=
    Scheme.QCoh.pushforward.mapsTo j _ inferInstance
  letI : IsIso (fromTildeΓ (R := CommRingCat.of A) (M := (pushforward j).obj ℱ)) :=
    isIso_fromTildeΓ_of_isQuasicoherent ((pushforward j).obj ℱ)
  letI : IsIso ((restrictAdjunction j).counit.app ℱ) :=
    ((asIso (restrictAdjunction j).counit).app ℱ).isIso_hom
  unfold tildeGlobalSectionsRestrictMap
  infer_instance

/-- Every quasi-coherent module on the domain of a quasi-compact open immersion extends to a
quasi-coherent module on its codomain. -/
theorem exists_quasiCoherentExtension
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (G : U.Modules) [G.IsQuasicoherent] :
    ∃ H : X.Modules, H.IsQuasicoherent ∧ Nonempty (H.restrict j ≅ G) := by
  exact ⟨(pushforward j).obj G, inferInstance, ⟨(asIso (restrictAdjunction j).counit).app G⟩⟩

section OpenExtension

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The inverse image of the pushed-forward morphism under the restriction unit.
This is the kernel construction of Stacks, Tag 01PE, expressed as a pullback. -/
def openExtensionPullback (j : U ⟶ X) [IsOpenImmersion j]
    (F : X.Modules) (G : U.Modules) (φ : G ⟶ F.restrict j) : X.Modules :=
  Limits.pullback ((restrictAdjunction j).unit.app F) ((pushforward j).map φ)

/-- The canonical comparison from the restriction of the pullback to its source. -/
def openExtensionPullbackRestrictMap (j : U ⟶ X) [IsOpenImmersion j]
    (F : X.Modules) (G : U.Modules) (φ : G ⟶ F.restrict j) :
    (openExtensionPullback j F G φ).restrict j ⟶ G :=
  (restrictFunctor j).map (Limits.pullback.snd _ _) ≫ (restrictAdjunction j).counit.app G

set_option backward.isDefEq.respectTransparency false in
/-- Applying restriction to its adjunction unit is invertible, by the triangle identity
and the explicitly constructed open-immersion counit. -/
theorem isIso_restrict_unit (j : U ⟶ X) [IsOpenImmersion j] (F : X.Modules) :
    IsIso ((restrictFunctor j).map ((restrictAdjunction j).unit.app F)) := by
  refine ⟨⟨(restrictAdjunction j).counit.app (F.restrict j),
    (restrictAdjunction j).left_triangle_components F, ?_⟩⟩
  apply (cancel_mono ((restrictAdjunction j).counit.app (F.restrict j))).mp
  calc
    _ = (restrictAdjunction j).counit.app (F.restrict j) ≫
        ((restrictFunctor j).map ((restrictAdjunction j).unit.app F) ≫
          (restrictAdjunction j).counit.app (F.restrict j)) := Category.assoc _ _ _
    _ = (restrictAdjunction j).counit.app (F.restrict j) ≫ 𝟙 _ :=
      congrArg (fun f => (restrictAdjunction j).counit.app (F.restrict j) ≫ f)
        ((restrictAdjunction j).left_triangle_components F)
    _ = _ := (Category.comp_id _).trans (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Restriction preserves finite limits: after forgetting to abelian-group
presheaves it is precomposition by the image-open functor. -/
theorem restrictFunctor_preservesFiniteLimits (j : U ⟶ X) [IsOpenImmersion j] :
    Limits.PreservesFiniteLimits (restrictFunctor j) := by
  let W := (Functor.whiskeringLeft U.Opensᵒᵖ X.Opensᵒᵖ AddCommGrpCat.{u}).obj j.opensFunctor.op
  haveI : Limits.PreservesFiniteLimits W :=
    ⟨fun J _ _ => CategoryTheory.whiskeringLeft_preservesLimitsOfShape J j.opensFunctor.op⟩
  let e : restrictFunctor j ⋙ toPresheaf U ≅
      toPresheaf X ⋙ W := Iso.refl _
  letI : Limits.PreservesFiniteLimits (toPresheaf X ⋙ W) :=
    Limits.comp_preservesFiniteLimits _ _
  letI : Limits.PreservesFiniteLimits (restrictFunctor j ⋙ toPresheaf U) :=
    Limits.preservesFiniteLimits_of_natIso e.symm
  exact Limits.preservesFiniteLimits_of_reflects_of_preserves _ (toPresheaf U)

set_option backward.isDefEq.respectTransparency false in
/-- The specified pullback comparison is an isomorphism, without any quasicoherence
or quasi-compactness assumption. -/
theorem isIso_openExtensionPullbackRestrictMap (j : U ⟶ X) [IsOpenImmersion j]
    (F : X.Modules) (G : U.Modules) (φ : G ⟶ F.restrict j) :
    IsIso (openExtensionPullbackRestrictMap j F G φ) := by
  letI := isIso_restrict_unit j F
  letI := restrictFunctor_preservesFiniteLimits j
  have hs := (IsPullback.of_hasPullback
    ((restrictAdjunction j).unit.app F) ((pushforward j).map φ)).map (restrictFunctor j)
  haveI := hs.isIso_snd_of_isIso
  exact inferInstanceAs (IsIso ((restrictFunctor j).map (Limits.pullback.snd _ _) ≫
    (restrictAdjunction j).counit.app G))

set_option backward.isDefEq.respectTransparency false in
/-- The restriction comparison commutes with the original morphism into `F|U`. -/
@[reassoc]
theorem openExtensionPullbackRestrictMap_comp (j : U ⟶ X) [IsOpenImmersion j]
    (F : X.Modules) (G : U.Modules) (φ : G ⟶ F.restrict j) :
    openExtensionPullbackRestrictMap j F G φ ≫ φ =
      (restrictFunctor j).map (Limits.pullback.fst
        ((restrictAdjunction j).unit.app F) ((pushforward j).map φ)) := by
  dsimp only [openExtensionPullbackRestrictMap]
  have hn := (restrictAdjunction j).counit.naturality φ
  dsimp only [Functor.comp_map, Functor.id_map] at hn
  rw [Category.assoc, ← hn]
  change (restrictFunctor j).map (Limits.pullback.snd _ _) ≫
    (restrictFunctor j).map ((pushforward j).map φ) ≫
      (restrictAdjunction j).counit.app (F.restrict j) = _
  rw [← Functor.map_comp_assoc, ← Limits.pullback.condition,
    Functor.map_comp, Category.assoc]
  have ht : (restrictFunctor j).map ((restrictAdjunction j).unit.app F) ≫
      (restrictAdjunction j).counit.app (F.restrict j) = 𝟙 _ :=
    (restrictAdjunction j).left_triangle_components F
  rw [ht, Category.comp_id]

/-- Quasicoherence of the explicit pullback follows from kernels and finite sums. -/
theorem openExtensionPullback_isQuasicoherent
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (F : X.Modules) [F.IsQuasicoherent]
    (G : U.Modules) [G.IsQuasicoherent] (φ : G ⟶ F.restrict j) :
    (openExtensionPullback j F G φ).IsQuasicoherent := by
  let P := Scheme.quasiCoherentModuleProperty X
  exact P.prop_of_isLimit_kernelFork
    (IsPullback.of_hasPullback
      ((restrictAdjunction j).unit.app F) ((pushforward j).map φ)).isLimitKernelFork
    (P.prop_biprod (inferInstance : F.IsQuasicoherent)
      (inferInstance : ((pushforward j).obj G).IsQuasicoherent))
    (inferInstance : ((pushforward j).obj (F.restrict j)).IsQuasicoherent)

set_option backward.isDefEq.respectTransparency false in
/-- A quasi-coherent subobject of the restriction of a quasi-coherent module along a
quasi-compact open immersion extends compatibly to a quasi-coherent subobject. -/
theorem exists_quasiCoherentSubsheafExtension
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (F : X.Modules) [F.IsQuasicoherent]
    (G : Subobject (F.restrict j)) [(G : U.Modules).IsQuasicoherent] :
    ∃ H : Subobject F,
      (H : X.Modules).IsQuasicoherent ∧
        ∃ e : (H : X.Modules).restrict j ≅ (G : U.Modules),
          e.hom ≫ G.arrow = (restrictFunctor j).map H.arrow := by
  let p : openExtensionPullback j F (G : U.Modules) G.arrow ⟶ F :=
    Limits.pullback.fst ((restrictAdjunction j).unit.app F)
    ((pushforward j).map G.arrow)
  haveI : Mono p := by
    dsimp [p]
    infer_instance
  let H : Subobject F := Subobject.mk p
  let e : (H : X.Modules).restrict j ≅ (G : U.Modules) :=
    (restrictFunctor j).mapIso (Subobject.underlyingIso p) ≪≫
      @asIso _ _ _ _ (openExtensionPullbackRestrictMap j F (G : U.Modules) G.arrow)
        (isIso_openExtensionPullbackRestrictMap j F (G : U.Modules) G.arrow)
  refine ⟨H, ?_, e, ?_⟩
  · exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (Subobject.underlyingIso p).symm
      (openExtensionPullback_isQuasicoherent j F (G : U.Modules) G.arrow)
  · change ((restrictFunctor j).map (Subobject.underlyingIso p).hom ≫
      openExtensionPullbackRestrictMap j F (G : U.Modules) G.arrow) ≫ G.arrow = _
    rw [Category.assoc, openExtensionPullbackRestrictMap_comp, ← Functor.map_comp]
    exact congrArg (restrictFunctor j).map (Subobject.underlyingIso_hom_comp_eq_mk p)

/-- A morphism from a quasi-coherent module into the restriction of a quasi-coherent module
along a quasi-compact open immersion extends compatibly from a quasi-coherent module. -/
theorem exists_quasiCoherentMorphismExtension
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (F : X.Modules) [F.IsQuasicoherent]
    (G : U.Modules) [G.IsQuasicoherent] (φ : G ⟶ F.restrict j) :
    ∃ H : X.Modules,
      H.IsQuasicoherent ∧
        ∃ ψ : H ⟶ F, ∃ e : H.restrict j ≅ G,
          e.hom ≫ φ = (restrictFunctor j).map ψ := by
  exact ⟨openExtensionPullback j F G φ, openExtensionPullback_isQuasicoherent j F G φ,
    Limits.pullback.fst _ _,
    @asIso _ _ _ _ (openExtensionPullbackRestrictMap j F G φ)
      (isIso_openExtensionPullbackRestrictMap j F G φ),
    openExtensionPullbackRestrictMap_comp j F G φ⟩

end OpenExtension

/-- The specified associated-sheaf map induced by the inclusion of a source submodule. -/
noncomputable def principalExtensionInclusion {R : CommRingCat.{u}} (M : ModuleCat R)
    (P : Submodule R M) : tilde (ModuleCat.of R P) ⟶ tilde M :=
  tilde.map (ModuleCat.ofHom P.subtype)

/-- The explicit associated-sheaf inclusion is mono: localization preserves the
injectivity of the source submodule inclusion at every point. -/
theorem principalExtensionInclusion_mono {R : CommRingCat.{u}} (M : ModuleCat R)
    (P : Submodule R M) : Mono (principalExtensionInclusion M P) := by
  constructor
  intro Z g h w
  ext U x
  apply Subtype.ext
  funext p
  apply IsLocalizedModule.map_injective p.1.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl P)
    (LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl M) P.subtype P.subtype_injective
  exact congrArg (fun q => ((q.app U x).val p)) w

/-- Compatible finite submodules on finitely many principal opens give an explicit
finite-type quasi-coherent subsheaf of the ambient associated sheaf. The local
identifications commute with the original inclusions, including on overlaps.

The input here is algebraic principal-open data; converting a subobject over an
arbitrary quasi-compact open immersion into this data is a separate interface. -/
theorem exists_finiteTypeTildeSubmodule_of_compatible
    {R : CommRingCat.{u}} (M : ModuleCat R) {ι : Type*} [Finite ι] (r : ι → R)
    (L : ∀ i, Submodule (Localization.Away (r i)) (LocalizedModule.Away (r i) M))
    (h : Affine.FiniteSubmoduleExtension.Compatible r L) (hfg : ∀ i, (L i).FG) :
    ∃ P : Submodule R M, P.FG ∧
      (tilde (ModuleCat.of R P)).IsQuasicoherent ∧
      (tilde (ModuleCat.of R P)).IsFiniteType ∧ Mono (principalExtensionInclusion M P) ∧
      (∀ i, ∃ e : P.localized (.powers (r i)) ≃ₗ[Localization.Away (r i)] L i,
        (L i).subtype.comp e.toLinearMap = (P.localized (.powers (r i))).subtype) ∧
      ∀ i j, P.localized (.powers (r i * r j)) =
        (Affine.FiniteSubmoduleExtension.contraction (r i) (L i)).localized
          (.powers (r i * r j)) := by
  obtain ⟨P, hP, _, hlocal, hoverlap⟩ :=
    Affine.FiniteSubmoduleExtension.exists_fg_submodule_with_overlap r L h hfg
  letI : Module.Finite R P := Module.Finite.iff_fg.mpr hP
  exact ⟨P, hP, inferInstance, tilde_isFiniteType_of_module_finite _,
    principalExtensionInclusion_mono M P, hlocal, hoverlap⟩

/-- The image of the given subobject on an actual affine chart of the open
subscheme. Both the ambient module and the map are fixed by restriction and
`moduleSpecΓFunctor`; no extension theorem enters this definition. -/
noncomputable def affineSubobjectSectionImage
    (j : U ⟶ X) [IsOpenImmersion j] (F : X.Modules)
    (G : Subobject (F.restrict j)) (V : U.affineOpens) :
    Submodule Γ(U, V)
      ((moduleSpecΓFunctor (R := Γ(U, V))).obj
        ((restrictFunctor V.2.fromSpec).obj (F.restrict j))) :=
  ((moduleSpecΓFunctor (R := Γ(U, V))).map
    ((restrictFunctor V.2.fromSpec).map G.arrow)).hom.range

/-- The chart image extracted from the specified finite-type quasicoherent
subobject is finitely generated, without a finiteness assumption on `F`. -/
theorem affineSubobjectSectionImage_fg
    (j : U ⟶ X) [IsOpenImmersion j] (F : X.Modules)
    (G : Subobject (F.restrict j))
    [(G : U.Modules).IsQuasicoherent] [(G : U.Modules).IsFiniteType]
    (V : U.affineOpens) : (affineSubobjectSectionImage j F G V).FG := by
  letI : Module.Finite Γ(U, V)
      ((moduleSpecΓFunctor (R := Γ(U, V))).obj
        ((restrictFunctor V.2.fromSpec).obj (G : U.Modules))) :=
    (Module.Finite.equiv_iff (affineOpenSectionsIso (G : U.Modules) V).toLinearEquiv).mpr
      (affineOpen_sections_finite_of_isFiniteType (G : U.Modules) V)
  exact Submodule.fg_range _

/-- The chart image is the image of the original inclusion, transported by
its canonical ambient section comparison. -/
theorem mem_affineSubobjectSectionImage
    (j : U ⟶ X) [IsOpenImmersion j] (F : X.Modules)
    (G : Subobject (F.restrict j)) (V : U.affineOpens)
    (x : (moduleSpecΓFunctor (R := Γ(U, V))).obj
      ((restrictFunctor V.2.fromSpec).obj (F.restrict j))) :
    x ∈ affineSubobjectSectionImage j F G V ↔
      (affineOpenSectionsIso (F.restrict j) V).hom x ∈ sectionImage G.arrow V.1 :=
  (affineOpenSectionsIso_mem_sectionImage G.arrow V x).symm


/-- A restriction isomorphism is an isomorphism on every smaller open. -/
theorem isIso_app_of_restrict {E H : X.Modules} (φ : E ⟶ H)
    (W T : X.Opens) (hT : T ≤ W)
    [IsIso ((restrictFunctor W.ι).map φ)] : IsIso (φ.app T) := by
  have he : W.ι ''ᵁ (W.ι ⁻¹ᵁ T) = T := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hT]
  rw [← he]
  exact inferInstanceAs (IsIso (((restrictFunctor W.ι).map φ).app (W.ι ⁻¹ᵁ T)))

/-- A restriction isomorphism remains invertible on an open immersion whose image
is contained in that open. -/
theorem isIso_restrict_of_range_le {E H : X.Modules} (φ : E ⟶ H)
    (W : X.Opens) [IsIso ((restrictFunctor W.ι).map φ)]
    (f : U ⟶ X) [IsOpenImmersion f] (hf : f.opensRange ≤ W) :
    IsIso ((restrictFunctor f).map φ) := by
  apply Hom.isIso_iff_isIso_app.mpr
  intro T
  exact isIso_app_of_restrict φ W (f ''ᵁ T)
    ((f.image_mono le_top).trans ((f.image_top_eq_opensRange).le.trans hf))

/-- Pushforward from an open only depends, after restriction, on the intersection.
This proves the needed open base-change property directly on actual sections. -/
theorem isIso_restrict_pushforward_of_overlap (W V : X.Opens)
    {E H : V.toScheme.Modules} (φ : E ⟶ H)
    [IsIso ((restrictFunctor (V.ι ⁻¹ᵁ W).ι).map φ)] :
    IsIso ((restrictFunctor W.ι).map ((pushforward V.ι).map φ)) := by
  apply Hom.isIso_iff_isIso_app.mpr
  intro T
  change IsIso (φ.app (V.ι ⁻¹ᵁ (W.ι ''ᵁ T)))
  exact isIso_app_of_restrict φ (V.ι ⁻¹ᵁ W) _
    (V.ι.preimage_mono ((W.ι.image_mono le_top).trans_eq
      (W.ι.image_top_eq_opensRange.trans (Scheme.Opens.opensRange_ι W))))

/-- Pulling back a subobject extension across another open does not change the
ambient module there when the prescribed subobject is the whole overlap. -/
theorem isIso_restrict_openExtension_fst (W V : X.Opens) (F : X.Modules)
    (E : V.toScheme.Modules) (φ : E ⟶ F.restrict V.ι)
    [IsIso ((restrictFunctor (V.ι ⁻¹ᵁ W).ι).map φ)] :
    IsIso ((restrictFunctor W.ι).map
      (Limits.pullback.fst ((restrictAdjunction V.ι).unit.app F)
        ((pushforward V.ι).map φ))) := by
  letI := restrictFunctor_preservesFiniteLimits W.ι
  have hs := (IsPullback.of_hasPullback
    ((restrictAdjunction V.ι).unit.app F) ((pushforward V.ι).map φ)).map (restrictFunctor W.ι)
  exact hs.isIso_fst_of_isIso (isIso_restrict_pushforward_of_overlap W V φ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite type of a quasicoherent module is detected by an open cover. -/
theorem isFiniteType_open_cover {ι : Type*} {Y : ι → Scheme.{u}}
    (f : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcover : (⨆ i, (f i).opensRange) = ⊤) (E : X.Modules) [E.IsQuasicoherent]
    (h : ∀ i, (E.restrict (f i)).IsFiniteType) : E.IsFiniteType := by
  refine IsFiniteType.of_fpqcCovering E (fun i => Over.mk (f i)) ?_ ?_
  · apply (Scheme.fpqcCovering_iff_mem_precoverage _).mpr
    change Presieve.ofArrows Y f ∈ Scheme.fpqcPrecoverage X
    apply Scheme.zariskiPrecoverage_le_fpqcPrecoverage
    apply (Scheme.ofArrows_mem_precoverage_iff _).mpr
    refine ⟨?_, fun i => inferInstanceAs (IsOpenImmersion (f i))⟩
    intro x
    have hx : x ∈ (⨆ i, (f i).opensRange) := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨i, hi⟩
  · intro i
    change ((pullback (f i)).obj E).IsFiniteType
    letI : (E.restrict (f i)).IsFiniteType := h i
    exact SheafOfModules.isFiniteType_of_iso ((restrictFunctorIsoPullback (f i)).app E)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite type on two opens gives finite type on their union. -/
theorem isFiniteType_restrict_union (E : X.Modules) [E.IsQuasicoherent] (W V : X.Opens)
    [(E.restrict W.ι).IsFiniteType] [(E.restrict V.ι).IsFiniteType] :
    (E.restrict (W ⊔ V).ι).IsFiniteType := by
  let Y : Bool → Scheme.{u} := fun b => if b then W.toScheme else V.toScheme
  let f : ∀ b, Y b ⟶ (W ⊔ V).toScheme
    | false => X.homOfLE le_sup_right
    | true => X.homOfLE le_sup_left
  haveI (b : Bool) : IsOpenImmersion (f b) := by cases b <;> dsimp [f] <;> infer_instance
  refine isFiniteType_open_cover f ?_ (E.restrict (W ⊔ V).ι) ?_
  · simp only [iSup_bool_eq, f, Scheme.opensRange_homOfLE]
    rw [← Scheme.Hom.preimage_sup]
    simpa only [Scheme.Opens.opensRange_ι] using (W ⊔ V).ι.preimage_opensRange
  · intro b
    cases b
    · let c : ((E.restrict (W ⊔ V).ι).restrict (X.homOfLE le_sup_right)) ≅ E.restrict V.ι :=
        ((restrictFunctorComp (X.homOfLE le_sup_right) (W ⊔ V).ι).app E).symm ≪≫
          (restrictFunctorCongr (X.homOfLE_ι le_sup_right)).app E
      exact SheafOfModules.isFiniteType_of_iso c.symm
    · let c : ((E.restrict (W ⊔ V).ι).restrict (X.homOfLE le_sup_left)) ≅ E.restrict W.ι :=
        ((restrictFunctorComp (X.homOfLE le_sup_left) (W ⊔ V).ι).app E).symm ≪≫
          (restrictFunctorCongr (X.homOfLE_ι le_sup_left)).app E
      exact SheafOfModules.isFiniteType_of_iso c.symm

/-- Morphisms from a quasicoherent module on an affine scheme are determined by
their actual global section maps. -/
theorem hom_eq_zero_of_moduleSpecΓ_map {R : CommRingCat.{u}}
    {E H : (Spec R).Modules} [E.IsQuasicoherent] (φ : E ⟶ H)
    (h : (moduleSpecΓFunctor (R := R)).map φ = 0) : φ = 0 := by
  apply (cancel_epi E.fromTildeΓ).mp
  have hn := (fromTildeΓNatTrans (R := R)).naturality φ
  change tilde.map ((moduleSpecΓFunctor (R := R)).map φ) ≫ H.fromTildeΓ =
    E.fromTildeΓ ≫ φ at hn
  rw [← hn, h]
  simp
  rfl

/-- Images of all opens of an open cover form a basis. -/
theorem isBasis_image_open_cover {ι : Type*} {Y : ι → Scheme.{u}}
    (f : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcover : (⨆ i, (f i).opensRange) = ⊤) :
    TopologicalSpace.Opens.IsBasis
      (Set.range (fun a : Σ i, (Y i).Opens => f a.1 ''ᵁ a.2)) := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro V x hx
  have ht : x ∈ (⨆ i, (f i).opensRange) := by rw [hcover]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp ht
  change x ∈ Set.range (f i) at hi
  obtain ⟨y, hy⟩ := hi
  refine ⟨f i ''ᵁ (f i ⁻¹ᵁ V), ⟨⟨i, f i ⁻¹ᵁ V⟩, rfl⟩, ?_, (f i).image_preimage_le V⟩
  exact ⟨y, by simpa [hy] using hx, hy⟩

/-- Restriction to an open cover detects equality of module-sheaf morphisms. -/
theorem hom_ext_open_cover {ι : Type*} {Y : ι → Scheme.{u}}
    (f : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcover : (⨆ i, (f i).opensRange) = ⊤)
    {E H : X.Modules} (φ ψ : E ⟶ H)
    (h : ∀ i, (restrictFunctor (f i)).map φ = (restrictFunctor (f i)).map ψ) : φ = ψ := by
  apply (toPresheaf X).map_injective
  apply TopCat.Sheaf.hom_ext E.presheaf ⟨H.presheaf, H.isSheaf⟩
    (isBasis_image_open_cover f hcover)
  intro a
  exact congrArg (fun q => q.app a.2) (h a.1)

namespace PrincipalSubobjectCoordinates

set_option backward.isDefEq.respectTransparency false

variable {R : CommRingCat.{u}} (j : U ⟶ Spec R) [IsOpenImmersion j]
  (F : (Spec R).Modules) (G : Subobject (F.restrict j))

/-- Ambient global sections whose actual restriction belongs to the given
subobject. This is an inverse image of the section image, not an extension
chosen using an existence theorem. Pushforward is used only to express the
restriction map and its section image in the same category of `R`-modules. -/
noncomputable def source : Submodule R ((moduleSpecΓFunctor (R := R)).obj F) :=
  (((moduleSpecΓFunctor (R := R)).map ((pushforward j).map G.arrow)).hom.range).comap
    (((moduleSpecΓFunctor (R := R)).map ((restrictAdjunction j).unit.app F)).hom)

/-- The local submodules all live in localizations of the same ambient
section module, with their actual inclusions. -/
noncomputable def localSubmodule (r : R) :
    Submodule (Localization.Away r)
      (LocalizedModule.Away r ((moduleSpecΓFunctor (R := R)).obj F)) :=
  (source j F G).localized (.powers r)

/-- The canonical coordinate map to actual sections on `D(r)`: first use
localization's universal comparison with sections of the associated sheaf,
then apply the affine reconstruction counit. The localization equivalence
here is mathlib's proved universal property, with both maps specified. -/
noncomputable def ambientMap (r : R) :
    LocalizedModule.Away r ((moduleSpecΓFunctor (R := R)).obj F) →ₗ[R]
      ((modulesSpecToSheaf.obj F).obj.obj (Opposite.op (PrimeSpectrum.basicOpen r))) :=
  (((modulesSpecToSheaf.map F.fromTildeΓ).hom.app
    (Opposite.op (PrimeSpectrum.basicOpen r))).hom).comp
      (IsLocalizedModule.linearEquiv (.powers r)
        (LocalizedModule.mkLinearMap (.powers r) ((moduleSpecΓFunctor (R := R)).obj F))
        (tilde.toOpen ((moduleSpecΓFunctor (R := R)).obj F)
          (PrimeSpectrum.basicOpen r)).hom).toLinearMap

/-- The coordinate map sends a numerator to the restriction of that same
ambient global section. This fixes its normalization. -/
theorem ambientMap_numerator (r : R) (m : (moduleSpecΓFunctor (R := R)).obj F) :
    ambientMap F r (LocalizedModule.mkLinearMap (.powers r) _ m) =
      ((modulesSpecToSheaf.obj F).obj.map
        (Opposite.op (homOfLE (show PrimeSpectrum.basicOpen r ≤ ⊤ from le_top)))).hom m := by
  dsimp only [ambientMap, LinearMap.comp_apply]
  erw [IsLocalizedModule.linearEquiv_apply]
  exact ConcreteCategory.congr_hom (toOpen_fromTildeΓ_app F (PrimeSpectrum.basicOpen r)) m

/-- Quasicoherence makes the specified coordinate map bijective. The only
inverse comparison used in its construction is localization's proved one. -/
theorem ambientMap_bijective [F.IsQuasicoherent] (r : R) :
    Function.Bijective (ambientMap F r) := by
  exact (ConcreteCategory.bijective_of_isIso
    ((modulesSpecToSheaf.map F.fromTildeΓ).hom.app
      (Opposite.op (PrimeSpectrum.basicOpen r)))).comp
        (IsLocalizedModule.linearEquiv (.powers r)
          (LocalizedModule.mkLinearMap (.powers r) ((moduleSpecΓFunctor (R := R)).obj F))
          (tilde.toOpen ((moduleSpecΓFunctor (R := R)).obj F)
            (PrimeSpectrum.basicOpen r)).hom).bijective

/-- The actual affine chart above a principal open contained in the open image. -/
def chart (r : R) (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange) : U.affineOpens :=
  ⟨j ⁻¹ᵁ PrimeSpectrum.basicOpen r, (IsAffineOpen.Spec_basicOpen r).preimage_of_isOpenImmersion j hr⟩

/-- The canonical coordinate comparison into the existing affine-chart
coordinates. Both arrows are fixed: restriction followed by the inverse of
`affineOpenSectionsIso`. No chart isomorphism is supplied by the caller. -/
noncomputable def chartMap (r : R) (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange)
    (z : LocalizedModule.Away r ((moduleSpecΓFunctor (R := R)).obj F)) :
    ((moduleSpecΓFunctor (R := Γ(U, chart j r hr))).obj
      ((restrictFunctor (chart j r hr).2.fromSpec).obj (F.restrict j))) :=
  (affineOpenSectionsIso (F.restrict j) (chart j r hr)).inv
    (((restrictAdjunction j).unit.app F).app (PrimeSpectrum.basicOpen r)
      (ambientMap F r z))

/-- The scalar comparison is localization's canonical comparison on `D(r)`,
followed by the actual open-immersion restriction of functions. -/
noncomputable def chartRingEquiv (r : R)
    (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange) :
    Localization.Away r ≃+* Γ(U, chart j r hr) :=
  (IsLocalization.algEquiv (.powers r) (Localization.Away r)
    Γ(Spec R, PrimeSpectrum.basicOpen r)).toRingEquiv.trans
      (@asIso _ _ _ _ (j.app (PrimeSpectrum.basicOpen r))
        (j.isIso_app _ hr)).commRingCatIsoToRingEquiv

instance chartRingEquiv_invPair (r : R)
    (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange) :
    RingHomInvPair (chartRingEquiv j r hr).toRingHom
      (chartRingEquiv j r hr).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (chartRingEquiv j r hr)

instance chartRingEquiv_invPair_symm (r : R)
    (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange) :
    RingHomInvPair (chartRingEquiv j r hr).symm.toRingHom
      (chartRingEquiv j r hr).toRingHom :=
  RingHomInvPair.symm _ _

instance chartRingEquiv_surjective (r : R)
    (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange) :
    RingHomSurjective (chartRingEquiv j r hr).toRingHom :=
  ⟨(chartRingEquiv j r hr).surjective⟩

/-- Normalization of the scalar comparison on numerators. -/
@[simp] theorem chartRingEquiv_algebraMap (r : R)
    (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange) (a : R) :
    chartRingEquiv j r hr (algebraMap R (Localization.Away r) a) =
      j.app (PrimeSpectrum.basicOpen r)
        (algebraMap R Γ(Spec R, PrimeSpectrum.basicOpen r) a) := by
  change j.app (PrimeSpectrum.basicOpen r)
    ((IsLocalization.algEquiv (.powers r) (Localization.Away r)
      Γ(Spec R, PrimeSpectrum.basicOpen r)) (algebraMap R _ a)) = _
  rw [AlgEquiv.commutes]

/-- The proved affine reconstruction and localization comparisons, with their
specified inverses. Its forward map is `ambientMap`. -/
noncomputable def ambientLinearEquiv [F.IsQuasicoherent] (r : R) :
    LocalizedModule.Away r ((moduleSpecΓFunctor (R := R)).obj F) ≃ₗ[R]
      ((modulesSpecToSheaf.obj F).obj.obj (Opposite.op (PrimeSpectrum.basicOpen r))) :=
  (IsLocalizedModule.linearEquiv (.powers r)
    (LocalizedModule.mkLinearMap (.powers r) ((moduleSpecΓFunctor (R := R)).obj F))
    (tilde.toOpen ((moduleSpecΓFunctor (R := R)).obj F)
      (PrimeSpectrum.basicOpen r)).hom).trans
    (asIso ((modulesSpecToSheaf.map F.fromTildeΓ).hom.app
      (Opposite.op (PrimeSpectrum.basicOpen r)))).toLinearEquiv

/-- Restriction to the inverse image of a principal open in the image of `j`.
The inverse is the sheaf map of the equality of image opens, followed by the
restriction section comparison; no bijectivity choice is involved. -/
noncomputable def chartRestrictionIso (r : R)
    (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange) :
    Γ(F, PrimeSpectrum.basicOpen r) ≅ Γ(F.restrict j, (chart j r hr).1) :=
  F.presheaf.mapIso (eqToIso (by
    change j ''ᵁ j ⁻¹ᵁ PrimeSpectrum.basicOpen r = PrimeSpectrum.basicOpen r
    rw [j.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hr])).op ≪≫
      (F.restrictAppIso j (chart j r hr).1).symm

@[simp] theorem chartRestrictionIso_hom (r : R)
    (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange) :
    (chartRestrictionIso j F r hr).hom =
      ((restrictAdjunction j).unit.app F).app (PrimeSpectrum.basicOpen r) := by
  rfl

/-- The explicit additive coordinate comparison. Its inverse uses, in order,
`affineOpenSectionsIso.hom`, inverse open restriction, and inverse affine
reconstruction and localization. -/
noncomputable def chartAddEquiv [F.IsQuasicoherent] (r : R)
    (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange) :
    LocalizedModule.Away r ((moduleSpecΓFunctor (R := R)).obj F) ≃+
      ((moduleSpecΓFunctor (R := Γ(U, chart j r hr))).obj
        ((restrictFunctor (chart j r hr).2.fromSpec).obj (F.restrict j))) :=
  (ambientLinearEquiv F r).toAddEquiv.trans
    ((chartRestrictionIso j F r hr).addCommGroupIsoToAddEquiv.trans
      (affineOpenSectionsIso (F.restrict j) (chart j r hr)).toLinearEquiv.symm.toAddEquiv)

@[simp] theorem chartAddEquiv_apply [F.IsQuasicoherent] (r : R)
    (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange)
    (z : LocalizedModule.Away r ((moduleSpecΓFunctor (R := R)).obj F)) :
    chartAddEquiv j F r hr z = chartMap j F r hr z := rfl

/-- The affine coordinate map respects the localized scalar action. -/
theorem ambientMap_smul (r : R) (a : Localization.Away r)
    (z : LocalizedModule.Away r ((moduleSpecΓFunctor (R := R)).obj F)) :
    ambientMap F r (a • z) =
      (IsLocalization.algEquiv (.powers r) (Localization.Away r)
        Γ(Spec R, PrimeSpectrum.basicOpen r)) a •
          (show Γ(F, PrimeSpectrum.basicOpen r) from ambientMap F r z) := by
  let e := IsLocalization.algEquiv (.powers r) (Localization.Away r)
    Γ(Spec R, PrimeSpectrum.basicOpen r)
  letI := Module.compHom Γ(F, PrimeSpectrum.basicOpen r) e.toRingHom
  haveI : IsScalarTower R (Localization.Away r) Γ(F, PrimeSpectrum.basicOpen r) :=
    .of_algebraMap_smul fun b x => by
      change e (algebraMap R (Localization.Away r) b) • x = b • x
      rw [e.commutes, algebraMap_smul]
  let f : LocalizedModule.Away r ((moduleSpecΓFunctor (R := R)).obj F) →ₗ[R]
      Γ(F, PrimeSpectrum.basicOpen r) := ambientMap F r
  exact f.map_smul_of_tower a z

/-- Actual open restriction is semilinear for actual restriction of functions. -/
theorem chartRestrictionIso_smul (r : R)
    (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange)
    (a : Γ(Spec R, PrimeSpectrum.basicOpen r)) (x : Γ(F, PrimeSpectrum.basicOpen r)) :
    (chartRestrictionIso j F r hr).hom (a • x) =
      (show Γ(U, chart j r hr) from j.app (PrimeSpectrum.basicOpen r) a) •
        (chartRestrictionIso j F r hr).hom x := by
  rw [chartRestrictionIso_hom]
  change F.presheaf.map (homOfLE (j.image_preimage_le _)).op (a • x) =
    (j.appIso (j ⁻¹ᵁ PrimeSpectrum.basicOpen r)).inv
      (j.app (PrimeSpectrum.basicOpen r) a) •
        F.presheaf.map (homOfLE (j.image_preimage_le _)).op x
  rw [Scheme.Modules.map_smul]
  exact congrArg (fun b => b • F.presheaf.map (homOfLE (j.image_preimage_le _)).op x)
    (ConcreteCategory.congr_hom (j.app_appIso_inv (PrimeSpectrum.basicOpen r)) a).symm

/-- Compatibility with the canonical comparison of scalars. -/
theorem chartMap_smul [F.IsQuasicoherent] (r : R)
    (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange) (a : Localization.Away r)
    (z : LocalizedModule.Away r ((moduleSpecΓFunctor (R := R)).obj F)) :
    chartMap j F r hr (a • z) =
      chartRingEquiv j r hr a • chartMap j F r hr z := by
  change (affineOpenSectionsIso (F.restrict j) (chart j r hr)).inv
    ((chartRestrictionIso j F r hr).hom (ambientMap F r (a • z))) = _
  rw [ambientMap_smul, chartRestrictionIso_smul]
  exact (affineOpenSectionsIso (F.restrict j) (chart j r hr)).inv.hom.map_smul _ _

/-- The semilinear chart coordinates, over the specified canonical ring
comparison. The forward function is exactly `chartMap`; the inverse is the
explicit composite in `chartAddEquiv`, independent of `chartMap_smul`. -/
noncomputable def chartLinearEquiv [F.IsQuasicoherent] (r : R)
    (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange) :
    LocalizedModule.Away r ((moduleSpecΓFunctor (R := R)).obj F) ≃ₛₗ[(chartRingEquiv j r hr).toRingHom]
      ((moduleSpecΓFunctor (R := Γ(U, chart j r hr))).obj
        ((restrictFunctor (chart j r hr).2.fromSpec).obj (F.restrict j))) :=
  { chartAddEquiv j F r hr with
    map_smul' := chartMap_smul j F r hr }

@[simp] theorem chartLinearEquiv_apply [F.IsQuasicoherent] (r : R)
    (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange)
    (z : LocalizedModule.Away r ((moduleSpecΓFunctor (R := R)).obj F)) :
    chartLinearEquiv j F r hr z = chartMap j F r hr z := rfl

/-- Numerators retain their original ambient section and inclusion. -/
theorem chartLinearEquiv_numerator [F.IsQuasicoherent] (r : R)
    (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange)
    (m : (moduleSpecΓFunctor (R := R)).obj F) :
    chartLinearEquiv j F r hr (LocalizedModule.mkLinearMap (.powers r) _ m) =
      (affineOpenSectionsIso (F.restrict j) (chart j r hr)).inv
        (((restrictAdjunction j).unit.app F).app (PrimeSpectrum.basicOpen r)
          (((modulesSpecToSheaf.obj F).obj.map (PrimeSpectrum.basicOpen r).leTop.op).hom m)) := by
  rw [chartLinearEquiv_apply]
  dsimp only [chartMap]
  rw [ambientMap_numerator F r m]
  rfl

@[simp] theorem chartLinearEquiv_symm_apply [F.IsQuasicoherent] (r : R)
    (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange) (x) :
    (chartLinearEquiv j F r hr).symm x =
      (ambientLinearEquiv F r).symm
        ((chartRestrictionIso j F r hr).inv
          ((affineOpenSectionsIso (F.restrict j) (chart j r hr)).hom x)) := rfl

set_option maxRecDepth 2048 in
@[simp] theorem chartLinearEquiv_left_inv [F.IsQuasicoherent] (r : R)
    (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange)
    (z : LocalizedModule.Away r ((moduleSpecΓFunctor (R := R)).obj F)) :
    (chartLinearEquiv j F r hr).symm (chartMap j F r hr z) = z :=
  (chartLinearEquiv j F r hr).symm_apply_apply z

@[simp] theorem chartLinearEquiv_right_inv [F.IsQuasicoherent] (r : R)
    (hr : PrimeSpectrum.basicOpen r ≤ j.opensRange) (x) :
    chartMap j F r hr ((chartLinearEquiv j F r hr).symm x) = x :=
  (chartLinearEquiv j F r hr).apply_symm_apply x

/-- Automatic overlap compatibility follows from the common source submodule;
it takes neither a compatibility certificate nor a restriction isomorphism. -/
theorem compatible {ι : Type*} (r : ι → R) :
    Affine.FiniteSubmoduleExtension.Compatible r (fun i => localSubmodule j F G (r i)) :=
  Affine.FiniteSubmoduleExtension.compatible_localizations (source j F G) r

/-- A quasi-compact open immersion into an affine scheme has a finite principal
cover of its actual image. The finite set may be empty. -/
theorem exists_finite_principal_cover [QuasiCompact j] :
    ∃ s : Finset R, j.opensRange = ⨆ r : s, PrimeSpectrum.basicOpen (r : R) := by
  classical
  letI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace j
  have hc : IsCompact (j.opensRange : Set (Spec R)) := by
    simpa [Scheme.Hom.opensRange, Set.image_univ] using isCompact_range j.continuous
  obtain ⟨s, hs, he⟩ :=
    (PrimeSpectrum.isBasis_basic_opens.isCompact_open_iff_eq_finite_iUnion
      PrimeSpectrum.basicOpen (fun r => PrimeSpectrum.isCompact_basicOpen r)
      (j.opensRange : Set (Spec R))).mp ⟨hc, j.opensRange.isOpen⟩
  refine ⟨hs.toFinset, ?_⟩
  apply SetLike.coe_injective
  simpa only [TopologicalSpace.Opens.coe_iSup, Set.iUnion_subtype,
    Set.Finite.mem_toFinset] using he

/-- A finite principal cover makes the specified open immersion quasi-compact,
including when the indexing type is empty. -/
theorem quasiCompact_of_cover {ι : Type*} [Finite ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i)) : QuasiCompact j := by
  have hc : IsCompact (j.opensRange : Set (Spec R)) := by
    rw [hcover, TopologicalSpace.Opens.coe_iSup]
    exact isCompact_iUnion fun i => (IsAffineOpen.Spec_basicOpen (r i)).isCompact
  have hu : IsCompact (Set.univ : Set U) := by
    apply j.isOpenEmbedding.isCompact_iff.mpr
    simpa [Scheme.Hom.opensRange, Set.image_univ] using hc
  letI : CompactSpace U := isCompact_univ_iff.mp hu
  infer_instance

/-- The actual restriction of global sections is a localization for a
quasicoherent module on an affine scheme. -/
theorem restriction_isLocalized (E : (Spec R).Modules) [E.IsQuasicoherent] (r : R) :
    IsLocalizedModule (.powers r)
      (((modulesSpecToSheaf.obj E).obj.map
        (PrimeSpectrum.basicOpen r).leTop.op).hom) :=
  (isIso_fromTildeΓ_iff_isLocalizing E).mp inferInstance r

/-- Naturality of actual restriction, expressed as an equality of linear maps. -/
theorem restriction_naturality {E H : (Spec R).Modules} (φ : E ⟶ H)
    (V : (Spec R).Opens) :
    (((modulesSpecToSheaf.obj H).obj.map V.leTop.op).hom).comp
        ((moduleSpecΓFunctor (R := R)).map φ).hom =
      (((modulesSpecToSheaf.map φ).hom.app (Opposite.op V)).hom).comp
          (((modulesSpecToSheaf.obj E).obj.map V.leTop.op).hom) := by
  exact congrArg
    (fun f : (modulesSpecToSheaf.obj E).obj.obj (Opposite.op ⊤) ⟶
        (modulesSpecToSheaf.obj H).obj.obj (Opposite.op V) => f.hom)
    ((modulesSpecToSheaf.map φ).hom.naturality V.leTop.op).symm

set_option maxHeartbeats 800000 in
/-- In the actual ambient sections on a member of a finite principal cover,
the localized source image equals the inverse image of the actual `G` section
image under restriction. This is equality of embedded submodules, not an
abstract isomorphism. The cover may be empty. -/
theorem local_image_eq [F.IsQuasicoherent]
    [(G : U.Modules).IsQuasicoherent]
    {ι : Type*} [Finite ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i)) (i : ι) :
    ((localSubmodule j F G (r i)).restrictScalars R).map (ambientMap F (r i)) =
      ((((modulesSpecToSheaf.map ((pushforward j).map G.arrow)).hom.app
        (Opposite.op (PrimeSpectrum.basicOpen (r i)))).hom.range).comap
          (((modulesSpecToSheaf.map ((restrictAdjunction j).unit.app F)).hom.app
            (Opposite.op (PrimeSpectrum.basicOpen (r i)))).hom)) := by
  letI : QuasiCompact j := quasiCompact_of_cover j r hcover
  letI : ((pushforward j).obj (G : U.Modules)).IsQuasicoherent :=
    Scheme.QCoh.pushforward.mapsTo j _ inferInstance
  let ρ (E : (Spec R).Modules) :=
    ((modulesSpecToSheaf.obj E).obj.map (PrimeSpectrum.basicOpen (r i)).leTop.op).hom
  let a := ((moduleSpecΓFunctor (R := R)).map ((restrictAdjunction j).unit.app F)).hom
  let b := ((moduleSpecΓFunctor (R := R)).map ((pushforward j).map G.arrow)).hom
  let a' := ((modulesSpecToSheaf.map ((restrictAdjunction j).unit.app F)).hom.app
    (Opposite.op (PrimeSpectrum.basicOpen (r i)))).hom
  let b' := ((modulesSpecToSheaf.map ((pushforward j).map G.arrow)).hom.app
    (Opposite.op (PrimeSpectrum.basicOpen (r i)))).hom
  letI : IsLocalizedModule (.powers (r i)) (ρ F) := restriction_isLocalized F (r i)
  letI : IsLocalizedModule (.powers (r i)) (ρ ((pushforward j).obj (F.restrict j))) :=
    restriction_isLocalized _ (r i)
  letI : IsLocalizedModule (.powers (r i)) (ρ ((pushforward j).obj (G : U.Modules))) :=
    restriction_isLocalized _ (r i)
  have ha : IsLocalizedModule.map (.powers (r i)) (ρ F)
      (ρ ((pushforward j).obj (F.restrict j))) a = a' := by
    apply IsLocalizedModule.ext (.powers (r i)) (ρ F)
      (IsLocalizedModule.map_units (ρ ((pushforward j).obj (F.restrict j))))
    rw [IsLocalizedModule.map_comp]
    exact restriction_naturality ((restrictAdjunction j).unit.app F)
      (PrimeSpectrum.basicOpen (r i))
  have hb : IsLocalizedModule.map (.powers (r i))
      (ρ ((pushforward j).obj (G : U.Modules)))
      (ρ ((pushforward j).obj (F.restrict j))) b = b' := by
    apply IsLocalizedModule.ext (.powers (r i))
      (ρ ((pushforward j).obj (G : U.Modules)))
      (IsLocalizedModule.map_units (ρ ((pushforward j).obj (F.restrict j))))
    rw [IsLocalizedModule.map_comp]
    exact restriction_naturality ((pushforward j).map G.arrow)
      (PrimeSpectrum.basicOpen (r i))
  have he : IsLocalizedModule.map (.powers (r i))
      (LocalizedModule.mkLinearMap (.powers (r i)) ((moduleSpecΓFunctor (R := R)).obj F))
      (ρ F) LinearMap.id = ambientMap F (r i) := by
    apply IsLocalizedModule.ext (.powers (r i))
      (LocalizedModule.mkLinearMap (.powers (r i)) ((moduleSpecΓFunctor (R := R)).obj F))
      (IsLocalizedModule.map_units (ρ F))
    ext m
    exact (IsLocalizedModule.map_apply _ _ _ _ m).trans (ambientMap_numerator F (r i) m).symm
  change ((source j F G).localized₀ (.powers (r i))
    (LocalizedModule.mkLinearMap (.powers (r i)) _)).map (ambientMap F (r i)) =
      b'.range.comap a'
  rw [← he]
  erw [Affine.FiniteSubmoduleExtension.map_localized₀]
  change (b.range.comap a).localized₀ (.powers (r i)) (ρ F) = _
  erw [Affine.FiniteSubmoduleExtension.localized₀_comap (.powers (r i)) (ρ F)
      (ρ ((pushforward j).obj (F.restrict j))) a b.range, ha,
    ← LinearMap.range_localizedMap_eq_localized₀_range (.powers (r i))
      (ρ ((pushforward j).obj (G : U.Modules)))
      (ρ ((pushforward j).obj (F.restrict j))) b, hb]

/-- The chart comparison identifies precisely the actual section image of
`G`. In particular it fixes the inclusion in the ambient chart module. -/
theorem local_mem_iff_chart_image [F.IsQuasicoherent]
    [(G : U.Modules).IsQuasicoherent]
    {ι : Type*} [Finite ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i)) (i : ι)
    (z : LocalizedModule.Away (r i) ((moduleSpecΓFunctor (R := R)).obj F)) :
    z ∈ localSubmodule j F G (r i) ↔
      chartMap j F (r i) ((le_iSup (fun i => PrimeSpectrum.basicOpen (r i)) i).trans_eq hcover.symm) z ∈
        affineSubobjectSectionImage j F G
          (chart j (r i) ((le_iSup (fun i => PrimeSpectrum.basicOpen (r i)) i).trans_eq hcover.symm)) := by
  rw [mem_affineSubobjectSectionImage]
  simp only [chartMap, Iso.inv_hom_id_apply]
  have heq := local_image_eq j F G r hcover i
  constructor
  · intro hz
    have hm := heq.le (Submodule.mem_map.mpr ⟨z, hz, rfl⟩)
    exact hm
  · intro hz
    obtain ⟨w, hw, he⟩ := heq.ge hz
    exact (ambientMap_bijective F (r i)).injective he ▸ hw

/-- Equality of the embedded local image under the semilinear coordinates. -/
theorem local_map_chartLinearEquiv [F.IsQuasicoherent]
    [(G : U.Modules).IsQuasicoherent]
    {ι : Type*} [Finite ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i)) (i : ι) :
    (localSubmodule j F G (r i)).map
      (chartLinearEquiv j F (r i)
        ((le_iSup (fun i => PrimeSpectrum.basicOpen (r i)) i).trans_eq hcover.symm)).toLinearMap =
      affineSubobjectSectionImage j F G
        (chart j (r i) ((le_iSup (fun i => PrimeSpectrum.basicOpen (r i)) i).trans_eq hcover.symm)) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (local_mem_iff_chart_image j F G r hcover i z).mp hz
  · intro hx
    let e := chartLinearEquiv j F (r i)
      ((le_iSup (fun i => PrimeSpectrum.basicOpen (r i)) i).trans_eq hcover.symm)
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    apply (local_mem_iff_chart_image j F G r hcover i (e.symm x)).mpr
    change e (e.symm x) ∈ _
    rw [e.apply_symm_apply]
    exact hx

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
/-- The coordinate equivalence restricted to the actual embedded submodule.
Its forward map is the restriction of the ambient chart map. -/
noncomputable def localLinearEquiv [F.IsQuasicoherent]
    [(G : U.Modules).IsQuasicoherent]
    {ι : Type*} [Finite ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i)) (i : ι) :
    localSubmodule j F G (r i) ≃ₛₗ[
      (chartRingEquiv j (r i)
        ((le_iSup (fun i => PrimeSpectrum.basicOpen (r i)) i).trans_eq hcover.symm)).toRingHom]
      affineSubobjectSectionImage j F G
        (chart j (r i) ((le_iSup (fun i => PrimeSpectrum.basicOpen (r i)) i).trans_eq hcover.symm)) := by
  let hr := (le_iSup (fun i => PrimeSpectrum.basicOpen (r i)) i).trans_eq hcover.symm
  let e := chartLinearEquiv j F (r i) hr
  have hmem (z) := local_mem_iff_chart_image j F G r hcover i z
  refine
    { toFun := fun z => ⟨e z, (hmem z).mp z.property⟩
      invFun := fun x => ⟨e.symm x, ?_⟩
      left_inv := fun z => Subtype.ext (e.symm_apply_apply z)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x)
      map_add' := fun x y => Subtype.ext (e.map_add x y)
      map_smul' := fun a z => Subtype.ext (e.map_smulₛₗ a z) }
  apply (hmem (e.symm x)).mpr
  change e (e.symm x) ∈ _
  rw [e.apply_symm_apply]
  exact x.property

/-- The restricted coordinates commute with the original submodule inclusions. -/
@[simp] theorem localLinearEquiv_inclusion [F.IsQuasicoherent]
    [(G : U.Modules).IsQuasicoherent]
    {ι : Type*} [Finite ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i)) (i : ι)
    (z : localSubmodule j F G (r i)) :
    (localLinearEquiv j F G r hcover i z).val = chartMap j F (r i)
      ((le_iSup (fun i => PrimeSpectrum.basicOpen (r i)) i).trans_eq hcover.symm) z := rfl

/-- Finite type of the actual quasicoherent subobject implies finite generation
in the unified localized coordinates; `F` itself need not be of finite type. -/
theorem local_fg [F.IsQuasicoherent]
    [(G : U.Modules).IsQuasicoherent] [(G : U.Modules).IsFiniteType]
    {ι : Type*} [Finite ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i)) (i : ι) :
    (localSubmodule j F G (r i)).FG := by
  let hr := (le_iSup (fun i => PrimeSpectrum.basicOpen (r i)) i).trans_eq hcover.symm
  apply Submodule.fg_of_fg_map_injective
    (chartLinearEquiv j F (r i) hr).toLinearMap
    (chartLinearEquiv j F (r i) hr).injective
  rw [local_map_chartLinearEquiv j F G r hcover i]
  exact affineSubobjectSectionImage_fg j F G _

/-- The empty family is admitted: its cover equation forces the actual open
image to be empty, while the compatibility assertion remains vacuous. -/
theorem empty_cover {ι : Type*} [IsEmpty ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i)) :
    j.opensRange = ⊥ ∧
      Affine.FiniteSubmoduleExtension.Compatible r (fun i => localSubmodule j F G (r i)) := by
  exact ⟨by simpa using hcover, compatible j F G r⟩

/-- The inclusion in the actual ambient sheaf, using its canonical affine
reconstruction rather than an externally supplied identification. -/
noncomputable def ambientInclusion
    (P : Submodule R ((moduleSpecΓFunctor (R := R)).obj F)) :
    tilde (ModuleCat.of R P) ⟶ F :=
  principalExtensionInclusion _ P ≫ F.fromTildeΓ

theorem ambientInclusion_mono [F.IsQuasicoherent]
    (P : Submodule R ((moduleSpecΓFunctor (R := R)).obj F)) :
    Mono (ambientInclusion F P) := by
  letI : Mono (principalExtensionInclusion ((moduleSpecΓFunctor (R := R)).obj F) P) :=
    principalExtensionInclusion_mono _ P
  letI : IsIso F.fromTildeΓ := isIso_fromTildeΓ_of_isQuasicoherent F
  change Mono (principalExtensionInclusion ((moduleSpecΓFunctor (R := R)).obj F) P ≫
    F.fromTildeΓ)
  infer_instance

/-- The actual ambient subobject associated to a submodule of global sections.
It is independent of the principal cover and of any restriction comparison. -/
noncomputable def ambientSubobject [F.IsQuasicoherent]
    (P : Submodule R ((moduleSpecΓFunctor (R := R)).obj F)) : Subobject F := by
  letI := ambientInclusion_mono F P
  exact Subobject.mk (ambientInclusion F P)

theorem ambientSubobject_isQuasicoherent [F.IsQuasicoherent]
    (P : Submodule R ((moduleSpecΓFunctor (R := R)).obj F)) :
    (ambientSubobject F P : (Spec R).Modules).IsQuasicoherent := by
  letI := ambientInclusion_mono F P
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    (Subobject.underlyingIso (ambientInclusion F P)).symm inferInstance

theorem ambientSubobject_isFiniteType [F.IsQuasicoherent]
    (P : Submodule R ((moduleSpecΓFunctor (R := R)).obj F)) (hP : P.FG) :
    (ambientSubobject F P : (Spec R).Modules).IsFiniteType := by
  letI := ambientInclusion_mono F P
  letI : Module.Finite R P := Module.Finite.iff_fg.mpr hP
  letI := tilde_isFiniteType_of_module_finite (ModuleCat.of R P)
  exact SheafOfModules.isFiniteType_of_iso
    (Subobject.underlyingIso (ambientInclusion F P)).symm

set_option backward.defeqAttrib.useBackward true in
set_option maxHeartbeats 800000 in
/-- The section image of the actual inclusion is the localized source submodule,
transported by the normalized ambient map. -/
theorem ambientInclusion_range [F.IsQuasicoherent]
    (P : Submodule R ((moduleSpecΓFunctor (R := R)).obj F)) (r : R) :
    (((modulesSpecToSheaf.map (ambientInclusion F P)).hom.app
      (Opposite.op (PrimeSpectrum.basicOpen r))).hom.range) =
        ((P.localized (.powers r)).restrictScalars R).map (ambientMap F r) := by
  let D := PrimeSpectrum.basicOpen r
  let ρ := ((modulesSpecToSheaf.obj F).obj.map D.leTop.op).hom
  let f := (tilde.toOpen (R := R) (ModuleCat.of R P) D).hom
  letI : IsLocalizedModule (.powers r) ρ := restriction_isLocalized F r
  letI : IsLocalizedModule (.powers r) f :=
    IsLocalizedModule.of_linearEquiv (.powers r)
      (StructureSheaf.toOpenₗ R (ModuleCat.of R P) (PrimeSpectrum.basicOpen r))
      (((tilde.modulesSpecToSheafIso (R := R) (ModuleCat.of R P)).app
        (Opposite.op (PrimeSpectrum.basicOpen r))).toLinearEquiv.symm)
  have hp : IsLocalizedModule.map (.powers r) f ρ P.subtype =
      (((modulesSpecToSheaf.map (ambientInclusion F P)).hom.app (Opposite.op D))).hom := by
    apply IsLocalizedModule.ext (.powers r) f (IsLocalizedModule.map_units ρ)
    rw [IsLocalizedModule.map_comp]
    have hn : tilde.toOpen (R := R) (ModuleCat.of R P) D ≫
        (modulesSpecToSheaf.map (ambientInclusion F P)).hom.app (Opposite.op D) =
          ModuleCat.ofHom P.subtype ≫ (modulesSpecToSheaf.obj F).obj.map D.leTop.op := by
      change tilde.toOpen (R := R) (ModuleCat.of R P) D ≫
        ((modulesSpecToSheaf.map (tilde.map (ModuleCat.ofHom P.subtype))).hom.app
          (Opposite.op D) ≫
          (modulesSpecToSheaf.map F.fromTildeΓ).hom.app (Opposite.op D)) = _
      rw [← Category.assoc, tilde.toOpen_map_app, Category.assoc]
      erw [toOpen_fromTildeΓ_app]
      rfl
    exact (congrArg (fun k => k.hom) hn).symm
  have he : IsLocalizedModule.map (.powers r)
      (LocalizedModule.mkLinearMap (.powers r) ((moduleSpecΓFunctor (R := R)).obj F))
      ρ LinearMap.id = ambientMap F r := by
    apply IsLocalizedModule.ext (.powers r)
      (LocalizedModule.mkLinearMap (.powers r) ((moduleSpecΓFunctor (R := R)).obj F))
      (IsLocalizedModule.map_units ρ)
    ext m
    exact (IsLocalizedModule.map_apply _ _ _ _ m).trans (ambientMap_numerator F r m).symm
  rw [← hp, LinearMap.range_localizedMap_eq_localized₀_range,
    Submodule.range_subtype]
  change P.localized₀ (.powers r) ρ =
    (P.localized₀ (.powers r) (LocalizedModule.mkLinearMap (.powers r) _)).map _
  rw [← he]
  erw [Affine.FiniteSubmoduleExtension.map_localized₀]

set_option backward.defeqAttrib.useBackward true in
set_option maxHeartbeats 800000 in
/-- Agreement in the unified localized module is agreement of the images of the
actual inclusions on each affine member of the open subscheme. -/
theorem restriction_section_range [F.IsQuasicoherent]
    [(G : U.Modules).IsQuasicoherent]
    {ι : Type*} [Finite ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i))
    (P : Submodule R ((moduleSpecΓFunctor (R := R)).obj F))
    (hloc : ∀ i, P.localized (.powers (r i)) = localSubmodule j F G (r i)) (i : ι) :
    let hr := (le_iSup (fun i => PrimeSpectrum.basicOpen (r i)) i).trans_eq hcover.symm
    Set.range (((restrictFunctor j).map (ambientInclusion F P)).app (chart j (r i) hr).1) =
      Set.range (G.arrow.app (chart j (r i) hr).1) := by
  let D := PrimeSpectrum.basicOpen (r i)
  let hr := (le_iSup (fun i => PrimeSpectrum.basicOpen (r i)) i).trans_eq hcover.symm
  let V := chart j (r i) hr
  let E := tilde (ModuleCat.of R P)
  let p := ambientInclusion F P
  let aE := chartRestrictionIso j E (r i) hr
  let aF := chartRestrictionIso j F (r i) hr
  have hn (x : Γ(E, D)) :
      ((restrictFunctor j).map p).app V.1 (aE.hom x) = aF.hom (p.app D x) := by
    have h := congrArg (fun q => q.app D) ((restrictAdjunction j).unit.naturality p)
    exact (ConcreteCategory.congr_hom h x).symm
  have heq := ambientInclusion_range F P (r i)
  rw [hloc i, local_image_eq j F G r hcover i] at heq
  have himage (z : Γ(F, D)) :
      z ∈ Set.range (p.app D) ↔ aF.hom z ∈ Set.range (G.arrow.app V.1) := by
    change z ∈ (((modulesSpecToSheaf.map p).hom.app (Opposite.op D)).hom.range) ↔ _
    rw [heq]
    rfl
  apply Set.ext
  intro z
  constructor
  · rintro ⟨x, rfl⟩
    have h := (himage (p.app D (aE.inv x))).mp ⟨aE.inv x, rfl⟩
    rw [← hn, Iso.inv_hom_id_apply] at h
    exact h
  · intro hz
    have h := (himage (aF.inv z)).mpr (by simpa using hz)
    obtain ⟨x, hx⟩ := h
    refine ⟨aE.hom x, ?_⟩
    rw [hn, hx, Iso.inv_hom_id_apply]

/-- The affine charts over a principal cover cover the open subscheme itself. -/
theorem chart_cover {ι : Type*} (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i)) :
    (⨆ i, ((chart j (r i)
      ((le_iSup (fun i => PrimeSpectrum.basicOpen (r i)) i).trans_eq hcover.symm)).2.fromSpec).opensRange) = ⊤ := by
  simp only [IsAffineOpen.opensRange_fromSpec]
  change (⨆ i, j ⁻¹ᵁ PrimeSpectrum.basicOpen (r i)) = ⊤
  rw [← Scheme.Hom.preimage_iSup, ← hcover, j.preimage_opensRange]

/-- Local agreement with the actual section images annihilates the cokernel
of the given inclusion. This is a separatedness assertion on the principal cover. -/
theorem restriction_comp_cokernel_eq_zero [F.IsQuasicoherent]
    [(G : U.Modules).IsQuasicoherent]
    {ι : Type*} [Finite ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i))
    (P : Submodule R ((moduleSpecΓFunctor (R := R)).obj F))
    (hloc : ∀ i, P.localized (.powers (r i)) = localSubmodule j F G (r i)) :
    (restrictFunctor j).map (ambientInclusion F P) ≫ Limits.cokernel.π G.arrow = 0 := by
  let hr (i : ι) := (le_iSup (fun i => PrimeSpectrum.basicOpen (r i)) i).trans_eq hcover.symm
  let V (i : ι) := chart j (r i) (hr i)
  let q := (restrictFunctor j).map (ambientInclusion F P) ≫ Limits.cokernel.π G.arrow
  apply hom_ext_open_cover (fun i => (V i).2.fromSpec) (chart_cover j r hcover) q 0
  intro i
  rw [Functor.map_zero]
  apply hom_eq_zero_of_moduleSpecΓ_map
  apply (cancel_mono (affineOpenSectionsIso (Limits.cokernel G.arrow) (V i)).hom).mp
  rw [Limits.zero_comp]
  have hn := affineOpenSectionsIso_naturality q (V i)
  rw [hn]
  have hq : q.val.app (Opposite.op (V i).1) = 0 := by
    ext x
    obtain ⟨y, hy⟩ := (restriction_section_range j F G r hcover P hloc i).le
      (Set.mem_range_self x)
    change (Limits.cokernel.π G.arrow).app (V i).1
      (((restrictFunctor j).map (ambientInclusion F P)).app (V i).1 x) = 0
    rw [← hy]
    exact ConcreteCategory.congr_hom
      (congrArg (fun φ => φ.app (V i).1) (Limits.cokernel.condition G.arrow)) y
  rw [hq, Limits.comp_zero]

/-- The specified restriction comparison. Its only inverse is that of the
canonical map from a mono to its abelian image, which is proved invertible.
The lift is the universal kernel lift, not a choice of a factorization. -/
noncomputable def restrictionFactor [F.IsQuasicoherent]
    [(G : U.Modules).IsQuasicoherent]
    {ι : Type*} [Finite ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i))
    (P : Submodule R ((moduleSpecΓFunctor (R := R)).obj F))
    (hloc : ∀ i, P.localized (.powers (r i)) = localSubmodule j F G (r i)) :
    (tilde (ModuleCat.of R P)).restrict j ⟶ (G : U.Modules) :=
  Limits.kernel.lift (Limits.cokernel.π G.arrow)
    ((restrictFunctor j).map (ambientInclusion F P))
    (restriction_comp_cokernel_eq_zero j F G r hcover P hloc) ≫
      inv (Abelian.factorThruImage G.arrow)

/-- The comparison commutes with the actual inclusions by the kernel equation. -/
theorem restrictionFactor_comp [F.IsQuasicoherent]
    [(G : U.Modules).IsQuasicoherent]
    {ι : Type*} [Finite ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i))
    (P : Submodule R ((moduleSpecΓFunctor (R := R)).obj F))
    (hloc : ∀ i, P.localized (.powers (r i)) = localSubmodule j F G (r i)) :
    restrictionFactor j F G r hcover P hloc ≫ G.arrow =
      (restrictFunctor j).map (ambientInclusion F P) := by
  dsimp only [restrictionFactor]
  have h : inv (Abelian.factorThruImage G.arrow) ≫ G.arrow =
      Abelian.image.ι G.arrow := by
    calc
      _ = inv (Abelian.factorThruImage G.arrow) ≫
          (Abelian.factorThruImage G.arrow ≫ Abelian.image.ι G.arrow) :=
        congrArg (fun k => inv (Abelian.factorThruImage G.arrow) ≫ k)
          (Abelian.image.fac G.arrow).symm
      _ = _ := by simp
  rw [Category.assoc, h]
  exact Limits.kernel.lift_ι _ _ _

/-- The reverse cokernel equation is the other containment of the same actual
section images. -/
theorem arrow_comp_cokernel_restriction_eq_zero [F.IsQuasicoherent]
    [(G : U.Modules).IsQuasicoherent]
    {ι : Type*} [Finite ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i))
    (P : Submodule R ((moduleSpecΓFunctor (R := R)).obj F))
    (hloc : ∀ i, P.localized (.powers (r i)) = localSubmodule j F G (r i)) :
    G.arrow ≫ Limits.cokernel.π ((restrictFunctor j).map (ambientInclusion F P)) = 0 := by
  let hr (i : ι) := (le_iSup (fun i => PrimeSpectrum.basicOpen (r i)) i).trans_eq hcover.symm
  let V (i : ι) := chart j (r i) (hr i)
  let p := (restrictFunctor j).map (ambientInclusion F P)
  let q := G.arrow ≫ Limits.cokernel.π p
  apply hom_ext_open_cover (fun i => (V i).2.fromSpec) (chart_cover j r hcover) q 0
  intro i
  rw [Functor.map_zero]
  apply hom_eq_zero_of_moduleSpecΓ_map
  apply (cancel_mono (affineOpenSectionsIso (Limits.cokernel p) (V i)).hom).mp
  rw [Limits.zero_comp, affineOpenSectionsIso_naturality q (V i)]
  have hq : q.val.app (Opposite.op (V i).1) = 0 := by
    ext y
    obtain ⟨x, hx⟩ := (restriction_section_range j F G r hcover P hloc i).ge
      (Set.mem_range_self y)
    change (Limits.cokernel.π p).app (V i).1 (G.arrow.app (V i).1 y) = 0
    rw [← hx]
    exact ConcreteCategory.congr_hom
      (congrArg (fun φ => φ.app (V i).1) (Limits.cokernel.condition p)) x
  rw [hq, Limits.comp_zero]

/-- The inverse comparison is a second universal kernel lift. The only inverse
used in this definition is the proved canonical image comparison of a mono. -/
noncomputable def restrictionInverse [F.IsQuasicoherent]
    [(G : U.Modules).IsQuasicoherent]
    {ι : Type*} [Finite ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i))
    (P : Submodule R ((moduleSpecΓFunctor (R := R)).obj F))
    (hloc : ∀ i, P.localized (.powers (r i)) = localSubmodule j F G (r i)) :
    (G : U.Modules) ⟶ (tilde (ModuleCat.of R P)).restrict j := by
  letI := ambientInclusion_mono F P
  letI := restrictFunctor_preservesFiniteLimits j
  let p := (restrictFunctor j).map (ambientInclusion F P)
  exact Limits.kernel.lift (Limits.cokernel.π p) G.arrow
    (arrow_comp_cokernel_restriction_eq_zero j F G r hcover P hloc) ≫
      inv (Abelian.factorThruImage p)

/-- The reverse comparison has the original inclusion as its composite. -/
@[reassoc]
theorem restrictionInverse_comp [F.IsQuasicoherent]
    [(G : U.Modules).IsQuasicoherent]
    {ι : Type*} [Finite ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i))
    (P : Submodule R ((moduleSpecΓFunctor (R := R)).obj F))
    (hloc : ∀ i, P.localized (.powers (r i)) = localSubmodule j F G (r i)) :
    restrictionInverse j F G r hcover P hloc ≫
      (restrictFunctor j).map (ambientInclusion F P) = G.arrow := by
  letI := ambientInclusion_mono F P
  letI := restrictFunctor_preservesFiniteLimits j
  let p := (restrictFunctor j).map (ambientInclusion F P)
  have h : inv (Abelian.factorThruImage p) ≫ p = Abelian.image.ι p := by
    calc
      _ = inv (Abelian.factorThruImage p) ≫
          (Abelian.factorThruImage p ≫ Abelian.image.ι p) :=
        congrArg (fun f => inv (Abelian.factorThruImage p) ≫ f) (Abelian.image.fac p).symm
      _ = _ := by simp
  dsimp only [restrictionInverse]
  rw [Category.assoc, h]
  exact Limits.kernel.lift_ι _ _ _

/-- Both inverse laws follow by cancellation of the actual inclusions. -/
theorem restrictionFactor_inverse_laws [F.IsQuasicoherent]
    [(G : U.Modules).IsQuasicoherent]
    {ι : Type*} [Finite ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i))
    (P : Submodule R ((moduleSpecΓFunctor (R := R)).obj F))
    (hloc : ∀ i, P.localized (.powers (r i)) = localSubmodule j F G (r i)) :
    restrictionFactor j F G r hcover P hloc ≫ restrictionInverse j F G r hcover P hloc = 𝟙 _ ∧
      restrictionInverse j F G r hcover P hloc ≫ restrictionFactor j F G r hcover P hloc = 𝟙 _ := by
  letI := ambientInclusion_mono F P
  letI := restrictFunctor_preservesFiniteLimits j
  constructor
  · apply (cancel_mono ((restrictFunctor j).map (ambientInclusion F P))).mp
    rw [Category.assoc, restrictionInverse_comp, restrictionFactor_comp, Category.id_comp]
  · apply (cancel_mono G.arrow).mp
    rw [Category.assoc, restrictionFactor_comp, restrictionInverse_comp, Category.id_comp]

/-- The actual restriction isomorphism with both maps specified by kernel lifts. -/
noncomputable def restrictionIso [F.IsQuasicoherent]
    [(G : U.Modules).IsQuasicoherent]
    {ι : Type*} [Finite ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i))
    (P : Submodule R ((moduleSpecΓFunctor (R := R)).obj F))
    (hloc : ∀ i, P.localized (.powers (r i)) = localSubmodule j F G (r i)) :
    (tilde (ModuleCat.of R P)).restrict j ≅ (G : U.Modules) where
  hom := restrictionFactor j F G r hcover P hloc
  inv := restrictionInverse j F G r hcover P hloc
  hom_inv_id := (restrictionFactor_inverse_laws j F G r hcover P hloc).1
  inv_hom_id := (restrictionFactor_inverse_laws j F G r hcover P hloc).2

/-- Agreement of the embedded localizations makes the specified comparison an
isomorphism, including for an empty cover. -/
theorem isIso_restrictionFactor [F.IsQuasicoherent]
    [(G : U.Modules).IsQuasicoherent]
    {ι : Type*} [Finite ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i))
    (P : Submodule R ((moduleSpecΓFunctor (R := R)).obj F))
    (hloc : ∀ i, P.localized (.powers (r i)) = localSubmodule j F G (r i)) :
    IsIso (restrictionFactor j F G r hcover P hloc) :=
  (restrictionIso j F G r hcover P hloc).isIso_hom

/-- A finite principal cover of the actual open subobject gives a finite-type
quasicoherent subobject of the actual ambient sheaf. Compatibility and the local
images are extracted from `G`; no bridge or arbitrary isomorphism is input.
The restriction isomorphism has the specified comparison above as its hom. -/
theorem exists_finiteType_subobject [F.IsQuasicoherent]
    [(G : U.Modules).IsQuasicoherent] [(G : U.Modules).IsFiniteType]
    {ι : Type*} [Finite ι] (r : ι → R)
    (hcover : j.opensRange = ⨆ i, PrimeSpectrum.basicOpen (r i)) :
    ∃ H : Subobject F,
      (H : (Spec R).Modules).IsQuasicoherent ∧
      (H : (Spec R).Modules).IsFiniteType ∧
      ∃ e : (H : (Spec R).Modules).restrict j ≅ (G : U.Modules),
        e.hom ≫ G.arrow = (restrictFunctor j).map H.arrow := by
  obtain ⟨P, hP, _, _, _, hequiv, _⟩ :=
    exists_finiteTypeTildeSubmodule_of_compatible ((moduleSpecΓFunctor (R := R)).obj F) r
      (fun i => localSubmodule j F G (r i)) (compatible j F G r)
      (local_fg j F G r hcover)
  have hloc (i : ι) : P.localized (.powers (r i)) = localSubmodule j F G (r i) := by
    obtain ⟨e, he⟩ := hequiv i
    ext x
    constructor
    · intro hx
      have hx' := (e ⟨x, hx⟩).property
      have hval := congrArg (fun f => f ⟨x, hx⟩) he
      change (e ⟨x, hx⟩).val = x at hval
      exact hval ▸ hx'
    · intro hx
      have hx' := (e.symm ⟨x, hx⟩).property
      have hval := congrArg (fun f => f (e.symm ⟨x, hx⟩)) he
      change (e (e.symm ⟨x, hx⟩)).val = (e.symm ⟨x, hx⟩).val at hval
      simp only [LinearEquiv.apply_symm_apply] at hval
      exact hval.symm ▸ hx'
  letI : Module.Finite R P := Module.Finite.iff_fg.mpr hP
  letI := ambientInclusion_mono F P
  let p := ambientInclusion F P
  let H : Subobject F := ambientSubobject F P
  let e : (H : (Spec R).Modules).restrict j ≅ (G : U.Modules) :=
    (restrictFunctor j).mapIso (Subobject.underlyingIso p) ≪≫
      restrictionIso j F G r hcover P hloc
  refine ⟨H, ?_, ?_, e, ?_⟩
  · exact ambientSubobject_isQuasicoherent F P
  · exact ambientSubobject_isFiniteType F P hP
  · change ((restrictFunctor j).map (Subobject.underlyingIso p).hom ≫
      restrictionFactor j F G r hcover P hloc) ≫ G.arrow = _
    rw [Category.assoc, restrictionFactor_comp, ← Functor.map_comp]
    exact congrArg (restrictFunctor j).map (Subobject.underlyingIso_hom_comp_eq_mk p)

/-- The affine finite-type extension theorem for an arbitrary quasi-compact open,
including the empty open. The restriction comparison is the canonical factorization. -/
theorem exists_finiteType_subobject_of_quasiCompact [QuasiCompact j] [F.IsQuasicoherent]
    [(G : U.Modules).IsQuasicoherent] [(G : U.Modules).IsFiniteType] :
    ∃ H : Subobject F,
      (H : (Spec R).Modules).IsQuasicoherent ∧
      (H : (Spec R).Modules).IsFiniteType ∧
      ∃ e : (H : (Spec R).Modules).restrict j ≅ (G : U.Modules),
        e.hom ≫ G.arrow = (restrictFunctor j).map H.arrow := by
  obtain ⟨s, hs⟩ := exists_finite_principal_cover j
  exact exists_finiteType_subobject j F G (fun r : s => (r : R)) hs

end PrincipalSubobjectCoordinates

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite-type subobject extension on any affine scheme, transported through its
canonical spectrum isomorphism. -/
theorem exists_finiteTypeQuasiCoherentSubsheafExtension_of_isAffine
    [IsAffine X] (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (F : X.Modules) [F.IsQuasicoherent] (G : Subobject (F.restrict j))
    [(G : U.Modules).IsQuasicoherent] [(G : U.Modules).IsFiniteType] :
    ∃ H : Subobject F,
      (H : X.Modules).IsQuasicoherent ∧ (H : X.Modules).IsFiniteType ∧
        ∃ e : (H : X.Modules).restrict j ≅ (G : U.Modules),
          e.hom ≫ G.arrow = (restrictFunctor j).map H.arrow := by
  let e := X.isoSpec
  let F' := F.restrict e.inv
  let j' := j ≫ e.hom
  let t : F'.restrict e.hom ≅ F :=
    ((restrictFunctorComp e.hom e.inv).app F).symm ≪≫
      (restrictFunctorCongr e.hom_inv_id).app F ≪≫ (restrictFunctorId (X := X)).app F
  let a : F'.restrict j' ≅ F.restrict j :=
    (restrictFunctorComp j e.hom).app F' ≪≫ (restrictFunctor j).mapIso t
  let g := G.arrow ≫ a.inv
  let G' : Subobject (F'.restrict j') := Subobject.mk g
  letI : (G' : U.Modules).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent U.ringCatSheaf).prop_of_iso
      (Subobject.underlyingIso g).symm inferInstance
  letI : (G' : U.Modules).IsFiniteType :=
    SheafOfModules.isFiniteType_of_iso (Subobject.underlyingIso g).symm
  obtain ⟨H', hHq, hHt, b, hb⟩ :=
    PrincipalSubobjectCoordinates.exists_finiteType_subobject_of_quasiCompact j' F' G'
  letI : (H' : (Spec Γ(X, ⊤)).Modules).IsQuasicoherent := hHq
  letI : (H' : (Spec Γ(X, ⊤)).Modules).IsFiniteType := hHt
  let p := (restrictFunctor e.hom).map H'.arrow ≫ t.hom
  letI := restrictFunctor_preservesFiniteLimits e.hom
  let H : Subobject F := Subobject.mk p
  let c : (H : X.Modules).restrict j ≅ (G : U.Modules) :=
    (restrictFunctor j).mapIso (Subobject.underlyingIso p) ≪≫
      ((restrictFunctorComp j e.hom).app (H' : (Spec Γ(X, ⊤)).Modules)).symm ≪≫
      b ≪≫ Subobject.underlyingIso g
  refine ⟨H, ?_, ?_, c, ?_⟩
  · exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (Subobject.underlyingIso p).symm inferInstance
  · exact SheafOfModules.isFiniteType_of_iso (Subobject.underlyingIso p).symm
  · have hg : (Subobject.underlyingIso g).hom ≫ G.arrow = G'.arrow ≫ a.hom := by
      apply (cancel_mono a.inv).mp
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
        Subobject.underlyingIso_hom_comp_eq_mk g
    have hn := (restrictFunctorComp j e.hom).inv.naturality H'.arrow
    change ((restrictFunctor j).map ((restrictFunctor e.hom).map H'.arrow)) ≫
        ((restrictFunctorComp j e.hom).inv.app F') =
      ((restrictFunctorComp j e.hom).inv.app (H' : (Spec Γ(X, ⊤)).Modules)) ≫
        (restrictFunctor j').map H'.arrow at hn
    change ((restrictFunctor j).map (Subobject.underlyingIso p).hom ≫
      ((restrictFunctorComp j e.hom).inv.app (H' : (Spec Γ(X, ⊤)).Modules)) ≫
        b.hom ≫ (Subobject.underlyingIso g).hom) ≫ G.arrow = _
    simp only [Category.assoc]
    rw [hg, ← Category.assoc b.hom, hb]
    erw [← reassoc_of% hn]
    change (restrictFunctor j).map (Subobject.underlyingIso p).hom ≫
      (restrictFunctor j).map ((restrictFunctor e.hom).map H'.arrow) ≫
        ((restrictFunctorComp j e.hom).app F').inv ≫
          ((restrictFunctorComp j e.hom).app F').hom ≫
            (restrictFunctor j).map t.hom = _
    rw [Iso.inv_hom_id_assoc, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (restrictFunctor j).map (Subobject.underlyingIso_hom_comp_eq_mk p)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On a quasi-compact quasi-separated scheme, a finite-type quasi-coherent subobject over a
quasi-compact open subscheme extends compatibly to a finite-type quasi-coherent subobject. -/
theorem exists_finiteTypeQuasiCoherentSubsheafExtension
    [CompactSpace X] [QuasiSeparatedSpace X]
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (F : X.Modules) [F.IsQuasicoherent]
    (G : Subobject (F.restrict j))
    [(G : U.Modules).IsQuasicoherent] [(G : U.Modules).IsFiniteType] :
    ∃ H : Subobject F,
      (H : X.Modules).IsQuasicoherent ∧ (H : X.Modules).IsFiniteType ∧
        ∃ e : (H : X.Modules).restrict j ≅ (G : U.Modules),
          e.hom ≫ G.arrow = (restrictFunctor j).map H.arrow := by
  classical
  have hRange : IsCompact (j.opensRange : Set X) := by
    letI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace j
    simpa only [Scheme.Hom.coe_opensRange] using isCompact_range j.continuous
  let P : X.Opens → Prop := fun S =>
    ∃ (H : X.Modules) (p : H ⟶ F), Mono p ∧ H.IsQuasicoherent ∧
      (H.restrict (j.opensRange ⊔ S).ι).IsFiniteType ∧
      ∃ e : H.restrict j ≅ (G : U.Modules),
        e.hom ≫ G.arrow = (restrictFunctor j).map p
  have hbot : P ⊥ := by
    let H := openExtensionPullback j F (G : U.Modules) G.arrow
    let p : H ⟶ F := Limits.pullback.fst
      ((restrictAdjunction j).unit.app F) ((pushforward j).map G.arrow)
    letI : H.IsQuasicoherent := openExtensionPullback_isQuasicoherent j F _ G.arrow
    letI : IsIso (openExtensionPullbackRestrictMap j F (G : U.Modules) G.arrow) :=
      isIso_openExtensionPullbackRestrictMap j F _ G.arrow
    let e := asIso (openExtensionPullbackRestrictMap j F (G : U.Modules) G.arrow)
    letI : (H.restrict j).IsFiniteType := SheafOfModules.isFiniteType_of_iso e.symm
    let a : U ≅ j.opensRange.toScheme :=
      IsOpenImmersion.isoOfRangeEq j j.opensRange.ι (by simp)
    let c : H.restrict j.opensRange.ι ≅ (H.restrict j).restrict a.inv :=
      (restrictFunctorCongr (IsOpenImmersion.isoOfRangeEq_inv_fac j j.opensRange.ι (by simp)).symm).app H ≪≫
        (restrictFunctorComp a.inv j).app H
    have ht : (H.restrict j.opensRange.ι).IsFiniteType :=
      SheafOfModules.isFiniteType_of_iso c.symm
    refine ⟨H, p, inferInstance, inferInstance, ?_, e, ?_⟩
    · exact Eq.mpr (congrArg (fun W : X.Opens => (H.restrict W.ι).IsFiniteType)
        (sup_bot_eq j.opensRange)) ht
    · exact openExtensionPullbackRestrictMap_comp j F _ G.arrow
  have hstep (S : X.Opens) (hS : IsCompact (S : Set X)) (V : X.affineOpens)
      (hPS : P S) : P (S ⊔ V.1) := by
    obtain ⟨H, p, hp, hHq, hHt, e, he⟩ := hPS
    letI : Mono p := hp
    letI : H.IsQuasicoherent := hHq
    let W := j.opensRange ⊔ S
    letI : (H.restrict W.ι).IsFiniteType := hHt
    have hW : IsCompact (W : Set X) := hRange.union hS
    let T := V.1.ι ⁻¹ᵁ W
    letI : IsAffine V.1.toScheme := V.2
    have hT : IsCompact (T : Set V.1.toScheme) := V.1.ι.isCompact_preimage hW
    letI : CompactSpace T.toScheme := isCompact_iff_compactSpace.mp hT
    let f := V.1.ι ∣_ W
    let c : (H.restrict V.1.ι).restrict T.ι ≅ (H.restrict W.ι).restrict f :=
      ((restrictFunctorComp T.ι V.1.ι).app H).symm ≪≫
        (restrictFunctorCongr (morphismRestrict_ι V.1.ι W).symm).app H ≪≫
          (restrictFunctorComp f W.ι).app H
    letI : ((H.restrict V.1.ι).restrict T.ι).IsFiniteType :=
      SheafOfModules.isFiniteType_of_iso c.symm
    let Q : Subobject ((H.restrict V.1.ι).restrict T.ι) := ⊤
    letI : (Q : T.toScheme.Modules).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent T.toScheme.ringCatSheaf).prop_of_iso
        (asIso Q.arrow).symm inferInstance
    letI : (Q : T.toScheme.Modules).IsFiniteType :=
      SheafOfModules.isFiniteType_of_iso (asIso Q.arrow).symm
    obtain ⟨K, hKq, hKt, b, hb⟩ :=
      exists_finiteTypeQuasiCoherentSubsheafExtension_of_isAffine T.ι (H.restrict V.1.ι) Q
    letI : (K : V.1.toScheme.Modules).IsQuasicoherent := hKq
    letI : (K : V.1.toScheme.Modules).IsFiniteType := hKt
    letI : IsIso ((restrictFunctor T.ι).map K.arrow) := by
      rw [← hb]
      infer_instance
    let M := openExtensionPullback V.1.ι H (K : V.1.toScheme.Modules) K.arrow
    let q : M ⟶ H := Limits.pullback.fst
      ((restrictAdjunction V.1.ι).unit.app H) ((pushforward V.1.ι).map K.arrow)
    letI : M.IsQuasicoherent := openExtensionPullback_isQuasicoherent V.1.ι H _ K.arrow
    letI : IsIso ((restrictFunctor W.ι).map q) :=
      isIso_restrict_openExtension_fst W V.1 H _ K.arrow
    letI : IsIso ((restrictFunctor j).map q) :=
      isIso_restrict_of_range_le q W j le_sup_left
    letI : (M.restrict W.ι).IsFiniteType :=
      SheafOfModules.isFiniteType_of_iso (asIso ((restrictFunctor W.ι).map q)).symm
    letI : IsIso (openExtensionPullbackRestrictMap V.1.ι H (K : V.1.toScheme.Modules) K.arrow) :=
      isIso_openExtensionPullbackRestrictMap V.1.ι H _ K.arrow
    letI : (M.restrict V.1.ι).IsFiniteType :=
      SheafOfModules.isFiniteType_of_iso
        (asIso (openExtensionPullbackRestrictMap V.1.ι H (K : V.1.toScheme.Modules) K.arrow)).symm
    have ht : (M.restrict (W ⊔ V.1).ι).IsFiniteType :=
      isFiniteType_restrict_union M W V.1
    refine ⟨M, q ≫ p, inferInstance, inferInstance, ?_,
      asIso ((restrictFunctor j).map q) ≪≫ e, ?_⟩
    · exact Eq.mp (congrArg (fun W : X.Opens => (M.restrict W.ι).IsFiniteType)
        (sup_assoc j.opensRange S V.1)) ht
    · change ((restrictFunctor j).map q ≫ e.hom) ≫ G.arrow = _
      rw [Category.assoc, he, ← Functor.map_comp]
  obtain ⟨H, p, hp, hHq, hHt, e, he⟩ :=
    compact_open_induction_on (P := P) ⊤ isCompact_univ hbot hstep
  letI : Mono p := hp
  letI : H.IsQuasicoherent := hHq
  haveI : (H.restrict (⊤ : X.Opens).ι).IsFiniteType :=
    Eq.mp (congrArg (fun W : X.Opens => (H.restrict W.ι).IsFiniteType)
      (sup_top_eq j.opensRange)) hHt
  letI : H.IsFiniteType := isFiniteType_open_cover
    (fun _ : Unit => (⊤ : X.Opens).ι) (by simp) H (fun _ => inferInstance)
  let K : Subobject F := Subobject.mk p
  let a : (K : X.Modules).restrict j ≅ (G : U.Modules) :=
    (restrictFunctor j).mapIso (Subobject.underlyingIso p) ≪≫ e
  refine ⟨K, ?_, ?_, a, ?_⟩
  · exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (Subobject.underlyingIso p).symm inferInstance
  · exact SheafOfModules.isFiniteType_of_iso (Subobject.underlyingIso p).symm
  · change ((restrictFunctor j).map (Subobject.underlyingIso p).hom ≫ e.hom) ≫ G.arrow = _
    rw [Category.assoc, he, ← Functor.map_comp]
    exact congrArg (restrictFunctor j).map (Subobject.underlyingIso_hom_comp_eq_mk p)

/-- Every finite-type quasi-coherent module on a quasi-compact open subscheme of a
quasi-compact quasi-separated scheme extends to a finite-type quasi-coherent module. -/
theorem exists_finiteTypeQuasiCoherentExtension
    [CompactSpace X] [QuasiSeparatedSpace X]
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (G : U.Modules) [G.IsQuasicoherent] [G.IsFiniteType] :
    ∃ G' : X.Modules,
      G'.IsQuasicoherent ∧ G'.IsFiniteType ∧ Nonempty (G'.restrict j ≅ G) := by
  obtain ⟨F, hF, ⟨e⟩⟩ := exists_quasiCoherentExtension j G
  letI : F.IsQuasicoherent := hF
  let T : Subobject (F.restrict j) := ⊤
  let t : (T : U.Modules) ≅ G := asIso T.arrow ≪≫ e
  letI : (T : U.Modules).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent U.ringCatSheaf).prop_of_iso t.symm
      (inferInstance : G.IsQuasicoherent)
  letI : (T : U.Modules).IsFiniteType := SheafOfModules.isFiniteType_of_iso.{u, u, u} t.symm
  obtain ⟨H, hH, hHt, ⟨a, _⟩⟩ :=
    exists_finiteTypeQuasiCoherentSubsheafExtension j F T
  exact ⟨H, hH, hHt, ⟨a ≪≫ t⟩⟩


end AlgebraicGeometry.Scheme.Modules
