module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Associated
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage.Sections
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Represented
public import ReasLib.AlgebraicGeometry.Scheme.Module.PullbackSections
public import ReasLib.CategoryTheory.Functor.SectionsTerminal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.QuasiCompact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Pullback
public import ReasLib.CategoryTheory.Sites.FilteredColimit.GlobalSections
public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-! # Absolute direct image to the spectrum of global sections -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TypeCat TopCat AlgebraicGeometry
open TopologicalSpace
open AlgebraicGeometry.AlgebraicSpace

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace


/-- The graph target of the absolute map to `Spec Γ(X, 𝒪_X)` is affine when
the ambient base is affine. For an arbitrary base this target is a product
with the base and need not be affine. -/
theorem specGamma_isAffine_of_affineBase {S : Scheme.{u}}
    [AlgebraicGeometry.IsAffine S] (X : AlgebraicSpace S) : IsAffine (specGamma X) := by
  haveI : AlgebraicGeometry.IsAffine (specGammaOver X).left := by
    change AlgebraicGeometry.IsAffine
      (pullback (overSpecZ (Spec (globalSectionsRing X))).hom
        (specULiftZIsTerminal.from S))
    haveI : AlgebraicGeometry.IsAffine
        (overSpecZ (Spec (globalSectionsRing X))).left :=
      inferInstanceAs (AlgebraicGeometry.IsAffine (Spec (globalSectionsRing X)))
    haveI : AlgebraicGeometry.IsAffine specZ.{u} :=
      inferInstanceAs (AlgebraicGeometry.IsAffine (Spec (.of (ULift.{u} ℤ))))
    exact Scheme.Pullback.isAffine_of_isAffine_isAffine_isAffine _ _
  exact instIsAffine_ofOver (specGammaOver X)

/-- Absolute direct image to Spec A: graph direct image, etale-to-Zariski
direct image, then direct image along the scheme projection. -/
noncomputable def toSpecAPushforward {S : Scheme.{u}} (X : AlgebraicSpace S) :
    X.Modules ⥤ (Spec (globalSectionsRing X)).Modules :=
  Modules.pushforward (toSpecGamma X) ⋙ Modules.toScheme (specGammaOver X) ⋙
    Scheme.Modules.pushforward (specGamma_fst X)

/-- Global sections with the A-action supplied by the actual absolute map
to Spec A and Mathlib's affine module global-sections functor. -/
noncomputable def moduleGlobalSections {S : Scheme.{u}} (X : AlgebraicSpace S)
    (F : X.Modules) : ModuleCat.{u} (globalSectionsRing X) :=
  (moduleSpecΓFunctor (R := globalSectionsRing X)).obj ((toSpecAPushforward X).obj F)

/-- The etale object selected by the inverse image of the whole Spec A
under the projection and the two explicit site comparison functors. -/
noncomputable def specAGlobalEtale {S : Scheme.{u}} (X : AlgebraicSpace S) :
    smallEtaleSite (specGamma X) :=
  (schemeEtaleRingedHom (specGammaOver X)).base.obj
    ((smallEtaleToOpensRingedHom (specGammaOver X).left).base.obj
      ((specGamma_fst X) ⁻¹ᵁ ⊤))

set_option backward.isDefEq.respectTransparency false in
/-- The map from any chart to the whole-scheme chart is its recovered scheme map,
followed by the inverse of the restriction of the scheme to its top open. -/
def specAGlobalEtaleFrom {S : Scheme.{u}} (X : AlgebraicSpace S)
    (V : smallEtaleSite (specGamma X)) : V ⟶ specAGlobalEtale X := by
  let U := specGammaOver X
  let a : V.left ⟶ U := yonedaEquiv V.hom
  let b : V.left ⟶ (specAGlobalEtale X).left :=
    Over.homMk (a.left ≫ U.left.topIso.inv) (by
      change (a.left ≫ U.left.topIso.inv) ≫ ((⊤ : U.left.Opens).ι ≫ U.hom) = _
      simpa only [Category.assoc, Scheme.toIso_inv_ι_assoc] using a.w)
  refine MorphismProperty.CostructuredArrow.homMk b trivial ?_
  change yoneda.map b ≫ yoneda.map _ = V.hom
  rw [← yoneda.map_comp]
  have hb : b ≫ schemeEtaleOverHom U
      ((smallEtaleToOpensRingedHom U.left).base.obj ⊤) = a := by
    apply Over.OverMorphism.ext
    change (a.left ≫ U.left.topIso.inv) ≫ (⊤ : U.left.Opens).ι = a.left
    simp only [Category.assoc, Scheme.toIso_inv_ι, Category.comp_id]
  exact (congrArg yoneda.map hb).trans (yonedaEquiv.symm_apply_apply V.hom)

set_option backward.isDefEq.respectTransparency false in
/-- Uniqueness of the explicitly constructed whole-scheme chart arrow. -/
theorem specAGlobalEtaleFrom_unique {S : Scheme.{u}} (X : AlgebraicSpace S)
    (V : smallEtaleSite (specGamma X)) (g : V ⟶ specAGlobalEtale X) :
    g = specAGlobalEtaleFrom X V := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Over.OverMorphism.ext
  apply (cancel_mono (specGammaOver X).left.topIso.hom).1
  have hg := Modules.representedChartHom_naturality (specGammaOver X) g
  have hopen : Modules.representedChartHom (specGammaOver X) (specAGlobalEtale X) =
      (⊤ : (specGammaOver X).left.Opens).ι :=
    Modules.representedChartHom_open (specGammaOver X) ((specGamma_fst X) ⁻¹ᵁ ⊤)
  rw [hopen] at hg
  change g.left.left ≫ (⊤ : (specGammaOver X).left.Opens).ι =
    ((yonedaEquiv V.hom : V.left ⟶ specGammaOver X).left ≫
      (specGammaOver X).left.topIso.inv) ≫ (specGammaOver X).left.topIso.hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  with_unfolding_all exact hg

/-- The whole-scheme chart is terminal, with the displayed chart arrows as its lifts. -/
def specAGlobalEtaleIsTerminal {S : Scheme.{u}} (X : AlgebraicSpace S) :
    IsTerminal (specAGlobalEtale X) :=
  IsTerminal.ofUniqueHom (specAGlobalEtaleFrom X) (specAGlobalEtaleFrom_unique X)

/-- Evaluation at the whole-scheme chart and reconstruction by chart restriction. -/
def specAGlobalSectionEquiv {S : Scheme.{u}} (X : AlgebraicSpace S)
    (M : (specGamma X).Modules) : M.sections ≃ M.val.obj (op (specAGlobalEtale X)) :=
  Functor.sectionsEquivTerminal (M.val.presheaf ⋙ forget _) _ (specAGlobalEtaleIsTerminal X)

/-- The terminal-chart equivalence evaluates the compatible family at that chart. -/
theorem specAGlobalSectionEquiv_apply {S : Scheme.{u}} (X : AlgebraicSpace S)
    (M : (specGamma X).Modules) (s : M.sections) :
    specAGlobalSectionEquiv X M s = s.1 (op (specAGlobalEtale X)) :=
  rfl

/-- Reconstruction evaluates on a chart by its explicit map to the whole-scheme chart. -/
theorem specAGlobalSectionEquiv_symm_apply {S : Scheme.{u}} (X : AlgebraicSpace S)
    (M : (specGamma X).Modules) (t : M.val.obj (op (specAGlobalEtale X)))
    (V : smallEtaleSite (specGamma X)) :
    ((specAGlobalSectionEquiv X M).symm t).1 (op V) =
      M.val.map (specAGlobalEtaleFrom X V).op t :=
  rfl

/-- Evaluate the direct image of a compatible section at the open pulled
back from the whole Spec A, through the two explicit site comparison functors. -/
@[no_expose] noncomputable def toSpecAGlobalSection {S : Scheme.{u}} (X : AlgebraicSpace S)
    (F : X.Modules) (s : F.sections) : moduleGlobalSections X F :=
  (moduleDirectImageSection (toSpecGamma X) F s).1 (op (specAGlobalEtale X))

/-- Recover a compatible section from the top-open Spec-A section: reconstruct the
section of the graph direct image by restriction, then take its adjoint transpose. -/
def fromSpecAGlobalSection {S : Scheme.{u}} (X : AlgebraicSpace S) (F : X.Modules)
    (t : moduleGlobalSections X F) : F.sections :=
  (ringedToposHom (toSpecGamma X)).modulePushforwardSectionsEquiv F
    ((specAGlobalSectionEquiv X ((Modules.pushforward (toSpecGamma X)).obj F)).symm t)

/-! The direct-image section comparison is kept as a named Prop obligation here so
the explicit reconstruction below does not hide a proof hole in an anonymous
term. -/
theorem toSpec_moduleDirectImageSection_eq_pushforwardSectionsEquiv_symm
    {S : Scheme.{u}} (X : AlgebraicSpace S) (F : X.Modules) (s : F.sections) :
    moduleDirectImageSection (toSpecGamma X) F s =
      ((ringedToposHom (toSpecGamma X)).modulePushforwardSectionsEquiv F).symm s :=
  moduleDirectImageSection_eq_pushforwardSectionsEquiv_symm (toSpecGamma X) F s

/-- The specified reconstruction recovers the source compatible section. -/
theorem fromSpecAGlobalSection_toSpecAGlobalSection {S : Scheme.{u}}
    (X : AlgebraicSpace S) (F : X.Modules) (s : F.sections) :
    fromSpecAGlobalSection X F (toSpecAGlobalSection X F s) = s := by
  change (ringedToposHom (toSpecGamma X)).modulePushforwardSectionsEquiv F
    ((specAGlobalSectionEquiv X ((Modules.pushforward (toSpecGamma X)).obj F)).symm
      ((moduleDirectImageSection (toSpecGamma X) F s).1 (op (specAGlobalEtale X)))) = s
  rw [← specAGlobalSectionEquiv_apply, Equiv.symm_apply_apply,
    toSpec_moduleDirectImageSection_eq_pushforwardSectionsEquiv_symm,
    Equiv.apply_symm_apply]

/-- Reconstructing a compatible section and evaluating it returns the given top-open section. -/
theorem toSpecAGlobalSection_fromSpecAGlobalSection {S : Scheme.{u}}
    (X : AlgebraicSpace S) (F : X.Modules) (t : moduleGlobalSections X F) :
    toSpecAGlobalSection X F (fromSpecAGlobalSection X F t) = t := by
  change (moduleDirectImageSection (toSpecGamma X) F
    ((ringedToposHom (toSpecGamma X)).modulePushforwardSectionsEquiv F
      ((specAGlobalSectionEquiv X ((Modules.pushforward (toSpecGamma X)).obj F)).symm t))).1
        (op (specAGlobalEtale X)) = t
  rw [toSpec_moduleDirectImageSection_eq_pushforwardSectionsEquiv_symm,
    Equiv.symm_apply_apply,
    ← specAGlobalSectionEquiv_apply, Equiv.apply_symm_apply]

/-- Compatible sections identify with the sections of the actual absolute
direct-image composite. Both directions are the displayed section maps. -/
def toSpecAGlobalSectionsEquiv {S : Scheme.{u}} (X : AlgebraicSpace S)
    (F : X.Modules) : F.sections ≃ moduleGlobalSections X F where
  toFun := toSpecAGlobalSection X F
  invFun := fromSpecAGlobalSection X F
  left_inv := fromSpecAGlobalSection_toSpecAGlobalSection X F
  right_inv := toSpecAGlobalSection_fromSpecAGlobalSection X F

@[simp] theorem toSpecAGlobalSectionsEquiv_apply {S : Scheme.{u}}
    (X : AlgebraicSpace S) (F : X.Modules) (s : F.sections) :
    toSpecAGlobalSectionsEquiv X F s = toSpecAGlobalSection X F s := rfl

@[simp] theorem toSpecAGlobalSectionsEquiv_symm_apply {S : Scheme.{u}}
    (X : AlgebraicSpace S) (F : X.Modules) (t : moduleGlobalSections X F) :
    (toSpecAGlobalSectionsEquiv X F).symm t = fromSpecAGlobalSection X F t := rfl

section FilteredSections

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem toSpec_moduleDirectImageSection_naturality {Y : AlgebraicSpace S} (p : X ⟶ Y)
    {F G : X.Modules} (f : F ⟶ G) (s : F.sections) :
    moduleDirectImageSection p G (SheafOfModules.sectionsMap f s) =
      SheafOfModules.sectionsMap ((Modules.pushforward p).map f)
        (moduleDirectImageSection p F s) := by
  let e := RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom p)
  have hs := typeDirectImageSection_naturality p
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).map f) s
  apply Subtype.ext
  funext V
  have hsV := congrArg (fun t ↦ t.val V) hs
  have h := congrArg (fun k ↦ k.hom.app V) (e.inv.naturality f)
  exact (congrArg ((e.inv.app G).hom.app V) hsV).trans
    (ConcreteCategory.congr_hom h
      ((typeDirectImageSection p _ s).val V))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation in the actual Spec-A model commutes with module-sheaf morphisms. -/
theorem toSpecAGlobalSection_naturality {F G : X.Modules} (f : F ⟶ G) (s : F.sections) :
    (toSpecAPushforward X ⋙ moduleSpecΓFunctor).map f (toSpecAGlobalSection X F s) =
      toSpecAGlobalSection X G (SheafOfModules.sectionsMap f s) := by
  exact (congrArg (fun t ↦ t.val (op (specAGlobalEtale X)))
    (toSpec_moduleDirectImageSection_naturality X (toSpecGamma X) f s)).symm

/-- Forget the module structure and lift only the underlying carriers to the site universe. -/
private abbrev toSpecLargeTypeSheaf : X.Modules ⥤ Sheaf (smallEtaleTopology X) (Type (u + 1)) :=
  SheafOfModules.toSheaf (structureSheaf X) ⋙
    sheafCompose (smallEtaleTopology X)
      SheafOfModules.PullbackExactness.largeForget.{u, u + 1}

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting and lifting commute with filtered module-sheaf colimits because they
commute with presheaf colimits and the specified sheafification localization. -/
private theorem toSpecLargeTypeSheaf_preservesFilteredColimits {I : Type u} [SmallCategory I] [IsFiltered I] :
    PreservesColimitsOfShape I (toSpecLargeTypeSheaf X) := by
  let J := smallEtaleTopology X
  let R := structureSheaf X
  let V := SheafOfModules.PullbackExactness.largeForget.{u, u + 1}
  let L : PresheafOfModules.{u} R.obj ⥤ X.Modules :=
    PresheafOfModules.sheafification (𝟙 R.obj)
  letI : J.PreservesSheafification V :=
    SheafOfModules.PullbackExactness.largeForget_preservesSheafification.{u + 1, u, u} J
  letI : PreservesColimitsOfShape I
      (PresheafOfModules.toPresheaf R.obj ⋙ presheafToSheaf J AddCommGrpCat.{u} ⋙
        sheafCompose J V) :=
    preservesColimitsOfShape_of_natIso
      (Functor.isoWhiskerLeft (PresheafOfModules.toPresheaf R.obj)
        (sheafComposeNatIso J V (sheafificationAdjunction J AddCommGrpCat.{u})
          (sheafificationAdjunction J (Type (u + 1)))))
  letI : PreservesColimitsOfShape I (L ⋙ toSpecLargeTypeSheaf X) := by
    change PreservesColimitsOfShape I
      (PresheafOfModules.toPresheaf.{u} R.obj ⋙ presheafToSheaf J AddCommGrpCat.{u} ⋙
        sheafCompose J V)
    infer_instance
  constructor
  intro F
  let P := F ⋙ SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
  letI : PreservesColimit (P ⋙ L) (toSpecLargeTypeSheaf X) :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves L (colimit.isColimit P))
      (isColimitOfPreserves (L ⋙ toSpecLargeTypeSheaf X) (colimit.isColimit P))
  let e : F ≅ P ⋙ L := (Functor.rightUnitor F).symm ≪≫ Functor.isoWhiskerLeft F
    (asIso (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)).counit).symm
  exact preservesColimit_of_iso_diagram (toSpecLargeTypeSheaf X) e.symm


/-- Pointwise `down` and `up` identify the lifted compatible families with the original ones. -/
private def toSpecLiftedSectionEquiv (F : X.Modules) :
    ((toSpecLargeTypeSheaf X).obj F).obj.sections ≃ F.sections where
  toFun t := ⟨fun U ↦ (t.val U).down, fun {U V} f ↦ congrArg ULift.down (t.property f)⟩
  invFun t := ⟨fun U ↦ ULift.up (t.val U), fun {U V} f ↦ congrArg ULift.up (t.property f)⟩
  left_inv t := by apply Subtype.ext; funext U; rfl
  right_inv t := by apply Subtype.ext; funext U; rfl

set_option backward.isDefEq.respectTransparency false in
/-- The natural comparison uses the actual section maps, followed by the literal carrier lift. -/
private def toSpecAGlobalSectionsTypeIso :
    toSpecLargeTypeSheaf X ⋙ sheafToPresheaf (smallEtaleTopology X) (Type (u + 1)) ⋙
        Functor.sectionsFunctor _ ≅
      (toSpecAPushforward X ⋙ moduleSpecΓFunctor) ⋙
        forget (ModuleCat.{u} (globalSectionsRing X)) ⋙ uliftFunctor.{u + 1, u} :=
  NatIso.ofComponents (fun F ↦
    ((toSpecLiftedSectionEquiv X F).trans
      ((toSpecAGlobalSectionsEquiv X F).trans
        { toFun := ULift.up
          invFun := ULift.down
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })).toIso) (by
    intro F G f
    ext s
    apply ULift.ext
    exact (toSpecAGlobalSection_naturality X f (toSpecLiftedSectionEquiv X F s)).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero qcqs filtered-colimit theorem, transported from the étale
quasi-compact test set to the actual absolute direct-image composite. -/
theorem toSpecAPushforward_preservesFilteredColimits_qcqs
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X]
    (I : Type u) [SmallCategory I] [IsFiltered I] :
    PreservesColimitsOfShape I (toSpecAPushforward X ⋙ moduleSpecΓFunctor) := by
  let J := smallEtaleTopology X
  let Γ := Sheaf.Γ J (Type (u + 1))
  letI : PreservesColimitsOfShape I (toSpecLargeTypeSheaf X) := toSpecLargeTypeSheaf_preservesFilteredColimits X
  letI : PreservesFilteredColimitsOfSize.{u, u} Γ :=
    preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1} Γ
  letI : PreservesColimitsOfShape I
      (toSpecLargeTypeSheaf X ⋙ sheafToPresheaf J (Type (u + 1)) ⋙ Functor.sectionsFunctor _) :=
    preservesColimitsOfShape_of_natIso
      (Functor.isoWhiskerLeft (toSpecLargeTypeSheaf X) (Sheaf.ΓNatIsoSectionsFunctor J))
  letI : PreservesColimitsOfShape I
      ((toSpecAPushforward X ⋙ moduleSpecΓFunctor) ⋙
        forget (ModuleCat.{u} (globalSectionsRing X)) ⋙ uliftFunctor.{u + 1, u}) :=
    preservesColimitsOfShape_of_natIso (toSpecAGlobalSectionsTypeIso X)
  exact preservesColimitsOfShape_of_reflects_of_preserves
    (toSpecAPushforward X ⋙ moduleSpecΓFunctor)
    (forget (ModuleCat.{u} (globalSectionsRing X)) ⋙ uliftFunctor.{u + 1, u})


end FilteredSections

/-! An additive functor preserves finite coproducts. The following cocone argument
assembles their images along the filtered diagram of finite subsets. -/
namespace ToSpecFiniteSubcoproducts
open CoproductsFromFiniteFiltered
noncomputable section
universe w v₁ v₂ u₁ u₂
set_option backward.isDefEq.respectTransparency false

variable {C : Type u₁} [Category.{v₁} C] [HasFiniteCoproducts C]
  {D : Type u₂} [Category.{v₂} D]
  {I : Type w} [HasColimitsOfShape (Finset (Discrete I)) C]
  (G : C ⥤ D) [PreservesFiniteCoproducts G]
  (f : I → C) [HasCoproduct f]
  [PreservesColimit (liftToFinsetObj (Discrete.functor f)) G]

private def finiteDesc (s : Cofan (fun i ↦ G.obj (f i))) (t : Finset (Discrete I)) :
    G.obj (∐ fun j : t ↦ f j.val.as) ⟶ s.pt :=
  (isColimitOfHasCoproductOfPreservesColimit G (fun j : t ↦ f j.val.as)).desc
    (Cofan.mk s.pt (fun j ↦ s.inj j.val.as))

omit [HasColimitsOfShape (Finset (Discrete I)) C] [HasCoproduct f]
  [PreservesColimit (liftToFinsetObj (Discrete.functor f)) G] in
private theorem finiteDesc_fac (s : Cofan (fun i ↦ G.obj (f i)))
    (t : Finset (Discrete I)) (j : t) :
    G.map (Sigma.ι (fun j : t ↦ f j.val.as) j) ≫ finiteDesc G f s t =
      s.inj j.val.as :=
  (isColimitOfHasCoproductOfPreservesColimit G (fun j : t ↦ f j.val.as)).fac
    (Cofan.mk s.pt (fun j ↦ s.inj j.val.as)) ⟨j⟩

private def finiteDescCocone (s : Cofan (fun i ↦ G.obj (f i))) :
    Cocone (liftToFinsetObj (Discrete.functor f) ⋙ G) where
  pt := s.pt
  ι := {
    app := finiteDesc G f s
    naturality := by
      intro t t' h
      apply (isColimitOfHasCoproductOfPreservesColimit G (fun j : t ↦ f j.val.as)).hom_ext
      rintro ⟨j⟩
      change G.map (Sigma.ι _ j) ≫ G.map _ ≫ finiteDesc G f s t' = _
      rw [← G.map_comp_assoc]
      simp only [liftToFinsetObj_map, Sigma.ι_desc]
      change G.map (Sigma.ι (fun x : t' ↦ f x.val.as)
        ⟨j.val, h.down.down j.property⟩) ≫ finiteDesc G f s t' =
        G.map (Sigma.ι (fun x : t ↦ f x.val.as) j) ≫ finiteDesc G f s t ≫ 𝟙 s.pt
      rw [Category.comp_id]
      exact (finiteDesc_fac G f s t' ⟨j.val, h.down.down j.property⟩).trans
        (finiteDesc_fac G f s t j).symm }

private def mappedCofanIsColimit :
    IsColimit (Cofan.mk (G.obj (∐ f)) (fun i ↦ G.map (Sigma.ι f i))) := by
  classical
  let hc := isColimitOfPreserves G (isColimitFiniteSubproductsCocone f)
  refine { desc := fun s ↦ hc.desc (finiteDescCocone G f s)
           fac := ?_
           uniq := ?_ }
  · intro s i
    let t : Finset (Discrete I) := {i}
    let j : t := ⟨i, Finset.mem_singleton_self _⟩
    change G.map (Sigma.ι f i.as) ≫ hc.desc (finiteDescCocone G f s) = s.ι.app i
    calc
      _ = G.map (Sigma.ι (fun j : t ↦ f j.val.as) j) ≫
          G.map ((finiteSubcoproductsCocone f).ι.app t) ≫
            hc.desc (finiteDescCocone G f s) := by
        rw [← G.map_comp_assoc]
        simp only [finiteSubcoproductsCocone_ι_app, Sigma.ι_desc]
        rfl
      _ = G.map (Sigma.ι (fun j : t ↦ f j.val.as) j) ≫ finiteDesc G f s t := by
        exact congrArg (fun k ↦ G.map (Sigma.ι (fun j : t ↦ f j.val.as) j) ≫ k)
          (hc.fac (finiteDescCocone G f s) t)
      _ = _ := finiteDesc_fac G f s t j
  · intro s m hm
    apply hc.hom_ext
    intro t
    calc
      _ = finiteDesc G f s t := by
        apply (isColimitOfHasCoproductOfPreservesColimit G
          (fun j : t ↦ f j.val.as)).hom_ext
        rintro ⟨j⟩
        change G.map (Sigma.ι (fun x : t ↦ f x.val.as) j) ≫
          G.map ((finiteSubcoproductsCocone f).ι.app t) ≫ m =
            G.map (Sigma.ι (fun x : t ↦ f x.val.as) j) ≫ finiteDesc G f s t
        rw [← G.map_comp_assoc]
        simp only [finiteSubcoproductsCocone_ι_app, Sigma.ι_desc]
        exact (hm ⟨j.val.as⟩).trans (finiteDesc_fac G f s t j).symm
      _ = _ := (hc.fac (finiteDescCocone G f s) t).symm

private theorem preservesCoproduct : PreservesColimit (Discrete.functor f) G := by
  apply preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct f)
  exact (isColimitMapCoconeCofanMkEquiv G f (fun i ↦ Sigma.ι f i)).symm
    (mappedCofanIsColimit G f)

end
end ToSpecFiniteSubcoproducts

set_option backward.isDefEq.respectTransparency false in
/-- Finite direct sums are preserved by additivity of each actual direct-image factor. -/
private theorem toSpecAGlobalSections_additive {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (toSpecAPushforward X ⋙ moduleSpecΓFunctor (R := globalSectionsRing X)).Additive :=
  by
    letI : (Modules.pushforward (toSpecGamma X)).Additive :=
      RingedSite.ToposHom.modulePushforward_additive (ringedToposHom (toSpecGamma X))
    letI : ((schemeEtaleRingedHom (specGammaOver X)).modulePushforward.{u}).Additive :=
      { map_add := by intros; rfl }
    letI : ((smallEtaleToOpensRingedHom (specGammaOver X).left).modulePushforward.{u}).Additive :=
      { map_add := by intros; rfl }
    letI : (opensToSchemeModules (specGammaOver X).left).Additive :=
      { map_add := by intros; rfl }
    letI : (Modules.toScheme (specGammaOver X)).Additive := by
      unfold Modules.toScheme
      infer_instance
    letI : (Scheme.Modules.pushforward (specGamma_fst X)).Additive := inferInstance
    letI : (moduleSpecΓFunctor (R := globalSectionsRing X)).Additive :=
      { map_add := by intros; rfl }
    constructor
    intro M N g h
    change (moduleSpecΓFunctor (R := globalSectionsRing X)).map
      ((Scheme.Modules.pushforward (specGamma_fst X)).map
        ((Modules.toScheme (specGammaOver X)).map
          ((Modules.pushforward (toSpecGamma X)).map (g + h)))) = _
    rw [Functor.map_add (Modules.pushforward (toSpecGamma X)),
      Functor.map_add (Modules.toScheme (specGammaOver X)),
      Functor.map_add (Scheme.Modules.pushforward (specGamma_fst X)),
      Functor.map_add (moduleSpecΓFunctor (R := globalSectionsRing X))]
    rfl


/-! The qcqs direct-sum certificate is stated for the actual composite used by
`moduleGlobalSectionsFunctor`.  The index is kept in the scheme universe; larger
indices are handled downstream only when the corresponding coproduct instances exist. -/
theorem toSpecAPushforward_preservesCoproducts_qcqs
    {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X] (I : Type u) :
    PreservesColimitsOfShape (Discrete I)
      (toSpecAPushforward X ⋙ moduleSpecΓFunctor (R := globalSectionsRing X)) := by
  let Γ := toSpecAPushforward X ⋙ moduleSpecΓFunctor (R := globalSectionsRing X)
  letI : Γ.Additive := toSpecAGlobalSections_additive X
  letI : PreservesColimitsOfShape (Finset (Discrete I)) Γ :=
    toSpecAPushforward_preservesFilteredColimits_qcqs X (Finset (Discrete I))
  letI (f : I → X.Modules) : PreservesColimit (Discrete.functor f) Γ :=
    ToSpecFiniteSubcoproducts.preservesCoproduct Γ f
  exact preservesColimitsOfShape_of_discrete Γ

private theorem tensorOXSectionsUnit_map_add {S : Scheme.{u}} (X : AlgebraicSpace S)
    (M : ModuleCat.{u} (globalSectionsRing X)) (m n : M) :
    toSpecAGlobalSection X (tensorOX X M) (tensorOXUnitSection X M (m + n)) =
      toSpecAGlobalSection X (tensorOX X M) (tensorOXUnitSection X M m) +
      toSpecAGlobalSection X (tensorOX X M) (tensorOXUnitSection X M n) :=
  sorry

private theorem tensorOXSectionsUnit_map_smul {S : Scheme.{u}} (X : AlgebraicSpace S)
    (M : ModuleCat.{u} (globalSectionsRing X)) (r : globalSectionsRing X) (m : M) :
    toSpecAGlobalSection X (tensorOX X M) (tensorOXUnitSection X M (r • m)) =
      r • toSpecAGlobalSection X (tensorOX X M) (tensorOXUnitSection X M m) :=
  sorry

/-- The canonical A-linear comparison m maps to the compatible sections
1 tensor m, followed by actual direct image to Spec A and top-open evaluation. -/
noncomputable def tensorOXSectionsUnit {S : Scheme.{u}} (X : AlgebraicSpace S)
    (M : ModuleCat.{u} (globalSectionsRing X)) :
    M ⟶ moduleGlobalSections X (tensorOX X M) :=
  @ModuleCat.ofHom (globalSectionsRing X) _ M (moduleGlobalSections X (tensorOX X M))
    M.isAddCommGroup M.isModule
    (moduleGlobalSections X (tensorOX X M)).isAddCommGroup
    (moduleGlobalSections X (tensorOX X M)).isModule
    { toFun := fun m ↦ toSpecAGlobalSection X (tensorOX X M) (tensorOXUnitSection X M m)
      map_add' := by exact tensorOXSectionsUnit_map_add X M
      map_smul' := by exact tensorOXSectionsUnit_map_smul X M }

/-- The section comparison evaluates a module element by taking its canonical
associated-module section and applying absolute direct image. -/
theorem tensorOXSectionsUnit_apply {S : Scheme.{u}} (X : AlgebraicSpace S)
    (M : ModuleCat.{u} (globalSectionsRing X)) (m : M) :
    (tensorOXSectionsUnit X M).hom m =
      toSpecAGlobalSection X (tensorOX X M) (tensorOXUnitSection X M m) :=
  rfl

/-- The comparison tilde M to p_*(M tensor O_X) is the transpose of the
specified section map under Mathlib's proved tilde-global-sections adjunction. -/
noncomputable def tensorOXPushforwardUnit {S : Scheme.{u}} (X : AlgebraicSpace S)
    (M : ModuleCat.{u} (globalSectionsRing X)) :
    ((AlgebraicGeometry.tilde.functor (globalSectionsRing X)).obj M) ⟶ (toSpecAPushforward X).obj (tensorOX X M) :=
  ((AlgebraicGeometry.tilde.adjunction (R := globalSectionsRing X)).homEquiv M
    ((toSpecAPushforward X).obj (tensorOX X M))).symm (tensorOXSectionsUnit X M)

end AlgebraicGeometry.AlgebraicSpace
