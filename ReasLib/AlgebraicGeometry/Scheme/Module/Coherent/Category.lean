module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Subquotient
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FiniteTypeGeneration
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteType.FilteredColimit
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure

/-!
# The Category of Coherent Quasicoherent Modules

Coherent quasicoherent modules on a scheme form an object property. On a locally Noetherian
scheme this property is a Serre class, and on a Noetherian scheme it admits epi lifts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.QCoh

open Scheme.Modules

attribute [local instance] IsFiltered.isConnected

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The arrows whose images are used: the specified inclusions followed by `f`. -/
noncomputable def finiteTypeQuasiCoherentCompositeDiagram
    {X : Scheme.{u}} (F M : X.Modules) (f : F ⟶ M) :
    FiniteTypeQuasiCoherentIndex F ⥤ Arrow X.Modules where
  obj G := Arrow.mk (G.val.arrow ≫ f)
  map {G H} h := Arrow.homMk (Subobject.ofLE G.val H.val (leOfHom h)) (𝟙 M)
    (by
      change Subobject.ofLE G.val H.val (leOfHom h) ≫ H.val.arrow ≫ f =
        (G.val.arrow ≫ f) ≫ 𝟙 M
      rw [← Category.assoc, Subobject.ofLE_arrow, Category.comp_id])
  map_id G := by
    apply Arrow.hom_ext
    · exact Subobject.ofLE_refl G.val
    · rfl
  map_comp {G H K} h k := by
    apply Arrow.hom_ext
    · exact (Subobject.ofLE_comp_ofLE G.val H.val K.val (leOfHom h) (leOfHom k)).symm
    · exact (Category.id_comp (𝟙 M)).symm

/-- The actual images of the specified composites, with their induced transition maps. -/
noncomputable def finiteTypeQuasiCoherentImageDiagram
    {X : Scheme.{u}} (F M : X.Modules) (f : F ⟶ M) :
    FiniteTypeQuasiCoherentIndex F ⥤ X.Modules :=
  finiteTypeQuasiCoherentCompositeDiagram F M f ⋙ Abelian.im

/-- The canonical cocone of image inclusions, with vertex the target of `f`. -/
noncomputable def finiteTypeQuasiCoherentImageCocone
    {X : Scheme.{u}} (F M : X.Modules) (f : F ⟶ M) :
    Limits.Cocone (finiteTypeQuasiCoherentImageDiagram F M f) where
  pt := M
  ι :=
    { app := fun G => Abelian.image.ι (G.val.arrow ≫ f)
      naturality := by
        intro G H h
        dsimp [finiteTypeQuasiCoherentImageDiagram, finiteTypeQuasiCoherentCompositeDiagram,
          Abelian.im]
        simp only [Limits.kernel.lift_ι] }

@[simp] theorem finiteTypeQuasiCoherentImageCocone_ι_app
    {X : Scheme.{u}} (F M : X.Modules) (f : F ⟶ M)
    (G : FiniteTypeQuasiCoherentIndex F) :
    (finiteTypeQuasiCoherentImageCocone F M f).ι.app G =
      Abelian.image.ι (G.val.arrow ≫ f) := rfl

/-- Each image is a finite-type quasi-coherent module, by quotient closure. -/
theorem finiteTypeQuasiCoherentImageDiagram_properties
    {X : Scheme.{u}} (F M : X.Modules) [M.IsQuasicoherent] (f : F ⟶ M)
    (G : FiniteTypeQuasiCoherentIndex F) :
    ((finiteTypeQuasiCoherentImageDiagram F M f).obj G).IsQuasicoherent ∧
      ((finiteTypeQuasiCoherentImageDiagram F M f).obj G).IsFiniteType := by
  letI : (G.val : X.Modules).IsQuasicoherent := G.property.1
  letI : (G.val : X.Modules).IsFiniteType := G.property.2
  exact ⟨inferInstanceAs ((Abelian.image (G.val.arrow ≫ f)).IsQuasicoherent),
    SheafOfModules.isFiniteType_image (G.val.arrow ≫ f)⟩

/-- Transition maps are the inclusions compatible with the image cocone. -/
theorem finiteTypeQuasiCoherentImageDiagram_map_mono
    {X : Scheme.{u}} (F M : X.Modules) (f : F ⟶ M)
    {G H : FiniteTypeQuasiCoherentIndex F} (h : G ⟶ H) :
    Mono ((finiteTypeQuasiCoherentImageDiagram F M f).map h) := by
  letI : Mono ((finiteTypeQuasiCoherentImageCocone F M f).ι.app G) :=
    inferInstanceAs (Mono (Abelian.image.ι (G.val.arrow ≫ f)))
  exact mono_of_mono_fac ((finiteTypeQuasiCoherentImageCocone F M f).w h)

/-- The source diagram maps to its actual image diagram by the canonical image quotients. -/
noncomputable def finiteTypeQuasiCoherentToImage
    {X : Scheme.{u}} (F M : X.Modules) (f : F ⟶ M) :
    finiteTypeQuasiCoherentDiagram F ⟶ finiteTypeQuasiCoherentImageDiagram F M f where
  app G := Abelian.factorThruImage (G.val.arrow ≫ f)
  naturality G H h := by
    apply (cancel_mono (Abelian.image.ι (H.val.arrow ≫ f))).mp
    dsimp [finiteTypeQuasiCoherentImageDiagram, finiteTypeQuasiCoherentCompositeDiagram,
      Abelian.im]
    simp only [Category.assoc, Limits.kernel.lift_ι,
      Category.comp_id, Subobject.ofLE_arrow_assoc]

@[simp] theorem finiteTypeQuasiCoherentImage_factorization
    {X : Scheme.{u}} (F M : X.Modules) (f : F ⟶ M)
    (G : FiniteTypeQuasiCoherentIndex F) :
    (finiteTypeQuasiCoherentToImage F M f).app G ≫
        (finiteTypeQuasiCoherentImageCocone F M f).ι.app G = G.val.arrow ≫ f :=
  Abelian.image.fac _

/-- A small model is justified by the Grothendieck category's well-poweredness.
In particular this does not infer smallness of objects from local smallness of morphisms. -/
theorem finiteTypeQuasiCoherentIndex_small {X : Scheme.{u}} (F : X.Modules) :
    Small.{u} (FiniteTypeQuasiCoherentIndex F) := by
  letI : IsGrothendieckAbelian.{u} X.Modules :=
    SheafOfModules.LargeSite.grothendieck _ X.ringCatSheaf
  infer_instance

/-- Images of the finite-type subobjects exhaust the target of an epimorphism.
The proof uses the colimit of the image diagram, not the source diagram with recomposed legs. -/
theorem finiteTypeQuasiCoherentImageCocone_isColimit
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (F M : X.Modules) [F.IsQuasicoherent] (f : F ⟶ M) [Epi f] :
    Nonempty (Limits.IsColimit (finiteTypeQuasiCoherentImageCocone F M f)) := by
  letI : IsGrothendieckAbelian.{u} X.Modules :=
    SheafOfModules.LargeSite.grothendieck _ X.ringCatSheaf
  letI := finiteTypeQuasiCoherentIndex_small F
  let e := equivSmallModel.{u} (FiniteTypeQuasiCoherentIndex F)
  letI : IsFiltered (SmallModel.{u} (FiniteTypeQuasiCoherentIndex F)) :=
    IsFiltered.of_equivalence e
  let D := e.inverse ⋙ finiteTypeQuasiCoherentImageDiagram F M f
  let c := (finiteTypeQuasiCoherentImageCocone F M f).whisker e.inverse
  let q : Limits.colimit D ⟶ M := Limits.colimit.desc D c
  letI : Mono q := by
    let α := c.ι
    haveI : ∀ j, Mono (α.app j) := fun j =>
      inferInstanceAs (Mono (Abelian.image.ι _))
    haveI := NatTrans.mono_of_mono_app α
    exact Limits.colim.map_mono' α (Limits.colimit.isColimit D)
      (Limits.isColimitConstCocone _ M) q (by
        intro j
        change Limits.colimit.ι D j ≫ q = c.ι.app j ≫ 𝟙 M
        exact (Limits.colimit.ι_desc c j).trans (Category.comp_id (c.ι.app j)).symm)
  let cF := (finiteTypeQuasiCoherentCocone F).whisker e.inverse
  let hF : Limits.IsColimit cF :=
    (Functor.Final.isColimitWhiskerEquiv e.inverse _).symm
      (finiteTypeQuasiCoherentCoconeIsColimit F)
  let t : Limits.Cocone (e.inverse ⋙ finiteTypeQuasiCoherentDiagram F) :=
    { pt := Limits.colimit D
      ι := Functor.whiskerLeft e.inverse (finiteTypeQuasiCoherentToImage F M f) ≫
        (Limits.colimit.cocone D).ι }
  have hfac : hF.desc t ≫ q = f := by
    apply hF.hom_ext
    intro j
    rw [hF.fac_assoc]
    dsimp [t]
    rw [Category.assoc, Limits.colimit.ι_desc]
    exact Abelian.image.fac _
  letI : Epi q := epi_of_epi_fac hfac
  letI : IsIso ((Limits.colimit.isColimit D).desc c) := isIso_of_mono_of_epi q
  exact ⟨Functor.Final.isColimitWhiskerEquiv e.inverse _
    (Limits.colimit.isColimit D).ofPointIso⟩

/-- Finite-type extraction from the actual image cocone. -/
@[stacks 01BB "image cocone extraction"]
theorem exists_epi_finiteTypeQuasiCoherentImage
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (F M : X.Modules) [F.IsQuasicoherent] [M.IsQuasicoherent]
    [M.IsFiniteType] (f : F ⟶ M) [Epi f] :
    ∃ G : FiniteTypeQuasiCoherentIndex F, Epi (G.val.arrow ≫ f) := by
  letI := finiteTypeQuasiCoherentIndex_small F
  let e := equivSmallModel.{u} (FiniteTypeQuasiCoherentIndex F)
  letI : IsFiltered (SmallModel.{u} (FiniteTypeQuasiCoherentIndex F)) :=
    IsFiltered.of_equivalence e
  obtain ⟨hc⟩ := finiteTypeQuasiCoherentImageCocone_isColimit F M f
  letI : ((finiteTypeQuasiCoherentImageCocone F M f).whisker e.inverse).pt.IsFiniteType :=
    inferInstanceAs M.IsFiniteType
  obtain ⟨i, hi⟩ := SheafOfModules.IsFiniteType.FilteredColimit.exists_epi_app
    (e.inverse ⋙ finiteTypeQuasiCoherentImageDiagram F M f)
    ((Functor.Final.isColimitWhiskerEquiv e.inverse _).symm hc)
  letI : Epi (Abelian.image.ι ((e.inverse.obj i).val.arrow ≫ f)) := hi
  refine ⟨e.inverse.obj i, ?_⟩
  rw [← Abelian.image.fac ((e.inverse.obj i).val.arrow ≫ f)]
  infer_instance

/-- The object property of coherent quasicoherent modules on a scheme. -/
abbrev isCoherent (X : Scheme.{u}) : ObjectProperty (Scheme.QCoh X) :=
  (SheafOfModules.isCoherent X.ringCatSheaf).inverseImage (Scheme.QCoh.inclusion X)

namespace isCoherent

/-- A quasicoherent module is in `isCoherent X` exactly when its underlying module sheaf is
coherent. -/
theorem mem_iff (X : Scheme.{u}) (F : Scheme.QCoh X) :
    isCoherent X F ↔ F.obj.IsCoherent := Iff.rfl

/-- On a locally Noetherian scheme, coherent quasicoherent modules form a Serre class. -/
instance isSerreClass (X : Scheme.{u}) [IsLocallyNoetherian X] :
    (isCoherent X).IsSerreClass := by
  letI : Limits.PreservesFiniteLimits (QCoh.inclusion X) :=
    ObjectProperty.IsWeakSerreClass.Inclusion.preservesFiniteLimits
      (Scheme.quasiCoherentModuleProperty X)
  letI : Limits.PreservesFiniteColimits (QCoh.inclusion X) :=
    ObjectProperty.IsWeakSerreClass.Inclusion.preservesFiniteColimits
      (Scheme.quasiCoherentModuleProperty X)
  letI : (QCoh.inclusion X).PreservesZeroMorphisms := inferInstance
  letI : (QCoh.inclusion X).PreservesEpimorphisms :=
    CategoryTheory.NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels
      (QCoh.inclusion X)
  refine { exists_zero := ?_, prop_of_mono := ?_, prop_of_epi := ?_, prop_X₂_of_shortExact := ?_ }
  · letI : (SheafOfModules.isCoherent X.ringCatSheaf).IsWeakSerreClass := inferInstance
    letI : (Scheme.quasiCoherentModuleProperty X).IsWeakSerreClass := inferInstance
    letI : (Scheme.quasiCoherentModuleProperty X).ContainsZero := inferInstance
    obtain ⟨Z, hZ, hZc⟩ :=
      (SheafOfModules.isCoherent X.ringCatSheaf).exists_prop_of_containsZero
    obtain ⟨Q, hQ, hQq⟩ :=
      (Scheme.quasiCoherentModuleProperty X).exists_prop_of_containsZero
    letI : Z.IsCoherent := hZc
    have hQc : Q.IsCoherent := SheafOfModules.IsCoherent.of_iso (hZ.iso hQ)
    let Z' : Scheme.QCoh X := ⟨Q, hQq⟩
    have hZ' : IsZero Z' :=
      IsZero.of_full_of_faithful_of_isZero (QCoh.inclusion X) Z' hQ
    exact ⟨Z', hZ', hQc⟩
  · intro F G f hf hG
    letI : Mono ((QCoh.inclusion X).map f) := inferInstance
    let I : Subobject G.obj := Subobject.mk ((QCoh.inclusion X).map f)
    have hIq : (I : X.Modules).IsQuasicoherent :=
      (Scheme.quasiCoherentModuleProperty X).prop_of_iso
        (Subobject.underlyingIso ((QCoh.inclusion X).map f)).symm F.property
    letI : (I : X.Modules).IsQuasicoherent := hIq
    letI : G.obj.IsCoherent := (mem_iff X G).mp hG
    letI : (I : X.Modules).IsCoherent :=
      Scheme.Modules.isCoherent_subobject_of_isQuasicoherent G.obj I
    exact (mem_iff X F).mpr
      (SheafOfModules.IsCoherent.of_iso (Subobject.underlyingIso
        ((QCoh.inclusion X).map f)))
  · intro F G f hf hF
    letI : Epi ((QCoh.inclusion X).map f) := inferInstance
    letI : F.obj.IsCoherent := (mem_iff X F).mp hF
    letI : G.obj.IsQuasicoherent := G.property
    exact (mem_iff X G).mpr
      (Scheme.Modules.isCoherent_of_epi_from_coherent
        (ℱ := F.obj) (𝒢 := G.obj) ((QCoh.inclusion X).map f))
  · intro S hS h₁ h₃
    letI : S.X₁.obj.IsCoherent := (mem_iff X S.X₁).mp h₁
    letI : S.X₃.obj.IsCoherent := (mem_iff X S.X₃).mp h₃
    have hmap : (S.map (QCoh.inclusion X)).ShortExact :=
      hS.map_of_exact (QCoh.inclusion X)
    letI : (S.map (QCoh.inclusion X)).X₁.IsCoherent := by
      change S.X₁.obj.IsCoherent
      infer_instance
    letI : (S.map (QCoh.inclusion X)).X₃.IsCoherent := by
      change S.X₃.obj.IsCoherent
      infer_instance
    exact (mem_iff X S.X₂).mpr
      (SheafOfModules.IsCoherent.middle_of_shortExact hmap)

/-- On a Noetherian scheme, epimorphisms onto coherent quasicoherent modules admit coherent
subobjects that remain epimorphic. -/
theorem hasEpiLift_via_finiteTypeImage (X : Scheme.{u}) [IsNoetherian X] :
    (isCoherent X).HasEpiLift := by
  constructor
  intro G F f hf
  letI : Epi f := hf
  letI : G.obj.IsQuasicoherent := G.property
  letI : F.obj.obj.IsQuasicoherent := F.obj.property
  have hF : F.obj.obj.IsCoherent := (mem_iff X F.obj).mp F.property
  have hFt := (isCoherent_iff_isQuasicoherent_and_isFiniteType F.obj.obj).mp hF
  letI : F.obj.obj.IsFiniteType := hFt.2
  letI : Epi ((inclusion X).map f) := inferInstance
  obtain ⟨H, hH⟩ := exists_epi_finiteTypeQuasiCoherentImage
    G.obj F.obj.obj ((inclusion X).map f)
  let H' : Scheme.QCoh X := ⟨(H.val : X.Modules), H.property.1⟩
  have hHc : isCoherent X H' := (mem_iff X H').mpr
    ((isCoherent_iff_isQuasicoherent_and_isFiniteType _).mpr H.property)
  let i : H' ⟶ G := ObjectProperty.homMk H.val.arrow
  haveI : Mono i := (inclusion X).mono_of_mono_map (by
    change Mono H.val.arrow
    infer_instance)
  haveI : Epi (i ≫ f) := (inclusion X).epi_of_epi_map (by
    exact hH)
  exact ⟨⟨H', hHc⟩, i, inferInstance, inferInstance⟩

instance hasEpiLift (X : Scheme.{u}) [IsNoetherian X] :
    (isCoherent X).HasEpiLift := hasEpiLift_via_finiteTypeImage X

end isCoherent

end AlgebraicGeometry.Scheme.QCoh
