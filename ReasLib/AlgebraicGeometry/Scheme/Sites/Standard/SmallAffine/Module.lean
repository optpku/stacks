module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Equivalence
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.SmallAffine
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.SmallAffine.Descent
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Colimits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.LocalPresentation
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small

/-!
# Modules on the small affine Zariski and étale sites

This module defines the structure sheaves and the restriction and associated-module functors used
to compare quasi-coherent modules on a scheme with modules on its small affine sites.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Presheaf

noncomputable section

universe u

namespace AlgebraicGeometry.SmallStandardTopology.Affine

/-- The commutative global-functions presheaf on the selected small affine site. -/
def commStructurePresheaf (τ : SmallStandardTopology) (S : Scheme.{u}) :
    (site τ S)ᵒᵖ ⥤ CommRingCat.{u} :=
  (toOver τ S).op ⋙ (Over.forget S).op ⋙ Scheme.Γ

/-- The affine commutative structure presheaf is the global-functions presheaf of the canonical
functor to `Over S`. -/
theorem commStructurePresheaf_spec (τ : SmallStandardTopology) (S : Scheme.{u}) :
    commStructurePresheaf τ S =
      (toOver τ S).op ⋙ (Over.forget S).op ⋙ Scheme.Γ := sorry

/-- The underlying ring-valued structure presheaf on the selected small affine site. -/
abbrev structurePresheaf (τ : SmallStandardTopology) (S : Scheme.{u}) :
    (site τ S)ᵒᵖ ⥤ RingCat.{u} :=
  ringPresheafOfComm (commStructurePresheaf τ S)

/-- The affine ring presheaf is obtained by forgetting commutativity. -/
theorem structurePresheaf_spec (τ : SmallStandardTopology) (S : Scheme.{u}) :
    structurePresheaf τ S = ringPresheafOfComm (commStructurePresheaf τ S) := sorry

/-- The affine global-functions presheaf satisfies the sheaf condition. -/
theorem structurePresheaf_isSheaf (τ : SmallStandardTopology) (S : Scheme.{u}) :
    Presheaf.IsSheaf (topology τ S) (structurePresheaf τ S) := sorry

/-- The ring-valued structure sheaf on the selected small affine site. -/
noncomputable def structureSheaf (τ : SmallStandardTopology) (S : Scheme.{u}) :
    Sheaf (topology τ S) RingCat.{u} :=
  ⟨structurePresheaf τ S, structurePresheaf_isSheaf τ S⟩

/-- The underlying presheaf of the affine structure sheaf is the affine global-functions
presheaf. -/
theorem structureSheaf_obj (τ : SmallStandardTopology) (S : Scheme.{u}) :
    (structureSheaf τ S).obj = structurePresheaf τ S := sorry

/-- The restricted full-small-site structure sheaf agrees with the affine structure sheaf. -/
theorem structureSheaf_eq_restriction (τ : SmallStandardTopology) (S : Scheme.{u}) :
    structureSheaf τ S =
      ((inclusion τ S).sheafPushforwardContinuous RingCat.{u}
        (topology τ S) (τ.topology S)).obj
          (Scheme.AssociatedModule.smallStructureSheaf τ S) := sorry

/-- The canonical structure-ring map used to restrict module sheaves to the selected affine
site. Its underlying presheaf map is the identity. -/
noncomputable def restrictionStructureMap
    (τ : SmallStandardTopology) (S : Scheme.{u}) :
    structureSheaf τ S ⟶
      ((inclusion τ S).sheafPushforwardContinuous RingCat.{u}
        (topology τ S) (τ.topology S)).obj
          (Scheme.AssociatedModule.smallStructureSheaf τ S) :=
  ⟨𝟙 _⟩

/-- The affine restriction structure map agrees with transport along the canonical
identification of structure sheaves. -/
theorem restrictionStructureMap_def
    (τ : SmallStandardTopology) (S : Scheme.{u}) :
    restrictionStructureMap τ S = eqToHom (structureSheaf_eq_restriction τ S) := sorry

/-- Bundle a module presheaf satisfying the sheaf condition as a module sheaf on the selected
affine site. -/
def asSheaf (τ : SmallStandardTopology) (S : Scheme.{u})
    (F : PresheafOfModules.{u} (structurePresheaf τ S))
    (hF : Presheaf.IsSheaf (topology τ S) F.presheaf) :
    SheafOfModules (structureSheaf τ S) :=
  ⟨F, hF⟩

/-- Forgetting the sheaf proof from `asSheaf` recovers the original module presheaf. -/
theorem asSheaf_val (τ : SmallStandardTopology) (S : Scheme.{u})
    (F : PresheafOfModules.{u} (structurePresheaf τ S))
    (hF : Presheaf.IsSheaf (topology τ S) F.presheaf) :
    (asSheaf τ S F hF).val = F := sorry

/-- Both affine presentations are essentially `u`-small: the Zariski
presentation only lifts the objects of the small category of affine opens,
while the étale presentation is Mathlib's essentially small affine site. -/
instance siteEssentiallySmall (τ : SmallStandardTopology) (S : Scheme.{u}) :
    EssentiallySmall.{u} (site τ S) := by
  cases τ with
  | zariski =>
    exact essentiallySmall_of_fully_faithful
      (Cat.ObjULift.down.{u, u, u + 1} S.smallAffineZariskiSite)
  | etale =>
    change EssentiallySmall.{u} S.AffineEtale
    infer_instance

/-- Slicing an essentially small affine presentation remains essentially small. -/
instance overSiteEssentiallySmall (τ : SmallStandardTopology) (S : Scheme.{u})
    (U : site τ S) : EssentiallySmall.{u} (Over U) := by
  change EssentiallySmall.{u} (CostructuredArrow (𝟭 (site τ S)) U)
  infer_instance

/-- Slice sites of the selected affine topology support composition with the ring-to-additive-group
forgetful functor. -/
instance overHasSheafCompose (τ : SmallStandardTopology) (S : Scheme.{u})
    (U : site τ S) :
    ((topology τ S).over U).HasSheafCompose
      (forget₂ RingCat.{u} AddCommGrpCat.{u}) := by
  exact hasSheafComposeEssentiallySmallSite.{_, _, _, _, _, _, u}
    ((topology τ S).over U) _ _ (forget₂ RingCat.{u} AddCommGrpCat.{u})

/-- The specified small-model reflector on an affine slice. -/
noncomputable def overSheafify (τ : SmallStandardTopology) (S : Scheme.{u})
    (U : site τ S) :
    ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
      Sheaf ((topology τ S).over U) AddCommGrpCat.{u} :=
  smallSheafify _ _

/-- The specified affine-slice reflector is left adjoint to inclusion. -/
noncomputable def overSheafificationAdjunction
    (τ : SmallStandardTopology) (S : Scheme.{u}) (U : site τ S) :
    overSheafify τ S U ⊣ sheafToPresheaf ((topology τ S).over U) AddCommGrpCat.{u} :=
  smallSheafificationAdjunction _ _

/-- Additive sheafification exists on every slice of the selected affine site.
The certificate comes from the specified reflector and adjunction. -/
instance overHasWeakSheafify (τ : SmallStandardTopology) (S : Scheme.{u})
    (U : site τ S) :
    HasWeakSheafify ((topology τ S).over U) AddCommGrpCat.{u} :=
  (overSheafificationAdjunction τ S U).isRightAdjoint

/-- Double slices of the affine presentations remain essentially small. -/
instance overOverSiteEssentiallySmall (τ : SmallStandardTopology) (S : Scheme.{u})
    (U : site τ S) (V : Over U) : EssentiallySmall.{u} (Over V) := by
  change EssentiallySmall.{u} (CostructuredArrow (𝟭 (Over U)) V)
  infer_instance

/-- The specified reflector on a double affine slice. -/
noncomputable def overOverSheafify (τ : SmallStandardTopology) (S : Scheme.{u})
    (U : site τ S) (V : Over U) :
    ((Over V)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
      Sheaf (((topology τ S).over U).over V) AddCommGrpCat.{u} :=
  smallSheafify _ _

/-- The adjunction for the specified double affine slice reflector. -/
noncomputable def overOverSheafificationAdjunction
    (τ : SmallStandardTopology) (S : Scheme.{u}) (U : site τ S) (V : Over U) :
    overOverSheafify τ S U V ⊣
      sheafToPresheaf (((topology τ S).over U).over V) AddCommGrpCat.{u} :=
  smallSheafificationAdjunction _ _

/-- Weak sheafification on a double affine slice comes from its specified adjunction. -/
instance overOverHasWeakSheafify (τ : SmallStandardTopology) (S : Scheme.{u})
    (U : site τ S) (V : Over U) :
    HasWeakSheafify (((topology τ S).over U).over V) AddCommGrpCat.{u} :=
  (overOverSheafificationAdjunction τ S U V).isRightAdjoint

/-- On double affine slices the sheafification equivalences are locally bijective. -/
instance overOverWEqualsLocallyBijective
    (τ : SmallStandardTopology) (S : Scheme.{u}) (U : site τ S) (V : Over U) :
    (((topology τ S).over U).over V).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, u}
    (((topology τ S).over U).over V)

/-- On every affine slice, sheafification equivalences are the locally bijective morphisms. -/
instance overWEqualsLocallyBijective
    (τ : SmallStandardTopology) (S : Scheme.{u}) (U : site τ S) :
    ((topology τ S).over U).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, u}
    ((topology τ S).over U)

/-- Restriction of module sheaves from the selected full small site to its affine subsite. -/
noncomputable def restriction (τ : SmallStandardTopology) (S : Scheme.{u}) :
    SheafOfModules (Scheme.AssociatedModule.smallStructureSheaf τ S) ⥤
      SheafOfModules (structureSheaf τ S) :=
  SheafOfModules.pushforward (restrictionStructureMap τ S)

/-- The underlying module presheaf of affine restriction is the canonical pushforward along the
affine inclusion. -/
theorem restriction_obj_val (τ : SmallStandardTopology) (S : Scheme.{u})
    (M : SheafOfModules (Scheme.AssociatedModule.smallStructureSheaf τ S)) :
    ((restriction τ S).obj M).val =
      (PresheafOfModules.pushforward (restrictionStructureMap τ S).hom).obj M.val := rfl

/-- The actual étale inclusion is a dense subsite, independently of the QCoh comparison. -/
theorem etaleInclusion_isDenseSubsite (S : Scheme.{u}) :
    (inclusion .etale S).IsDenseSubsite (topology .etale S)
      (SmallStandardTopology.etale.topology S) := by
  exact inferInstanceAs ((Scheme.AffineEtale.Spec S).IsDenseSubsite
    (Scheme.AffineEtale.topology S) S.smallEtaleTopology)

/-- The actual affine inclusion remains dense on slices.  Fullness lifts the arrow
from an affine chart to the base of the slice; cover density supplies the charts. -/
theorem etaleOverInclusion_isDenseSubsite (S : Scheme.{u}) (X : site .etale S) :
    (Over.post (X := X) (inclusion .etale S)).IsDenseSubsite
      ((topology .etale S).over X)
      ((SmallStandardTopology.etale.topology S).over ((inclusion .etale S).obj X)) := by
  let G := inclusion .etale S
  let K := SmallStandardTopology.etale.topology S
  letI : G.Full := inferInstanceAs (Scheme.AffineEtale.Spec S).Full
  letI : G.Faithful := inferInstanceAs (Scheme.AffineEtale.Spec S).Faithful
  letI : G.IsDenseSubsite (topology .etale S) K := etaleInclusion_isDenseSubsite S
  letI : (Over.post (X := X) G).IsCoverDense (K.over (G.obj X)) := by
    constructor
    intro T
    rw [GrothendieckTopology.mem_over_iff]
    apply K.superset_covering _ (G.is_cover_of_isCoverDense K T.left)
    rintro W f ⟨⟨i, a, b, hab⟩⟩
    rw [Sieve.overEquiv_iff]
    refine ⟨⟨Over.mk (G.preimage (b ≫ T.hom)),
      Over.homMk a ?_, Over.homMk b ?_, ?_⟩⟩
    · change a ≫ G.map (G.preimage (b ≫ T.hom)) = f ≫ T.hom
      rw [G.map_preimage, ← Category.assoc, hab]
    · change b ≫ T.hom = G.map (G.preimage (b ≫ T.hom))
      rw [G.map_preimage]
    · ext
      exact hab
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro U R
  rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff,
    Sieve.overEquiv_functorPushforward_post]
  exact Functor.functorPushforward_mem_iff (G := G)
    (J := topology .etale S) (K := K)

/-- Restriction on the actual étale slice, with the identity map on coefficient sections. -/
def etaleOverRestriction (S : Scheme.{u}) (X : site .etale S) :
    SheafOfModules.{u} ((Scheme.AssociatedModule.smallStructureSheaf .etale S).over
      ((inclusion .etale S).obj X)) ⥤
    SheafOfModules.{u} ((structureSheaf .etale S).over X) :=
  SheafOfModules.pushforward (F := Over.post (inclusion .etale S)) ⟨𝟙 _⟩

/-- On a slice, restriction still evaluates at the actual affine chart. -/
theorem etaleOverRestriction_obj_sections (S : Scheme.{u}) (X : site .etale S)
    (M : SheafOfModules ((Scheme.AssociatedModule.smallStructureSheaf .etale S).over
      ((inclusion .etale S).obj X))) (U : (Over X)ᵒᵖ) :
    (((etaleOverRestriction S X).obj M).val.obj U : Type u) =
      (M.val.obj ((Over.post (inclusion .etale S)).op.obj U) : Type u) := rfl

/-- The slice restriction of a module morphism has the original component. -/
theorem etaleOverRestriction_map_app_apply (S : Scheme.{u}) (X : site .etale S)
    {M N : SheafOfModules ((Scheme.AssociatedModule.smallStructureSheaf .etale S).over
      ((inclusion .etale S).obj X))} (f : M ⟶ N) (U : (Over X)ᵒᵖ)
    (m : M.val.obj ((Over.post (inclusion .etale S)).op.obj U)) :
    ((etaleOverRestriction S X).map f).val.app U m =
      f.val.app ((Over.post (inclusion .etale S)).op.obj U) m := rfl

/-- Restricting to an affine slice commutes literally with restricting to the affine site. -/
theorem etaleOverRestriction_obj_over (S : Scheme.{u}) (X : site .etale S)
    (M : SheafOfModules (Scheme.AssociatedModule.smallStructureSheaf .etale S)) :
    (etaleOverRestriction S X).obj (M.over ((inclusion .etale S).obj X)) =
      ((restriction .etale S).obj M).over X := rfl

/-- Restriction evaluates the original module at the image affine chart. -/
theorem etaleRestriction_obj_sections (S : Scheme.{u})
    (M : SheafOfModules (Scheme.AssociatedModule.smallStructureSheaf .etale S))
    (U : (site .etale S)ᵒᵖ) :
    (((restriction .etale S).obj M).val.obj U : Type u) =
      (M.val.obj ((inclusion .etale S).op.obj U) : Type u) := rfl

/-- The restriction maps on sections are the original module restriction maps. -/
theorem etaleRestriction_obj_map_apply (S : Scheme.{u})
    (M : SheafOfModules (Scheme.AssociatedModule.smallStructureSheaf .etale S))
    {U V : (site .etale S)ᵒᵖ} (f : U ⟶ V)
    (m : M.val.obj ((inclusion .etale S).op.obj U)) :
    ((restriction .etale S).obj M).val.map f m =
      M.val.map ((inclusion .etale S).op.map f) m := rfl

/-- Restriction of a module morphism is evaluation at the same affine chart. -/
theorem etaleRestriction_map_app_apply (S : Scheme.{u})
    {M N : SheafOfModules (Scheme.AssociatedModule.smallStructureSheaf .etale S)}
    (f : M ⟶ N) (U : (site .etale S)ᵒᵖ)
    (m : M.val.obj ((inclusion .etale S).op.obj U)) :
    ((restriction .etale S).map f).val.app U m =
      f.val.app ((inclusion .etale S).op.obj U) m := rfl

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Additive dense gluing extends affine-slice module morphisms; linearity is checked locally. -/
theorem etaleOverRestriction_full (S : Scheme.{u}) (X : site .etale S) : (etaleOverRestriction S X).Full := by
  let G := Over.post (X := X) (inclusion .etale S)
  let R := (Scheme.AssociatedModule.smallStructureSheaf .etale S).over
    ((inclusion .etale S).obj X)
  let K := (SmallStandardTopology.etale.topology S).over ((inclusion .etale S).obj X)
  letI := etaleOverInclusion_isDenseSubsite S X
  letI : (inclusion .etale S).Full := inferInstanceAs (Scheme.AffineEtale.Spec S).Full
  letI : (inclusion .etale S).Faithful := inferInstanceAs (Scheme.AffineEtale.Spec S).Faithful
  letI : G.Full := inferInstance
  letI : G.IsCoverDense K := Functor.IsDenseSubsite.isCoverDense
    ((topology .etale S).over X) K G
  constructor
  intro M N f
  let a : G.op ⋙ M.val.presheaf ⟶ G.op ⋙ N.val.presheaf :=
    (PresheafOfModules.toPresheaf _).map f.val
  let b : M.val.presheaf ⟶ N.val.presheaf :=
    Functor.IsCoverDense.sheafHom (G := G) (ℱ' := ⟨_, N.isSheaf⟩) a
  have hb : Functor.whiskerLeft G.op b = a :=
    Functor.IsCoverDense.sheafHom_restrict_eq (G := G) (K := K)
      (ℱ := M.val.presheaf) (ℱ' := ⟨_, N.isSheaf⟩) a
  have hlin : ∀ U (r : R.obj.obj U) (m : M.val.obj U), b.app U (r • m) = r • b.app U m := by
    intro U r m
    apply Functor.IsCoverDense.ext G
      ((sheafCompose K (forget AddCommGrpCat.{u})).obj
        ((SheafOfModules.toSheaf _).obj N)) U.unop
    intro V g
    change N.val.map g.op (b.app U (r • m)) =
      N.val.map g.op (r • b.app U m)
    have nat (z : M.val.obj U) :
        N.val.map g.op (b.app U z) = b.app (Opposite.op (G.obj V)) (M.val.map g.op z) :=
      (CategoryTheory.congr_fun (b.naturality g.op) z).symm
    rw [nat, M.val.map_smul, N.val.map_smul, nat]
    have hv := NatTrans.congr_app hb (Opposite.op V)
    change b.app (Opposite.op (G.obj V)) = a.app (Opposite.op V) at hv
    rw [hv]
    exact (f.val.app (Opposite.op V)).hom.map_smul _ _
  refine ⟨⟨PresheafOfModules.homMk b hlin⟩, ?_⟩
  ext V m
  exact CategoryTheory.congr_fun (NatTrans.congr_app hb V) m
set_option maxHeartbeats 1600000 in
/-- The actual affine slice detects equality of module morphisms. -/
theorem etaleOverRestriction_faithful (S : Scheme.{u}) (X : site .etale S) :
    (etaleOverRestriction S X).Faithful := by
  let G := Over.post (X := X) (inclusion .etale S)
  letI := etaleOverInclusion_isDenseSubsite S X
  constructor
  intro M N f g h
  apply (SheafOfModules.toSheaf _).map_injective
  apply (G.sheafPushforwardContinuous AddCommGrpCat.{u}
    ((topology .etale S).over X)
    ((SmallStandardTopology.etale.topology S).over ((inclusion .etale S).obj X))).map_injective
  exact congrArg ((SheafOfModules.toSheaf _).map) h

/-- Affine families covering the terminal sheaf also cover in the full étale site. -/
theorem etaleInclusion_coversTop (S : Scheme.{u}) {I : Type*} (X : I → site .etale S)
    (hX : (topology .etale S).CoversTop X) :
    (SmallStandardTopology.etale.topology S).CoversTop
      (fun i ↦ (inclusion .etale S).obj (X i)) := by
  let G := inclusion .etale S
  let K := SmallStandardTopology.etale.topology S
  letI := etaleInclusion_isDenseSubsite S
  intro W
  apply K.transitive (G.is_cover_of_isCoverDense K W)
  rintro V g ⟨⟨U, a, b, hab⟩⟩
  apply K.superset_covering _ (K.pullback_stable a
    ((Functor.IsDenseSubsite.coverPreserving (topology .etale S) K G).cover_preserve (hX U)))
  rintro Z k ⟨A, v, w, hv, hw⟩
  obtain ⟨i, ⟨v'⟩⟩ := hv
  exact ⟨i, ⟨w ≫ G.map v'⟩⟩

open SheafOfModules CategoryTheory.Limits in
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Lift an affine-slice presentation using the unique lifts of its relation and generator
maps. The cokernel desc is lifted by the same fully faithful restriction; no module object
is chosen from an essential image. -/
noncomputable def etaleOverRestrictionLiftPresentation (S : Scheme.{u}) (X : site .etale S)
    (M : SheafOfModules ((Scheme.AssociatedModule.smallStructureSheaf .etale S).over
      ((inclusion .etale S).obj X)))
    (P : ((etaleOverRestriction S X).obj M).Presentation) : M.Presentation := by
  letI := etaleOverInclusion_isDenseSubsite S X
  letI := etaleOverRestriction_full S X
  letI := etaleOverRestriction_faithful S X
  letI : HasSheafify ((topology .etale S).over X) AddCommGrpCat.{u} :=
    SheafOfModules.PullbackExactness.hasSheafify_of_weak _
  letI : HasSheafify
      ((SmallStandardTopology.etale.topology S).over ((inclusion .etale S).obj X))
      AddCommGrpCat.{u} := SheafOfModules.PullbackExactness.hasSheafify_of_weak _
  let F := etaleOverRestriction S X
  letI : PreservesColimitsOfSize.{u,u} F :=
    SheafOfModules.ContinuousColimits.preservesColimitsOfSize_of_locallyBijective
      (J := (topology .etale S).over X)
      (K := (SmallStandardTopology.etale.topology S).over ((inclusion .etale S).obj X))
      (Over.post (X := X) (inclusion .etale S)) _
  let eI := mapFreeIso F P.relations.I (Iso.refl _)
  let eJ := mapFreeIso F P.generators.I (Iso.refl _)
  let a := P.relations.π ≫ kernel.ι P.generators.π
  let r := F.preimage (eI.inv ≫ a ≫ eJ.hom)
  let g := F.preimage (eJ.inv ≫ P.generators.π)
  have hr : F.map r = eI.inv ≫ a ≫ eJ.hom := F.map_preimage _
  have hg : F.map g = eJ.inv ≫ P.generators.π := F.map_preimage _
  have hz : r ≫ g = 0 := by
    apply F.map_injective
    simp only [Functor.map_comp, hr, hg, Functor.map_zero, Category.assoc,
      Iso.hom_inv_id_assoc, a, kernel.condition, comp_zero]
  have H : IsColimit (CokernelCofork.ofπ g hz) := by
    let d (c : CokernelCofork r) : M ⟶ c.pt := F.preimage
      (P.isColimit.desc (CokernelCofork.ofπ (eJ.hom ≫ F.map c.π) (by
        have hh := congrArg (fun k ↦ eI.hom ≫ F.map k) c.condition
        simpa only [Functor.map_comp, Functor.map_zero, hr, a, GeneratingSections.π,
          Category.assoc, Iso.hom_inv_id_assoc, comp_zero] using hh)))
    have hd (c : CokernelCofork r) : g ≫ d c = c.π := by
      apply F.map_injective
      rw [Functor.map_comp, hg]
      dsimp only [d]
      rw [F.map_preimage, Category.assoc]
      erw [P.isColimit.fac _ WalkingParallelPair.one]
      change eJ.inv ≫ (eJ.hom ≫ F.map c.π) = F.map c.π
      exact eJ.inv_hom_id_assoc _
    refine Cofork.IsColimit.mk _ d hd ?_
    intro c m hm
    change g ≫ m = c.π at hm
    apply F.map_injective
    apply Cofork.IsColimit.hom_ext P.isColimit
    change P.generators.π ≫ F.map m = P.generators.π ≫ F.map (d c)
    have hgm : F.map g ≫ F.map m = F.map c.π := by rw [← F.map_comp, hm]
    have hgd : F.map g ≫ F.map (d c) = F.map c.π := by rw [← F.map_comp, hd]
    rw [hg] at hgm hgd
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
      congrArg (fun k ↦ eJ.hom ≫ k) (hgm.trans hgd.symm)
  exact presentationOfIsCokernelFree r g hz H

/-- Étale restriction transports local presentations using slice sheafification. -/
theorem etaleRestriction_preserves_isQuasicoherent (S : Scheme.{u})
    (M : SheafOfModules (Scheme.AssociatedModule.smallStructureSheaf .etale S))
    [M.IsQuasicoherent] : ((restriction .etale S).obj M).IsQuasicoherent := by
  letI := etaleInclusion_isDenseSubsite S
  letI (U : site .etale S) :
      HasSheafify ((topology .etale S).over U) AddCommGrpCat.{u} :=
    SheafOfModules.PullbackExactness.hasSheafify_of_weak _
  letI (U : SmallStandardTopology.etale.site S) :
      HasSheafify ((SmallStandardTopology.etale.topology S).over U) AddCommGrpCat.{u} :=
    SheafOfModules.PullbackExactness.hasSheafify_of_weak _
  apply SheafOfModules.isQuasicoherent_pushforward (inclusion .etale S)
    (restrictionStructureMap .etale S) (Iso.refl _) ?_
  intro X Y f
  letI : (Over.post (X := X) (inclusion .etale S) ⋙ Over.map f).IsCocontinuous
      ((topology .etale S).over X) ((SmallStandardTopology.etale.topology S).over Y) :=
    isCocontinuous_comp _ _ _
      ((SmallStandardTopology.etale.topology S).over ((inclusion .etale S).obj X))
  exact SheafOfModules.ContinuousColimits.preservesColimitsOfSize_of_locallyBijective
    (J := (topology .etale S).over X)
    (K := (SmallStandardTopology.etale.topology S).over Y)
    (Over.post (X := X) (inclusion .etale S) ⋙ Over.map f) _

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Affine-slice local presentations lift and cover the full étale site. -/
theorem etaleRestriction_reflects_isQuasicoherent (S : Scheme.{u})
    (M : SheafOfModules (Scheme.AssociatedModule.smallStructureSheaf .etale S))
    (h : ((restriction .etale S).obj M).IsQuasicoherent) : M.IsQuasicoherent := by
  letI (U : site .etale S) :
      HasSheafify ((topology .etale S).over U) AddCommGrpCat.{u} :=
    SheafOfModules.PullbackExactness.hasSheafify_of_weak _
  letI (U : SmallStandardTopology.etale.site S) :
      HasSheafify ((SmallStandardTopology.etale.topology S).over U) AddCommGrpCat.{u} :=
    SheafOfModules.PullbackExactness.hasSheafify_of_weak _
  obtain ⟨q⟩ := h.nonempty_quasicoherentData
  apply SheafOfModules.QuasicoherentData.isQuasicoherent
  refine
    { I := q.I
      X := fun i ↦ (inclusion .etale S).obj (q.X i)
      coversTop := etaleInclusion_coversTop S q.X q.coversTop
      presentation := ?_ }
  intro i
  exact etaleOverRestrictionLiftPresentation S (q.X i)
    (M.over ((inclusion .etale S).obj (q.X i))) (q.presentation i)

/-- Restriction to the actual dense affine étale subsite detects and preserves QCoh. -/
theorem etaleRestriction_isQuasicoherent_iff (S : Scheme.{u})
    (M : SheafOfModules (Scheme.AssociatedModule.smallStructureSheaf .etale S)) :
    ((restriction .etale S).obj M).IsQuasicoherent ↔ M.IsQuasicoherent := by
  constructor
  · exact etaleRestriction_reflects_isQuasicoherent S M
  · intro h
    letI := h
    exact etaleRestriction_preserves_isQuasicoherent S M

/-- Affine restriction preserves quasi-coherence. -/
theorem restriction_mapsTo (τ : SmallStandardTopology) (S : Scheme.{u}) :
    SheafOfModules.isQuasicoherent
        (Scheme.AssociatedModule.smallStructureSheaf τ S) ≤
      (SheafOfModules.isQuasicoherent (structureSheaf τ S)).inverseImage
        (restriction τ S) := sorry

namespace restriction

/-- The restriction of a quasi-coherent module sheaf is quasi-coherent. -/
instance objIsQuasicoherent (τ : SmallStandardTopology) (S : Scheme.{u})
    (M : (SheafOfModules.isQuasicoherent
      (Scheme.AssociatedModule.smallStructureSheaf τ S)).FullSubcategory) :
    ((restriction τ S).obj M.obj).IsQuasicoherent := sorry

end restriction

/-- Restriction from quasi-coherent modules on the full small site to quasi-coherent modules on
the affine subsite. -/
noncomputable def qcRestriction (τ : SmallStandardTopology) (S : Scheme.{u}) :
    (SheafOfModules.isQuasicoherent
        (Scheme.AssociatedModule.smallStructureSheaf τ S)).FullSubcategory ⥤
      (SheafOfModules.isQuasicoherent (structureSheaf τ S)).FullSubcategory :=
  ObjectProperty.FullSubcategory.restrict (restriction τ S) (restriction_mapsTo τ S)

/-- The object underlying affine quasi-coherent restriction is ordinary module-sheaf
restriction. -/
theorem qcRestriction_obj (τ : SmallStandardTopology) (S : Scheme.{u})
    (M : (SheafOfModules.isQuasicoherent
      (Scheme.AssociatedModule.smallStructureSheaf τ S)).FullSubcategory) :
    ((qcRestriction τ S).obj M).obj = (restriction τ S).obj M.obj := sorry

namespace qcRestriction

/-- Restriction along the dense affine subsite is an equivalence on quasi-coherent module
sheaves. -/
instance isEquivalence (τ : SmallStandardTopology) (S : Scheme.{u}) :
    (qcRestriction τ S).IsEquivalence := sorry

end qcRestriction

/-- The functor associating an affine-site quasi-coherent module to a quasi-coherent module on
`S`. -/
noncomputable def associated (τ : SmallStandardTopology) (S : Scheme.{u}) :
    Scheme.QCoh S ⥤
      (SheafOfModules.isQuasicoherent (structureSheaf τ S)).FullSubcategory :=
  Scheme.AssociatedModule.smallFunctor τ S ⋙ qcRestriction τ S

/-- The affine module associated to `G` is obtained by full-small-site association followed by
affine restriction. -/
theorem associated_obj (τ : SmallStandardTopology) (S : Scheme.{u})
    (G : Scheme.QCoh S) :
    (associated τ S).obj G =
      (qcRestriction τ S).obj
        ((Scheme.AssociatedModule.smallFunctor τ S).obj G) := sorry

namespace associated

/-- The associated affine-module functor is an equivalence. -/
instance isEquivalence (τ : SmallStandardTopology) (S : Scheme.{u}) :
    (associated τ S).IsEquivalence := sorry

end associated

/-- An affine quasi-coherent module has a unique scheme model when it is identified with an
associated module and every other such identification is induced by a unique compatible
isomorphism. -/
def HasUniqueSchemeModel (τ : SmallStandardTopology) (S : Scheme.{u})
    (M : (SheafOfModules.isQuasicoherent
      (structureSheaf τ S)).FullSubcategory) : Prop :=
  ∃ (G : Scheme.QCoh S) (e : (associated τ S).obj G ≅ M),
    ∀ (G' : Scheme.QCoh S) (e' : (associated τ S).obj G' ≅ M),
      ∃! i : G ≅ G', (associated τ S).map i.hom ≫ e'.hom = e.hom

/-- A scheme model consists of an associated-module identification and is unique exactly when
every competing identification is induced by a unique compatible isomorphism. -/
theorem hasUniqueSchemeModel_iff (τ : SmallStandardTopology) (S : Scheme.{u})
    (M : (SheafOfModules.isQuasicoherent
      (structureSheaf τ S)).FullSubcategory) :
    HasUniqueSchemeModel τ S M ↔
      ∃ (G : Scheme.QCoh S) (e : (associated τ S).obj G ≅ M),
        ∀ (G' : Scheme.QCoh S) (e' : (associated τ S).obj G' ≅ M),
          ∃! i : G ≅ G', (associated τ S).map i.hom ≫ e'.hom = e.hom := sorry

end AlgebraicGeometry.SmallStandardTopology.Affine

namespace AlgebraicGeometry.SmallStandardTopology.Affine

open Opposite
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (S : Scheme.{u}) (F : PresheafOfModules.{u} (structurePresheaf .etale S))

/-- The specified base-change comparison, with the global-function coefficient first. -/
def etaleTensorToSections {U V : site .etale S} (f : V ⟶ U) :
    letI : Algebra Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)
      Γ((toOver .etale S ⋙ Over.forget S).obj V, ⊤) :=
      ((commStructurePresheaf .etale S).map f.op).hom.toAlgebra
    Γ((toOver .etale S ⋙ Over.forget S).obj V, ⊤) ⊗[Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)]
      F.obj (op U) →ₗ[Γ((toOver .etale S ⋙ Over.forget S).obj V, ⊤)] F.obj (op V) :=
  (PresheafOfModules.BaseChange.map (commStructurePresheaf .etale S) F f.op).hom

@[simp] theorem etaleTensorToSections_tmul {U V : site .etale S} (f : V ⟶ U)
    (a : Γ((toOver .etale S ⋙ Over.forget S).obj V, ⊤)) (m : F.obj (op U)) :
    letI : Algebra Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)
      Γ((toOver .etale S ⋙ Over.forget S).obj V, ⊤) :=
      ((commStructurePresheaf .etale S).map f.op).hom.toAlgebra
    etaleTensorToSections S F f (a ⊗ₜ m) = a • F.map f.op m :=
  PresheafOfModules.BaseChange.map_tmul _ _ _ _ _

/-- Coefficient restriction along an actual site arrow, for a specified common base map. -/
def etaleCoefficientRestrict {U V W : site .etale S} (f : V ⟶ U) (g : W ⟶ V)
    (h : W ⟶ U) (w : g ≫ f = h) :
    let O := commStructurePresheaf .etale S
    letI : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ((toOver .etale S ⋙ Over.forget S).obj V, ⊤) := (O.map f.op).hom.toAlgebra
    letI : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ((toOver .etale S ⋙ Over.forget S).obj W, ⊤) := (O.map h.op).hom.toAlgebra
    Γ((toOver .etale S ⋙ Over.forget S).obj V, ⊤) ⊗[Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)] F.obj (op U) →ₗ[Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)]
      Γ((toOver .etale S ⋙ Over.forget S).obj W, ⊤) ⊗[Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)] F.obj (op U) := by
  let O := commStructurePresheaf .etale S
  letI : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ((toOver .etale S ⋙ Over.forget S).obj V, ⊤) := (O.map f.op).hom.toAlgebra
  letI : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ((toOver .etale S ⋙ Over.forget S).obj W, ⊤) := (O.map h.op).hom.toAlgebra
  let a : Γ((toOver .etale S ⋙ Over.forget S).obj V, ⊤) →ₐ[Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)] Γ((toOver .etale S ⋙ Over.forget S).obj W, ⊤) :=
    { (O.map g.op).hom with
      commutes' := fun r ↦ by
        change (O.map f.op ≫ O.map g.op) r = O.map h.op r
        rw [← O.map_comp, ← op_comp, w] }
  exact TensorProduct.map a.toLinearMap (LinearMap.id)

@[simp] theorem etaleCoefficientRestrict_tmul {U V W : site .etale S}
    (f : V ⟶ U) (g : W ⟶ V) (h : W ⟶ U) (w : g ≫ f = h)
    (a : Γ((toOver .etale S ⋙ Over.forget S).obj V, ⊤)) (m : F.obj (op U)) :
    let O := commStructurePresheaf .etale S
    letI : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ((toOver .etale S ⋙ Over.forget S).obj V, ⊤) := (O.map f.op).hom.toAlgebra
    letI : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ((toOver .etale S ⋙ Over.forget S).obj W, ⊤) := (O.map h.op).hom.toAlgebra
    etaleCoefficientRestrict S F f g h w (a ⊗ₜ m) = TensorProduct.tmul (M := Γ((toOver .etale S ⋙ Over.forget S).obj W, ⊤))
      Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)
      (((toOver .etale S ⋙ Over.forget S).map g).appTop a) m := rfl

/-- Actual module restriction commutes with the canonical comparison on pure tensors. -/
theorem etaleTensorToSections_restrict_tmul {U V W : site .etale S}
    (f : V ⟶ U) (g : W ⟶ V) (h : W ⟶ U) (w : g ≫ f = h)
    (a : Γ((toOver .etale S ⋙ Over.forget S).obj V, ⊤)) (m : F.obj (op U)) :
    let O := commStructurePresheaf .etale S
    letI : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ((toOver .etale S ⋙ Over.forget S).obj V, ⊤) := (O.map f.op).hom.toAlgebra
    letI : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ((toOver .etale S ⋙ Over.forget S).obj W, ⊤) := (O.map h.op).hom.toAlgebra
    F.map g.op (etaleTensorToSections S F f (a ⊗ₜ m)) =
      etaleTensorToSections S F h (etaleCoefficientRestrict S F f g h w (a ⊗ₜ m)) := by
  simp only [etaleCoefficientRestrict_tmul, etaleTensorToSections_tmul, F.map_smul]
  congr 1
  rw [← F.map_comp_apply, ← op_comp, w]

/-- The same comparison holds on arbitrary tensors, without a sheaf hypothesis. -/
theorem etaleTensorToSections_restrict {U V W : site .etale S}
    (f : V ⟶ U) (g : W ⟶ V) (h : W ⟶ U) (w : g ≫ f = h) :
    let O := commStructurePresheaf .etale S
    letI : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ((toOver .etale S ⋙ Over.forget S).obj V, ⊤) := (O.map f.op).hom.toAlgebra
    letI : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ((toOver .etale S ⋙ Over.forget S).obj W, ⊤) := (O.map h.op).hom.toAlgebra
    ∀ x, F.map g.op (etaleTensorToSections S F f x) =
      etaleTensorToSections S F h (etaleCoefficientRestrict S F f g h w x) := by
  intro O x
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [(etaleTensorToSections S F f).map_zero, (F.map g.op).hom.map_zero,
      (etaleCoefficientRestrict S F f g h w).map_zero, (etaleTensorToSections S F h).map_zero]
  | tmul a m => exact etaleTensorToSections_restrict_tmul S F f g h w a m
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Compatibility supplies injectivity of precisely the specified canonical comparison. -/
theorem etaleTensorToSections_injective
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf .etale S) F)
    {U V : site .etale S} (f : V ⟶ U) :
    Function.Injective (etaleTensorToSections S F f) := by
  letI : IsIso (PresheafOfModules.BaseChange.map (commStructurePresheaf .etale S) F f.op) := hF f.op
  exact (asIso (PresheafOfModules.BaseChange.map (commStructurePresheaf .etale S) F f.op)).toLinearEquiv.injective


variable (U : site .etale S) (n : ℕ) (family : Fin n → Over U) (i j : Fin n)

/-- First coefficient restriction to the actual site overlap. -/
def etaleFamily_overlap_rhoFirst :=
  etaleCoefficientRestrict S F (family i).hom
    (etaleFamily_overlap_first S U n family i j)
    (etaleFamily_overlap_first S U n family i j ≫ (family i).hom) rfl

/-- Second coefficient restriction, with the same target algebra as the first. -/
def etaleFamily_overlap_rhoSecond :=
  etaleCoefficientRestrict S F (family j).hom
    (etaleFamily_overlap_second S U n family i j)
    (etaleFamily_overlap_first S U n family i j ≫ (family i).hom)
    (etaleFamily_overlap_condition S U n family i j).symm

/-- Arbitrary tensor comparison for the first actual overlap projection. -/
theorem etaleFamily_overlap_restrict :
    let O := commStructurePresheaf .etale S
    letI : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ((toOver .etale S ⋙ Over.forget S).obj (family i).left, ⊤) :=
      (O.map (family i).hom.op).hom.toAlgebra
    ∀ x, F.map (etaleFamily_overlap_first S U n family i j).op
      (etaleTensorToSections S F (family i).hom x) =
      etaleTensorToSections S F
        (etaleFamily_overlap_first S U n family i j ≫ (family i).hom)
        (etaleFamily_overlap_rhoFirst S F U n family i j x) :=
  etaleTensorToSections_restrict S F _ _ _ rfl

/-- Arbitrary tensor comparison for the second actual overlap projection. -/
theorem etaleFamily_overlap_restrict_second :
    let O := commStructurePresheaf .etale S
    letI : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ((toOver .etale S ⋙ Over.forget S).obj (family j).left, ⊤) :=
      (O.map (family j).hom.op).hom.toAlgebra
    ∀ x, F.map (etaleFamily_overlap_second S U n family i j).op
      (etaleTensorToSections S F (family j).hom x) =
      etaleTensorToSections S F
        (etaleFamily_overlap_first S U n family i j ≫ (family i).hom)
        (etaleFamily_overlap_rhoSecond S F U n family i j x) :=
  etaleTensorToSections_restrict S F _ _ _ (etaleFamily_overlap_condition S U n family i j).symm

/-- Vanishing of the transported coefficient difference is equivalent to actual compatibility.
The hypothesis refers to the specified canonical comparison, rather than an arbitrary isomorphism. -/
theorem etaleFamily_overlap_difference_eq_zero_iff
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf .etale S) F) :
    let O := commStructurePresheaf .etale S
    letI : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ((toOver .etale S ⋙ Over.forget S).obj (family i).left, ⊤) :=
      (O.map (family i).hom.op).hom.toAlgebra
    letI : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ((toOver .etale S ⋙ Over.forget S).obj (family j).left, ⊤) :=
      (O.map (family j).hom.op).hom.toAlgebra
    ∀ x y,
      etaleFamily_overlap_rhoFirst S F U n family i j x -
        etaleFamily_overlap_rhoSecond S F U n family i j y = 0 ↔
      F.map (etaleFamily_overlap_first S U n family i j).op
          (etaleTensorToSections S F (family i).hom x) =
        F.map (etaleFamily_overlap_second S U n family i j).op
          (etaleTensorToSections S F (family j).hom y) := by
  intro O x y
  rw [sub_eq_zero, etaleFamily_overlap_restrict, etaleFamily_overlap_restrict_second]
  exact (etaleTensorToSections_injective S F hF _).eq_iff.symm

end AlgebraicGeometry.SmallStandardTopology.Affine

namespace AlgebraicGeometry.SmallStandardTopology.Affine
open Opposite CategoryTheory.Limits
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (S : Scheme.{u}) (F : PresheafOfModules.{u} (structurePresheaf .etale S))
  (U : site .etale S) (n : ℕ) (family : Fin n → Over U) (i j : Fin n)

local instance siteSchemeAffine (V : site .etale S) :
    IsAffine ((toOver .etale S ⋙ Over.forget S).obj V) :=
  inferInstanceAs (IsAffine (Spec V.left.unop))

/-- Transport of overlap coefficients along the specified affine isomorphism. -/
def etaleFamily_overlap_transport :
    let q := toOver .etale S ⋙ Over.forget S
    let D := etaleFamily S U n family
    let O := commStructurePresheaf .etale S
    let h := etaleFamily_overlap_first S U n family i j ≫ (family i).hom
    letI : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ(pullback (D.map i) (D.map j), ⊤) :=
      (pullback.fst (D.map i) (D.map j) ≫ D.map i).appTop.hom.toAlgebra
    letI : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ(q.obj (etaleFamily_overlap S U n family i j), ⊤) := (O.map h.op).hom.toAlgebra
    (Γ(pullback (D.map i) (D.map j), ⊤) ⊗[Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)] F.obj (op U)) ≃ₗ[Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)]
      (Γ(q.obj (etaleFamily_overlap S U n family i j), ⊤) ⊗[Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)] F.obj (op U)) := by
  intro q D O h
  let P := pullback (D.map i) (D.map j)
  letI : IsAffine (D.U i) := D.isAffine i
  letI : IsAffine (D.U j) := D.isAffine j
  letI : Algebra Γ(q.obj U, ⊤) Γ(P, ⊤) :=
    (pullback.fst (D.map i) (D.map j) ≫ D.map i).appTop.hom.toAlgebra
  letI : Algebra Γ(q.obj U, ⊤) Γ(q.obj (etaleFamily_overlap S U n family i j), ⊤) :=
    (O.map h.op).hom.toAlgebra
  let e : Γ(P, ⊤) ≃ₐ[Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)] Γ(q.obj (etaleFamily_overlap S U n family i j), ⊤) :=
    { (Scheme.Γ.mapIso P.isoSpec.symm.op).commRingCatIsoToRingEquiv with
      commutes' := fun r ↦ by
        change (P.isoSpec.inv ≫ pullback.fst (D.map i) (D.map j) ≫ D.map i).appTop r =
          (q.map h).appTop r
        dsimp only [h]
        rw [Functor.map_comp, etaleFamily_overlap_toScheme_first, Category.assoc]
        rfl }
  exact TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl _ _)

/-- The transported first coefficient restriction is the actual site coefficient restriction. -/
theorem etaleFamily_overlap_transport_first :
    let O := commStructurePresheaf .etale S
    let D := etaleFamily S U n family
    letI : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ((toOver .etale S ⋙ Over.forget S).obj (family i).left, ⊤) :=
      (O.map (family i).hom.op).hom.toAlgebra
    ∀ x, etaleFamily_overlap_transport S F U n family i j (D.cechRestrictFirst (F.obj (op U)) i j x) =
      etaleFamily_overlap_rhoFirst S F U n family i j x := by
  intro O D x
  letI : IsAffine (D.U i) := D.isAffine i
  letI : IsAffine (D.U j) := D.isAffine j
  letI : Algebra Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)
      Γ((toOver .etale S ⋙ Over.forget S).obj (etaleFamily_overlap S U n family i j), ⊤) :=
    ((commStructurePresheaf .etale S).map
      (etaleFamily_overlap_first S U n family i j ≫ (family i).hom).op).hom.toAlgebra
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [(D.cechRestrictFirst (F.obj (op U)) i j).map_zero,
      (etaleFamily_overlap_transport S F U n family i j).map_zero,
      (etaleFamily_overlap_rhoFirst S F U n family i j).map_zero]
  | tmul a m =>
    change TensorProduct.tmul
      (M := Γ((toOver .etale S ⋙ Over.forget S).obj (etaleFamily_overlap S U n family i j), ⊤))
      Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)
      ((pullback (D.map i) (D.map j)).isoSpec.inv.appTop
        ((pullback.fst (D.map i) (D.map j)).appTop a)) m =
      TensorProduct.tmul
        (M := Γ((toOver .etale S ⋙ Over.forget S).obj (etaleFamily_overlap S U n family i j), ⊤))
        Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)
        (((toOver .etale S ⋙ Over.forget S).map (etaleFamily_overlap_first S U n family i j)).appTop a) m
    congr 1
    rw [etaleFamily_overlap_toScheme_first]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The transported second coefficient restriction is the actual site coefficient restriction. -/
theorem etaleFamily_overlap_transport_second :
    let O := commStructurePresheaf .etale S
    let D := etaleFamily S U n family
    letI : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ((toOver .etale S ⋙ Over.forget S).obj (family j).left, ⊤) :=
      (O.map (family j).hom.op).hom.toAlgebra
    ∀ x, etaleFamily_overlap_transport S F U n family i j (D.cechRestrictSecond (F.obj (op U)) i j x) =
      etaleFamily_overlap_rhoSecond S F U n family i j x := by
  intro O D x
  letI : IsAffine (D.U i) := D.isAffine i
  letI : IsAffine (D.U j) := D.isAffine j
  letI : Algebra Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)
      Γ((toOver .etale S ⋙ Over.forget S).obj (etaleFamily_overlap S U n family i j), ⊤) :=
    ((commStructurePresheaf .etale S).map
      (etaleFamily_overlap_first S U n family i j ≫ (family i).hom).op).hom.toAlgebra
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [(D.cechRestrictSecond (F.obj (op U)) i j).map_zero,
      (etaleFamily_overlap_transport S F U n family i j).map_zero,
      (etaleFamily_overlap_rhoSecond S F U n family i j).map_zero]
  | tmul a m =>
    change TensorProduct.tmul
      (M := Γ((toOver .etale S ⋙ Over.forget S).obj (etaleFamily_overlap S U n family i j), ⊤))
      Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)
      ((pullback (D.map i) (D.map j)).isoSpec.inv.appTop
        ((pullback.snd (D.map i) (D.map j)).appTop a)) m =
      TensorProduct.tmul
        (M := Γ((toOver .etale S ⋙ Over.forget S).obj (etaleFamily_overlap S U n family i j), ⊤))
        Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)
        (((toOver .etale S ⋙ Over.forget S).map (etaleFamily_overlap_second S U n family i j)).appTop a) m
    congr 1
    rw [etaleFamily_overlap_toScheme_second]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The concrete Čech difference computes the difference of the two actual restrictions. -/
theorem etaleFamily_overlap_cechDifference_map :
    let O := commStructurePresheaf .etale S
    let D := etaleFamily S U n family
    letI (k : Fin n) : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ((toOver .etale S ⋙ Over.forget S).obj (family k).left, ⊤) :=
      (O.map (family k).hom.op).hom.toAlgebra
    ∀ x, etaleTensorToSections S F
      (etaleFamily_overlap_first S U n family i j ≫ (family i).hom)
      (etaleFamily_overlap_transport S F U n family i j (D.cechDifference (F.obj (op U)) x i j)) =
      @Sub.sub (F.obj (op (etaleFamily_overlap S U n family i j))) inferInstance
        (F.map (etaleFamily_overlap_first S U n family i j).op (etaleTensorToSections S F (family i).hom (x i)))
        (F.map (etaleFamily_overlap_second S U n family i j).op (etaleTensorToSections S F (family j).hom (x j))) := by
  intro O D x
  rw [D.cechDifference_apply, map_sub, map_sub, etaleFamily_overlap_transport_first,
    etaleFamily_overlap_transport_second, etaleFamily_overlap_restrict,
    etaleFamily_overlap_restrict_second]
  rfl

/-- A Čech component vanishes exactly when the actual restrictions agree. -/
theorem etaleFamily_overlap_cechDifference_eq_zero_iff
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf .etale S) F) :
    let O := commStructurePresheaf .etale S
    let D := etaleFamily S U n family
    letI (k : Fin n) : Algebra (Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤)) Γ((toOver .etale S ⋙ Over.forget S).obj (family k).left, ⊤) :=
      (O.map (family k).hom.op).hom.toAlgebra
    ∀ x, D.cechDifference (F.obj (op U)) x i j = 0 ↔
      F.map (etaleFamily_overlap_first S U n family i j).op (etaleTensorToSections S F (family i).hom (x i)) =
        F.map (etaleFamily_overlap_second S U n family i j).op (etaleTensorToSections S F (family j).hom (x j)) := by
  intro O D x
  have ht := etaleFamily_overlap_cechDifference_map S F U n family i j x
  constructor
  · intro hz
    have hs := ht.symm
    rw [hz, map_zero, map_zero] at hs
    exact sub_eq_zero.mp hs
  · intro heq
    apply (etaleFamily_overlap_transport S F U n family i j).injective
    apply etaleTensorToSections_injective S F hF _
    have hs := ht.trans (sub_eq_zero.mpr heq)
    simpa only [map_zero] using hs

end AlgebraicGeometry.SmallStandardTopology.Affine

namespace AlgebraicGeometry.SmallStandardTopology.Affine
open Opposite
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Exactness and injectivity of the actual finite étale Čech sequence. -/
theorem etaleFamily_cech_existsUnique
    (S : Scheme.{u}) (U : site .etale S) (n : ℕ) (family : Fin n → Over U)
    (hc : (etaleFamily S U n family).Covers)
    (M : Type u) [AddCommGroup M] [Module Γ((toOver .etale S ⋙ Over.forget S).obj U, ⊤) M] :
    let D := etaleFamily S U n family
    letI : IsAffine ((toOver .etale S ⋙ Over.forget S).obj U) :=
      inferInstanceAs (IsAffine (Spec U.left.unop))
    ∀ x, D.cechDifference M x = 0 → ∃! m, D.cechAugmentation M m = x := by
  letI : IsAffine ((toOver .etale S ⋙ Over.forget S).obj U) :=
    inferInstanceAs (IsAffine (Spec U.left.unop))
  intro D x hx
  have hf : ∀ i, Flat (D.map i) := fun i ↦ by
    letI := etaleFamily_map_etale S U n family i
    infer_instance
  obtain ⟨m, hm⟩ := (D.cechAugmentation_exact M hf hc x).mp hx
  exact ⟨m, hm, fun y hy ↦ D.cechAugmentation_injective M hf hc (hy.trans hm.symm)⟩

end AlgebraicGeometry.SmallStandardTopology.Affine

namespace AlgebraicGeometry.SmallStandardTopology.Affine

open Opposite
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (S : Scheme.{u})

/-- Every covering sieve of an affine étale chart has a finite jointly
surjective refinement, with the empty refinement permitted. -/
theorem etaleFiniteRefinement (S : Scheme.{u}) {U : site .etale S} {R : Sieve U}
    (hR : R ∈ topology .etale S U) :
    ∃ (n : ℕ) (family : Fin n → Over U),
      (etaleFamily S U n family).Covers ∧ ∀ i, R (family i).hom := by
  classical
  let G := inclusion .etale S
  letI : G.IsDenseSubsite (topology .etale S) (SmallStandardTopology.etale.topology S) :=
    etaleInclusion_isDenseSubsite S
  have hp := (Functor.IsDenseSubsite.coverPreserving (topology .etale S)
    (SmallStandardTopology.etale.topology S) G).cover_preserve hR
  rw [← Sieve.ofArrows_category R, Sieve.functorPushforward_ofArrows] at hp
  have hits := (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mp hp
  let A := R.arrows.category
  let g (i : A) := i.obj.hom
  have he (i : A) : Etale ((toScheme .etale S).map (g i)) :=
    etaleFamily_map_etale S U 1 (fun _ ↦ i.obj) 0
  letI : IsAffine ((toScheme .etale S).obj U) :=
    inferInstanceAs (IsAffine (Spec U.left.unop))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun i : A ↦ Set.range ((toScheme .etale S).map (g i)))
    (fun i ↦ by
      letI := he i
      exact (Scheme.Hom.isOpenMap ((toScheme .etale S).map (g i))).isOpen_range)
    (by
      change (Set.univ : Set (G.obj U).left) ⊆
        ⋃ i : R.arrows.category, Set.range (G.map i.obj.hom).left
      exact hits.symm.le)
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin s
  let e : Fin n ≃ s := e₀.symm
  refine ⟨n, fun i ↦ (e i).val.obj, ?_, fun i ↦ (e i).val.property⟩
  intro x
  have hx := hs (Set.mem_univ x)
  simp only [Set.mem_iUnion, Set.mem_range] at hx
  obtain ⟨i, hi, y, hy⟩ := hx
  refine ⟨e.symm ⟨i, hi⟩, ?_⟩
  change x ∈ Set.range ((toScheme .etale S).map (g (e (e.symm ⟨i, hi⟩)).val))
  rw [Equiv.apply_symm_apply]
  exact ⟨y, hy⟩


/-- A finite jointly surjective family generates a covering sieve. -/
theorem etaleFamily_mem_topology (U : site .etale S) (n : ℕ)
    (family : Fin n → Over U) (hc : (etaleFamily S U n family).Covers) :
    Sieve.ofArrows (fun i ↦ (family i).left) (fun i ↦ (family i).hom) ∈ topology .etale S U := by
  let G := inclusion .etale S
  letI : G.IsDenseSubsite (topology .etale S) (SmallStandardTopology.etale.topology S) :=
    etaleInclusion_isDenseSubsite S
  apply (Functor.functorPushforward_mem_iff (G := G)
    (J := topology .etale S) (K := SmallStandardTopology.etale.topology S)).mp
  rw [Sieve.functorPushforward_ofArrows]
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact hc x

variable (F : PresheafOfModules.{u} (structurePresheaf .etale S))

/-- Base-change-compatible presheaves have unique gluing on finite actual covers. -/
theorem etaleFamily_module_existsUnique
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf .etale S) F)
    (U : site .etale S) (n : ℕ) (family : Fin n → Over U)
    (hc : (etaleFamily S U n family).Covers)
    (s : ∀ i, F.obj (op (family i).left))
    (hs : ∀ i j (W : site .etale S) (a : W ⟶ (family i).left)
      (b : W ⟶ (family j).left), a ≫ (family i).hom = b ≫ (family j).hom →
        F.map a.op (s i) = F.map b.op (s j)) :
    ∃! m : F.obj (op U), ∀ i, F.map (family i).hom.op m = s i := by
  classical
  let O := commStructurePresheaf .etale S
  let D := etaleFamily S U n family
  letI : IsAffine ((toScheme .etale S).obj U) :=
    inferInstanceAs (IsAffine (Spec U.left.unop))
  letI (i : Fin n) : Algebra Γ((toScheme .etale S).obj U, ⊤)
      Γ((toScheme .etale S).obj (family i).left, ⊤) := (O.map (family i).hom.op).hom.toAlgebra
  letI (i : Fin n) : IsIso (PresheafOfModules.BaseChange.map O F (family i).hom.op) :=
    hF (family i).hom.op
  let e (i : Fin n) :=
    (asIso (PresheafOfModules.BaseChange.map O F (family i).hom.op)).toLinearEquiv
  let x (i : Fin n) := (e i).symm (s i)
  have hx (i : Fin n) : etaleTensorToSections S F (family i).hom (x i) = s i :=
    (e i).apply_symm_apply (s i)
  have hz : D.cechDifference (F.obj (op U)) x = 0 := by
    ext i j
    apply (etaleFamily_overlap_cechDifference_eq_zero_iff S F U n family i j hF x).mpr
    rw [hx i, hx j]
    exact hs i j _ _ _ (etaleFamily_overlap_condition S U n family i j)
  have hf (i : Fin n) : Flat (D.map i) := by
    letI := etaleFamily_map_etale S U n family i
    infer_instance
  obtain ⟨m, hm⟩ := (D.cechAugmentation_exact (F.obj (op U)) hf hc x).mp hz
  refine ⟨m, ?_, ?_⟩
  · intro i
    have h := congrArg (fun y ↦ etaleTensorToSections S F (family i).hom (y i)) hm
    change etaleTensorToSections S F (family i).hom
      ((1 : Γ(D.U i, ⊤)) ⊗ₜ[_] m) = etaleTensorToSections S F (family i).hom (x i) at h
    simpa only [etaleTensorToSections_tmul, one_smul, hx i] using h
  · intro m' hm'
    apply D.cechAugmentation_injective (F.obj (op U)) hf hc
    apply Eq.trans _ hm.symm
    funext i
    apply etaleTensorToSections_injective S F hF (family i).hom
    change etaleTensorToSections S F (family i).hom
      ((1 : Γ(D.U i, ⊤)) ⊗ₜ[_] m') = etaleTensorToSections S F (family i).hom (x i)
    erw [etaleTensorToSections_tmul, one_smul, hx i]
    exact hm' i

/-- Finite-cover gluing in the presieve sheaf interface. -/
theorem etaleFamily_module_isSheafFor
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf .etale S) F)
    (U : site .etale S) (n : ℕ) (family : Fin n → Over U)
    (hc : (etaleFamily S U n family).Covers) :
    Presieve.IsSheafFor (F.presheaf ⋙ forget AddCommGrpCat)
      (Presieve.ofArrows (fun i ↦ (family i).left) (fun i ↦ (family i).hom)) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  exact etaleFamily_module_existsUnique S F hF U n family hc x
    (fun i j W a b hab ↦ hx i j W a b hab)

/-- Finite refinements give separatedness on every covering sieve. -/
theorem etaleModule_isSeparatedFor_cover
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf .etale S) F)
    {U : site .etale S} {R : Sieve U} (hR : R ∈ topology .etale S U) :
    Presieve.IsSeparatedFor (F.presheaf ⋙ forget AddCommGrpCat) R.arrows := by
  obtain ⟨n, family, hc, hf⟩ := etaleFiniteRefinement S hR
  have h := (etaleFamily_module_isSheafFor S F hF U n family hc).isSeparatedFor
  have hle : Presieve.ofArrows (fun i ↦ (family i).left)
      (fun i ↦ (family i).hom) ≤ R.arrows := by
    rintro W a ⟨i⟩
    exact hf i
  intro x t₁ t₂ ht₁ ht₂
  exact h _ _ _ (Presieve.isAmalgamation_restrict hle x t₁ ht₁)
    (Presieve.isAmalgamation_restrict hle x t₂ ht₂)

/-- Coefficient descent implies sheafness on the full affine étale site. -/
theorem etaleModule_isSheaf_of_baseChangeCompatible
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf .etale S) F) :
    Presheaf.IsSheaf (topology .etale S) F.presheaf := by
  apply SheafOfModules.LocalPresentation.additive_isSheaf_of_elements
  intro U R hR
  obtain ⟨n, family, hc, hf⟩ := etaleFiniteRefinement S hR
  let T := Sieve.ofArrows (fun i ↦ (family i).left) (fun i ↦ (family i).hom)
  have hT : Presieve.IsSheafFor (F.presheaf ⋙ forget AddCommGrpCat) T.arrows :=
    (Presieve.isSheafFor_iff_generate _).mp
      (etaleFamily_module_isSheafFor S F hF U n family hc)
  have hle : T.arrows ≤ R.arrows := by
    apply (Sieve.generate_le_iff _ _).mpr
    rintro W a ⟨i⟩
    exact hf i
  apply Presieve.isSheafFor_subsieve_aux _ hle hT
  intro W a ha
  exact etaleModule_isSeparatedFor_cover S F hF
    ((topology .etale S).pullback_stable a (etaleFamily_mem_topology S U n family hc))

/-- A constant-index free presheaf is already a sheaf on the actual affine étale site. -/
theorem etaleFreeConst_isSheaf (I : Type u) :
    Presheaf.IsSheaf (topology .etale S)
      (PresheafOfModules.BaseChange.freeConst (commStructurePresheaf .etale S) I).presheaf := by
  apply etaleModule_isSheaf_of_baseChangeCompatible
  intro U V f
  exact (PresheafOfModules.BaseChange.freeConstBaseChangeIso
    (commStructurePresheaf .etale S) I f).isIso_hom

instance etaleAdditiveHasSheafify :
    HasSheafify (topology .etale S) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u} _ _

instance etaleOverAdditiveHasSheafify (U : site .etale S) :
    HasSheafify ((topology .etale S).over U) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u} _ _

instance etaleAdditiveWEqualsLocallyBijective :
    (topology .etale S).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, u} _

instance etaleOverAdditiveWEqualsLocallyBijective (U : site .etale S) :
    ((topology .etale S).over U).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, u} _

set_option maxHeartbeats 800000 in
/-- The canonical basis map on an actual affine étale chart is invertible. -/
theorem etaleFreeSectionBasisMap_isIso (I : Type u) (V : (site .etale S)ᵒᵖ) :
    CategoryTheory.IsIso (SheafOfModules.LocalPresentation.freeSectionBasisMap
      (R := structureSheaf .etale S) I V) :=
  SheafOfModules.LocalPresentation.freeSectionBasisMap_isIso_of_isSheaf I V
    (etaleFreeConst_isSheaf S I)

set_option maxHeartbeats 800000 in
/-- The same free presheaf is a sheaf on every actual affine étale slice. -/
theorem etaleOverFreeConst_isSheaf (U : site .etale S) (I : Type u) :
    Presheaf.IsSheaf ((topology .etale S).over U)
      (PresheafOfModules.freeObj (R := ((structureSheaf .etale S).over U).obj)
        ((Functor.const (Over U)ᵒᵖ).obj I)).presheaf := by
  let M := asSheaf .etale S
    (PresheafOfModules.BaseChange.freeConst (commStructurePresheaf .etale S) I)
    (etaleFreeConst_isSheaf S I)
  exact (M.over U).isSheaf

set_option maxHeartbeats 800000 in
/-- The canonical standard-basis map on any affine étale slice is invertible. -/
theorem etaleOverFreeSectionBasisMap_isIso (U : site .etale S) (I : Type u)
    (V : (Over U)ᵒᵖ) :
    CategoryTheory.IsIso (SheafOfModules.LocalPresentation.freeSectionBasisMap
      (R := (structureSheaf .etale S).over U) I V) :=
  SheafOfModules.LocalPresentation.freeSectionBasisMap_isIso_of_isSheaf I V
    (etaleOverFreeConst_isSheaf S U I)

end AlgebraicGeometry.SmallStandardTopology.Affine
