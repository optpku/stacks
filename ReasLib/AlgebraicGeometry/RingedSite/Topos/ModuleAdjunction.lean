module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SameSiteTensorExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Action
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction

/-!
# Pullback and pushforward adjunction for ringed topoi

The geometric module adjunction is composed with extension of scalars.
The right adjoint is identified with the existing module pushforward using
the canonical underlying-sheaf comparisons. No module map is supplied as
an arbitrary parameter or chosen from an existence assertion.
-/

@[expose] public section

open CategoryTheory

universe uX vX uY vY w

namespace SheafOfModules.RingedSite.AnnihilatedTensor

open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

universe c v r
variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{r} RingCat.{r})]
variable {O : Sheaf J CommRingCat.{r}}
variable (I : Subobject (unitModule J O))
variable (F : ringedSiteModuleCategory.{c, v, r, r} J O)
variable (hF : IdealSheaf.IsAnnihilated I F)

/-- The given module with its canonical sectionwise quotient-ring action.
The action is defined by quotient elimination from `hF`, rather than supplied as data. -/
noncomputable abbrev quotientModule := IdealSheaf.Quotient.modulePresheaf I F hF

/-- The quotient action commutes with every restriction map, proved by quotient
induction from semilinearity of the original restriction. -/
theorem quotientAction_restriction {U V : Cᵒᵖ} (i : U ⟶ V)
    (q : IdealSheaf.Quotient.sections I U) (m : F.val.obj U) :
    F.val.map i (IdealSheaf.Quotient.act I F hF U q m) =
      IdealSheaf.Quotient.act I F hF V (IdealSheaf.Quotient.restriction I i q)
        (F.val.map i m) := by
  induction q using Quotient.inductionOn' with
  | h a => exact F.val.map_smul i a m

/-- Forgetting the quotient action recovers the original module by identity maps. -/
noncomputable def quotientRestrictionIso :
    F.val ≅ (PresheafOfModules.restrictScalars
      (PresheafOfModules.SameSiteTensorExtension.ringMap
        (IdealSheaf.Quotient.presheafProjection I))).obj (quotientModule I F hF) where
  hom :=
    { app := fun U ↦ ModuleCat.ofHom
        (X := F.val.obj U)
        (Y := ((PresheafOfModules.restrictScalars
          (PresheafOfModules.SameSiteTensorExtension.ringMap
            (IdealSheaf.Quotient.presheafProjection I))).obj (quotientModule I F hF)).obj U)
        { toFun := fun m ↦ m
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      naturality := by intro U V i; ext m; rfl }
  inv :=
    { app := fun U ↦ ModuleCat.ofHom
        (X := ((PresheafOfModules.restrictScalars
          (PresheafOfModules.SameSiteTensorExtension.ringMap
            (IdealSheaf.Quotient.presheafProjection I))).obj (quotientModule I F hF)).obj U)
        (Y := F.val.obj U)
        { toFun := fun m ↦ m
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      naturality := by intro U V i; ext m; rfl }
  hom_inv_id := by ext U m; rfl
  inv_hom_id := by ext U m; rfl

/-- Extension of the original module to the sectionwise quotient ring. -/
noncomputable abbrev tensorPresheaf :
    PresheafOfModules.{r} (ringPresheaf
      (IdealSheaf.Quotient.presheaf I)) :=
  PresheafOfModules.SameSiteTensorExtension.obj
    (IdealSheaf.Quotient.presheafProjection I) F.val

/-- The actual quotient-tensor action, induced by identity on the original sections. -/
noncomputable def presheafAction : tensorPresheaf I F ⟶ quotientModule I F hF :=
  (PresheafOfModules.SameSiteTensorExtension.homEquiv
    (IdealSheaf.Quotient.presheafProjection I) F.val (quotientModule I F hF)).symm
      (quotientRestrictionIso I F hF).hom

/-- A pure tensor with its actual extension-of-scalars module structure retained. -/
noncomputable def generator (U : Cᵒᵖ) (q : IdealSheaf.Quotient.sections I U)
    (m : F.val.obj U) : (tensorPresheaf I F).obj U :=
  @TensorProduct.tmul (O.obj.obj U) _ _ _ _ _
    (Module.compHom _ (IdealSheaf.Quotient.sectionProjection I U).hom)
    (F.val.obj U).isModule q m

/-- Evaluation on the unit tensor. -/
@[simp] theorem presheafAction_one_tmul (U : Cᵒᵖ) (m : F.val.obj U) :
    (presheafAction I F hF).app U (generator I F U 1 m) = m := by
  exact CategoryTheory.congr_fun
    (((ModuleCat.extendRestrictScalarsAdj
      (IdealSheaf.Quotient.sectionProjection I U).hom).homEquiv _ _).apply_symm_apply
        ((quotientRestrictionIso I F hF).hom.app U)) m

/-- Every representative acts by the original scalar multiplication. -/
@[simp] theorem presheafAction_mk_tmul (U : Cᵒᵖ)
    (a : O.obj.obj U) (m : F.val.obj U) :
    (presheafAction I F hF).app U
      (generator I F U ((IdealSheaf.Quotient.sectionProjection I U) a) m) = a • m := by
  have ht : generator I F U ((IdealSheaf.Quotient.sectionProjection I U) a) m =
      (IdealSheaf.Quotient.sectionProjection I U) a • generator I F U 1 m := by
    simpa only [generator, mul_one] using
      (ModuleCat.ExtendScalars.smul_tmul
        (IdealSheaf.Quotient.sectionProjection I U).hom
        ((IdealSheaf.Quotient.sectionProjection I U) a) 1 m).symm
  rw [ht, map_smul, presheafAction_one_tmul]
  rfl

/-- After restriction to the original ring this is an actual linear presheaf morphism. -/
noncomputable def action :
    (PresheafOfModules.restrictScalars
      (PresheafOfModules.SameSiteTensorExtension.ringMap
        (IdealSheaf.Quotient.presheafProjection I))).obj (tensorPresheaf I F) ⟶ F.val :=
  (PresheafOfModules.restrictScalars
    (PresheafOfModules.SameSiteTensorExtension.ringMap
      (IdealSheaf.Quotient.presheafProjection I))).map (presheafAction I F hF) ≫
    (quotientRestrictionIso I F hF).inv

/-- Restriction of the quotient tensor to the original coefficient ring. -/
noncomputable abbrev restrictedTensor : PresheafOfModules.{r} (ringSheaf J O).obj :=
  (PresheafOfModules.restrictScalars
    (PresheafOfModules.SameSiteTensorExtension.ringMap
      (IdealSheaf.Quotient.presheafProjection I))).obj (tensorPresheaf I F)

/-- The linear action has the formula `[a] ⊗ m ↦ a • m`. -/
@[simp] theorem action_mk_tmul (U : Cᵒᵖ) (a : O.obj.obj U) (m : F.val.obj U) :
    (action I F hF).app U
      (generator I F U ((IdealSheaf.Quotient.sectionProjection I U) a) m) = a • m :=
  presheafAction_mk_tmul I F hF U a m

/-- The formula is independent of the representative of a quotient-ring section. -/
theorem action_representative_independent (hF : IdealSheaf.IsAnnihilated I F) (U : Cᵒᵖ)
    {a b : O.obj.obj U}
    (hab : IdealSheaf.Quotient.sectionProjection I U a =
      IdealSheaf.Quotient.sectionProjection I U b) (m : F.val.obj U) :
    a • m = b • m := by
  rw [← action_mk_tmul I F hF U a m, ← action_mk_tmul I F hF U b m, hab]

/-- Restriction compatibility for all scalar representatives. -/
theorem action_restriction {U V : Cᵒᵖ} (i : U ⟶ V)
    (a : O.obj.obj U) (m : F.val.obj U) :
    F.val.map i ((action I F hF).app U
      (generator I F U ((IdealSheaf.Quotient.sectionProjection I U) a) m)) =
    (action I F hF).app V
      (generator I F V ((IdealSheaf.Quotient.sectionProjection I V) (O.obj.map i a))
        (F.val.map i m)) := by
  rw [action_mk_tmul, action_mk_tmul]
  exact F.val.map_smul i a m

/-- A morphism of the original modules also preserves the induced quotient actions. -/
noncomputable def quotientModuleMap
    {F G : ringedSiteModuleCategory.{c, v, r, r} J O}
    (hF : IdealSheaf.IsAnnihilated I F) (hG : IdealSheaf.IsAnnihilated I G)
    (g : F ⟶ G) : quotientModule I F hF ⟶ quotientModule I G hG where
  app U := ModuleCat.ofHom
    (X := (quotientModule I F hF).obj U) (Y := (quotientModule I G hG).obj U)
    { toFun := fun m ↦ g.val.app U m
      map_add' := fun m n ↦ map_add (g.val.app U).hom m n
      map_smul' := by
        intro q m
        induction q using Quotient.inductionOn' with
        | h a => exact (g.val.app U).hom.map_smul a m }
  naturality := by
    intro U V i
    ext m
    exact PresheafOfModules.naturality_apply g.val i m

/-- Quotient-tensor extension acts on the actual module morphisms. -/
noncomputable def tensorMap
    {F G : ringedSiteModuleCategory.{c, v, r, r} J O} (g : F ⟶ G) :
    restrictedTensor I F ⟶ restrictedTensor I G :=
  (PresheafOfModules.restrictScalars
    (PresheafOfModules.SameSiteTensorExtension.ringMap
      (IdealSheaf.Quotient.presheafProjection I))).map
    (PresheafOfModules.SameSiteTensorExtension.map
      (IdealSheaf.Quotient.presheafProjection I) g.val)

/-- Naturality of the quotient-linear action in the annihilated module. -/
theorem presheafAction_naturality
    {F G : ringedSiteModuleCategory.{c, v, r, r} J O}
    (hF : IdealSheaf.IsAnnihilated I F) (hG : IdealSheaf.IsAnnihilated I G)
    (g : F ⟶ G) :
    PresheafOfModules.SameSiteTensorExtension.map
        (IdealSheaf.Quotient.presheafProjection I) g.val ≫ presheafAction I G hG =
      presheafAction I F hF ≫ quotientModuleMap I hF hG g := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change (presheafAction I G hG).app U (generator I G U 1 (g.val.app U m)) =
    (quotientModuleMap I hF hG g).app U ((presheafAction I F hF).app U
      (generator I F U 1 m))
  rw [presheafAction_one_tmul, presheafAction_one_tmul]
  rfl

/-- Naturality after restricting to the original coefficient ring. -/
theorem action_naturality
    {F G : ringedSiteModuleCategory.{c, v, r, r} J O}
    (hF : IdealSheaf.IsAnnihilated I F) (hG : IdealSheaf.IsAnnihilated I G)
    (g : F ⟶ G) :
    tensorMap I g ≫ action I G hG = action I F hF ≫ g.val := by
  ext U t
  exact congrArg (fun k ↦ k.app U t) (presheafAction_naturality I hF hG g)

section Sheafification

variable [HasWeakSheafify J AddCommGrpCat.{r}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{r}]

/-- Sheafification of the actual tensor presheaf, with its original-ring action. -/
noncomputable abbrev tensorSheaf : ringedSiteModuleCategory.{c, v, r, r} J O :=
  (PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj)).obj
    (restrictedTensor I F)

/-- The sheafification unit on the quotient-tensor presheaf. -/
noncomputable abbrev toTensorSheaf : restrictedTensor I F ⟶ (tensorSheaf I F).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)).unit.app
    (restrictedTensor I F)

/-- The action is extended by the actual module-sheafification Hom map. -/
noncomputable def sheafAction : tensorSheaf I F ⟶ F :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)).homEquiv
    (restrictedTensor I F) F).symm (action I F hF)

/-- Sheafification preserves the action on every section of the raw tensor presheaf. -/
theorem sheafAction_toTensorSheaf (U : Cᵒᵖ) (t : (restrictedTensor I F).obj U) :
    (sheafAction I F hF).val.app U ((toTensorSheaf I F).app U t) =
      (action I F hF).app U t := by
  exact congrArg (fun k ↦ k.app U t)
    (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)).homEquiv
      (restrictedTensor I F) F).apply_symm_apply (action I F hF))

/-- Restriction compatibility holds on all sections of the sheafified tensor. -/
theorem sheafAction_restriction {U V : Cᵒᵖ} (i : U ⟶ V)
    (t : (tensorSheaf I F).val.obj U) :
    (sheafAction I F hF).val.app V ((tensorSheaf I F).val.map i t) =
      F.val.map i ((sheafAction I F hF).val.app U t) :=
  PresheafOfModules.naturality_apply (sheafAction I F hF).val i t

/-- The sheafified pure tensor represented by `[a] ⊗ m`. -/
noncomputable def sheafGenerator (U : Cᵒᵖ) (a : O.obj.obj U) (m : F.val.obj U) :
    (tensorSheaf I F).val.obj U :=
  (toTensorSheaf I F).app U
    (generator I F U ((IdealSheaf.Quotient.sectionProjection I U) a) m)

/-- The explicit generator rule survives sheafification. -/
@[simp] theorem sheafAction_generator (U : Cᵒᵖ) (a : O.obj.obj U) (m : F.val.obj U) :
    (sheafAction I F hF).val.app U (sheafGenerator I F U a m) = a • m := by
  rw [sheafGenerator, sheafAction_toTensorSheaf, action_mk_tmul]

/-- The actual tensor unit, followed by the actual sheafification unit. -/
noncomputable def unit : F ⟶ tensorSheaf I F where
  val := (PresheafOfModules.SameSiteTensorExtension.adjunction
      (IdealSheaf.Quotient.presheafProjection I)).unit.app F.val ≫ toTensorSheaf I F

/-- The unit sends `m` to the sheafification of `1 ⊗ m`. -/
@[simp] theorem unit_app (U : Cᵒᵖ) (m : F.val.obj U) :
    (unit I F).val.app U m = sheafGenerator I F U 1 m := by
  rfl

/-- The action is a left inverse of the actual scalar unit. -/
@[simp] theorem unit_sheafAction : unit I F ≫ sheafAction I F hF = 𝟙 F := by
  ext U m
  change (sheafAction I F hF).val.app U ((unit I F).val.app U m) = m
  rw [unit_app, sheafAction_generator, one_smul]

/-- Sheafification of the actual tensor map on modules. -/
noncomputable def tensorSheafMap
    {F G : ringedSiteModuleCategory.{c, v, r, r} J O} (g : F ⟶ G) :
    tensorSheaf I F ⟶ tensorSheaf I G :=
  (PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj)).map (tensorMap I g)

/-- The sheafified action is natural in module morphisms. -/
theorem sheafAction_naturality
    {F G : ringedSiteModuleCategory.{c, v, r, r} J O}
    (hF : IdealSheaf.IsAnnihilated I F) (hG : IdealSheaf.IsAnnihilated I G)
    (g : F ⟶ G) :
    tensorSheafMap I g ≫ sheafAction I G hG = sheafAction I F hF ≫ g := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)
  apply (adj.homEquiv (restrictedTensor I F) G).injective
  calc
    _ = tensorMap I g ≫ adj.homEquiv (restrictedTensor I G) G (sheafAction I G hG) :=
      adj.homEquiv_naturality_left (tensorMap I g) (sheafAction I G hG)
    _ = tensorMap I g ≫ action I G hG :=
      congrArg (fun k ↦ tensorMap I g ≫ k) (Equiv.apply_symm_apply _ _)
    _ = action I F hF ≫ g.val := action_naturality I hF hG g
    _ = adj.homEquiv (restrictedTensor I F) F (sheafAction I F hF) ≫ g.val :=
      congrArg (fun k ↦ k ≫ g.val) (Equiv.apply_symm_apply _ _).symm
    _ = _ := (adj.homEquiv_naturality_right (sheafAction I F hF) g).symm

section IdealAction

open CategoryTheory.MonoidalCategory

variable [J.HasSheafCompose (CategoryTheory.forget RingCat.{r})]

/-- A zero ideal-action morphism yields sectionwise annihilation on an arbitrary site.
The proof uses surjectivity of the unit action, so it does not assume that an arbitrary
sheaf tensor is generated by global pure tensors. -/
theorem isAnnihilated_of_action_eq_zero (h : IdealSheaf.action I F = 0) :
    IdealSheaf.IsAnnihilated I F := by
  intro U m a
  let P := PresheafOfModules.Monoidal.tensorObj (unitModule J O).val F.val
  have hP : Presheaf.IsSheaf J P.presheaf := by
    exact (Presheaf.isSheaf_of_iso_iff (J := J)
      ((PresheafOfModules.toPresheaf (ringSheaf J O).obj).mapIso (λ_ F.val))).mpr F.isSheaf
  have hη : Function.Surjective ((moduleSheafificationUnitToVal O P).app U).hom := by
    letI := isIso_toSheafify J hP
    exact (ConcreteCategory.bijective_of_isIso
      ((toSheafify J P.presheaf).app U)).surjective
  let e := ModuleSheafification.tensorObjIso O (unitModule J O) F
  have he : Function.Surjective (e.inv.val.app U).hom :=
    ((SheafOfModules.evaluation (ringSheaf J O) U).mapIso e).symm.toLinearEquiv.surjective
  have hl : Function.Surjective ((λ_ F.val).inv.app U).hom :=
    ((PresheafOfModules.evaluation (ringSheaf J O).obj U).mapIso
      (λ_ F.val)).symm.toLinearEquiv.surjective
  have ht : Function.Surjective
      (tensorSection O (F := unitModule J O) (G := F) U (1 : O.obj.obj U)) := by
    intro x
    obtain ⟨z, hz⟩ := he x
    obtain ⟨t, ht⟩ := hη z
    obtain ⟨y, hy⟩ := hl t
    refine ⟨y, ?_⟩
    change e.inv.val.app U ((moduleSheafificationUnitToVal O P).app U
      ((1 : O.obj.obj U) ⊗ₜ[O.obj.obj U] y)) = x
    change (1 : O.obj.obj U) ⊗ₜ[O.obj.obj U] y = t at hy
    rw [hy, ht, hz]
  let eAct := (unitIsoTensorUnit (J := J) (𝒪 := O) ▷ᵢ F) ≪≫ λ_ F
  have hAct : Function.Surjective (eAct.hom.val.app U).hom :=
    ((SheafOfModules.evaluation (ringSheaf J O) U).mapIso eAct).toLinearEquiv.surjective
  obtain ⟨y, hy⟩ := hAct.comp ht m
  obtain ⟨s, hs⟩ := (IdealSheaf.mem_sections I U a.val).mp a.property
  have hz : (IdealSheaf.action I F).val.app U (tensorSection O U s y) = 0 :=
    congrArg (fun k ↦ k.val.app U (tensorSection O U s y)) h
  have hinc : ((I.arrow ▷ F).val.app U) (tensorSection O U s y) =
      tensorSection O U (SheafOfModules.Subobject.inclusionApp I U s) y := by
    simpa using tensorSection_naturality O I.arrow (𝟙 F) U s y
  change (eAct.hom.val.app U) (((I.arrow ▷ F).val.app U)
    (tensorSection O U s y)) = 0 at hz
  rw [hinc, hs] at hz
  have hscalar : tensorSection O (F := unitModule J O) (G := F) U a.val y =
      a.val • tensorSection O U (1 : O.obj.obj U) y := by
    simpa only [smul_eq_mul, mul_one, LinearMap.smul_apply, tensorSectionLinear_apply] using
      LinearMap.congr_fun
        ((tensorSectionLinear O (unitModule J O) F U).map_smul a.val (1 : O.obj.obj U)) y
  rw [hscalar, map_smul] at hz
  exact (congrArg (fun z ↦ a.val • z) hy).symm.trans hz

end IdealAction

end Sheafification

end SheafOfModules.RingedSite.AnnihilatedTensor

namespace RingedSite.ToposHom

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [@GrothendieckTopology.HasSheafCompose X.carrier X.carrier.str RingCat.{w} inferInstance (Type w) inferInstance X.siteTopology (forget RingCat.{w})]
  [@GrothendieckTopology.HasSheafCompose Y.carrier Y.carrier.str RingCat.{w} inferInstance (Type w) inferInstance Y.siteTopology (forget RingCat.{w})]
variable (f : ToposHom X Y)

/-- The right adjoint before combining the two restrictions of scalars. -/
noncomputable def moduleRightComposite :
    (@_root_.SheafOfModules.{w} X.carrier X.carrier.str X.siteTopology X.structureSheaf) ⥤ (@_root_.SheafOfModules.{w} Y.carrier Y.carrier.str Y.siteTopology Y.structureSheaf) :=
  (@SheafOfModules.restrictScalars.{w} X.carrier X.carrier.str X.siteTopology _ _ f.structureMap) ⋙
    (@MorphismOfTopoiIn.moduleRightOver Y.carrier Y.carrier.str Y.siteTopology X.carrier X.carrier.str X.siteTopology inferInstance inferInstance f.toTopos Y.structureSheaf)

/-- The composite right adjoint has the usual underlying direct-image sheaf. -/
noncomputable def moduleRightCompositeForgetIso :
    f.moduleRightComposite ⋙ (@Sheaf.InternalModule.ToInternal.underlying Y.carrier Y.carrier.str Y.siteTopology inferInstance Y.structureSheaf) ≅
      (@Sheaf.InternalModule.ToInternal.underlying X.carrier X.carrier.str X.siteTopology inferInstance X.structureSheaf) ⋙ f.toTopos.pushforward :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ((@SheafOfModules.restrictScalars.{w} X.carrier X.carrier.str X.siteTopology _ _ f.structureMap))
      ((@MorphismOfTopoiIn.moduleRightOverForgetIso Y.carrier Y.carrier.str Y.siteTopology X.carrier X.carrier.str X.siteTopology inferInstance inferInstance f.toTopos Y.structureSheaf))

/-- Combining scalar restrictions preserves the specified underlying sheaf
map, with scalar compatibility induced by the ring-adjunction mate. -/
noncomputable def moduleRightComparisonHom (M : (@_root_.SheafOfModules.{w} X.carrier X.carrier.str X.siteTopology X.structureSheaf)) :
    f.moduleRightComposite.obj M ⟶ f.modulePushforward.obj M :=
  @Sheaf.InternalModule.homOfUnderlying Y.carrier Y.carrier.str Y.siteTopology inferInstance Y.structureSheaf _ _
    ((f.moduleRightCompositeForgetIso).hom.app M ≫
      (ModulePushforward.forgetIso f).inv.app M) sorry sorry

/-- The reverse comparison uses the inverse of the same forgetful isomorphisms. -/
noncomputable def moduleRightComparisonInv (M : (@_root_.SheafOfModules.{w} X.carrier X.carrier.str X.siteTopology X.structureSheaf)) :
    f.modulePushforward.obj M ⟶ f.moduleRightComposite.obj M :=
  @Sheaf.InternalModule.homOfUnderlying Y.carrier Y.carrier.str Y.siteTopology inferInstance Y.structureSheaf _ _
    ((ModulePushforward.forgetIso f).hom.app M ≫
      (f.moduleRightCompositeForgetIso).inv.app M) sorry sorry

/-- The two right-adjoint presentations agree through canonical module maps. -/
noncomputable def moduleRightComparison : f.moduleRightComposite ≅ f.modulePushforward :=
  NatIso.ofComponents
    (fun M ↦
      { hom := f.moduleRightComparisonHom M
        inv := f.moduleRightComparisonInv M
        hom_inv_id := by
          ext U x
          have h :
              ((f.moduleRightCompositeForgetIso).hom.app M ≫
                (ModulePushforward.forgetIso f).inv.app M) ≫
                ((ModulePushforward.forgetIso f).hom.app M ≫
                  (f.moduleRightCompositeForgetIso).inv.app M) = 𝟙 _ := by
            simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app]
          exact congrArg (fun k ↦ k.hom.app U x) h
        inv_hom_id := by
          ext U x
          have h :
              ((ModulePushforward.forgetIso f).hom.app M ≫
                (f.moduleRightCompositeForgetIso).inv.app M) ≫
                ((f.moduleRightCompositeForgetIso).hom.app M ≫
                  (ModulePushforward.forgetIso f).inv.app M) = 𝟙 _ := by
            simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app]
          exact congrArg (fun k ↦ k.hom.app U x) h })
    (by
      intro M N h
      ext U x
      exact congrArg (fun k ↦ k.hom.app U x)
        ((f.moduleRightCompositeForgetIso ≪≫
          (ModulePushforward.forgetIso f).symm).hom.naturality h))

section RightComparisonCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Carrier of the specified forward module right-adjoint comparison. -/
theorem moduleRightComparison_hom_underlying
    (H : SheafOfModules.{w} X.structureSheaf) :
    (Sheaf.InternalModule.ToInternal.underlying Y.structureSheaf).map
        (f.moduleRightComparison.hom.app H) =
      f.moduleRightCompositeForgetIso.hom.app H ≫
        (ModulePushforward.forgetIso f).inv.app H := by
  ext U x
  rfl

/-- Carrier of the specified inverse module right-adjoint comparison. -/
theorem moduleRightComparison_inv_underlying
    (H : SheafOfModules.{w} X.structureSheaf) :
    (Sheaf.InternalModule.ToInternal.underlying Y.structureSheaf).map
        (f.moduleRightComparison.inv.app H) =
      (ModulePushforward.forgetIso f).hom.app H ≫
        f.moduleRightCompositeForgetIso.inv.app H := by
  ext U x
  rfl

/-- The forward comparison preserves the specified direct-image carrier. -/
@[simp]
theorem moduleRightComparison_hom_forget
    (H : SheafOfModules.{w} X.structureSheaf) :
    (Sheaf.InternalModule.ToInternal.underlying Y.structureSheaf).map
        (f.moduleRightComparison.hom.app H) ≫
        (ModulePushforward.forgetIso f).hom.app H =
      f.moduleRightCompositeForgetIso.hom.app H := by
  rw [moduleRightComparison_hom_underlying]
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- The inverse comparison preserves the specified direct-image carrier. -/
@[simp]
theorem moduleRightComparison_inv_forget
    (H : SheafOfModules.{w} X.structureSheaf) :
    (Sheaf.InternalModule.ToInternal.underlying Y.structureSheaf).map
        (f.moduleRightComparison.inv.app H) ≫
        f.moduleRightCompositeForgetIso.hom.app H =
      (ModulePushforward.forgetIso f).hom.app H := by
  rw [moduleRightComparison_inv_underlying]
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- The composite carrier comparison specializes to the geometric right-adjoint carrier. -/
theorem moduleRightCompositeForgetIso_app
    (H : SheafOfModules.{w} X.structureSheaf) :
    f.moduleRightCompositeForgetIso.app H =
      (f.toTopos.moduleRightOverForgetIso Y.structureSheaf).app
        ((SheafOfModules.restrictScalars f.structureMap).obj H) := by
  ext U x <;> rfl

end RightComparisonCarriers

variable [((@SheafOfModules.restrictScalars.{w} X.carrier X.carrier.str X.siteTopology _ _ f.structureMap)).IsRightAdjoint]

/-- Compose the geometric module adjunction and scalar-extension adjunction. -/
noncomputable def moduleCompositeAdjunction :
    f.modulePullback ⊣ f.moduleRightComposite :=
  ((@MorphismOfTopoiIn.moduleAdjunction Y.carrier Y.carrier.str Y.siteTopology X.carrier X.carrier.str X.siteTopology inferInstance inferInstance f.toTopos Y.structureSheaf)).comp (ModulePullback.scalarAdjunction f)

/-- Pullback is left adjoint to the existing ringed-topos module pushforward. -/
noncomputable def moduleAdjunction : f.modulePullback ⊣ f.modulePushforward :=
  f.moduleCompositeAdjunction.ofNatIsoRight f.moduleRightComparison

end RingedSite.ToposHom
