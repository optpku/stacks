module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Glueing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Differentials

/-!
# Transitivity for relative differentials of algebraic spaces

For composable morphisms `X ⟶ Y ⟶ B` of algebraic spaces over a scheme `S`, the
canonical comparison morphisms form the right-exact transitivity sequence

  `(Modules.pullback f).obj (relativeDifferentials g) ⟶ relativeDifferentials (f ≫ g) ⟶
  relativeDifferentials f ⟶ 0`.

The maps and short complex are explicit data; exactness and epimorphy are recorded
separately.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.Sheaf.InternalModule

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Differentials.Transitivity

variable {S : Scheme.{u}} {X Y B : AlgebraicSpace S}

/-- The canonical map `(Modules.pullback f).obj (relativeDifferentials g) ⟶
relativeDifferentials (f ≫ g)` for composable morphisms of algebraic spaces. -/
noncomputable def baseChange (f : X ⟶ Y) (g : Y ⟶ B) :
    (Modules.pullback f).obj (relativeDifferentials g) ⟶ relativeDifferentials (f ≫ g) :=
  comparison f (𝟙 B) g (f ≫ g) (Eq.symm (Category.comp_id (f ≫ g)))

/-- `baseChange` is the differential comparison of the identity square on `B`. -/
theorem baseChange_eq (f : X ⟶ Y) (g : Y ⟶ B) :
    baseChange f g =
      comparison f (𝟙 B) g (f ≫ g) (Eq.symm (Category.comp_id (f ≫ g))) := by
  rfl

/-- The left transitivity morphism is the differential comparison attached to the identity
square on `B`. -/
theorem baseChange_isComparison (f : X ⟶ Y) (g : Y ⟶ B) :
    IsComparison f g (f ≫ g) (baseChange f g) := by
  intro U t
  simp only [baseChange, comparison, Equiv.apply_symm_apply]
  exact congrArg (fun D => D.d t)
    (SheafOfModules.RingedSite.relativeDifferentialDesc_fac.{u + 1, u, u}
      (commInverseImageStructureSheafMap g)
      (F := (ringedToposHom f).modulePushforward.obj (relativeDifferentials (f ≫ g)))
      (comparisonDerivation f (𝟙 B) g (f ≫ g)
        (Eq.symm (Category.comp_id (f ≫ g)))))

/-- The canonical map `relativeDifferentials (f ≫ g) ⟶ relativeDifferentials f` for
composable morphisms of algebraic spaces. -/
noncomputable def projection (f : X ⟶ Y) (g : Y ⟶ B) :
    relativeDifferentials (f ≫ g) ⟶ relativeDifferentials f :=
  (SmallEtaleModuleGlueing.modulesPullbackId X).inv.app (relativeDifferentials (f ≫ g)) ≫
    comparison (𝟙 X) g (f ≫ g) f (Category.id_comp (f ≫ g))

/-- `projection` is identity-pullback transport of the differential comparison of the identity
square on `X`. -/
theorem projection_eq (f : X ⟶ Y) (g : Y ⟶ B) :
    projection f g =
      (SmallEtaleModuleGlueing.modulesPullbackId X).inv.app (relativeDifferentials (f ≫ g)) ≫
        comparison (𝟙 X) g (f ≫ g) f (Category.id_comp (f ≫ g)) := by
  rfl

/-- A morphism is the right transitivity morphism when it sends every universal
`B`-relative differential to the corresponding `Y`-relative differential. -/
def IsProjection (f : X ⟶ Y) (g : Y ⟶ B)
    (tau : relativeDifferentials (f ≫ g) ⟶ relativeDifferentials f) : Prop :=
  ∀ {U : (smallEtaleSite X)ᵒᵖ} (t : (commStructureSheaf X).obj.obj U),
    tau.val.app U ((universalDerivation (f ≫ g)).d t) = (universalDerivation f).d t

section

-- Keep reductions of the existing ringed-topos comparisons local to these proofs.
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- Transport the comparison from module pullback to the explicit restriction adjunction. -/
private theorem comparison_restrict
    {X X' Y Y' : AlgebraicSpace S} (f : X' ⟶ X) [Etale f] (g : Y' ⟶ Y) (h : X ⟶ Y) (h' : X' ⟶ Y')
    (sq : f ≫ h = h' ≫ g) :
    (Modules.restrictFunctorIsoPullback f).hom.app (relativeDifferentials h) ≫
        comparison f g h h' sq =
      ((Modules.restrictAdjunction f).homEquiv _ _).symm
        (comparisonAdjoint f g h h' sq) := by
  apply ((Modules.restrictAdjunction f).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  rw [Functor.map_comp, ← Category.assoc, Modules.restrictFunctorIsoPullback_spec]
  rw [← Adjunction.homEquiv_unit]
  exact Equiv.apply_symm_apply _ _

/-- On an atlas chart, the identity comparison evaluates to the original differential. -/
private theorem comparisonSection_id_counit_atlas (f : X ⟶ Y)
    (U₀ : SmallEtale.AtlasCharts.Site X)
    (t : (commStructureSheaf X).obj.obj
      (op ((SmallEtale.AtlasCharts.inclusion X).obj U₀))) :
    let U := (SmallEtale.AtlasCharts.inclusion X).obj U₀
    ((Modules.restrictAdjunction (𝟙 X)).counit.app (relativeDifferentials f)).val.app (op U)
      (comparisonSection (𝟙 X) f t) = (universalDerivation f).d t := by
  dsimp only
  let U := (SmallEtale.AtlasCharts.inclusion X).obj U₀
  let V := (Modules.restrictPostcompose (𝟙 X)).obj U
  let a : StructuredArrow (op ((etaleBaseChange (𝟙 X)).obj V))
      (SpacesEtale.AtlasCharts.inclusion X).op :=
    StructuredArrow.mk (Y := op U₀) (Modules.restrictGraphOver (𝟙 X) U).op
  have hn := Modules.restrictGraphOver_type_naturality (𝟙 X)
    (universalDerivation_typeHom f) U
  have hr := EtaleRingedTopos.structureUnderlying_chartEvaluation (𝟙 X) V a t
  have he := congrArg (fun k => k.left)
    (Modules.restrictPostcomposeHomOfSquare_graph (𝟙 X) U)
  change EtaleRingedTopos.schemeMap (𝟙 X) V a = 𝟙 U.left at he
  rw [he] at hr
  have hr' : EtaleTopos.extensionEvaluation X (EtaleRingedTopos.structureTypes X)
      (Modules.restrictGraphOver (𝟙 X) U)
      ((EtaleRingedTopos.structureUnderlying (𝟙 X)).hom.app (op V) t) = t := by
    rw [EtaleRingedTopos.forgetIso_eq_refl] at hr
    change EtaleTopos.extensionEvaluation X (EtaleRingedTopos.structureTypes X)
        (Modules.restrictGraphOver (𝟙 X) U)
        ((EtaleRingedTopos.structureUnderlying (𝟙 X)).hom.app (op V) t) =
      (𝟙 U.left.left : U.left.left ⟶ U.left.left).appTop t at hr
    simpa only [Scheme.Hom.id_appTop, CommRingCat.id_apply] using hr
  have hs : comparisonSectionTypeHom (𝟙 X) f =
      EtaleRingedTopos.structureUnderlying (𝟙 X) ≫
        (typePushforward (𝟙 X)).map (universalDerivation_typeHom f) := by
    unfold comparisonSectionTypeHom
    have hf : (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map
          (structureSheafMap (𝟙 X)) ≫
        (ringPushforwardForgetIso (𝟙 X)).hom.app (structureSheaf X) =
        EtaleRingedTopos.structureUnderlying (𝟙 X) := by
      change (EtaleRingedTopos.structureUnderlying (𝟙 X) ≫
          (EtaleRingedTopos.forgetIso (𝟙 X)).inv.app (structureSheaf X)) ≫
        (EtaleRingedTopos.forgetIso (𝟙 X)).hom.app (structureSheaf X) = _
      simp only [Category.assoc, Iso.inv_hom_id_app]
      exact Category.comp_id _
    rw [← Category.assoc, hf]
    rfl
  let e := (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom (𝟙 X))).app
    (relativeDifferentials f)
  change EtaleTopos.extensionEvaluation X _ (Modules.restrictGraphOver (𝟙 X) U)
    (e.hom.hom.app (op V) (e.inv.hom.app (op V)
      ((comparisonSectionTypeHom (𝟙 X) f).hom.app (op V) t))) = _
  have hc := congrArg (fun k => k.hom.app (op V)
    ((comparisonSectionTypeHom (𝟙 X) f).hom.app (op V) t)) e.inv_hom_id
  change e.hom.hom.app (op V) (e.inv.hom.app (op V)
    ((comparisonSectionTypeHom (𝟙 X) f).hom.app (op V) t)) = _ at hc
  rw [hc, hs]
  change EtaleTopos.extensionEvaluation X _ (Modules.restrictGraphOver (𝟙 X) U)
    ((((EtaleTopos.extension X).map (universalDerivation_typeHom f)).hom.app
      (op ((etaleBaseChange (𝟙 X)).obj V)))
      ((EtaleRingedTopos.structureUnderlying (𝟙 X)).hom.app (op V) t)) = _
  have hn' := ConcreteCategory.congr_hom hn
    ((EtaleRingedTopos.structureUnderlying (𝟙 X)).hom.app (op V) t)
  change _ = (universalDerivation_typeHom f).hom.app (op U)
    (EtaleTopos.extensionEvaluation X (EtaleRingedTopos.structureTypes X)
      (Modules.restrictGraphOver (𝟙 X) U)
      ((EtaleRingedTopos.structureUnderlying (𝟙 X)).hom.app (op V) t)) at hn'
  exact hn'.trans (congrArg ((universalDerivation_typeHom f).hom.app (op U)) hr')

/-- The canonical transitivity projection satisfies its generator characterization. -/
theorem projection_isProjection (f : X ⟶ Y) (g : Y ⟶ B) :
    IsProjection f g (projection f g) := by
  have h : universalDerivation_typeHom (f ≫ g) ≫
      (ToInternal.underlying (structureSheaf X)).map (projection f g) =
      universalDerivation_typeHom f := by
    apply (EtaleTopos.smallEquivalence X).functor.map_injective
    ext U₀ t
    let U := (SmallEtale.AtlasCharts.inclusion X).obj U₀.unop
    change (projection f g).val.app (op U)
      ((universalDerivation (f ≫ g)).d (X := op U) t) =
        (universalDerivation f).d (X := op U) t
    change ((Modules.restrictFunctorIsoPullback (𝟙 X)).hom.app
        (relativeDifferentials (f ≫ g)) ≫
      comparison (𝟙 X) g (f ≫ g) f (Category.id_comp (f ≫ g))).val.app (op U)
        ((universalDerivation (f ≫ g)).d t) = _
    rw [comparison_restrict, Adjunction.homEquiv_counit]
    change ((Modules.restrictAdjunction (𝟙 X)).counit.app
        (relativeDifferentials f)).val.app (op U)
      ((comparisonAdjoint (𝟙 X) g (f ≫ g) f
        (Category.id_comp (f ≫ g))).val.app (op U)
          ((universalDerivation (f ≫ g)).d t)) = _
    have hd := comparison_d (𝟙 X) g (f ≫ g) f (Category.id_comp (f ≫ g)) (U := op U) t
    simp only [comparison, Equiv.apply_symm_apply] at hd
    exact (congrArg (fun s =>
      ((Modules.restrictAdjunction (𝟙 X)).counit.app (relativeDifferentials f)).val.app
        (op U) s) hd).trans (comparisonSection_id_counit_atlas f U₀.unop t)
  intro U t
  exact congrArg (fun k => k.hom.app U t) h

private theorem comparisonSection_self_zero (f : X ⟶ Y) {U : (smallEtaleSite Y)ᵒᵖ}
    (t : (commStructureSheaf Y).obj.obj U) : comparisonSection f f t = 0 := by
  have hi : IsIso ((forget₂ CommRingCat RingCat).map
      ((commInverseImageStructureSheafMap (𝟙 Y)).hom.app U)) := by
    rw [commInverseImageStructureSheafMap_app]
    dsimp only [commInverseImageStructureSheaf_forget, commStructureSheaf_forget,
      eqToHom_refl, NatTrans.id_app, Category.id_comp, Category.comp_id]
    infer_instance
  letI : IsIso ((commInverseImageStructureSheafMap (𝟙 Y)).hom.app U) :=
    isIso_of_reflects_iso _ (forget₂ CommRingCat RingCat)
  obtain ⟨a, ha⟩ :=
    (ConcreteCategory.bijective_of_isIso
      ((commInverseImageStructureSheafMap (𝟙 Y)).hom.app U)).surjective t
  rw [← ha]
  exact comparisonSection_base f (𝟙 Y) (𝟙 Y) f rfl a

private theorem sectionTransport_naturality
    {X Y : AlgebraicSpace S} (F : X.Modules ⥤ Y.Modules)
    (G : Sheaf (smallEtaleTopology X) (Type u) ⥤
      Sheaf (smallEtaleTopology Y) (Type u))
    (e : F ⋙ ToInternal.underlying (structureSheaf Y) ≅
      ToInternal.underlying (structureSheaf X) ⋙ G)
    {M N : X.Modules} (a : M ⟶ N) {U : (smallEtaleSite Y)ᵒᵖ}
    (s : (G.obj ((ToInternal.underlying (structureSheaf X)).obj M)).obj.obj U) :
    (F.map a).val.app U
        (ToInternal.sectionEquiv (structureSheaf Y) (F.obj M) U
          ((e.inv.app M).hom.app U s)) =
      ToInternal.sectionEquiv (structureSheaf Y) (F.obj N) U
        ((e.inv.app N).hom.app U
          ((G.map ((ToInternal.underlying (structureSheaf X)).map a)).hom.app U s)) := by
  exact (congrArg (fun k =>
    ToInternal.sectionEquiv (structureSheaf Y) (F.obj N) U (k.hom.app U s))
      (e.inv.naturality a)).symm

private theorem comparisonSection_projection (f : X ⟶ Y) (g : Y ⟶ B) {U : (smallEtaleSite Y)ᵒᵖ}
    (t : (commStructureSheaf Y).obj.obj U) :
    (((ringedToposHom f).modulePushforward.map (projection f g)).val.app U)
      (comparisonSection f (f ≫ g) t) = comparisonSection f f t := by
  have hp : universalDerivation_typeHom (f ≫ g) ≫
      (ToInternal.underlying (structureSheaf X)).map (projection f g) =
      universalDerivation_typeHom f := by
    ext V s
    exact projection_isProjection f g s
  have hs : comparisonSectionTypeHom f (f ≫ g) ≫
      (ringedToposHom f).toTopos.pushforward.map
        ((ToInternal.underlying (structureSheaf X)).map (projection f g)) =
      comparisonSectionTypeHom f f := by
    unfold comparisonSectionTypeHom
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, hp]
  have hn := sectionTransport_naturality
    (ringedToposHom f).modulePushforward (ringedToposHom f).toTopos.pushforward
    (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f))
    (projection f g) ((comparisonSectionTypeHom f (f ≫ g)).hom.app U t)
  refine hn.trans ?_
  apply congrArg (fun s => ToInternal.sectionEquiv (structureSheaf Y)
    ((ringedToposHom f).modulePushforward.obj (relativeDifferentials f)) U
      (((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).inv.app
        (relativeDifferentials f)).hom.app U s))
  exact congrArg (fun k => k.hom.app U t) hs


/-- The canonical transitivity maps of relative differentials have zero composite. -/
theorem baseChange_comp_projection (f : X ⟶ Y) (g : Y ⟶ B) :
    baseChange f g ≫ projection f g = 0 := by
  apply ((Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  have hz : (Modules.pullbackPushforwardAdjunction f).homEquiv
      (relativeDifferentials g) (relativeDifferentials f) 0 = 0 := by
    simp [Adjunction.homEquiv_unit]
  rw [Adjunction.homEquiv_naturality_right, hz]
  apply SheafOfModules.RingedSite.relativeDifferential_postcomp_injective
    (commInverseImageStructureSheafMap g)
  ext U t
  change (((Modules.pushforward f).map (projection f g)).val.app U)
    (((Modules.pullbackPushforwardAdjunction f).homEquiv _ _ (baseChange f g)).val.app U
      ((universalDerivation g).d t)) = 0
  rw [baseChange_isComparison f g t]
  exact (comparisonSection_projection f g t).trans (comparisonSection_self_zero f t)
end

/-- The canonical transitivity short complex for relative differentials of composable
morphisms of algebraic spaces. -/
noncomputable def complex (f : X ⟶ Y) (g : Y ⟶ B) : ShortComplex X.Modules :=
  ShortComplex.mk (baseChange f g) (projection f g) (baseChange_comp_projection f g)

/-- `complex` is the short complex on `baseChange` and `projection`. -/
theorem complex_eq (f : X ⟶ Y) (g : Y ⟶ B) :
    complex f g =
      ShortComplex.mk (baseChange f g) (projection f g) (baseChange_comp_projection f g) := by
  rfl

/-- The canonical transitivity short complex of two morphisms of algebraic spaces is
exact. -/
theorem exact (f : X ⟶ Y) (g : Y ⟶ B) : (complex f g).Exact :=
  sorry

/-- The projection in the transitivity sequence of relative differentials of algebraic
spaces is an epimorphism. -/
instance projection_epi (f : X ⟶ Y) (g : Y ⟶ B) : Epi (projection f g) := by
  constructor
  intro F a b h
  apply SheafOfModules.RingedSite.relativeDifferential_postcomp_injective
    (commInverseImageStructureSheafMap f)
  ext U t
  have h' := congrArg (fun k => k.val.app U ((universalDerivation (f ≫ g)).d t)) h
  change a.val.app U ((universalDerivation f).d t) =
    b.val.app U ((universalDerivation f).d t)
  change a.val.app U ((projection f g).val.app U
      ((universalDerivation (f ≫ g)).d t)) =
    b.val.app U ((projection f g).val.app U
      ((universalDerivation (f ≫ g)).d t)) at h'
  simpa only [projection_isProjection f g] using h'

/-- For two composable morphisms of algebraic spaces, the canonical transitivity complex of
relative differentials is exact and its projection is an epimorphism. -/
theorem exact_and_epi (f : X ⟶ Y) (g : Y ⟶ B) :
    (complex f g).Exact ∧ Epi (projection f g) := by
  exact ⟨exact f g, projection_epi f g⟩

end AlgebraicGeometry.AlgebraicSpace.Hom.Differentials.Transitivity
