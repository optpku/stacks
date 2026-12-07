module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.AmbientSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.InvariantSection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommInvariants
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.GeometricPoint
noncomputable section
universe u

namespace NoncommAssociatedSections
open AlgebraicGeometry.Scheme.AmbientAssociatedSheaf
variable {X : Scheme.{u}} (Λ : Type (u + 1)) [Ring Λ] [Finite Λ]
variable [ConnectedSpace X] (xbar : GeometricPoint X)
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]

/-- Global sections are evaluation on the identity object of the small étale site. -/
def sections : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ) ⥤ ModuleCat.{u + 1} Λ :=
  sheafToPresheaf _ _ ⋙ (CategoryTheory.evaluation X.Etaleᵒᵖ (ModuleCat.{u + 1} Λ)).obj (op (AlgebraicGeometry.Scheme.Etale.globalEtale X))

/-- Compatibility alias for the shared pointing of the identity étale object. -/
abbrev globalPoint : (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).fiber.obj (AlgebraicGeometry.Scheme.Etale.globalEtale X) :=
  AlgebraicGeometry.Scheme.AmbientAssociatedSheaf.globalPoint xbar

/-- The section-to-stalk morphism is the actual germ map at the geometric point. -/
def sectionGerm (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (sections Λ).obj F ⟶ (StalkRepresentation.stalk Λ xbar).obj F :=
  (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber (AlgebraicGeometry.Scheme.Etale.globalEtale X) (AlgebraicGeometry.Scheme.AmbientAssociatedSheaf.globalPoint xbar) F.obj

omit [Finite Λ] [ConnectedSpace X]
  [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
  [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)] in
/-- Germ evaluation commutes with morphisms of sheaves. -/
theorem sectionGerm_naturality
    {F H : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)} (f : F ⟶ H) :
    (sections Λ).map f ≫ sectionGerm Λ xbar H =
      sectionGerm Λ xbar F ≫ (StalkRepresentation.stalk Λ xbar).map f := by
  exact ((AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber_naturality
    f.hom (AlgebraicGeometry.Scheme.Etale.globalEtale X)
    (AlgebraicGeometry.Scheme.AmbientAssociatedSheaf.globalPoint xbar)).symm

/-- Sections of the ambient associated sheaf, as a functor on all discrete representations. -/
def realizedSections : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)) ⥤
    ModuleCat.{u + 1} Λ :=
  functor ⋙ sections Λ

/-- A global section gives its actual vector by germ evaluation followed by the
colimit of the published finite linear stalk counits. -/
def sectionVector (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    (realizedSections Λ xbar).obj M ⟶ M.obj.V :=
  sectionGerm Λ xbar (obj M) ≫ stalkComparison M

/-- Monodromy fixes the germ of a global section of the realized representation. -/
theorem sectionVector_fixed (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)))
    (s : (realizedSections Λ xbar).obj M) (g : Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)) :
    (M.obj.ρ g).hom ((sectionVector Λ xbar M).hom s) = (sectionVector Λ xbar M).hom s := sorry

/-- The canonical sections-to-invariants map is the germ vector with its fixed-vector proof. -/
def sectionsToInvariants (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    (realizedSections Λ xbar).obj M ⟶
      (NoncommInvariants.functor Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).obj M :=
  ModuleCat.ofHom
    { toFun := fun s ↦ ⟨(sectionVector Λ xbar M).hom s, sectionVector_fixed Λ xbar M s⟩
      map_add' := by intros; apply Subtype.ext; exact map_add _ _ _
      map_smul' := by intros; apply Subtype.ext; exact map_smul _ _ _ }

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the specified germ comparison in equivariant linear coefficient maps. -/
theorem sectionsToInvariants_naturality
    {M N : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))} (f : M ⟶ N) :
    (realizedSections Λ xbar).map f ≫ sectionsToInvariants Λ xbar N =
      sectionsToInvariants Λ xbar M ≫
        (NoncommInvariants.functor Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).map f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  have h : (realizedSections Λ xbar).map f ≫ sectionVector Λ xbar N =
      sectionVector Λ xbar M ≫ f.hom.hom := by
    unfold sectionVector
    calc
      _ = ((sections Λ).map (functor.map f) ≫
          sectionGerm Λ xbar (functor.obj N)) ≫ stalkComparison N :=
        (Category.assoc _ _ _).symm
      _ = (sectionGerm Λ xbar (functor.obj M) ≫
          (StalkRepresentation.stalk Λ xbar).map (functor.map f)) ≫
            stalkComparison N :=
        congrArg (fun k ↦ k ≫ stalkComparison N)
          (sectionGerm_naturality Λ xbar (functor.map f))
      _ = _ := by
        rw [Category.assoc, stalkComparison_naturality f, ← Category.assoc]
        rfl
  exact congrArg (fun k ↦ k s) h

/-- The actual natural transformation from realized sections to continuous invariants. -/
def sectionsComparison : realizedSections Λ xbar ⟶
    NoncommInvariants.functor Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)) where
  app := sectionsToInvariants Λ xbar
  naturality := fun _ _ f ↦ sectionsToInvariants_naturality Λ xbar f

/-- An invariant vector gives a section by its finite cyclic realization and colimit inclusion. -/
def invariantsToSections
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    (NoncommInvariants.functor Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).obj M ⟶
      (realizedSections Λ xbar).obj M :=
  ModuleCat.ofHom
    { toFun := fun m ↦ invariantSection Λ xbar M m.val m.property
      map_add' := sorry
      map_smul' := sorry }

section GermComputation

open AlgebraicGeometry.Scheme.ModuleSheafInverse
open scoped FintypeCatDiscrete

variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]

set_option backward.isDefEq.respectTransparency false in
/-- Sheafified representable sections evaluate at their geometric pointing. -/
theorem representedSection_germ (Y U : X.Etale) (p : xbar.toSmallEtalePoint.fiber.obj U) (f : U ⟶ Y) :
    representedSheafFiberEquiv xbar Y
      (xbar.toSmallEtalePoint.toPresheafFiber U p
        (X.smallEtaleTopology.sheafifiedRepresentable Y).obj
        ((toSheafify X.smallEtaleTopology (uliftYoneda.{u + 1}.obj Y)).app (op U) (ULift.up f))) =
      ULift.up (xbar.toSmallEtalePoint.fiber.map f p) := by
  let Φ := xbar.toSmallEtalePoint
  let P := uliftYoneda.{u + 1}.obj Y
  change representableFiberEquiv xbar Y
    (inv (Φ.presheafFiber.map (toSheafify X.smallEtaleTopology P))
      (Φ.toPresheafFiber U p (X.smallEtaleTopology.sheafifiedRepresentable Y).obj ((toSheafify X.smallEtaleTopology P).app (op U) (ULift.up f)))) = _
  rw [← Φ.toPresheafFiber_naturality_apply]
  rw [IsIso.hom_inv_id_apply]
  have hw := congrArg (fun q ↦ q (ULift.up (𝟙 Y : Y ⟶ Y)))
    (Φ.toPresheafFiber_w (P := P) f p)
  change representableFiberEquiv xbar Y (Φ.toPresheafFiber U p P (ULift.up f)) = _
  rw [show Φ.toPresheafFiber U p P (ULift.up f) =
    pointToRepresentableFiber xbar Y (ULift.up (Φ.fiber.map f p)) from by simpa [P, pointToRepresentableFiber] using hw]
  exact representableFiber_right_inv xbar Y _

set_option backward.isDefEq.respectTransparency false in
/-- The set-stalk counit cancels the intermediate finite étale representation. -/
theorem setStalkCounit_represented (S : ContAction FintypeCat.{u} (Aut (GeometricPoint.finiteFiber xbar)))
    (z : xbar.toSmallEtalePoint.presheafFiber.obj (setSheaf xbar S).obj) :
    ((finiteLocallyConstant_equivalence_finitePi1Sets xbar).counitIso.app S).hom.hom.hom
      (setStalkEquiv xbar _ z).down =
    (by
      letI : (GeometricPoint.fiberAction xbar).IsEquivalence :=
        CategoryTheory.PreGaloisCategory.functorToContAction_isEquivalence (GeometricPoint.finiteFiber xbar)
      exact ((GeometricPoint.fiberAction xbar).asEquivalence.counitIso.app S).hom.hom.hom
        (representedSheafFiberEquiv xbar
          ((FiniteEtale.toEtale X).obj ((GeometricPoint.fiberAction xbar).asEquivalence.inverse.obj S)) z).down) := by
  letI : (GeometricPoint.fiberAction xbar).IsEquivalence :=
    CategoryTheory.PreGaloisCategory.functorToContAction_isEquivalence (GeometricPoint.finiteFiber xbar)
  let E := finiteEtaleFiniteLocallyConstantEquivalence (X := X)
  let G := (GeometricPoint.fiberAction xbar).asEquivalence
  let T := G.inverse.obj S
  have hn := representedSheafFiberEquiv_naturality xbar
    ((FiniteEtale.toEtale X).map (E.unitIso.inv.app T))
    (xbar.toSmallEtalePoint.presheafFiber.map
      ((Sheaf.finiteLocallyConstant X.smallEtaleTopology).ι.map
        (E.counitIso.inv.app (E.functor.obj T))).hom z)
  have hc := congrArg (fun q ↦ (xbar.toSmallEtalePoint.sheafFiber.map
    ((Sheaf.finiteLocallyConstant X.smallEtaleTopology).ι.map q)) z)
    (E.counitIso_functor_comp T)
  simp only [Functor.map_comp, CategoryTheory.comp_apply] at hc
  simp only [finiteLocallyConstant_equivalence_finitePi1Sets]
  change (G.counitIso.app S).hom.hom.hom
    ((G.functor.map (E.unitIso.inv.app T)).hom.hom
      (representedSheafFiberEquiv xbar
        ((FiniteEtale.toEtale X).obj (E.inverse.obj (E.functor.obj T)))
        (xbar.toSmallEtalePoint.presheafFiber.map
          ((Sheaf.finiteLocallyConstant X.smallEtaleTopology).ι.map
            (E.counitIso.inv.app (E.functor.obj T))).hom z)).down) = _
  have hnd := congrArg ULift.down hn
  have hc' :
      xbar.toSmallEtalePoint.sheafFiber.map
        ((Sheaf.finiteLocallyConstant X.smallEtaleTopology).ι.map
          (E.functor.map (E.unitIso.inv.app T)))
        (xbar.toSmallEtalePoint.presheafFiber.map
          ((Sheaf.finiteLocallyConstant X.smallEtaleTopology).ι.map
            (E.counitIso.inv.app (E.functor.obj T))).hom z) = z := by
    calc
      _ = (xbar.toSmallEtalePoint.sheafFiber.map (𝟙 ((E.functor.obj T).obj))) z := hc
      _ = z := congrArg (fun k ↦ k z)
        (xbar.toSmallEtalePoint.sheafFiber.map_id ((E.functor.obj T).obj))
  exact (congrArg (fun a ↦ (G.counitIso.app S).hom.hom.hom a) hnd.symm).trans
    (congrArg (fun a ↦ (G.counitIso.app S).hom.hom.hom
      (representedSheafFiberEquiv xbar ((FiniteEtale.toEtale X).obj T) a).down) hc')

set_option backward.isDefEq.respectTransparency false in
/-- The finite section of a fixed vector has that vector as its counit germ. -/
theorem finiteFixedSection_germ
    (M : (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory)
    (m : M.obj.obj.V) (hm : ∀ g, (M.obj.obj.ρ g).hom m = m) :
    counitLinearEquiv xbar Λ M
      (NoncommAssociatedSections.sectionGerm Λ xbar ((associatedSheafFunctor Λ xbar).obj M)
        (finiteFixedSection Λ xbar M m hm)) = m := by
  change counitEquiv xbar Λ M
    (xbar.toSmallEtalePoint.toPresheafFiber (Etale.globalEtale X)
      (NoncommAssociatedSections.globalPoint xbar) (sheaf Λ xbar M).obj
      (finiteFixedSection Λ xbar M m hm)) = m
  rw [counitEquiv_apply, moduleFiberForgetEquiv_toPresheafFiber]
  rw [show underlyingSetCounit Λ xbar M =
    (finiteLocallyConstant_equivalence_finitePi1Sets xbar).counitIso.app (moduleSet Λ xbar M) from rfl]
  erw [setStalkCounit_represented]
  letI : (GeometricPoint.fiberAction xbar).IsEquivalence :=
    CategoryTheory.PreGaloisCategory.functorToContAction_isEquivalence (GeometricPoint.finiteFiber xbar)
  let E := (GeometricPoint.fiberAction xbar).asEquivalence
  let T := (FiniteEtale.toEtale X).obj (E.inverse.obj (moduleSet Λ xbar M))
  change (carrierEquiv Λ xbar M).symm
    ((E.counitIso.app (moduleSet Λ xbar M)).hom.hom.hom
      (representedSheafFiberEquiv xbar T
        (xbar.toSmallEtalePoint.toPresheafFiber (Etale.globalEtale X)
          (NoncommAssociatedSections.globalPoint xbar) (X.smallEtaleTopology.sheafifiedRepresentable T).obj
          ((toSheafify X.smallEtaleTopology (uliftYoneda.{u + 1}.obj T)).app _
            (ULift.up ((FiniteEtale.toEtale X).map
              (finiteFixedSectionMorphism Λ xbar M m hm)))))).down) = m
  rw [representedSection_germ]
  have h := equivalence_map_unit_comp_counit E (identityFiniteEtale (X := X))
    (moduleSet Λ xbar M) (finiteFixedActionMap Λ xbar M m hm)
  have h' := congrArg (fun k ↦ k.hom.hom
    (NoncommAssociatedSections.globalPoint xbar)) h
  change (E.counitIso.app (moduleSet Λ xbar M)).hom.hom.hom
      ((GeometricPoint.finiteFiber xbar).map (finiteFixedSectionMorphism Λ xbar M m hm)
        (NoncommAssociatedSections.globalPoint xbar)) = carrierEquiv Λ xbar M m at h'
  erw [h']
  exact (carrierEquiv Λ xbar M).symm_apply_apply m

end GermComputation

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the section realized from a fixed vector recovers that invariant vector. -/
theorem invariantsToSections_sectionsToInvariants
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    invariantsToSections Λ xbar M ≫ sectionsToInvariants Λ xbar M = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  let S := fixedSpan Λ xbar M m.val m.property
  let t := finiteFixedSection Λ xbar (finiteObject S)
    (fixedSpanGenerator Λ xbar M m.val m.property)
    (fixedSpanGenerator_fixed Λ xbar M m.val m.property)
  have hn := congrArg (fun k ↦ k t)
    (NoncommAssociatedSections.sectionGerm_naturality Λ xbar (colimit.ι (diagram M) S))
  have hc := congrArg (fun k ↦ k
    (NoncommAssociatedSections.sectionGerm Λ xbar
      ((associatedSheafFunctor Λ xbar).obj (finiteObject S)) t))
    (stalkComparison_ι M S)
  change stalkComparison M
    (NoncommAssociatedSections.sectionGerm Λ xbar (obj M)
      ((colimit.ι (diagram M) S).hom.app _ t)) = m.val
  simp only [CategoryTheory.comp_apply] at hn hc
  erw [hn]
  change stalkComparison M
    ((StalkRepresentation.stalk Λ xbar).map (colimit.ι (diagram M) S)
      (NoncommAssociatedSections.sectionGerm Λ xbar
        ((associatedSheafFunctor Λ xbar).obj (finiteObject S)) t)) = _
  erw [hc]
  exact congrArg Subtype.val (finiteFixedSection_germ Λ xbar (finiteObject S)
    (fixedSpanGenerator Λ xbar M m.val m.property)
    (fixedSpanGenerator_fixed Λ xbar M m.val m.property))

/-- Finite realization of the germ vector recovers the original section. -/
theorem sectionsToInvariants_invariantsToSections
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    sectionsToInvariants Λ xbar M ≫ invariantsToSections Λ xbar M = 𝟙 _ := sorry

/-- Germ evaluation is invertible by the specified finite-realization section map. -/
instance sectionsToInvariants_isIso
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))) :
    IsIso (sectionsToInvariants Λ xbar M) :=
  ⟨⟨invariantsToSections Λ xbar M, sectionsToInvariants_invariantsToSections Λ xbar M,
    invariantsToSections_sectionsToInvariants Λ xbar M⟩⟩

/-- The sections/invariants comparison stores its germ map and finite-realization reverse. -/
def sectionsIso : realizedSections Λ xbar ≅
    NoncommInvariants.functor Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)) :=
  NatIso.ofComponents
    (fun M ↦
      { hom := sectionsToInvariants Λ xbar M
        inv := invariantsToSections Λ xbar M
        hom_inv_id := sectionsToInvariants_invariantsToSections Λ xbar M
        inv_hom_id := invariantsToSections_sectionsToInvariants Λ xbar M })
    (fun f ↦ sectionsToInvariants_naturality Λ xbar f)

/-- The inverse comparison acts by the actual finite cyclic realization. -/
@[simp] theorem sectionsIso_inv_app
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)))
    (m : (NoncommInvariants.functor Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).obj M) :
    (sectionsIso Λ xbar).inv.app M m = invariantSection Λ xbar M m.val m.property := rfl

set_option backward.isDefEq.respectTransparency false in
/-- On finite inputs the vector underlying the comparison is exactly the published
finite germ counit after the finite-input realization comparison. -/
theorem sectionVector_finite
    (M : (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory) :
    sectionVector Λ xbar M.obj =
      (sections Λ).map (finiteComparison M) ≫
        sectionGerm Λ xbar ((associatedSheafFunctor Λ xbar).obj M) ≫
        (ModuleSheafInverse.counitLinearEquiv xbar Λ M).toModuleIso.hom := by
  unfold sectionVector
  rw [stalkComparison_finite, ← Category.assoc, ← sectionGerm_naturality,
    Category.assoc]

end NoncommAssociatedSections
