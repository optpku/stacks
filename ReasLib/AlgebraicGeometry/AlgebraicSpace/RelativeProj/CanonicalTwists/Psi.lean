module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists.Twist
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists.Algebra
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.AffineSectionMap

/-!
# The canonical graded homomorphism `ψ : π^* 𝒜 ⟶ ⊕_{n ≥ 0} 𝒪_P(n)`

On each affine étale chart of `underline{Proj}_X(𝒜)`, the degree-`n` component is
the pullback of `homogeneousPullbackMap` along the classifying section. These
chart maps descend uniquely through restriction to the affine étale basis.
-/

@[expose] public section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace SheafOfModules.RingedSite
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
variable {deg : DegreePieces 𝒜} (F : ProjFunctor X 𝒜)
variable (hF : F.IsAssociatedToQuadruples deg)

/-- The homogeneous map used on the local chart has the prescribed section
map under the two actual adjunctions. The affine source transport here is the
specified associated-module counit, rather than an arbitrary presentation. -/
theorem localHomogeneousPullbackMap_sections
    (U : affineEtaleSite (toAlgebraicSpace F hF)) (n : ℕ) :
    RingedSpace.Module.Associated.idHomEquiv U.obj.left.left.toRingedSpace _ _
      ((Scheme.Modules.associatedCounitIso U.obj.left.left
          (localAlgebra F hF U (n : ℤ))
          (localAlgebra_quasicoherent F hF U (n : ℤ))).hom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction
          (Scheme.RelativeProjAffineSectionRing.toBase (localAlgebra F hF U))).homEquiv _ _
          (Scheme.RelativeProjAffineSectionRing.homogeneousPullbackMap
            (localAlgebra F hF U) (localAlgebra_quasicoherent F hF U) n)) =
      Scheme.RelativeProjAffineSectionRing.homogeneousSectionsMap
        (localAlgebra F hF U) n := by
  simp only [Scheme.RelativeProjAffineSectionRing.homogeneousPullbackMap,
    Equiv.apply_symm_apply, Scheme.RelativeProjAffineSectionRing.homogeneousSheafMap,
    Iso.hom_inv_id_assoc]

/-- Under the specified two adjunctions and affine counit, the section `a`
is sent to the actual fraction `a/1` in the pushforward. -/
theorem localHomogeneousPullbackMap_sections_apply
    (U : affineEtaleSite (toAlgebraicSpace F hF)) (n : ℕ)
    (a : Scheme.Modules.globalSections (localAlgebra F hF U (n : ℤ))) :
    (RingedSpace.Module.Associated.idHomEquiv U.obj.left.left.toRingedSpace _ _
      ((Scheme.Modules.associatedCounitIso U.obj.left.left
          (localAlgebra F hF U (n : ℤ))
          (localAlgebra_quasicoherent F hF U (n : ℤ))).hom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction
          (Scheme.RelativeProjAffineSectionRing.toBase (localAlgebra F hF U))).homEquiv _ _
          (Scheme.RelativeProjAffineSectionRing.homogeneousPullbackMap
            (localAlgebra F hF U) (localAlgebra_quasicoherent F hF U) n))).hom a =
      Scheme.RelativeProjAffineSectionRing.homogeneousPushforwardSection
        (localAlgebra F hF U) n a := by
  rw [localHomogeneousPullbackMap_sections]
  rfl

/-- Local `ψ` on an affine étale chart: pull back `homogeneousPullbackMap` of the
local section algebra along the classifying section. -/
def localPsi (U : affineEtaleSite (toAlgebraicSpace F hF)) (n : ℕ) :
    (Scheme.Modules.pullback (sectionMap F hF U)).obj
      ((Scheme.Modules.pullback
        (Scheme.RelativeProjAffineSectionRing.toBase (localAlgebra F hF U))).obj
        (localAlgebra F hF U (n : ℤ))) ⟶
    localObj F hF U n :=
  (Scheme.Modules.pullback (sectionMap F hF U)).map
    (Scheme.RelativeProjAffineSectionRing.homogeneousPullbackMap
      (localAlgebra F hF U) (localAlgebra_quasicoherent F hF U) n)

/-- Identify the iterated pullback of the local algebra along `sectionMap` and
`toBase` with the local algebra itself, using `sectionMap_toBase`. -/
def localPsiSourceIso (U : affineEtaleSite (toAlgebraicSpace F hF)) (n : ℕ) :
    (Scheme.Modules.pullback (sectionMap F hF U)).obj
      ((Scheme.Modules.pullback
        (Scheme.RelativeProjAffineSectionRing.toBase (localAlgebra F hF U))).obj
        (localAlgebra F hF U (n : ℤ))) ≅
    localAlgebra F hF U (n : ℤ) :=
  (Scheme.Modules.pullbackComp (sectionMap F hF U)
      (Scheme.RelativeProjAffineSectionRing.toBase (localAlgebra F hF U))).app
    (localAlgebra F hF U (n : ℤ)) ≪≫
  (Scheme.Modules.pullbackCongr (sectionMap_toBase F hF U)).app
    (localAlgebra F hF U (n : ℤ)) ≪≫
  (Scheme.Modules.pullbackId U.obj.left.left).app (localAlgebra F hF U (n : ℤ))

/-- The chartwise nonnegative twist map, as a morphism out of the local algebra. -/
def localPsiChart (U : affineEtaleSite (toAlgebraicSpace F hF)) (n : ℕ) :
    localAlgebra F hF U (n : ℤ) ⟶ localObj F hF U n :=
  (localPsiSourceIso F hF U n).inv ≫ localPsi F hF U n

/-- Undoing the source identification recovers the pullback of the actual
homogeneous section map (whose section formula is `a/1`). -/
theorem localPsiSourceIso_hom_comp_chart
    (U : affineEtaleSite (toAlgebraicSpace F hF)) (n : ℕ) :
    (localPsiSourceIso F hF U n).hom ≫ localPsiChart F hF U n =
      (Scheme.Modules.pullback (sectionMap F hF U)).map
        (Scheme.RelativeProjAffineSectionRing.homogeneousPullbackMap
          (localAlgebra F hF U) (localAlgebra_quasicoherent F hF U) n) := by
  exact (localPsiSourceIso F hF U n).hom_inv_id_assoc (localPsi F hF U n)

/-- Identify the restricted pullback of `π^* 𝒜_n` with the local algebra, via
`pullbackCompIso` along `U.obj.hom ≫ π`. -/
def localAlgebraCompIso (U : affineEtaleSite (toAlgebraicSpace F hF)) (n : ℕ) :
    (Modules.restrictToScheme U.obj.left).obj
      ((Modules.pullback U.obj.hom).obj
        ((Modules.pullback (toAlgebraicSpace_hom F hF)).obj (deg.obj n))) ≅
    localAlgebra F hF U (n : ℤ) :=
  (Modules.restrictToScheme U.obj.left).mapIso
    ((Modules.pullbackCompIso U.obj.hom (toAlgebraicSpace_hom F hF)).app (deg.obj n))

/-- Top sections of the local algebra, with the affine-basis structure-ring action. -/
def affineSourceModule (U : affineEtaleSite (toAlgebraicSpace F hF)) (n : ℕ) :
    ModuleCat.{u} ((affineStructureSheaf (toAlgebraicSpace F hF)).obj.obj (op U)) :=
  (ModuleCat.restrictScalars
    (eqToIso (affineStructureSheaf_obj U)).hom.hom).obj
      (U.obj.left.left.toRingedSpace.moduleGlobalSectionsFunctor.obj
        (localAlgebra F hF U (n : ℤ)))

/-- Chartwise `localPsiChart` as a map of affine-basis modules. -/
def affinePsiApp (U : (affineEtaleSite (toAlgebraicSpace F hF))ᵒᵖ) (n : ℕ) :
    affineSourceModule F hF U.unop n ⟶ affineSectionModule F hF U.unop n :=
  @ModuleCat.ofHom
    ((affineStructureSheaf (toAlgebraicSpace F hF)).obj.obj U) _
    (affineSourceModule F hF U.unop n) (affineSectionModule F hF U.unop n)
    (affineSourceModule F hF U.unop n).isAddCommGroup
    (affineSourceModule F hF U.unop n).isModule
    (affineSectionModule F hF U.unop n).isAddCommGroup
    (affineSectionModule F hF U.unop n).isModule
    { toFun := (Scheme.Modules.globalSectionsMap (localPsiChart F hF U.unop n)).hom
      map_add' := (U.unop.obj.left.left.toRingedSpace.moduleGlobalSectionsFunctor.map
        (localPsiChart F hF U.unop n)).hom.map_add
      map_smul' := fun r x ↦
        (U.unop.obj.left.left.toRingedSpace.moduleGlobalSectionsFunctor.map
          (localPsiChart F hF U.unop n)).hom.map_smul
            ((eqToIso (affineStructureSheaf_obj U.unop)).hom.hom r) x }

/-- Restriction of `π^* 𝒜_n` to the affine étale basis. -/
def affinePullbackSheaf (n : ℕ) :
    SheafOfModules.{u} (affineStructureSheaf (toAlgebraicSpace F hF)) :=
  (affineRestriction (toAlgebraicSpace F hF)).obj
    ((Modules.pullback (toAlgebraicSpace_hom F hF)).obj (deg.obj n))

/-- The identity-on-underlying-scheme comparison from the top-open étale object of an
affine chart to the chart itself. -/
def affineChartFromSiteObject
    (U : (affineEtaleSite (toAlgebraicSpace F hF))ᵒᵖ) :
    (Modules.restrictPostcompose U.unop.obj.hom).obj
      (Modules.RestrictToScheme.siteObject U.unop.obj.left ⊤) ⟶
    U.unop.obj :=
  MorphismProperty.CostructuredArrow.homMk
    (Over.homMk (⊤ : U.unop.obj.left.left.Opens).ι sorry) trivial sorry

/-- Sections of the affine-basis pullback sheaf are sections of `π^* 𝒜_n` on the
underlying small étale object. -/
def affinePullbackAsEtale
    (U : (affineEtaleSite (toAlgebraicSpace F hF))ᵒᵖ) (n : ℕ)
    (x : (affinePullbackSheaf F hF n).val.obj U) :
    ((Modules.pullback (toAlgebraicSpace_hom F hF)).obj (deg.obj n)).val.obj
      (op U.unop.obj) :=
  x

/-- Identify `π^* 𝒜_n` on an affine chart with the restricted composite pullback,
evaluated at the top open. -/
def affinePullbackToSourceApp (U : (affineEtaleSite (toAlgebraicSpace F hF))ᵒᵖ)
    (n : ℕ) :
    (affinePullbackSheaf F hF n).val.obj U ⟶
      (ModuleCat.restrictScalars
        (eqToIso (affineStructureSheaf_obj U.unop)).hom.hom).obj
          (((Modules.restrictToScheme U.unop.obj.left).obj
            ((Modules.pullback U.unop.obj.hom).obj
              ((Modules.pullback (toAlgebraicSpace_hom F hF)).obj
                (deg.obj n)))).val.obj (op ⊤)) :=
  @ModuleCat.ofHom
    ((affineStructureSheaf (toAlgebraicSpace F hF)).obj.obj U) _
    ((affinePullbackSheaf F hF n).val.obj U)
    ((ModuleCat.restrictScalars
      (eqToIso (affineStructureSheaf_obj U.unop)).hom.hom).obj
        (((Modules.restrictToScheme U.unop.obj.left).obj
          ((Modules.pullback U.unop.obj.hom).obj
            ((Modules.pullback (toAlgebraicSpace_hom F hF)).obj
              (deg.obj n)))).val.obj (op ⊤)))
    ((affinePullbackSheaf F hF n).val.obj U).isAddCommGroup
    ((affinePullbackSheaf F hF n).val.obj U).isModule
    ((ModuleCat.restrictScalars
      (eqToIso (affineStructureSheaf_obj U.unop)).hom.hom).obj
        (((Modules.restrictToScheme U.unop.obj.left).obj
          ((Modules.pullback U.unop.obj.hom).obj
            ((Modules.pullback (toAlgebraicSpace_hom F hF)).obj
              (deg.obj n)))).val.obj (op ⊤))).isAddCommGroup
    ((ModuleCat.restrictScalars
      (eqToIso (affineStructureSheaf_obj U.unop)).hom.hom).obj
        (((Modules.restrictToScheme U.unop.obj.left).obj
          ((Modules.pullback U.unop.obj.hom).obj
            ((Modules.pullback (toAlgebraicSpace_hom F hF)).obj
              (deg.obj n)))).val.obj (op ⊤))).isModule
    { toFun := fun x ↦
        (Modules.RestrictToScheme.sectionEquiv U.unop.obj.left
            ((Modules.pullback U.unop.obj.hom).obj
              ((Modules.pullback (toAlgebraicSpace_hom F hF)).obj (deg.obj n)))
            ⊤).symm
          (((@Modules.restrictFunctorIsoPullback _ _ _ U.unop.obj.hom
                (etale_hom U.unop.obj)).app
              ((Modules.pullback (toAlgebraicSpace_hom F hF)).obj (deg.obj n))).hom.val.app
            (op (Modules.RestrictToScheme.siteObject U.unop.obj.left ⊤))
            ((@Modules.restrictAppIso _ _ _
                ((Modules.pullback (toAlgebraicSpace_hom F hF)).obj (deg.obj n))
                U.unop.obj.hom (etale_hom U.unop.obj)
                (Modules.RestrictToScheme.siteObject U.unop.obj.left ⊤)).inv
              (((Modules.pullback (toAlgebraicSpace_hom F hF)).obj (deg.obj n)).val.map
                (affineChartFromSiteObject F hF U).op
                (affinePullbackAsEtale F hF U n x))))
      map_add' := sorry
      map_smul' := sorry }

/-- Transport restricted composite-pullback sections to local-algebra sections. -/
def restrictTopToLocalAlgebra (U : (affineEtaleSite (toAlgebraicSpace F hF))ᵒᵖ)
    (n : ℕ) :
    (ModuleCat.restrictScalars
        (eqToIso (affineStructureSheaf_obj U.unop)).hom.hom).obj
      (((Modules.restrictToScheme U.unop.obj.left).obj
        ((Modules.pullback U.unop.obj.hom).obj
          ((Modules.pullback (toAlgebraicSpace_hom F hF)).obj
            (deg.obj n)))).val.obj (op ⊤)) ⟶
      affineSourceModule F hF U.unop n :=
  (ModuleCat.restrictScalars
      (eqToIso (affineStructureSheaf_obj U.unop)).hom.hom).map
    ((localAlgebraCompIso F hF U.unop n).hom.val.app (op ⊤))

/-- Chartwise map from the restricted pullback `π^* 𝒜_n` to local Serre sections. -/
def affinePullbackPsiApp (U : (affineEtaleSite (toAlgebraicSpace F hF))ᵒᵖ) (n : ℕ) :
    (affinePullbackSheaf F hF n).val.obj U ⟶ affineSectionModule F hF U.unop n :=
  affinePullbackToSourceApp F hF U n ≫
    restrictTopToLocalAlgebra F hF U n ≫ affinePsiApp F hF U n

/-- The affine-basis map evaluates the local chart morphism on the transported
section. Both source transports are the specified maps, not chosen inverses. -/
theorem affinePullbackPsiApp_apply
    (U : (affineEtaleSite (toAlgebraicSpace F hF))ᵒᵖ) (n : ℕ)
    (x : (affinePullbackSheaf F hF n).val.obj U) :
    (affinePullbackPsiApp F hF U n).hom x =
      (Scheme.Modules.globalSectionsMap (localPsiChart F hF U.unop n)).hom
        ((restrictTopToLocalAlgebra F hF U n).hom
          ((affinePullbackToSourceApp F hF U n).hom x)) := rfl

/-- The affine-basis morphism whose extension is the degree-`n` component of `ψ`. -/
def affinePullbackPsiMap (n : ℕ) :
    affinePullbackSheaf F hF n ⟶ affineSheaf F hF n where
  val :=
    { app := fun U ↦ affinePullbackPsiApp F hF U n
      naturality := sorry }

/-- The components of `affinePullbackPsiMap` are `affinePullbackPsiApp`. -/
theorem affinePullbackPsiMap_app (n : ℕ)
    (U : (affineEtaleSite (toAlgebraicSpace F hF))ᵒᵖ) :
    (affinePullbackPsiMap F hF n).val.app U = affinePullbackPsiApp F hF U n :=
  rfl


/-- Identify `π^* 𝒜_n` with its dense-basis extension. The forward map is the specified sectionwise inverse of the dense-basis counit. -/
def psiSourceIso (n : ℕ) :
    (Modules.pullback (toAlgebraicSpace_hom F hF)).obj (deg.obj n) ≅
      (affineExtension (toAlgebraicSpace F hF)).obj (affinePullbackSheaf F hF n) :=
  (affineExtensionCounitIso (toAlgebraicSpace F hF)
    ((Modules.pullback (toAlgebraicSpace_hom F hF)).obj (deg.obj n))).symm

/-- The degree-`n` component of `ψ`, obtained by descending `localPsiChart`. -/
def psiHom (n : ℕ) :
    (Modules.pullback (toAlgebraicSpace_hom F hF)).obj (deg.obj n) ⟶ obj F hF n :=
  (psiSourceIso F hF n).hom ≫
    (affineExtension (toAlgebraicSpace F hF)).map (affinePullbackPsiMap F hF n)

/-- Restricting the source identification is the unit of the same dense-basis
adjunction used to extend the affine morphism. -/
theorem psiSourceIso_restrict (n : ℕ) :
    (affineRestriction (toAlgebraicSpace F hF)).map (psiSourceIso F hF n).hom =
      (affineExtensionAdjunction (toAlgebraicSpace F hF)).unit.app
        (affinePullbackSheaf F hF n) := by
  apply (cancel_mono ((affineRestriction (toAlgebraicSpace F hF)).map
    ((psiSourceIso F hF n).inv))).1
  rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id]
  exact ((affineExtensionAdjunction (toAlgebraicSpace F hF)).right_triangle_components
    ((Modules.pullback (toAlgebraicSpace_hom F hF)).obj (deg.obj n))).symm

/-- The actual global morphism restricts to the specified affine-basis morphism. -/
theorem psiHom_affineRestriction (n : ℕ) :
    (affineRestriction (toAlgebraicSpace F hF)).map (psiHom F hF n) ≫
        (affineComparison F hF (n : ℤ)).inv =
      affinePullbackPsiMap F hF n := by
  rw [psiHom, CategoryTheory.Functor.map_comp, psiSourceIso_restrict]
  have h := (affineExtensionAdjunction (toAlgebraicSpace F hF)).unit.naturality
    (affinePullbackPsiMap F hF n)
  change affinePullbackPsiMap F hF n ≫ (affineComparison F hF (n : ℤ)).hom =
    (affineExtensionAdjunction (toAlgebraicSpace F hF)).unit.app
      (affinePullbackSheaf F hF n) ≫
    (affineRestriction (toAlgebraicSpace F hF)).map
      ((affineExtension (toAlgebraicSpace F hF)).map (affinePullbackPsiMap F hF n)) at h
  exact (congrArg (fun k ↦ k ≫ (affineComparison F hF (n : ℤ)).inv) h.symm).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (fun k ↦ affinePullbackPsiMap F hF n ≫ k)
        (affineComparison F hF (n : ℤ)).hom_inv_id).trans (Category.comp_id _)))

/-- Section formula for `psiHom` on every object of the affine étale basis. -/
theorem psiHom_affine_apply
    (U : (affineEtaleSite (toAlgebraicSpace F hF))ᵒᵖ) (n : ℕ)
    (x : (affinePullbackSheaf F hF n).val.obj U) :
    ((affineComparison F hF (n : ℤ)).inv.val.app U).hom
        ((((affineRestriction (toAlgebraicSpace F hF)).map
          (psiHom F hF n)).val.app U).hom x) =
      (Scheme.Modules.globalSectionsMap (localPsiChart F hF U.unop n)).hom
        ((restrictTopToLocalAlgebra F hF U n).hom
          ((affinePullbackToSourceApp F hF U n).hom x)) := by
  change (((affineRestriction (toAlgebraicSpace F hF)).map (psiHom F hF n) ≫
    (affineComparison F hF (n : ℤ)).inv).val.app U).hom x = _
  rw [psiHom_affineRestriction]
  exact affinePullbackPsiApp_apply F hF U n x

/-- A homomorphism of graded algebras `π^* 𝒜 ⟶ ⊕_{n ≥ 0} 𝒪_P(n)`, recorded
degreewise on nonnegative pieces together with the unit and multiplication laws. -/
structure CanonicalHom {S : Scheme.{u}} {X : AlgebraicSpace S}
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    {deg : DegreePieces 𝒜} (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) where
  /-- The degree-`n` component `π^* 𝒜_n ⟶ 𝒪_P(n)`. -/
  hom : ∀ n : ℕ,
    (Modules.pullback (toAlgebraicSpace_hom F hF)).obj (deg.obj n) ⟶ obj F hF n
  /-- The degree-zero component preserves the unit. -/
  map_one :
    Modules.structureModulePullbackInv (toAlgebraicSpace_hom F hF) ≫
        (Modules.pullback (toAlgebraicSpace_hom F hF)).map (degreeZeroUnit deg) ≫
          hom 0 =
      unit F hF
  /-- Homogeneous components preserve multiplication. -/
  map_mul : ∀ i j : ℕ,
    pullbackTensorLax (toAlgebraicSpace_hom F hF) (deg.obj i) (deg.obj j) ≫
        (Modules.pullback (toAlgebraicSpace_hom F hF)).map (deg.mul i j) ≫
          hom (i + j) =
      tensorHom (hom i) (hom j) ≫
        mul F hF (Int.ofNat i) (Int.ofNat j) ≫
          eqToHom (congrArg (obj F hF) (Int.natCast_add i j))

namespace CanonicalHom

/-- Construct a canonical homomorphism from its degreewise components and laws. -/
def of {S : Scheme.{u}} {X : AlgebraicSpace S}
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    {deg : DegreePieces 𝒜} {F : ProjFunctor X 𝒜}
    {hF : F.IsAssociatedToQuadruples deg}
    (hom : ∀ n : ℕ,
      (Modules.pullback (toAlgebraicSpace_hom F hF)).obj (deg.obj n) ⟶ obj F hF n)
    (map_one :
      Modules.structureModulePullbackInv (toAlgebraicSpace_hom F hF) ≫
          (Modules.pullback (toAlgebraicSpace_hom F hF)).map (degreeZeroUnit deg) ≫
            hom 0 =
        unit F hF)
    (map_mul : ∀ i j : ℕ,
      pullbackTensorLax (toAlgebraicSpace_hom F hF) (deg.obj i) (deg.obj j) ≫
          (Modules.pullback (toAlgebraicSpace_hom F hF)).map (deg.mul i j) ≫
            hom (i + j) =
        tensorHom (hom i) (hom j) ≫
          mul F hF (Int.ofNat i) (Int.ofNat j) ≫
            eqToHom (congrArg (obj F hF) (Int.natCast_add i j))) :
    CanonicalHom F hF where
  hom := hom
  map_one := map_one
  map_mul := map_mul

/-- The unit and multiplication laws of a canonical homomorphism. -/
def spec {S : Scheme.{u}} {X : AlgebraicSpace S}
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    {deg : DegreePieces 𝒜} {F : ProjFunctor X 𝒜}
    {hF : F.IsAssociatedToQuadruples deg}
    (ψ : CanonicalHom F hF) : Prop :=
  (Modules.structureModulePullbackInv (toAlgebraicSpace_hom F hF) ≫
        (Modules.pullback (toAlgebraicSpace_hom F hF)).map (degreeZeroUnit deg) ≫
          ψ.hom 0 =
      unit F hF) ∧
    ∀ i j : ℕ,
      pullbackTensorLax (toAlgebraicSpace_hom F hF) (deg.obj i) (deg.obj j) ≫
          (Modules.pullback (toAlgebraicSpace_hom F hF)).map (deg.mul i j) ≫
            ψ.hom (i + j) =
        tensorHom (ψ.hom i) (ψ.hom j) ≫
          mul F hF (Int.ofNat i) (Int.ofNat j) ≫
            eqToHom (congrArg (obj F hF) (Int.natCast_add i j))

/-- Every canonical homomorphism satisfies `spec`. -/
theorem spec_of {S : Scheme.{u}} {X : AlgebraicSpace S}
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    {deg : DegreePieces 𝒜} {F : ProjFunctor X 𝒜}
    {hF : F.IsAssociatedToQuadruples deg}
    (ψ : CanonicalHom F hF) : spec ψ :=
  ⟨ψ.map_one, ψ.map_mul⟩

end CanonicalHom

/-- The canonical homomorphism `ψ : π^* 𝒜 ⟶ ⊕_{n ≥ 0} 𝒪_P(n)`. -/
def psi : CanonicalHom F hF where
  hom := psiHom F hF
  map_one := sorry
  map_mul := sorry

/-- The degree-`n` component of `psi` is `psiHom`. -/
theorem psi_hom (n : ℕ) : (psi F hF).hom n = psiHom F hF n :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists
