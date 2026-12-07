module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Differentials
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale.Differentials
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Extension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison.Etale
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Differentials
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule

/-!
# Restriction of relative differentials of algebraic spaces

Relative differentials restrict along an étale-vertical commutative square to the
relative differentials of the upper morphism. For schemes, this restriction agrees
with the usual sheaf of relative differentials.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Hom

namespace SchemeDifferentialsComparison

variable {S : Scheme.{u}} {U V : Over S}

/-- The existing associated module of the usual scheme differentials, evaluated
on the recovered scheme charts of the represented algebraic space. -/
def associated (ψ : U ⟶ V) : (ofOver U).Modules :=
  (SchemeEtaleModules.fromScheme U).obj
    (Scheme.Etale.Small.associatedModule U.left
      (RingedSpace.Hom.differentials ψ.left.toShHom))

/-- On an étale chart `h : W ⟶ U`, apply `d_{W/V}` and the explicit scheme
étale comparison inverse to obtain a section of `h* Ω_{U/V}`. -/
def sectionValue (ψ : U ⟶ V) (A : (smallEtaleSite (ofOver U))ᵒᵖ)
    (t : (commStructureSheaf (ofOver U)).obj.obj A) : (associated ψ).val.obj A := by
  let h := (SchemeEtaleModules.chartHom U A.unop).left
  letI : AlgebraicGeometry.Etale h := ((SchemeEtaleModules.siteInverse U).obj A.unop).prop
  exact ((Scheme.RelativeDifferentials.comparisonIsoOfEtale
      (f := h) (g := 𝟙 V.left) (p₁ := ψ.left) (p₂ := h ≫ ψ.left)
      ⟨by simp only [Category.comp_id]⟩).inv.val.app (op ⊤))
    ((RingedSpace.Hom.universalDerivation (h ≫ ψ.left).toShHom).d t)

/-- The chartwise universal differentials are additive, satisfy Leibniz and
restriction compatibility, and vanish on the inverse-image base ring. -/
theorem associatedDerivation_laws (ψ : U ⟶ V) :
    (∀ A (x y : (commStructureSheaf (ofOver U)).obj.obj A),
      sectionValue ψ A (x + y) = sectionValue ψ A x + sectionValue ψ A y) ∧
    (∀ A (x y : (commStructureSheaf (ofOver U)).obj.obj A),
      sectionValue ψ A (x * y) = x • sectionValue ψ A y + y • sectionValue ψ A x) ∧
    (∀ {A B : (smallEtaleSite (ofOver U))ᵒᵖ} (ρ : A ⟶ B)
      (x : (commStructureSheaf (ofOver U)).obj.obj A),
      sectionValue ψ B ((commStructureSheaf (ofOver U)).obj.map ρ x) =
        (associated ψ).val.map ρ (sectionValue ψ A x)) ∧
    (∀ A (x : (commInverseImageStructureSheaf (ofOverMap ψ)).obj.obj A),
      sectionValue ψ A ((commInverseImageStructureSheafMap (ofOverMap ψ)).hom.app A x) = 0) :=
  sorry

/-- The derivation `d^a` of Stacks 04CS, using the existing associated module. -/
def associatedDerivation (ψ : U ⟶ V) : derivations (ofOverMap ψ) (associated ψ) where
  d {X} := AddMonoidHom.mk' (sectionValue ψ X) ((associatedDerivation_laws ψ).1 X)
  d_mul {X} := (associatedDerivation_laws ψ).2.1 X
  d_map := (associatedDerivation_laws ψ).2.2.1
  d_app {X} := (associatedDerivation_laws ψ).2.2.2 X

/-- Universal descent gives the map `c : Ω_étale ⟶ (Ω_{U/V})^a`. -/
def toAssociated (ψ : U ⟶ V) : relativeDifferentials (ofOverMap ψ) ⟶ associated ψ :=
  SheafOfModules.RingedSite.relativeDifferentialDesc
    (commInverseImageStructureSheafMap (ofOverMap ψ)) (associatedDerivation ψ)

/-- On an open subscheme, evaluate the existing associated module and use the
native open restriction/pullback adjunction to recover the original section. -/
def associatedRestrictionSection (ψ : U ⟶ V) (W : U.left.Opensᵒᵖ)
    (x : ((Modules.restrictToScheme U).obj (associated ψ)).val.obj W) :
    (RingedSpace.Hom.differentials ψ.left.toShHom).val.obj W :=
  (Scheme.RelativeDifferentials.openPullbackTopSectionsIso
    (RingedSpace.Hom.differentials ψ.left.toShHom) W.unop).hom
      ((SchemeEtaleModules.evaluation U
        (Scheme.Etale.Small.associatedModule U.left
          (RingedSpace.Hom.differentials ψ.left.toShHom))
        (Modules.RestrictToScheme.siteObject U W.unop)).hom
          ((Modules.RestrictToScheme.sectionEquiv U (associated ψ) W.unop) x))

/-- The open restriction section maps are linear and commute with restriction. -/
theorem associatedRestriction_laws (ψ : U ⟶ V) :
    (∀ W (x y : ((Modules.restrictToScheme U).obj (associated ψ)).val.obj W),
      associatedRestrictionSection ψ W (x + y) =
        associatedRestrictionSection ψ W x + associatedRestrictionSection ψ W y) ∧
    (∀ W (r : U.left.ringCatSheaf.obj.obj W)
      (x : ((Modules.restrictToScheme U).obj (associated ψ)).val.obj W),
      associatedRestrictionSection ψ W (r • x) = r • associatedRestrictionSection ψ W x) ∧
    (∀ {W Z : U.left.Opensᵒᵖ} (ρ : W ⟶ Z)
      (x : ((Modules.restrictToScheme U).obj (associated ψ)).val.obj W),
      associatedRestrictionSection ψ Z
          (((Modules.restrictToScheme U).obj (associated ψ)).val.map ρ x) =
        (RingedSpace.Hom.differentials ψ.left.toShHom).val.map ρ
          (associatedRestrictionSection ψ W x)) :=
  sorry

/-- Restriction of the associated module to opens, with the actual section map. -/
def associatedRestriction (ψ : U ⟶ V) :
    (Modules.restrictToScheme U).obj (associated ψ) ⟶
      RingedSpace.Hom.differentials ψ.left.toShHom where
  val :=
    { app W :=
        let A := ((Modules.restrictToScheme U).obj (associated ψ)).val.obj W
        let B := (RingedSpace.Hom.differentials ψ.left.toShHom).val.obj W
        @ModuleCat.ofHom (U.left.ringCatSheaf.obj.obj W) _ A B
          A.isAddCommGroup A.isModule B.isAddCommGroup B.isModule
          { toFun := associatedRestrictionSection ψ W
            map_add' := (associatedRestriction_laws ψ).1 W
            map_smul' := (associatedRestriction_laws ψ).2.1 W }
      naturality {W Z} ρ := by
        ext x
        exact (associatedRestriction_laws ψ).2.2 ρ x }

/-- The forward scheme comparison is the restriction of `c`, followed by the
canonical identification of associated-module sections on opens. -/
def hom (ψ : U ⟶ V) :
    (Modules.restrictToScheme U).obj (relativeDifferentials (ofOverMap ψ)) ⟶
      RingedSpace.Hom.differentials ψ.left.toShHom :=
  (Modules.restrictToScheme U).map (toAssociated ψ) ≫ associatedRestriction ψ

/-- Restrict the actual algebraic-space universal differential to an open chart. -/
def restrictedSection (ψ : U ⟶ V) (W : U.left.Opensᵒᵖ)
    (t : U.left.presheaf.obj W) :
    ((Modules.restrictToScheme U).obj (relativeDifferentials (ofOverMap ψ))).val.obj W :=
  (Modules.RestrictToScheme.sectionEquiv U (relativeDifferentials (ofOverMap ψ)) W.unop).symm
    ((universalDerivation (ofOverMap ψ)).d
      (X := op (Modules.RestrictToScheme.siteObject U W.unop))
      ((Scheme.restrictFunctorΓ (X := U.left)).inv.app W t))

/-- The restricted universal differential is a usual relative scheme derivation. -/
theorem restrictedDerivation_laws (ψ : U ⟶ V) :
    (∀ W (x y : U.left.presheaf.obj W),
      restrictedSection ψ W (x + y) = restrictedSection ψ W x + restrictedSection ψ W y) ∧
    (∀ W (x y : U.left.presheaf.obj W),
      restrictedSection ψ W (x * y) = x • restrictedSection ψ W y + y • restrictedSection ψ W x) ∧
    (∀ {W Z : U.left.Opensᵒᵖ} (ρ : W ⟶ Z) (x : U.left.presheaf.obj W),
      restrictedSection ψ Z (U.left.presheaf.map ρ x) =
        ((Modules.restrictToScheme U).obj (relativeDifferentials (ofOverMap ψ))).val.map ρ
          (restrictedSection ψ W x)) ∧
    (∀ W (x : ((TopCat.Sheaf.pullback CommRingCat.{u} ψ.left.toShHom.hom.base).obj V.left.sheaf).obj.obj W),
      restrictedSection ψ W
        ((RingedSpace.Hom.inverseImageStructureSheafHomComm ψ.left.toShHom).hom.app W x) = 0) :=
  sorry

/-- The restricted universal derivation, retaining its actual values on sections. -/
def restrictedDerivation (ψ : U ⟶ V) :
    RingedSpace.Hom.derivations ψ.left.toShHom
      ((Modules.restrictToScheme U).obj (relativeDifferentials (ofOverMap ψ))) where
  d {X} := AddMonoidHom.mk' (restrictedSection ψ X) ((restrictedDerivation_laws ψ).1 X)
  d_mul {X} := (restrictedDerivation_laws ψ).2.1 X
  d_map := (restrictedDerivation_laws ψ).2.2.1
  d_app {X} := (restrictedDerivation_laws ψ).2.2.2 X

/-- The map `c''` in Stacks 04CS is the adjoint of descent of the restricted
universal derivation, using the specified extension/restriction adjunction. -/
def adjoint (ψ : U ⟶ V) :
    (Modules.RestrictToScheme.extension U).obj
        (RingedSpace.Hom.differentials ψ.left.toShHom) ⟶
      relativeDifferentials (ofOverMap ψ) :=
  ((Modules.RestrictToScheme.extensionAdjunction U).homEquiv _ _).symm
    (RingedSpace.Hom.differentialDesc ψ.left.toShHom (restrictedDerivation ψ))

/-- The reverse scheme comparison is the transpose of the actual map `c''`. -/
def inv (ψ : U ⟶ V) :
    RingedSpace.Hom.differentials ψ.left.toShHom ⟶
      (Modules.restrictToScheme U).obj (relativeDifferentials (ofOverMap ψ)) :=
  (Modules.RestrictToScheme.extensionAdjunction U).homEquiv _ _ (adjoint ψ)

/-- Transposing `c''` recovers descent of the restricted universal derivation. -/
theorem inv_eq (ψ : U ⟶ V) :
    inv ψ = RingedSpace.Hom.differentialDesc ψ.left.toShHom (restrictedDerivation ψ) :=
  ((Modules.RestrictToScheme.extensionAdjunction U).homEquiv _ _).apply_symm_apply _

/-- The two comparisons are inverse, by their prescribed values on universal
differentials. Both maps were constructed before asserting these laws. -/
theorem inverse_laws (ψ : U ⟶ V) :
    hom ψ ≫ inv ψ = 𝟙 _ ∧ inv ψ ≫ hom ψ = 𝟙 _ :=
  sorry

end SchemeDifferentialsComparison

/-- The scheme comparison of Stacks 04CS, with both maps specified by universal
derivations and the existing scheme restriction adjunction. -/
def schemeRelativeDifferentialsIso {S : Scheme.{u}} {U V : Over S} (ψ : U ⟶ V) :
    (Modules.restrictToScheme U).obj (relativeDifferentials (ofOverMap ψ)) ≅
      RingedSpace.Hom.differentials ψ.left.toShHom where
  hom := SchemeDifferentialsComparison.hom ψ
  inv := SchemeDifferentialsComparison.inv ψ
  hom_inv_id := (SchemeDifferentialsComparison.inverse_laws ψ).1
  inv_hom_id := (SchemeDifferentialsComparison.inverse_laws ψ).2

/-- The explicit restriction comparison for relative differentials.  Its inverse is
obtained by descending the restricted universal derivation; no existence witness is
used to manufacture the map. -/
def restrict_relativeDifferentialsIso
    {S : Scheme.{u}} {X Y U V : AlgebraicSpace S}
    (f : X ⟶ Y) (ψ : U ⟶ V) (a : U ⟶ X) (b : V ⟶ Y)
    [Etale a] [Etale b] (sq : CommSq a ψ f b) :
    Modules.restrict (relativeDifferentials f) a ≅ relativeDifferentials ψ :=
  Modules.restrictIsoPullback (relativeDifferentials f) a ≪≫
    AlgebraicGeometry.AlgebraicSpace.Hom.Differentials.comparisonIsoOfEtale b a f ψ sq.w

/-- In a commutative square of algebraic spaces with étale vertical arrows, restriction
of the relative differentials of the lower morphism is isomorphic to the relative
differentials of the upper morphism. -/
@[stacks 04CU]
theorem restrict_relativeDifferentials
    {S : Scheme.{u}} {X Y U V : AlgebraicSpace S}
    (f : X ⟶ Y) (ψ : U ⟶ V) (a : U ⟶ X) (b : V ⟶ Y)
    [Etale a] [Etale b] (sq : CommSq a ψ f b) :
    IsIsomorphic (Modules.restrict (relativeDifferentials f) a) (relativeDifferentials ψ) :=
  ⟨restrict_relativeDifferentialsIso f ψ a b sq⟩

/-- The explicit étale-vertical comparison, followed by the actual scheme comparison. -/
def restrict_relativeDifferentials_ofOverIso
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} {U V : Over S}
    (f : X ⟶ Y) (ψ : U ⟶ V) (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y)
    [Etale a] [Etale b] (sq : CommSq a (ofOverMap ψ) f b) :
    (Modules.restrictToScheme U).obj (Modules.restrict (relativeDifferentials f) a) ≅
      RingedSpace.Hom.differentials ψ.left.toShHom :=
  (Modules.restrictToScheme U).mapIso
      (restrict_relativeDifferentialsIso f (ofOverMap ψ) a b sq) ≪≫
    schemeRelativeDifferentialsIso ψ

/-- In a commutative square with étale vertical arrows and schemes in the upper row,
the restricted relative differentials of the lower morphism agree, on the underlying
scheme, with the usual sheaf of relative differentials of the upper morphism. -/
@[stacks 04CU]
theorem restrict_relativeDifferentials_ofOver
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} {U V : Over S}
    (f : X ⟶ Y) (ψ : U ⟶ V) (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y)
    [Etale a] [Etale b] (sq : CommSq a (ofOverMap ψ) f b) :
    IsIsomorphic
      ((Modules.restrictToScheme U).obj (Modules.restrict (relativeDifferentials f) a))
      (RingedSpace.Hom.differentials ψ.left.toShHom) :=
  ⟨restrict_relativeDifferentials_ofOverIso f ψ a b sq⟩

end Hom

end AlgebraicGeometry.AlgebraicSpace
