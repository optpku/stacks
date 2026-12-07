module

public import ReasLib.CategoryTheory.Abelian.SerreQuotient
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.FlatBaseChange
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.FlatBaseChange.Fppf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Parasitic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Coreflector.Counit
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Coreflector.Exactness
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Abelian

/-!
# Fppf Serre localization and quasi-coherent coreflection

Locally quasi-coherent fppf modules with flat base change admit a Serre
localization by parasitic objects. Restriction to the étale site followed by
quasi-coherent coreflection descends to a functor from this localization to
quasi-coherent fppf modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.FppfModules.LQCohFbc

variable {S : Scheme.{u}}

/-- Parasitic objects of `FppfModules.LQCohFbc X`, obtained by restricting
`FppfModules.parasitic` along the inclusion into fppf modules. -/
abbrev parasitic (X : GroupoidsOver S) [AlgebraicStack X] :
    ObjectProperty (FppfModules.LQCohFbc X) :=
  (FppfModules.parasitic X).inverseImage (FppfModules.inclusion X)

/-- An object of `FppfModules.LQCohFbc X` is parasitic if and only if its
underlying fppf module is parasitic. -/
theorem parasitic_iff {X : GroupoidsOver S} [AlgebraicStack X]
    (F : FppfModules.LQCohFbc X) :
    parasitic X F ↔ FppfModules.parasitic X ((FppfModules.inclusion X).obj F) :=
  Iff.rfl

/-- Membership in `parasitic X` is inverse image of `FppfModules.parasitic`
along `FppfModules.inclusion X`. -/
theorem mem_parasitic {X : GroupoidsOver S} [AlgebraicStack X]
    (F : FppfModules.LQCohFbc X) :
    parasitic X F ↔ FppfModules.parasitic X ((FppfModules.inclusion X).obj F) :=
  parasitic_iff F

/-- Parasitic objects of `FppfModules.LQCohFbc X` form a Serre class. -/
instance parasitic_isSerreClass (X : GroupoidsOver S) [AlgebraicStack X] :
    IsSerreClass (parasitic X) := by
  letI : Abelian (associatedModules X .fppf) := fppfModulesAbelian X
  have hP : associatedModules.parasitic X .fppf = FppfModules.parasitic X := by
    ext F
    constructor
    · intro h
      constructor
      intro U x hx
      exact ModuleCat.isZero_iff_subsingleton.mpr
        (ModuleCat.subsingleton_of_isZero (h.isZero_of_flat x hx))
    · intro h
      constructor
      intro U x hx
      exact ModuleCat.isZero_iff_subsingleton.mpr
        (ModuleCat.subsingleton_of_isZero (h.isZero_of_flat x hx))
  haveI : IsSerreClass (FppfModules.parasitic X) :=
    hP ▸ associatedModules.parasiticIsSerreClass X .fppf
  exact inferInstanceAs
    (IsSerreClass ((FppfModules.parasitic X).inverseImage (FppfModules.inclusion X)))

/-- The Serre localization of locally quasi-coherent fppf modules with flat
base change by parasitic objects. -/
abbrev Quotient (X : GroupoidsOver S) [AlgebraicStack X] :=
  (parasitic X).isoModSerre.Localization

/-- `Quotient X` is the localization of `FppfModules.LQCohFbc X` at isomorphisms
modulo parasitic objects. -/
theorem Quotient_eq (X : GroupoidsOver S) [AlgebraicStack X] :
    Quotient X = (parasitic X).isoModSerre.Localization := rfl

/-- The Serre quotient functor `Q : FppfModules.LQCohFbc X ⥤ Quotient X`. -/
def toQCoh (X : GroupoidsOver S) [AlgebraicStack X] :
    FppfModules.LQCohFbc X ⥤ Quotient X :=
  (parasitic X).isoModSerre.Q

/-- `toQCoh X` is the canonical localization functor at
`(parasitic X).isoModSerre`. -/
theorem toQCoh_eq (X : GroupoidsOver S) [AlgebraicStack X] :
    toQCoh X = (parasitic X).isoModSerre.Q := rfl

/-- The kernel of `toQCoh X` is exactly the parasitic objects of
`FppfModules.LQCohFbc X`. -/
theorem toQCoh_kernel (X : GroupoidsOver S) [AlgebraicStack X] :
    Functor.kernel (toQCoh X) = parasitic X := by
  ext F
  exact SerreClassLocalization.isZero_obj_iff (parasitic X).isoModSerre.Q (parasitic X) F

/-- An object of `FppfModules.LQCohFbc X` becomes zero after `toQCoh` if and
only if it is parasitic. -/
theorem toQCoh_isZero_iff {X : GroupoidsOver S} [AlgebraicStack X]
    (F : FppfModules.LQCohFbc X) :
    IsZero ((toQCoh X).obj F) ↔ parasitic X F :=
  SerreClassLocalization.isZero_obj_iff (parasitic X).isoModSerre.Q (parasitic X) F

/-- `toQCoh X` is an exact functor of abelian categories. -/
theorem toQCoh_exact (X : GroupoidsOver S) [AlgebraicStack X] :
    exactFunctor (FppfModules.LQCohFbc X) (Quotient X) (toQCoh X) := by
  exact ⟨inferInstanceAs (PreservesFiniteLimits (parasitic X).isoModSerre.Q),
    inferInstanceAs (PreservesFiniteColimits (parasitic X).isoModSerre.Q)⟩

/-- Restriction from locally quasi-coherent fppf modules with flat base change
to locally quasi-coherent étale modules with flat base change. -/
def restrictionFunctor (X : GroupoidsOver S) [AlgebraicStack X] :
    FppfModules.LQCohFbc X ⥤ GroupoidsOver.LQCohFbc X :=
  (GroupoidsOver.lqcohFbc X).lift
    (FppfModules.inclusion X ⋙ GroupoidsOver.restriction X)
    (fun F ↦ F.property)

/-- The quasi-coherent coreflector on locally quasi-coherent fppf modules with
flat base change, obtained by étale restriction and quasi-coherent coreflection. -/
def coreflector (X : GroupoidsOver S) [AlgebraicStack X] :
    FppfModules.LQCohFbc X ⥤ GroupoidsOver.QCoh X :=
  restrictionFunctor X ⋙ GroupoidsOver.LQCohFbc.toQCoh X

/-- The fppf quasi-coherent coreflector preserves finite limits and finite colimits. -/
theorem coreflector_exact (X : GroupoidsOver S) [AlgebraicStack X] :
    exactFunctor (FppfModules.LQCohFbc X) (GroupoidsOver.QCoh X)
      (coreflector X) := by
  let ff : (restrictionFunctor X).FullyFaithful :=
    { preimage := fun f ↦ ObjectProperty.homMk (restrictionHomInv f.hom)
      map_preimage := fun {F G} f ↦ by
        apply ObjectProperty.hom_ext
        exact (restrictionHomEquiv_laws F.obj G.obj).2 f.hom
      preimage_map := fun {F G} f ↦ by
        apply ObjectProperty.hom_ext
        exact (restrictionHomEquiv_laws F.obj G.obj).1 f.hom }
  letI := ff.full
  letI := ff.faithful
  haveI : (restrictionFunctor X).EssSurj := by
    constructor
    intro F
    let G := (GroupoidsOver.LQCohFbc.toFppf X).obj F
    let e : (GroupoidsOver.restriction X).obj G ≅ F.obj :=
      (SheafOfModules.fullyFaithfulForget _).preimageIso
        (restrictionPresheafIso G ≪≫
          PresheafOfModules.Restriction.compComponentIso'
            (fppfToEtaleStructurePresheafIso X).inv
            (fppfToEtaleStructurePresheafIso X).hom
            (𝟙 _) (fppfToEtaleStructurePresheafIso X).inv_hom_id F.obj.val ≪≫
          (PresheafOfModules.Restriction.idComponentIso' (𝟙 _) rfl F.obj.val).symm)
    let G' : FppfModules.LQCohFbc X :=
      ⟨G, (GroupoidsOver.lqcohFbc X).prop_of_iso e.symm F.property⟩
    exact ⟨G', ⟨(GroupoidsOver.lqcohFbc X).isoMk e⟩⟩
  haveI : (restrictionFunctor X).IsEquivalence := {}
  haveI : PreservesFiniteLimits (GroupoidsOver.LQCohFbc.toQCoh X) :=
    (GroupoidsOver.LQCohFbc.toQCoh_exact X).1
  haveI : PreservesFiniteColimits (GroupoidsOver.LQCohFbc.toQCoh X) :=
    (GroupoidsOver.LQCohFbc.toQCoh_exact X).2
  exact ⟨inferInstanceAs (PreservesFiniteLimits
      (restrictionFunctor X ⋙ GroupoidsOver.LQCohFbc.toQCoh X)),
    inferInstanceAs (PreservesFiniteColimits
      (restrictionFunctor X ⋙ GroupoidsOver.LQCohFbc.toQCoh X))⟩

/-- The kernel of the fppf quasi-coherent coreflector consists exactly of
parasitic objects. -/
theorem coreflector_kernel (X : GroupoidsOver S) [AlgebraicStack X] :
    Functor.kernel (coreflector X) = parasitic X := by
  ext F
  change IsZero ((GroupoidsOver.LQCohFbc.toQCoh X).obj
    ((restrictionFunctor X).obj F)) ↔ _
  rw [GroupoidsOver.LQCohFbc.toQCoh_isZero_iff]
  change EtaleModules.IsParasitic ((GroupoidsOver.restriction X).obj F.obj) ↔
    GroupoidsOver.IsParasitic F.obj.val
  constructor
  · intro h
    constructor
    intro U x hx
    exact ModuleCat.isZero_iff_subsingleton.mpr
      (ModuleCat.subsingleton_of_isZero (h.isZero_of_flat x hx))
  · intro h
    constructor
    intro U x hx
    exact ModuleCat.isZero_iff_subsingleton.mpr
      (ModuleCat.subsingleton_of_isZero (h.isZero_of_flat x hx))

/-- The fppf quasi-coherent coreflector inverts morphisms that are isomorphisms
modulo parasitic objects. -/
theorem coreflector_inverts_isoModSerre (X : GroupoidsOver S) [AlgebraicStack X] :
    (parasitic X).isoModSerre.IsInvertedBy (coreflector X) := by
  haveI : PreservesFiniteLimits (coreflector X) := (coreflector_exact X).1
  haveI : PreservesFiniteColimits (coreflector X) := (coreflector_exact X).2
  apply ((parasitic X).isoModSerre_isInvertedBy_iff (coreflector X)).2
  exact le_of_eq (coreflector_kernel X).symm

/-- The functor from the Serre localization by parasitic objects to
quasi-coherent fppf modules induced by quasi-coherent coreflection. -/
def quotientToQCoh (X : GroupoidsOver S) [AlgebraicStack X] :
    Quotient X ⥤ GroupoidsOver.QCoh X :=
  Localization.Construction.lift (coreflector X) (coreflector_inverts_isoModSerre X)

/-- Localization followed by its induced quasi-coherent comparison is
canonically isomorphic to the fppf quasi-coherent coreflector. -/
def toQCoh_comp_quotientToQCoh (X : GroupoidsOver S) [AlgebraicStack X] :
    toQCoh X ⋙ quotientToQCoh X ≅ coreflector X :=
  eqToIso (Localization.Construction.fac (coreflector X)
    (coreflector_inverts_isoModSerre X))

/-- The functor from the parasitic Serre localization to quasi-coherent fppf
modules preserves finite limits and finite colimits. -/
theorem quotientToQCoh_exact (X : GroupoidsOver S) [AlgebraicStack X] :
    exactFunctor (Quotient X) (GroupoidsOver.QCoh X) (quotientToQCoh X) := by
  apply (SerreClassLocalization.exactFunctor_comp_iff
    (parasitic X).isoModSerre.Q (parasitic X) (quotientToQCoh X)).1
  exact ObjectProperty.prop_of_iso _ (toQCoh_comp_quotientToQCoh X).symm
    (coreflector_exact X)

/-- An object of the parasitic Serre localization is zero if and only if its
image as a quasi-coherent fppf module is zero. -/
theorem quotientToQCoh_isZero_iff {X : GroupoidsOver S} [AlgebraicStack X]
    (F : Quotient X) :
    IsZero ((quotientToQCoh X).obj F) ↔ IsZero F := by
  let E := (parasitic X).isoModSerre.Q.objPreimage F
  let e := (parasitic X).isoModSerre.Q.objObjPreimageIso F
  have hcore : IsZero ((coreflector X).obj E) ↔ parasitic X E :=
    Iff.of_eq (congrArg (fun P ↦ P E) (coreflector_kernel X))
  exact ((quotientToQCoh X).mapIso e).isZero_iff.symm.trans
    (((toQCoh_comp_quotientToQCoh X).app E).isZero_iff.trans
      (hcore.trans ((toQCoh_isZero_iff E).symm.trans e.isZero_iff)))

end AlgebraicGeometry.GroupoidsOver.FppfModules.LQCohFbc
