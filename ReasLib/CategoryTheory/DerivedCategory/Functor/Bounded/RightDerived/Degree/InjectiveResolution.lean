module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.SingleFunctor
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Definition
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Homology.Below
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Bounded
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Total
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Global
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Cohomology
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded and ordinary right-derived degrees

This leaf gives the concrete comparison between the canonical bounded-below degree functor and
Mathlib's ordinary injective-resolution right-derived functor.  The comparison is assembled from
the chosen injective resolution, the bounded-below computation isomorphism, and the explicit
integer-indexed resolution homology comparison.  It does not choose an isomorphism from a bare
`IsIsomorphic` proposition.
-/

open CategoryTheory ComplexShape

noncomputable section

universe wA wB vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.Bounded.degree

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]
  [HasInjectiveResolutions A]
  (F : A ⥤ B) [F.Additive]
  [F.toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso A)]

/-- The chosen bounded-below injective resolution of an object, viewed as a
bounded-below termwise-injective cochain complex. -/
@[stacks 015A "injective-resolution representative for bounded degree comparison"]
noncomputable def resolutionPlus (X : A) : CochainComplex.InjectivePlus A :=
  ⟨⟨(injectiveResolution X).cochainComplex, ⟨0, inferInstance⟩⟩, fun _ => inferInstance⟩

/-- The comparison map from the single cochain complex to the chosen injective resolution. -/
@[stacks 015A "injective-resolution comparison cochain map"]
noncomputable def resolutionHom (X : A) :
    (CochainComplex.Plus.singleFunctor A 0).obj X ⟶ (resolutionPlus X).obj :=
  ObjectProperty.homMk (injectiveResolution X).ι'

/-- The comparison cochain map is a bounded-below quasi-isomorphism. -/
@[stacks 015A "injective-resolution comparison is a quasi-isomorphism"]
theorem resolutionHom_mem (X : A) :
    CochainComplex.Plus.quasiIso A (resolutionHom X) := by
  change HomologicalComplex.quasiIso A (up ℤ) (injectiveResolution X).ι'
  rw [HomologicalComplex.mem_quasiIso_iff]
  infer_instance

/-- The comparison morphism after passage to the bounded-below homotopy category. -/
@[stacks 015A "injective-resolution comparison in the bounded homotopy category"]
noncomputable def resolutionHomotopy (X : A) :
    (HomotopyCategory.Plus.singleFunctor A 0).obj X ⟶
      (HomotopyCategory.Plus.quotient A).obj (resolutionPlus X).obj :=
  ObjectProperty.homMk
    ((HomotopyCategory.quotient A (up ℤ)).map (injectiveResolution X).ι')

/-- The homotopy-category comparison is a quasi-isomorphism. -/
@[stacks 015A "injective-resolution homotopy comparison is a quasi-isomorphism"]
theorem resolutionHomotopy_mem (X : A) :
    HomotopyCategory.Plus.quasiIso A (resolutionHomotopy X) := by
  change HomotopyCategory.quasiIso A (up ℤ)
    ((HomotopyCategory.quotient A (up ℤ)).map (injectiveResolution X).ι')
  rw [HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomologicalComplex.mem_quasiIso_iff]
  infer_instance

/-- The total bounded-derived unit is invertible on the chosen injective resolution.
Mathlib's injective derivability structure applies: degree zero of the chosen resolutions
provides enough injectives, and the displayed resolution is termwise injective. -/
@[stacks 015A "injective-resolution pointwise computation"]
theorem resolutionValueUnit_isIso (X : A) :
    IsIso ((F.toBoundedBelowDerived.totalRightDerivedUnit
      (DerivedCategory.Plus.Qh : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A)
      (HomotopyCategory.Plus.quasiIso A)).app
      ((HomotopyCategory.Plus.quotient A).obj (resolutionPlus X).obj)) := by
  letI : EnoughInjectives A := {
    presentation Y := ⟨{
      J := (injectiveResolution Y).cocomplex.X 0
      f := (HomologicalComplex.singleObjXSelf (up ℕ) 0 Y).inv ≫
        (injectiveResolution Y).ι.f 0 }⟩ }
  letI (n : ℤ) : Injective
      (((HomotopyCategory.Plus.quotient A).obj (resolutionPlus X).obj).obj.as.X n) := by
    change Injective ((injectiveResolution X).cochainComplex.X n)
    infer_instance
  infer_instance

/-- The bounded-derived value on the chosen injective resolution is canonically
identified with the canonical bounded-derived value on the single object. -/
@[stacks 015A "bounded-derived injective-resolution value comparison"]
noncomputable def resolutionValueIso (X : A) :
    F.toBoundedBelowDerived.obj
        ((HomotopyCategory.Plus.quotient A).obj (resolutionPlus X).obj) ≅
      (Functor.RightDerived.Bounded.functor F).obj
        ((DerivedCategory.Plus.singleFunctor A 0).obj X) := by
  let Q : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A :=
    (DerivedCategory.Plus.Qh : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A)
  let S := HomotopyCategory.Plus.quasiIso A
  let R := F.toBoundedBelowDerived.totalRightDerived Q S
  let Y := (HomotopyCategory.Plus.quotient A).obj (resolutionPlus X).obj
  let U := (F.toBoundedBelowDerived.totalRightDerivedUnit Q S).app Y
  let hU : IsIso U := resolutionValueUnit_isIso F X
  let uIso : F.toBoundedBelowDerived.obj Y ≅ R.obj (Q.obj Y) :=
    { hom := U
      inv := @CategoryTheory.inv _ _ _ _ U hU
      hom_inv_id := @IsIso.hom_inv_id _ _ _ _ U hU
      inv_hom_id := @IsIso.inv_hom_id _ _ _ _ U hU }
  exact uIso ≪≫
    R.mapIso
      (CategoryTheory.Localization.isoOfHom Q S (resolutionHomotopy X)
        (resolutionHomotopy_mem X)).symm ≪≫
    R.mapIso ((DerivedCategory.Plus.singleFunctor.fromHomotopy.iso A 0).app X)

/-- The component comparison from a bounded-below degree to the ordinary
injective-resolution right-derived degree. -/
@[stacks 015A "bounded degree to ordinary right-derived component"]
noncomputable def degreeIsoRightDerived (n : ℕ) (X : A) :
    (DerivedCategory.Plus.homologyFunctor B (Int.ofNat n)).obj
        ((Functor.RightDerived.Bounded.functor F).obj
          ((DerivedCategory.Plus.singleFunctor A 0).obj X)) ≅
      (F.rightDerived n).obj X :=
  ((DerivedCategory.Plus.homologyFunctor B (Int.ofNat n)).mapIso
      (resolutionValueIso F X)).symm ≪≫
    (Functor.Homotopy.Plus.Homology.homologyIso F (resolutionPlus X).obj
      (Int.ofNat n)).symm ≪≫
    CategoryTheory.InjectiveResolution.RightDerived.homologyIso
      (injectiveResolution X) F n

/-- Naturality of the bounded-to-ordinary right-derived degree component. -/
@[reassoc, stacks 015A "naturality of the bounded-to-ordinary degree component"]
theorem degreeIsoRightDerived_hom_naturality {X Y : A} (f : X ⟶ Y) (n : ℕ) :
    (Functor.RightDerived.Bounded.degree F (Int.ofNat n)).map f ≫
        (degreeIsoRightDerived F n Y).hom =
      (degreeIsoRightDerived F n X).hom ≫ (F.rightDerived n).map f := sorry

/-- The bounded-below degree functor is canonically isomorphic to the ordinary
injective-resolution right-derived functor in every nonnegative degree. -/
@[stacks 015A "bounded and ordinary right-derived degree isomorphism"]
noncomputable def degreeFunctorIsoRightDerived (n : ℕ) :
    Functor.RightDerived.Bounded.degree F (Int.ofNat n) ≅ F.rightDerived n :=
  NatIso.ofComponents (fun X => degreeIsoRightDerived F n X)
    (fun f => degreeIsoRightDerived_hom_naturality F f n)

end CategoryTheory.Functor.RightDerived.Bounded.degree

universe w

namespace CategoryTheory.Functor.RightDerived.Homotopy

set_option backward.isDefEq.respectTransparency false

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
variable (F : A ⥤ B) [F.Additive] [IsGrothendieckAbelian.{w} A]
variable [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
  (HomotopyCategory.quasiIso A (up ℤ))]

/-- The actual unbounded-derived unit computes a bounded-below injective resolution.
The inverse certificate comes from the specified K-injective model. -/
theorem cochainUnit_injectiveResolution_isIso {X : A} (I : InjectiveResolution X) :
    IsIso ((cochainUnit F).app I.cochainComplex) := by
  letI : I.cochainComplex.IsKInjective :=
    CochainComplex.isKInjective_of_injective I.cochainComplex 0
  exact Functor.RightDerived.Homotopy.cochainUnit_isIso F I.cochainComplex

/-- Compute the total derived value of a single object using the *same* injective resolution
as the ordinary right derived functor. The inverse is only taken for the specified unit and
for the localized quasi-isomorphism `I.ι'`. -/
def injectiveResolutionValueIso {X : A} (I : InjectiveResolution X) :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (up ℤ)).obj I.cochainComplex) ≅
      (functor F).obj (DerivedCategory.Q.obj ((CochainComplex.singleFunctor A 0).obj X)) := by
  letI := cochainUnit_injectiveResolution_isIso F I
  exact asIso ((cochainUnit F).app I.cochainComplex) ≪≫
    (functor F).mapIso (asIso (DerivedCategory.Q.map I.ι')).symm

/-- The value comparison recovers the specified unit after the augmentation. -/
@[reassoc (attr := simp)]
theorem injectiveResolutionValueIso_hom_comp {X : A} (I : InjectiveResolution X) :
    (injectiveResolutionValueIso F I).hom ≫ (functor F).map (DerivedCategory.Q.map I.ι') =
      (cochainUnit F).app I.cochainComplex := by
  letI := cochainUnit_injectiveResolution_isIso F I
  simp [injectiveResolutionValueIso]

/-- The value comparison is natural for a morphism of injective resolutions. -/
@[reassoc]
theorem injectiveResolutionValueIso_hom_naturality
    {X Y : A} {I : InjectiveResolution X} {I' : InjectiveResolution Y} {f : X ⟶ Y}
    (g : InjectiveResolution.Hom I I' f) :
    DerivedCategory.Q.map ((F.mapHomologicalComplex (up ℤ)).map g.hom') ≫
        (injectiveResolutionValueIso F I').hom =
      (injectiveResolutionValueIso F I).hom ≫
        (functor F).map (DerivedCategory.Q.map ((CochainComplex.singleFunctor A 0).map f)) := by
  apply (cancel_mono ((functor F).map (DerivedCategory.Q.map I'.ι'))).mp
  rw [Category.assoc, injectiveResolutionValueIso_hom_comp]
  rw [Category.assoc, ← (functor F).map_comp, ← DerivedCategory.Q.map_comp,
    ← g.ι'_comp_hom', DerivedCategory.Q.map_comp, (functor F).map_comp,
    ← Category.assoc, injectiveResolutionValueIso_hom_comp]
  exact (cochainUnit F).naturality g.hom'

/-- Inverse form of the value comparison's naturality. -/
@[reassoc]
theorem injectiveResolutionValueIso_inv_naturality
    {X Y : A} {I : InjectiveResolution X} {I' : InjectiveResolution Y} {f : X ⟶ Y}
    (g : InjectiveResolution.Hom I I' f) :
    (functor F).map (DerivedCategory.Q.map ((CochainComplex.singleFunctor A 0).map f)) ≫
        (injectiveResolutionValueIso F I').inv =
      (injectiveResolutionValueIso F I).inv ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex (up ℤ)).map g.hom') := by
  apply (cancel_epi (injectiveResolutionValueIso F I).hom).mp
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← injectiveResolutionValueIso_hom_naturality F g]
  simp

variable [HasInjectiveResolutions A]

/-- Homology of total derivation on a single complex agrees with ordinary right derivation.
The final comparison restricts the mapped integer extension of `I.cocomplex` back to `ℕ`;
in degree zero it uses the vanishing of degree `-1`, rather than a positive-degree formula. -/
def singleObjHomologyIso {X : A} (I : InjectiveResolution X) (q : ℕ) :
    (cochainCohomologyFunctor F (Int.ofNat q)).obj ((CochainComplex.singleFunctor A 0).obj X) ≅
      (F.rightDerived q).obj X :=
  ((DerivedCategory.homologyFunctor B (Int.ofNat q)).mapIso
    (injectiveResolutionValueIso F I)).symm ≪≫
  (DerivedCategory.homologyFunctorFactors B (Int.ofNat q)).app
    ((F.mapHomologicalComplex (up ℤ)).obj I.cochainComplex) ≪≫
  InjectiveResolution.RightDerived.homologyIso I F q

/-- Naturality for a morphism of the very same resolutions used on both sides. In particular,
the comparison is independent of the resolution and of the lift of an object morphism. -/
@[reassoc]
theorem singleObjHomologyIso_hom_naturality
    {X Y : A} {I : InjectiveResolution X} {I' : InjectiveResolution Y} {f : X ⟶ Y}
    (g : InjectiveResolution.Hom I I' f) (q : ℕ) :
    (cochainCohomologyFunctor F (Int.ofNat q)).map ((CochainComplex.singleFunctor A 0).map f) ≫
        (singleObjHomologyIso F I' q).hom =
      (singleObjHomologyIso F I q).hom ≫ (F.rightDerived q).map f := by
  change (DerivedCategory.homologyFunctor B (Int.ofNat q)).map
      ((functor F).map (DerivedCategory.Q.map ((CochainComplex.singleFunctor A 0).map f))) ≫
      (DerivedCategory.homologyFunctor B (Int.ofNat q)).map
        (injectiveResolutionValueIso F I').inv ≫
      (DerivedCategory.homologyFunctorFactors B (Int.ofNat q)).hom.app
        ((F.mapHomologicalComplex (up ℤ)).obj I'.cochainComplex) ≫
      (InjectiveResolution.RightDerived.homologyIso I' F q).hom =
    ((DerivedCategory.homologyFunctor B (Int.ofNat q)).map
        (injectiveResolutionValueIso F I).inv ≫
      (DerivedCategory.homologyFunctorFactors B (Int.ofNat q)).hom.app
        ((F.mapHomologicalComplex (up ℤ)).obj I.cochainComplex) ≫
      (InjectiveResolution.RightDerived.homologyIso I F q).hom) ≫ (F.rightDerived q).map f
  simp only [Category.assoc]
  rw [← (DerivedCategory.homologyFunctor B (Int.ofNat q)).map_comp_assoc,
    injectiveResolutionValueIso_inv_naturality F g,
    (DerivedCategory.homologyFunctor B (Int.ofNat q)).map_comp_assoc,
    DerivedCategory.homologyFunctorFactors_hom_naturality_assoc,
    InjectiveResolution.RightDerived.homologyIso_hom_naturality]


/-- The ordinary/total comparison is an actual natural isomorphism of functors, obtained
from the two indexings of the chosen injective resolutions. -/
def singleHomologyIso (q : ℕ) :
    CochainComplex.singleFunctor A 0 ⋙ cochainCohomologyFunctor F (Int.ofNat q) ≅ F.rightDerived q :=
  NatIso.ofComponents (fun X => singleObjHomologyIso F (injectiveResolution X) q)
    (fun {X Y} f => singleObjHomologyIso_hom_naturality F
      (show InjectiveResolution.Hom (injectiveResolution X) (injectiveResolution Y) f from
        { hom := InjectiveResolution.desc f (injectiveResolution Y) (injectiveResolution X)
          ι_f_zero_comp_hom_f_zero := by
            simpa using InjectiveResolution.desc_commutes_zero f
              (injectiveResolution Y) (injectiveResolution X) }) q)


end CategoryTheory.Functor.RightDerived.Homotopy

end


noncomputable section

universe wA wB vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.Homotopy

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
variable (F : A ⥤ B) [F.Additive]
variable [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
  (HomotopyCategory.quasiIso A (up ℤ))] [HasInjectiveResolutions A]

/-- The augmentation of a single object in degree `j` into the shifted ordinary injective
resolution. Its single/shift comparison is Mathlib's specified comparison. -/
def shiftedResolutionHom {X : A} (I : InjectiveResolution X) (j : ℤ) :
    (CochainComplex.singleFunctor A j).obj X ⟶ I.cochainComplex⟦-j⟧ :=
  ((CochainComplex.singleFunctors A).shiftIso (-j) j 0 (by omega)).inv.app X ≫ I.ι'⟦-j⟧'

set_option backward.isDefEq.respectTransparency false in
/-- The shifted augmentation is a quasi-isomorphism, using the proved augmentation and
shift criteria, without any derived-computation assumption. -/
instance shiftedResolutionHom_quasiIso {X : A} (I : InjectiveResolution X) (j : ℤ) :
    QuasiIso (shiftedResolutionHom I j) := by
  let hshift : QuasiIso (I.ι'⟦-j⟧') :=
    (CochainComplex.quasiIso_shift_iff I.ι' (-j)).mpr inferInstance
  change QuasiIso
    (((CochainComplex.singleFunctors A).shiftIso (-j) j 0 (by omega)).inv.app X ≫
      I.ι'⟦-j⟧')
  haveI : IsIso (((CochainComplex.singleFunctors A).shiftIso
      (-j) j 0 (by omega)).inv.app X) := inferInstance
  have hsingle : QuasiIso (((CochainComplex.singleFunctors A).shiftIso
      (-j) j 0 (by omega)).inv.app X) := inferInstance
  exact _root_.quasiIso_comp _ _ (hφ := hsingle) (hφ' := hshift)

/-- The ordinary right-derived value mapped to total-derived cohomology of the single
object in degree `j`. The map uses the actual cochain unit on the shifted ordinary resolution.
Only the localized augmentation is inverted; no inverse of that unit is selected. This
orientation permits normalization before proving a computation theorem for the unit. -/
def rightDerivedToSingle {X : A} (I : InjectiveResolution X) (i : ℕ) (j n : ℤ)
    (hn : -j + n = Int.ofNat i) :
    (F.rightDerived i).obj X ⟶
      (cochainCohomologyFunctor F n).obj ((CochainComplex.singleFunctor A j).obj X) :=
  (InjectiveResolution.RightDerived.homologyIso I F i).inv ≫
    (HomologicalComplex.homologyMapIso
      (((F.mapHomologicalComplex (up ℤ)).commShiftIso (-j)).app I.cochainComplex) n ≪≫
      ((HomologicalComplex.homologyFunctor B (up ℤ) (0 : ℤ)).shiftIso
        (-j) n (Int.ofNat i) hn).app
          ((F.mapHomologicalComplex (up ℤ)).obj I.cochainComplex)).inv ≫
    cochainUnitHomology F (I.cochainComplex⟦-j⟧) n ≫
    (cohomologyFunctor F n).map
      (CategoryTheory.inv (DerivedCategory.Q.map (shiftedResolutionHom I j)))

end CategoryTheory.Functor.RightDerived.Homotopy

end
