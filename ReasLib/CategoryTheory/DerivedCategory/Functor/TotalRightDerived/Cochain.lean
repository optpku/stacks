module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Homotopy
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.Derived.Cochain
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived
import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Global

@[expose] public section

/-!
# Total Right Derived Functors of Cochain-Level Additive Functors

For an additive functor `F : A ⥤ B` between abelian categories, this module isolates the
cochain-level functor `F.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q`.  When that
functor admits a total right derived functor with respect to quasi-isomorphisms, the resulting
functor `DerivedCategory A ⥤ DerivedCategory B`, its comparison unit, and its universal
right-derived-functor witness are available here.

Unlike the K-injective construction in `TotalRightDerived.lean`, this API assumes only the
chosen `HasRightDerivedFunctor` instance.  It therefore applies to differential graded modules
and to any other abelian category where right derivability has been established separately.
The additional comparison with ordinary right derived functors uses a Grothendieck source;
this lets the specified unbounded model be compared with the canonical K-injective model.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe w uA vA wA uB vB wB

namespace CategoryTheory.Functor

section

variable {A : Type uA} {B : Type uB}
variable [Category.{vA} A] [Preadditive A]
variable [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]

/-- The cochain-level functor induced by an additive functor, followed by localization in the
target derived category. -/
@[stacks 05TH "cochain-level functor followed by derived localization"]
abbrev RightDerived.Cochain.toDerived (F : A ⥤ B) [F.Additive] :
    CochainComplex A ℤ ⥤ DerivedCategory B :=
  Derived.Cochain.toDerived F


end


section

variable {A : Type uA} {B : Type uB}
variable [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]

/-- The total right derived functor of the cochain-level functor induced by `F`. -/
@[stacks 05TH "total right derived functor of a cochain-level functor"]
abbrev RightDerived.Cochain.functor
    (F : A ⥤ B) [F.Additive]
    [Functor.HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived F)
      (HomologicalComplex.quasiIso A (up ℤ))] :
    DerivedCategory A ⥤ DerivedCategory B :=
  (RightDerived.Cochain.toDerived F).totalRightDerived
    (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A)
    (HomologicalComplex.quasiIso A (up ℤ))

/-- The canonical comparison unit from the cochain-level functor of `F` to its total right
derived functor. -/
@[stacks 05TH "cochain-level total right derived comparison unit"]
abbrev RightDerived.Cochain.unit
    (F : A ⥤ B) [F.Additive]
    [Functor.HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived F)
      (HomologicalComplex.quasiIso A (up ℤ))] :
    RightDerived.Cochain.toDerived F ⟶
      (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A) ⋙
        RightDerived.Cochain.functor F :=
  (RightDerived.Cochain.toDerived F).totalRightDerivedUnit
    (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A)
    (HomologicalComplex.quasiIso A (up ℤ))

/-- The total right derived functor of the cochain-level functor induced by `F` satisfies the
canonical right-derived universal property with respect to quasi-isomorphisms. -/
@[stacks 05TH "cochain-level total right derived universal property"]
noncomputable instance RightDerived.Cochain.isRightDerived
    (F : A ⥤ B) [F.Additive]
    [Functor.HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived F)
      (HomologicalComplex.quasiIso A (up ℤ))] :
    (RightDerived.Cochain.functor F).IsRightDerivedFunctor
      (RightDerived.Cochain.unit F)
      (HomologicalComplex.quasiIso A (up ℤ)) :=
  Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
    (RightDerived.Cochain.toDerived F)
    (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A)
    (HomologicalComplex.quasiIso A (up ℤ))


namespace RightDerived.Cochain

open CategoryTheory.Limits

variable (F : A ⥤ B) [F.Additive]
variable [Functor.HasRightDerivedFunctor (toDerived F)
  (HomologicalComplex.quasiIso A (up ℤ))]

/-- Higher direct images of complexes, computed by the chosen total right derived
functor. This definition works for arbitrary abelian coefficient categories. -/
def homology (p : ℤ) : CochainComplex A ℤ ⥤ B :=
  DerivedCategory.Q ⋙ functor F ⋙ DerivedCategory.homologyFunctor B p

section Models

set_option backward.isDefEq.respectTransparency false

variable [IsGrothendieckAbelian.{w} A]

/-- The canonical model identification, determined by the two specified units. -/
def kInjectiveIso : Functor.KInjectiveModel.derived.{w} F ≅ functor F := by
  letI hNative : (functor F).IsRightDerivedFunctor (unit F)
      (HomologicalComplex.quasiIso A (up ℤ)) :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
      (toDerived F) (DerivedCategory.Q (C := A))
      (HomologicalComplex.quasiIso A (up ℤ))
  exact Functor.KInjectiveModel.isoOfModel F (functor F) (unit F)

/-- The model identification respects the actual cochain derivation unit. -/
@[reassoc]
theorem kInjectiveIso_unit :
    Functor.KInjectiveModel.unit F ≫
      whiskerLeft DerivedCategory.Q (kInjectiveIso F).hom = unit F := by
  simpa only [kInjectiveIso, Functor.KInjectiveModel.isoOfModel,
    Functor.rightDerivedUnique, Functor.rightDerivedNatIso_hom, Iso.refl_hom,
    Category.id_comp] using
    Functor.rightDerivedNatTrans_fac (Functor.KInjectiveModel.derived F) (functor F)
      (Functor.KInjectiveModel.unit F) (unit F)
      (HomologicalComplex.quasiIso A (up ℤ)) (𝟙 _)

/-- Unit compatibility uniquely specifies the forward model comparison. -/
theorem kInjectiveIso_hom_unique
    (γ : Functor.KInjectiveModel.derived.{w} F ⟶ functor F)
    (hγ : Functor.KInjectiveModel.unit F ≫ whiskerLeft DerivedCategory.Q γ = unit F) :
    γ = (kInjectiveIso F).hom := by
  apply Functor.rightDerived_ext _ (Functor.KInjectiveModel.unit F)
    (HomologicalComplex.quasiIso A (up ℤ))
  exact hγ.trans (kInjectiveIso_unit F).symm

/-- The homotopy unit of the actual cochain model, transported by the unique
unit-normalized comparison, rather than chosen independently. -/
def homotopyUnit : Functor.Homotopy.toDerived F ⟶ DerivedCategory.Qh ⋙ functor F :=
  Functor.KInjectiveModel.Homotopy.unit F ≫
    whiskerLeft DerivedCategory.Qh (kInjectiveIso F).hom

/-- Converting the transported homotopy unit back to cochains recovers the
original specified cochain unit. -/
theorem homotopyUnit_onCochains :
    Functor.KInjectiveModel.Homotopy.extensionOnCochains F (functor F)
      (homotopyUnit F) = unit F := by
  rw [homotopyUnit, Functor.KInjectiveModel.Homotopy.extensionOnCochains_unit,
    kInjectiveIso_unit]

/-- The transported unit retains the homotopy-source universal property. -/
instance homotopyIsRightDerived :
    (functor F).IsRightDerivedFunctor (homotopyUnit F)
      (HomotopyCategory.quasiIso A (up ℤ)) := by
  exact (Functor.isRightDerivedFunctor_iff_of_iso
    (Functor.KInjectiveModel.Homotopy.unit F) (homotopyUnit F)
    (HomotopyCategory.quasiIso A (up ℤ)) (kInjectiveIso F) rfl).mp inferInstance

/-- Canonical comparison with the homotopy total right derived functor. -/
def homotopyIso : RightDerived.Homotopy.functor F ≅ functor F :=
  Functor.rightDerivedUnique (RF := RightDerived.Homotopy.functor F)
    (RF' := functor F) (α := RightDerived.Homotopy.unit F)
    (α'₂ := homotopyUnit F) (W := HomotopyCategory.quasiIso A (up ℤ))

/-- The homotopy comparison is normalized by the specified units. -/
@[reassoc]
theorem homotopyIso_unit :
    RightDerived.Homotopy.unit F ≫
      whiskerLeft DerivedCategory.Qh (homotopyIso F).hom = homotopyUnit F := by
  simpa only [homotopyIso, Functor.rightDerivedUnique,
    Functor.rightDerivedNatIso_hom, Iso.refl_hom, Category.id_comp] using
    Functor.rightDerivedNatTrans_fac (RightDerived.Homotopy.functor F) (functor F)
      (RightDerived.Homotopy.unit F) (homotopyUnit F)
      (HomotopyCategory.quasiIso A (up ℤ)) (𝟙 _)

/-- The canonical comparison transports homology of every specified derived map. -/
theorem homologyMap_isIso_iff_homotopy {E E' : DerivedCategory A}
    (f : E ⟶ E') (i : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor B i).map
      ((RightDerived.Homotopy.functor F).map f)) ↔
    IsIso ((DerivedCategory.homologyFunctor B i).map ((functor F).map f)) := by
  exact NatIso.isIso_map_iff
    (isoWhiskerRight (homotopyIso F) (DerivedCategory.homologyFunctor B i)) f

end Models

section Single

set_option backward.isDefEq.respectTransparency false

variable [IsGrothendieckAbelian.{w} A]

/-- The specified derivation unit is invertible on the integer extension of an injective
resolution. In a Grothendieck source, compare the supplied total-derived model with the
canonical K-injective model; the bounded-below extension is K-injective (Stacks 05TH).
This uses actual model uniqueness, rather than inferring pointwise computation from a global
Kan-extension property alone. -/
theorem unit_app_injectiveResolution_isIso {X : A} (I : InjectiveResolution X) :
    IsIso ((unit F).app I.cochainComplex) := by
  let T := Functor.KInjectiveModel.derived.{w} F
  let α := Functor.KInjectiveModel.unit.{w} F
  let e := Functor.rightDerivedUnique (RF := T) (RF' := functor F)
    (α := α) (α'₂ := unit F) (W := HomologicalComplex.quasiIso A (up ℤ))
  letI : I.cochainComplex.IsKInjective :=
    CochainComplex.isKInjective_of_injective I.cochainComplex 0
  letI : IsIso (α.app I.cochainComplex) :=
    Functor.RightDerived.Homotopy.modelUnit_isIso F I.cochainComplex
  have h := NatTrans.congr_app
    (Functor.rightDerivedNatTrans_fac T (functor F) α (unit F)
      (HomologicalComplex.quasiIso A (up ℤ)) (𝟙 _)) I.cochainComplex
  have he : α.app I.cochainComplex ≫ e.hom.app (DerivedCategory.Q.obj I.cochainComplex) =
      (unit F).app I.cochainComplex := by
    simpa only [e, Functor.rightDerivedUnique, Functor.rightDerivedNatIso_hom,
      Iso.refl_hom, NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app,
      Category.id_comp] using h
  rw [← he]
  infer_instance

/-- Compute the total derived value of a single object using the *same* injective resolution
as the ordinary right derived functor. The inverse is only taken for the specified unit and
for the localized quasi-isomorphism `I.ι'`. -/
def injectiveResolutionValueIso {X : A} (I : InjectiveResolution X) :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (up ℤ)).obj I.cochainComplex) ≅
      (functor F).obj (DerivedCategory.Q.obj ((CochainComplex.singleFunctor A 0).obj X)) := by
  letI := unit_app_injectiveResolution_isIso F I
  exact asIso ((unit F).app I.cochainComplex) ≪≫
    (functor F).mapIso (asIso (DerivedCategory.Q.map I.ι')).symm

/-- The value comparison recovers the specified unit after the augmentation. -/
@[reassoc (attr := simp)]
theorem injectiveResolutionValueIso_hom_comp {X : A} (I : InjectiveResolution X) :
    (injectiveResolutionValueIso F I).hom ≫ (functor F).map (DerivedCategory.Q.map I.ι') =
      (unit F).app I.cochainComplex := by
  letI := unit_app_injectiveResolution_isIso F I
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
  exact (unit F).naturality g.hom'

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
    (homology F (Int.ofNat q)).obj ((CochainComplex.singleFunctor A 0).obj X) ≅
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
    (homology F (Int.ofNat q)).map ((CochainComplex.singleFunctor A 0).map f) ≫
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
    CochainComplex.singleFunctor A 0 ⋙ homology F (Int.ofNat q) ≅ F.rightDerived q :=
  NatIso.ofComponents (fun X => singleObjHomologyIso F (injectiveResolution X) q)
    (fun {X Y} f => singleObjHomologyIso_hom_naturality F
      (show InjectiveResolution.Hom (injectiveResolution X) (injectiveResolution Y) f from
        { hom := InjectiveResolution.desc f (injectiveResolution Y) (injectiveResolution X)
          ι_f_zero_comp_hom_f_zero := by
            simpa using InjectiveResolution.desc_commutes_zero f
              (injectiveResolution Y) (injectiveResolution X) }) q)

/-- The object comparison does not depend on which injective resolution computes it. -/
theorem singleObjHomologyIso_eq {X : A} (I I' : InjectiveResolution X) (q : ℕ) :
    singleObjHomologyIso F I q = singleObjHomologyIso F I' q := by
  apply Iso.ext
  have h := singleObjHomologyIso_hom_naturality F
    (show InjectiveResolution.Hom I I' (𝟙 X) from
      { hom := InjectiveResolution.desc (𝟙 X) I' I
        ι_f_zero_comp_hom_f_zero := by
          simpa using InjectiveResolution.desc_commutes_zero (𝟙 X) I' I }) q
  simpa using h.symm

/-- The bridge respects actual colimit injections for any diagram of objects. Neither
filteredness nor preservation of a colimit is needed for this square. -/
@[reassoc]
theorem singleHomologyIso_colimit_ι {J : Type*} [Category J] (D : J ⥤ A)
    [HasColimit D] (q : ℕ) (j : J) :
    (homology F (Int.ofNat q)).map
        ((CochainComplex.singleFunctor A 0).map (colimit.ι D j)) ≫
        (singleHomologyIso F q).hom.app (colimit D) =
      (singleHomologyIso F q).hom.app (D.obj j) ≫
        (F.rightDerived q).map (colimit.ι D j) :=
  (singleHomologyIso F q).hom.naturality (colimit.ι D j)

end Single

variable {J : Type*} [Category J] (K : J ⥤ CochainComplex A ℤ)
variable [HasColimit K] (p : ℤ)

/-- The actual stage map to the higher direct image of the termwise colimit. -/
def colimitStageMap (j : J) :
    (homology F p).obj (K.obj j) ⟶ (homology F p).obj (colimit K) :=
  (homology F p).map (colimit.ι K j)

/-- Compatibility follows from the colimit relations before applying the derived
functor, so no exactness or boundedness assumption is needed for this construction. -/
theorem colimitStageMap_naturality {i j : J} (φ : i ⟶ j) :
    (homology F p).map (K.map φ) ≫ colimitStageMap F K p j =
      colimitStageMap F K p i := by
  dsimp only [colimitStageMap]
  rw [← (homology F p).map_comp, colimit.w K φ]

/-- The higher direct images of the colimit injections form a cocone. -/
def colimitCocone : Cocone (K ⋙ homology F p) where
  pt := (homology F p).obj (colimit K)
  ι :=
    { app := colimitStageMap F K p
      naturality := fun i j φ =>
        (colimitStageMap_naturality F K p φ).trans
          (Category.comp_id (colimitStageMap F K p i)).symm }

variable [HasColimit (K ⋙ homology F p)]

/-- The canonical comparison, with direction from the colimit of higher direct
images to the higher direct image of the termwise colimit. Invertibility is a
separate mathematical assertion. -/
def colimitComparison :
    colimit (K ⋙ homology F p) ⟶ (homology F p).obj (colimit K) :=
  colimit.desc (K ⋙ homology F p) (colimitCocone F K p)

/-- The comparison is defined by the actual derived images of the injections. -/
@[reassoc]
theorem ι_colimitComparison (j : J) :
    colimit.ι (K ⋙ homology F p) j ≫ colimitComparison F K p =
      colimitStageMap F K p j :=
  colimit.ι_desc (colimitCocone F K p) j

/-- The stage formulas uniquely determine the comparison. -/
theorem colimitComparison_unique
    (φ : colimit (K ⋙ homology F p) ⟶ (homology F p).obj (colimit K))
    (hφ : ∀ j, colimit.ι (K ⋙ homology F p) j ≫ φ = colimitStageMap F K p j) :
    φ = colimitComparison F K p := by
  apply colimit.hom_ext
  intro j
  exact (hφ j).trans (ι_colimitComparison F K p j).symm

/-- The specified comparison is exactly the standard colimit preservation map. -/
theorem colimitComparison_eq_post :
    colimitComparison F K p = colimit.post K (homology F p) := by
  apply colimit.hom_ext
  intro j
  rw [ι_colimitComparison, colimit.ι_post]
  rfl

section SingleColimit

set_option backward.isDefEq.respectTransparency false

variable [IsGrothendieckAbelian.{w} A]

variable [HasInjectiveResolutions A]
variable {J : Type*} [Category J] (D : J ⥤ A) [HasColimit D] (q : ℕ)
variable [HasColimit (D ⋙ CochainComplex.singleFunctor A 0)]
variable [HasColimit ((D ⋙ CochainComplex.singleFunctor A 0) ⋙ homology F (Int.ofNat q))]

/-- The actual total-derived colimit comparison and the single-complex colimit comparison
recover the ordinary image of each injection under the ordinary/total bridge. This formula
requires no preservation hypothesis on either derived functor. -/
@[reassoc]
theorem ι_colimitComparison_singleHomologyIso (j : J) :
    colimit.ι ((D ⋙ CochainComplex.singleFunctor A 0) ⋙ homology F (Int.ofNat q)) j ≫
        colimitComparison F (D ⋙ CochainComplex.singleFunctor A 0) (Int.ofNat q) ≫
        (homology F (Int.ofNat q)).map (colimit.post D (CochainComplex.singleFunctor A 0)) ≫
        (singleHomologyIso F q).hom.app (colimit D) =
      (singleHomologyIso F q).hom.app (D.obj j) ≫
        (F.rightDerived q).map (colimit.ι D j) := by
  rw [ι_colimitComparison_assoc]
  dsimp only [colimitStageMap]
  rw [← (homology F (Int.ofNat q)).map_comp_assoc, colimit.ι_post]
  exact singleHomologyIso_colimit_ι F D q j

/-- The full comparison square follows from the injection formulas: transport of the
ordinary colimit comparison equals the total-derived comparison followed by the bridge. -/
theorem colimitComparison_singleHomologyIso [HasColimit (D ⋙ F.rightDerived q)] :
    colimMap ((Functor.associator D (CochainComplex.singleFunctor A 0)
        (homology F (Int.ofNat q))).hom ≫ whiskerLeft D (singleHomologyIso F q).hom) ≫
        colimit.post D (F.rightDerived q) =
      colimitComparison F (D ⋙ CochainComplex.singleFunctor A 0) (Int.ofNat q) ≫
        (homology F (Int.ofNat q)).map (colimit.post D (CochainComplex.singleFunctor A 0)) ≫
        (singleHomologyIso F q).hom.app (colimit D) := by
  apply colimit.hom_ext
  intro j
  rw [ι_colimMap_assoc]
  change (𝟙 _ ≫ (singleHomologyIso F q).hom.app (D.obj j)) ≫
    colimit.ι (D ⋙ F.rightDerived q) j ≫ colimit.post D (F.rightDerived q) = _
  rw [Category.id_comp, colimit.ι_post]
  exact (ι_colimitComparison_singleHomologyIso F D q j).symm

end SingleColimit

section ColimitComparisonProperties

variable {J : Type*} [Category J]

/-- Naturality in a diagram of complexes. In particular this is the square needed when
comparing a diagram with its functorial truncations; both horizontal maps are the existing
comparisons defined by the derived images of colimit injections. -/
@[reassoc]
theorem colimitComparison_naturality
    {K L : J ⥤ CochainComplex A ℤ} [HasColimit K] [HasColimit L]
    (τ : K ⟶ L) (p : ℤ)
    [HasColimit (K ⋙ homology F p)] [HasColimit (L ⋙ homology F p)] :
    colimMap (whiskerRight τ (homology F p)) ≫ colimitComparison F L p =
      colimitComparison F K p ≫ (homology F p).map (colimMap τ) := by
  apply colimit.hom_ext
  intro j
  rw [ι_colimMap_assoc, ι_colimitComparison, ι_colimitComparison_assoc]
  change (homology F p).map (τ.app j) ≫ (homology F p).map (colimit.ι L j) =
    (homology F p).map (colimit.ι K j) ≫ (homology F p).map (colimMap τ)
  rw [← (homology F p).map_comp, ← (homology F p).map_comp, ι_colimMap]

variable [IsGrothendieckAbelian.{w} A] [HasInjectiveResolutions A]
  (D : J ⥤ A) [HasColimit D] (q : ℕ)
  [HasColimit (D ⋙ CochainComplex.singleFunctor A 0)]
  [HasColimit ((D ⋙ CochainComplex.singleFunctor A 0) ⋙ homology F (Int.ofNat q))]
  [HasColimit (D ⋙ F.rightDerived q)]
  [PreservesColimit D (CochainComplex.singleFunctor A 0)]

set_option backward.isDefEq.respectTransparency false in
/-- The actual comparison on single complexes is invertible exactly when the ordinary
right-derived comparison is. The proof uses the existing square of injection formulas,
so it applies to the specified `colimitComparison`, rather than an arbitrary isomorphism. -/
theorem colimitComparison_single_isIso_iff :
    IsIso (colimitComparison F (D ⋙ CochainComplex.singleFunctor A 0) (Int.ofNat q)) ↔
      IsIso (colimit.post D (F.rightDerived q)) := by
  let α := (Functor.associator D (CochainComplex.singleFunctor A 0)
    (homology F (Int.ofNat q))).hom ≫ whiskerLeft D (singleHomologyIso F q).hom
  haveI : IsIso α := by dsimp [α]; infer_instance
  have h : colimMap α ≫ colimit.post D (F.rightDerived q) =
      colimitComparison F (D ⋙ CochainComplex.singleFunctor A 0) (Int.ofNat q) ≫
        (homology F (Int.ofNat q)).map (colimit.post D (CochainComplex.singleFunctor A 0)) ≫
        (singleHomologyIso F q).hom.app (colimit D) :=
    colimitComparison_singleHomologyIso F D q
  constructor
  · intro hc
    letI := hc
    haveI : IsIso (colimMap α ≫ colimit.post D (F.rightDerived q)) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_left (colimMap α) _
  · intro hc
    letI := hc
    haveI : IsIso
        (colimitComparison F (D ⋙ CochainComplex.singleFunctor A 0) (Int.ofNat q) ≫
          (homology F (Int.ofNat q)).map
            (colimit.post D (CochainComplex.singleFunctor A 0)) ≫
          (singleHomologyIso F q).hom.app (colimit D)) := by
      rw [← h]
      infer_instance
    exact IsIso.of_isIso_comp_right
      (colimitComparison F (D ⋙ CochainComplex.singleFunctor A 0) (Int.ofNat q))
      ((homology F (Int.ofNat q)).map
        (colimit.post D (CochainComplex.singleFunctor A 0)) ≫
        (singleHomologyIso F q).hom.app (colimit D))

/-- Preservation by the ordinary right-derived functor supplies the single-degree base
case. In particular the resulting invertibility concerns the map determined by
`colimitStageMap`, with its original direction and injection formula. -/
theorem colimitComparison_single_isIso [PreservesColimit D (F.rightDerived q)] :
    IsIso (colimitComparison F (D ⋙ CochainComplex.singleFunctor A 0) (Int.ofNat q)) :=
  (colimitComparison_single_isIso_iff F D q).mpr inferInstance


end ColimitComparisonProperties

end RightDerived.Cochain


end

end CategoryTheory.Functor
