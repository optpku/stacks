module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.FormComparison
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.ExteriorPower.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.LocalCohomology.FundamentalClass
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Sequence
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.DegreeZero
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Properties
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree.Dualizable

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  Opposite RingedSpace RingedSpace.Hom Scheme.Hom SheafOfModules.RingedSite
open SheafOfModules.RingedSite.ExteriorAlgebra
  SheafOfModules.RingedSite.ExteriorPower
  Scheme.Hom.LocalCohomology
  Scheme.Hom.LocalCohomology.EquationPresentation
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.DeRham.Gysin

variable {Z X S : Scheme.{u}}

/-- Exterior-power relative differential forms on a scheme are quasicoherent. -/
theorem relativeFormIsQuasicoherent (f : X ⟶ S) (p : ℕ) :
    (sheaf X.𝒪 Ω[f.toShHom] p).IsQuasicoherent := sorry

/-- A relative differential-form sheaf, regarded as a quasicoherent scheme module. -/
abbrev relativeFormQCoh (f : X ⟶ S) (p : ℕ) : Scheme.QCoh X :=
  ⟨sheaf X.𝒪 Ω[f.toShHom] p, relativeFormIsQuasicoherent f p⟩

/-- Relative forms restricted to an open equation chart are canonically identified with the
relative forms of the restricted base morphism. -/
noncomputable def restrictedFormComparison {i : Z ⟶ X} [IsClosedImmersion i] {c : ℕ}
    (P : EquationPresentation i c) (f : X ⟶ S) (p : ℕ) :
    (Scheme.Modules.pullback P.carrier.ι).obj
        (sheaf X.𝒪 Ω[f.toShHom] p) ⟶
      sheaf P.carrier.toScheme.𝒪 Ω[(P.carrier.ι ≫ f).toShHom] p :=
  (Scheme.Modules.fromRingedSpace P.carrier.toScheme).map
    (Scheme.RelativeDifferentials.formComparison
      (CommSq.mk (Category.comp_id _).symm :
        CommSq P.carrier.ι (P.carrier.ι ≫ f) f (𝟙 S)) p)

/-- Transport a pulled-back section to its ambient open by native restriction maps. -/
noncomputable def openFormAmbientSection (F : X.Modules) (U : X.Opens)
    (W : U.toScheme.Opensᵒᵖ)
    (x : ((Scheme.Modules.pullback U.ι).obj F).val.obj W) :
    F.val.obj (op (U.ι ''ᵁ W.unop)) :=
  (F.restrictAppIso U.ι W.unop).hom
    (((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app F).app W.unop x)

/-- Transport an ambient section to the pullback by native restriction maps. -/
noncomputable def openFormPulledBackSection (F : X.Modules) (U : X.Opens)
    (W : U.toScheme.Opensᵒᵖ) (x : F.val.obj (op (U.ι ''ᵁ W.unop))) :
    ((Scheme.Modules.pullback U.ι).obj F).val.obj W :=
  ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app F).app W.unop
    ((F.restrictAppIso U.ι W.unop).inv x)

set_option backward.isDefEq.respectTransparency false in
/-- Differentiate a section on an open subscheme in the ambient scheme and restrict it back. -/
noncomputable def openDifferentialInverseSection (f : X ⟶ S) (U : X.Opens)
    (W : U.toScheme.Opensᵒᵖ) (a : U.toScheme.presheaf.obj W) :
    ((Scheme.Modules.pullback U.ι).obj Ω[f.toShHom]).val.obj W :=
  openFormPulledBackSection Ω[f.toShHom] U W ((d[f.toShHom]).d a)

/-- The restricted ambient differential is a derivation over the same base. -/
theorem openDifferentialInverseSection_laws (f : X ⟶ S) (U : X.Opens) :
    (∀ (W : U.toScheme.Opensᵒᵖ) (a b : U.toScheme.presheaf.obj W),
      openDifferentialInverseSection f U W (a + b) =
        openDifferentialInverseSection f U W a + openDifferentialInverseSection f U W b) ∧
    (∀ (W : U.toScheme.Opensᵒᵖ) (a b : U.toScheme.presheaf.obj W),
      openDifferentialInverseSection f U W (a * b) =
        a • openDifferentialInverseSection f U W b +
          b • openDifferentialInverseSection f U W a) ∧
    (∀ (W V : U.toScheme.Opensᵒᵖ) (r : W ⟶ V) (a : U.toScheme.presheaf.obj W),
      openDifferentialInverseSection f U V (U.toScheme.presheaf.map r a) =
        ((Scheme.Modules.pullback U.ι).obj Ω[f.toShHom]).val.map r
          (openDifferentialInverseSection f U W a)) ∧
    (∀ (W : U.toScheme.Opensᵒᵖ)
      (a : ((TopCat.Sheaf.pullback CommRingCat.{u} (U.ι ≫ f).toShHom.hom.base).obj
        S.sheaf).obj.obj W),
      openDifferentialInverseSection f U W
        ((RingedSpace.Hom.inverseImageStructureSheafHomComm
          (U.ι ≫ f).toShHom).hom.app W a) = 0) := sorry

/-- Relative differentials on an open subscheme map back by descent of the restricted
ambient universal derivation. This fixes the underlying section map before its laws. -/
noncomputable def openDifferentialInverse (f : X ⟶ S) (U : X.Opens) :
    Ω[(U.ι ≫ f).toShHom] ⟶ (Scheme.Modules.pullback U.ι).obj Ω[f.toShHom] :=
  RingedSpace.Hom.differentialDesc (U.ι ≫ f).toShHom
    { d := fun {W} ↦ AddMonoidHom.mk' (openDifferentialInverseSection f U W)
        ((openDifferentialInverseSection_laws f U).1 W)
      d_mul := fun {W} ↦ (openDifferentialInverseSection_laws f U).2.1 W
      d_map := fun {W V} r ↦ (openDifferentialInverseSection_laws f U).2.2.1 W V r
      d_app := fun {W} ↦ (openDifferentialInverseSection_laws f U).2.2.2 W }

set_option backward.isDefEq.respectTransparency false in
/-- Multiply restricted one-forms on the ambient open. The one-form inverse descends
the restricted ambient differential; both section transports are native open-restriction maps. -/
noncomputable def openFormInverseProduct (f : X ⟶ S) (U : X.Opens) (p : ℕ)
    (W : U.toScheme.Opensᵒᵖ)
    (v : Fin p → Ω[(U.ι ≫ f).toShHom].val.obj W) :
    ((Scheme.Modules.pullback U.ι).obj (sheaf X.𝒪 Ω[f.toShHom] p)).val.obj W :=
  openFormPulledBackSection (sheaf X.𝒪 Ω[f.toShHom] p) U W
    ((moduleSheafificationUnitToVal X.𝒪
      (presheaf X.𝒪 Ω[f.toShHom] p)).app (op (U.ι ''ᵁ W.unop))
        (ModuleCat.exteriorPower.mk
          (R := X.𝒪.obj.obj (op (U.ι ''ᵁ W.unop)))
          (M := Ω[f.toShHom].val.obj (op (U.ι ''ᵁ W.unop)))
          (fun j ↦ openFormAmbientSection Ω[f.toShHom] U W
              ((openDifferentialInverse f U).val.app W (v j)))))

/-- Ambient exterior multiplication of restricted one-forms is multilinear and alternating. -/
theorem openFormInverseProduct_laws (f : X ⟶ S) (U : X.Opens) (p : ℕ)
    (W : U.toScheme.Opensᵒᵖ) :
    (∀ [DecidableEq (Fin p)] (v : Fin p → Ω[(U.ι ≫ f).toShHom].val.obj W)
      (j : Fin p) (x y : Ω[(U.ι ≫ f).toShHom].val.obj W),
      openFormInverseProduct f U p W (Function.update v j (x + y)) =
        openFormInverseProduct f U p W (Function.update v j x) +
          openFormInverseProduct f U p W (Function.update v j y)) ∧
    (∀ [DecidableEq (Fin p)] (v : Fin p → Ω[(U.ι ≫ f).toShHom].val.obj W)
      (j : Fin p) (r : U.toScheme.𝒪.obj.obj W)
      (x : Ω[(U.ι ≫ f).toShHom].val.obj W),
      openFormInverseProduct f U p W (Function.update v j (r • x)) =
        r • openFormInverseProduct f U p W (Function.update v j x)) ∧
    (∀ (v : Fin p → Ω[(U.ι ≫ f).toShHom].val.obj W) (j k : Fin p),
      v j = v k → j ≠ k → openFormInverseProduct f U p W v = 0) := sorry

/-- Descent of ambient exterior multiplication on one open of the open subscheme. -/
noncomputable def openFormInverseApp (f : X ⟶ S) (U : X.Opens) (p : ℕ)
    (W : U.toScheme.Opensᵒᵖ) :
    (presheaf U.toScheme.𝒪 Ω[(U.ι ≫ f).toShHom] p).obj W ⟶
      ((Scheme.Modules.pullback U.ι).obj (sheaf X.𝒪 Ω[f.toShHom] p)).val.obj W :=
  ModuleCat.exteriorPower.desc (R := U.toScheme.𝒪.obj.obj W)
    { toFun := openFormInverseProduct f U p W
      map_update_add' := (openFormInverseProduct_laws f U p W).1
      map_update_smul' := (openFormInverseProduct_laws f U p W).2.1
      map_eq_zero_of_eq' := (openFormInverseProduct_laws f U p W).2.2 }

/-- The ambient exterior multiplication maps commute with restriction of opens. -/
theorem openFormInverseApp_naturality (f : X ⟶ S) (U : X.Opens) (p : ℕ)
    {W V : U.toScheme.Opensᵒᵖ} (r : W ⟶ V) :
    (presheaf U.toScheme.𝒪 Ω[(U.ι ≫ f).toShHom] p).map r ≫
        (ModuleCat.restrictScalars (U.toScheme.𝒪.obj.map r).hom).map
          (openFormInverseApp f U p V) =
      openFormInverseApp f U p W ≫
        ((Scheme.Modules.pullback U.ι).obj (sheaf X.𝒪 Ω[f.toShHom] p)).val.map r := sorry

/-- The open-form inverse is sheafification descent of a specified sectionwise map.
No invertibility assertion is used to select its underlying function. -/
noncomputable def openFormInverse (f : X ⟶ S) (U : X.Opens) (p : ℕ) :
    sheaf U.toScheme.𝒪 Ω[(U.ι ≫ f).toShHom] p ⟶
      (Scheme.Modules.pullback U.ι).obj (sheaf X.𝒪 Ω[f.toShHom] p) :=
  (moduleSheafificationHomEquiv U.toScheme.𝒪
    (presheaf U.toScheme.𝒪 Ω[(U.ι ≫ f).toShHom] p)
    ((Scheme.Modules.pullback U.ι).obj (sheaf X.𝒪 Ω[f.toShHom] p))).symm
    { app W := openFormInverseApp f U p W
      naturality r := openFormInverseApp_naturality f U p r }

/-- The inverse retains its specified sectionwise exterior-power descent map. -/
theorem openFormInverse_desc (f : X ⟶ S) (U : X.Opens) (p : ℕ) :
    moduleSheafificationHomEquiv U.toScheme.𝒪
        (presheaf U.toScheme.𝒪 Ω[(U.ι ≫ f).toShHom] p)
        ((Scheme.Modules.pullback U.ι).obj (sheaf X.𝒪 Ω[f.toShHom] p))
        (openFormInverse f U p) =
      { app W := openFormInverseApp f U p W
        naturality r := openFormInverseApp_naturality f U p r } :=
  Equiv.apply_symm_apply _ _

/-- The specified ambient exterior multiplication inverts the equation-chart comparison. -/
theorem restrictedFormComparison_inverse_laws {i : Z ⟶ X} [IsClosedImmersion i] {c : ℕ}
    (P : EquationPresentation i c) (f : X ⟶ S) (p : ℕ) :
    (restrictedFormComparison P f p ≫ openFormInverse f P.carrier p = 𝟙 _) ∧
      (openFormInverse f P.carrier p ≫ restrictedFormComparison P f p = 𝟙 _) := sorry

/-- The relative-form comparison for an open equation chart is invertible. -/
theorem restrictedFormComparisonIsIso {i : Z ⟶ X} [IsClosedImmersion i] {c : ℕ}
    (P : EquationPresentation i c) (f : X ⟶ S) (p : ℕ) :
    IsIso (restrictedFormComparison P f p) :=
  (show (Scheme.Modules.pullback P.carrier.ι).obj (sheaf X.𝒪 Ω[f.toShHom] p) ≅
      sheaf P.carrier.toScheme.𝒪 Ω[(P.carrier.ι ≫ f).toShHom] p from
    { hom := restrictedFormComparison P f p
      inv := openFormInverse f P.carrier p
      hom_inv_id := (restrictedFormComparison_inverse_laws P f p).1
      inv_hom_id := (restrictedFormComparison_inverse_laws P f p).2 }).isIso_hom

/-- The canonical isomorphism from restricted ambient forms to forms of the restricted base
morphism, with the inverse given by ambient exterior multiplication. -/
noncomputable def restrictedFormIso {i : Z ⟶ X} [IsClosedImmersion i] {c : ℕ}
    (P : EquationPresentation i c) (f : X ⟶ S) (p : ℕ) :
    P.coefficients (relativeFormQCoh f p) ≅
      sheaf P.carrier.toScheme.𝒪 Ω[(P.carrier.ι ≫ f).toShHom] p :=
  (Scheme.Modules.restrictFunctorIsoPullback P.carrier.ι).app _ ≪≫
    { hom := restrictedFormComparison P f p
      inv := openFormInverse f P.carrier p
      hom_inv_id := (restrictedFormComparison_inverse_laws P f p).1
      inv_hom_id := (restrictedFormComparison_inverse_laws P f p).2 }

/-- The restricted-form isomorphism uses the specified ambient exterior inverse. -/
theorem restrictedFormIso_inv {i : Z ⟶ X} [IsClosedImmersion i] {c : ℕ}
    (P : EquationPresentation i c) (f : X ⟶ S) (p : ℕ) :
    (restrictedFormIso P f p).inv = openFormInverse f P.carrier p ≫
      ((Scheme.Modules.restrictFunctorIsoPullback P.carrier.ι).app _).inv := rfl

/-- The degreewise map from exterior powers after pullback to the pullback of exterior powers,
obtained from the canonical inverse comparison for the total exterior algebra. -/
noncomputable def pullbackFormComparisonInv (i : Z ⟶ X) (f : X ⟶ S) (p : ℕ) :
    sheaf Z.𝒪 ((RingedSpace.Hom.pullback i.toShHom).obj Ω[f.toShHom]) p ⟶
      (Scheme.Modules.pullback i).obj (sheaf X.𝒪 Ω[f.toShHom] p) :=
  (Scheme.Modules.fromRingedSpace Z).map
    (powerι Z.𝒪
        ((RingedSpace.Hom.pullback i.toShHom).obj Ω[f.toShHom]) p ≫
      ExteriorAlg.Pullback.comparisonInv i.toShHom Ω[f.toShHom] ≫
      (RingedSpace.Hom.pullback i.toShHom).map
        ((decompositionAppIso
          X.𝒪 Ω[f.toShHom]).hom ≫
          Limits.Sigma.π
            (gradedObject X.𝒪 Ω[f.toShHom]) p))

/-- Wedge a pulled-back ambient `p`-form on the right with the image of a top conormal form. -/
noncomputable def determinantWedgeForm (i : Z ⟶ X) (f : X ⟶ S) (c p : ℕ) :
    sheaf Z.𝒪 (Scheme.Hom.conormalSheaf i) c ⊗
        sheaf Z.𝒪 ((RingedSpace.Hom.pullback i.toShHom).obj Ω[f.toShHom]) p ⟶
      (Scheme.Modules.pullback i).obj (sheaf X.𝒪 Ω[f.toShHom] (p + c)) :=
  (β_ (sheaf Z.𝒪 (Scheme.Hom.conormalSheaf i) c)
      (sheaf Z.𝒪 ((RingedSpace.Hom.pullback i.toShHom).obj Ω[f.toShHom]) p)).hom ≫
    (𝟙 _ ⊗ₘ ExteriorPower.map Z.𝒪 (Conormal.Differentials.map i f) c) ≫
    mul Z.𝒪
      ((RingedSpace.Hom.pullback i.toShHom).obj Ω[f.toShHom]) p c ≫
    pullbackFormComparisonInv i f (p + c)

/-- Wedge multiplication by a top conormal form kills the relations defining the next
exterior power of `Ω_{Z/S}`. -/
theorem determinantWedgeForm_relation (i : Z ⟶ X) [IsClosedImmersion i]
    (f : X ⟶ S) (c p : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank c (Scheme.Hom.conormalSheaf i)] :
    (sequence Z.𝒪 (Conormal.Differentials.complex i f) p).f ≫
      MonoidalClosed.curry (determinantWedgeForm i f c (p + 1)) = 0 := sorry

/-- The exterior-power conormal sequence has an epimorphic final arrow. -/
theorem conormalExteriorSequenceEpi (i : Z ⟶ X) [IsClosedImmersion i]
    (f : X ⟶ S) (p : ℕ) :
    Epi (sequence Z.𝒪 (Conormal.Differentials.complex i f) p).g := sorry

/-- The exterior-power conormal sequence is exact. -/
theorem conormalExteriorSequenceExact (i : Z ⟶ X) [IsClosedImmersion i]
    (f : X ⟶ S) (p : ℕ) :
    (sequence Z.𝒪 (Conormal.Differentials.complex i f) p).Exact := sorry

/-- The canonical map from relative forms on `Z` to the internal Hom from the conormal
determinant into pulled-back ambient relative forms. -/
noncomputable def formToInternalHom (i : Z ⟶ X) [IsClosedImmersion i]
    (f : X ⟶ S) (c : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank c (Scheme.Hom.conormalSheaf i)] :
    (p : ℕ) → sheaf Z.𝒪 Ω[(i ≫ f).toShHom] p ⟶
      (ihom (sheaf Z.𝒪 (Scheme.Hom.conormalSheaf i) c)).obj
        ((Scheme.Modules.pullback i).obj (sheaf X.𝒪 Ω[f.toShHom] (p + c)))
  | 0 =>
      degreeZero Z.𝒪 Ω[(i ≫ f).toShHom] ≫
        one Z.𝒪
          ((RingedSpace.Hom.pullback i.toShHom).obj Ω[f.toShHom]) ≫
        MonoidalClosed.curry (determinantWedgeForm i f c 0)
  | p + 1 =>
      @ShortComplex.Exact.desc _ _ _
          (sequence Z.𝒪 (Conormal.Differentials.complex i f) p) _
          (conormalExteriorSequenceExact i f p) _
          (MonoidalClosed.curry (determinantWedgeForm i f c (p + 1)))
          (determinantWedgeForm_relation i f c p)
          (conormalExteriorSequenceEpi i f p)

/-- The tensor/internal-Hom comparison for the conormal determinant is invertible. -/
theorem determinantTensorComparisonIsIso (i : Z ⟶ X) (c : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank c (Scheme.Hom.conormalSheaf i)]
    (M : Z.Modules) :
    IsIso (MonoidalClosed.Dual.tensorComparison
      (sheaf Z.𝒪 (Scheme.Hom.conormalSheaf i) c) M) := sorry

/-- The canonical conormal-duality map from relative forms on `Z` to the source object of the
fundamental-class transformation. -/
noncomputable def formToFundamentalSource (i : Z ⟶ X) [IsClosedImmersion i]
    (f : X ⟶ S) (c p : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank c (Scheme.Hom.conormalSheaf i)] :
    sheaf Z.𝒪 Ω[(i ≫ f).toShHom] p ⟶
      (ihom (sheaf Z.𝒪 (Scheme.Hom.conormalSheaf i) c)).obj
        (SheafOfModules.unit Z.ringCatSheaf) ⊗
        (Scheme.Modules.pullback i).obj (sheaf X.𝒪 Ω[f.toShHom] (p + c)) :=
  formToInternalHom i f c p ≫
    @CategoryTheory.inv _ _ _ _
      (MonoidalClosed.Dual.tensorComparison
        (sheaf Z.𝒪 (Scheme.Hom.conormalSheaf i) c)
        ((Scheme.Modules.pullback i).obj (sheaf X.𝒪 Ω[f.toShHom] (p + c))))
      (determinantTensorComparisonIsIso i c
        ((Scheme.Modules.pullback i).obj (sheaf X.𝒪 Ω[f.toShHom] (p + c)))) ≫
    MonoidalCategoryStruct.whiskerLeft
      ((Scheme.Modules.pullback i).obj (sheaf X.𝒪 Ω[f.toShHom] (p + c)))
      ((ihom (sheaf Z.𝒪 (Scheme.Hom.conormalSheaf i) c)).map
        ((RingedSpace.unitIsoTensorUnit Z.toRingedSpace).symm.hom)) ≫
    (β_ ((Scheme.Modules.pullback i).obj (sheaf X.𝒪 Ω[f.toShHom] (p + c)))
      ((ihom (sheaf Z.𝒪 (Scheme.Hom.conormalSheaf i) c)).obj
        (SheafOfModules.unit Z.ringCatSheaf))).hom

/-- Pushforward of the conormal-duality map into the source of the fundamental-class
transformation. -/
noncomputable def toFundamentalSource (i : Z ⟶ X) [IsClosedImmersion i]
    (f : X ⟶ S) (c p : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank c (Scheme.Hom.conormalSheaf i)] :
    (Scheme.Modules.toRingedSpace X).obj
        ((Scheme.Modules.pushforward i).obj (sheaf Z.𝒪 Ω[(i ≫ f).toShHom] p)) ⟶
      (sourceFunctor i c).obj
        (relativeFormQCoh f (p + c)) :=
  (Scheme.Modules.toRingedSpace X).map
    ((Scheme.Modules.pushforward i).map (formToFundamentalSource i f c p))

/-- The degreewise canonical comparison from the pullback of ambient forms to the exterior
powers of the pulled-back relative differential module. -/
noncomputable def pullbackFormComparison (i : Z ⟶ X) (f : X ⟶ S) (p : ℕ) :
    (Scheme.Modules.pullback i).obj (sheaf X.𝒪 Ω[f.toShHom] p) ⟶
      sheaf Z.𝒪 ((RingedSpace.Hom.pullback i.toShHom).obj Ω[f.toShHom]) p :=
  (Scheme.Modules.pullback i).map
      (Limits.Sigma.ι (gradedObject X.𝒪 Ω[f.toShHom]) p) ≫
    (Scheme.Modules.pullback i).map
      ((decompositionAppIso X.𝒪 Ω[f.toShHom]).inv) ≫
    ExteriorAlg.Pullback.comparison i.toShHom Ω[f.toShHom] ≫
    (decompositionAppIso Z.𝒪
      ((RingedSpace.Hom.pullback i.toShHom).obj Ω[f.toShHom])).hom ≫
    Limits.Sigma.π
      (gradedObject Z.𝒪
        ((RingedSpace.Hom.pullback i.toShHom).obj Ω[f.toShHom])) p

/-- The canonical map from pulled-back ambient forms to relative forms on the closed
subscheme. -/
noncomputable def pullbackFormToClosedForm (i : Z ⟶ X) (f : X ⟶ S) :
    (p : ℕ) → (Scheme.Modules.pullback i).obj (sheaf X.𝒪 Ω[f.toShHom] p) ⟶
      sheaf Z.𝒪 Ω[(i ≫ f).toShHom] p
  | 0 =>
      pullbackFormComparison i f 0 ≫
        degreeZero Z.𝒪 ((RingedSpace.Hom.pullback i.toShHom).obj Ω[f.toShHom]) ≫
        (degreeZeroIso Z.𝒪 Ω[(i ≫ f).toShHom]).inv
  | p + 1 =>
      pullbackFormComparison i f (p + 1) ≫
        (sequence Z.𝒪 (Conormal.Differentials.complex i f) p).g

/-- The presented-form comparison with the exterior-power model is invertible. -/
theorem formToExteriorIsIso (f : X ⟶ S) (p : ℕ) :
    IsIso (formToExterior f p) :=
  (Scheme.RelativeDifferentials.formExteriorIso f p).isIso_hom

/-- The canonical degree-`p` Gysin morphism for a finitely presented closed immersion whose
conormal sheaf is locally free of rank `c`. -/
noncomputable def mapOfClosedImmersion (i : Z ⟶ X) [IsClosedImmersion i]
    [Scheme.Hom.FinitePresentation i] (f : X ⟶ S) (c p : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank c (Scheme.Hom.conormalSheaf i)] :
    (Scheme.Modules.toRingedSpace X).obj
        ((Scheme.Modules.pushforward i).obj (sheaf Z.𝒪 Ω[(i ≫ f).toShHom] p)) ⟶
      (functor i c).obj (relativeFormQCoh f (p + c)) :=
  toFundamentalSource i f c p ≫
    (fundamentalClass i c).app
      (relativeFormQCoh f (p + c))

/-- The equation-map relative forms are canonically identified with the exterior-power sheaves
used by the global construction. -/
noncomputable def equationRelativeFormIso {i : Z ⟶ X} [IsClosedImmersion i] {c : ℕ}
    (P : EquationPresentation i c)
    (f : X ⟶ S) (p : ℕ) :
    relativeForm (P.carrier.ι ≫ f) p ≅
      sheaf P.carrier.toScheme.𝒪 Ω[(P.carrier.ι ≫ f).toShHom] p :=
  eqToIso (Scheme.Modules.fromRingedSpace_obj
      (RingedSpace.DeRham.form (P.carrier.ι ≫ f).toLRSHom.toShHom p)) ≪≫
    Scheme.RelativeDifferentials.formExteriorIso (P.carrier.ι ≫ f) p

/-- The source comparison on an equation chart restricts pulled-back ambient forms, identifies
the restricted forms with those for `P.carrier.ι ≫ f`, and passes to the equation presentation
of `Ω^p`. -/
noncomputable def equationGysinSourceComparison (i : Z ⟶ X) [IsClosedImmersion i]
    (f : X ⟶ S) (c p : ℕ) (P : EquationPresentation i c) :
    ((Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pullback i).obj (sheaf X.𝒪 Ω[f.toShHom] p))).val.presheaf.obj
          (op P.carrier) ⟶
      (source (P.carrier.ι ≫ f) P.generators p).val.presheaf.obj (op ⊤) :=
  let M := (Scheme.Modules.pullback i).obj (sheaf X.𝒪 Ω[f.toShHom] p)
  let N := (Scheme.Modules.pushforward i).obj M
  AddCommGrpCat.ofHom
      (N.val.map
        (eqToHom (P.carrier.ι.image_top_eq_opensRange.trans
          (Scheme.Opens.opensRange_ι P.carrier))).op).hom.toAddMonoidHom ≫
    AddCommGrpCat.ofHom
      (Scheme.Modules.restrictAppIso P.carrier.ι N ⊤).inv.hom ≫
    AddCommGrpCat.ofHom
      (((Scheme.Modules.restrictFunctorIsoPullback P.carrier.ι).hom.app N).val.app
        (op ⊤)).hom.toAddMonoidHom ≫
    AddCommGrpCat.ofHom
      ((((BaseChange.map (restrictionSquare P)).app M ≫
        (Scheme.Modules.pushforward P.restrictedImmersion).map
          (coefficientBaseChange P (relativeFormQCoh f p))).val.app
            (op ⊤)).hom.toAddMonoidHom) ≫
    coefficientComparison P (relativeFormQCoh f p) ≫
    (forget₂ _ _).map
      (((ModuleCech.LocalCohomology.zeroLocusPullback P.generators).map
        ((restrictedFormIso P f p).hom ≫
          (equationRelativeFormIso P f p).inv)).val.app (op ⊤)) ≫
    (forget₂ _ _).map
      ((projection (P.carrier.ι ≫ f) P.generators p).val.app (op ⊤))

/-- The target comparison from the local equation Gysin target to the component of global
cohomology with support on the equation chart. -/
noncomputable def equationGysinTargetComparison (i : Z ⟶ X) [IsClosedImmersion i]
    (f : X ⟶ S) (c p : ℕ) [Scheme.Hom.FinitePresentation i]
    [SheafOfModules.IsFiniteLocallyFreeOfRank c (Scheme.Hom.conormalSheaf i)]
    (P : EquationPresentation i c) :
    ((ModuleCech.LocalCohomology.cohomologyFunctor P.generators).obj
        (relativeForm (P.carrier.ι ≫ f) p)).val.presheaf.obj (op ⊤) ⟶
      ((functor i c).obj (relativeFormQCoh f p)).val.presheaf.obj (op P.carrier) :=
  (forget₂ _ _).map
      (((ModuleCech.LocalCohomology.cohomologyFunctor P.generators).map
        ((equationRelativeFormIso P f p).hom ≫
          (restrictedFormIso P f p).inv)).val.app (op ⊤)) ≫
    targetComparison P (relativeFormQCoh f p)

/-- On an affine equation presentation, the canonical closed-immersion Gysin morphism agrees,
after the canonical source and target comparisons, with the Gysin morphism determined by the
ordered equations. -/
theorem mapOfClosedImmersion_ofPresentation (i : Z ⟶ X) [IsClosedImmersion i]
    [Scheme.Hom.FinitePresentation i] (f : X ⟶ S) (c p : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank c (Scheme.Hom.conormalSheaf i)]
    (P : EquationPresentation i c) :
    (forget₂ _ _).map
          (((Scheme.Modules.pushforward i).map
            (pullbackFormToClosedForm i f p)).val.app (op P.carrier)) ≫
        (forget₂ _ _).map
          ((mapOfClosedImmersion i f c p).val.app (op P.carrier)) =
      equationGysinSourceComparison i f c p P ≫
        (forget₂ _ _).map
          ((map (P.carrier.ι ≫ f) P.generators p).val.app (op ⊤)) ≫
        equationGysinTargetComparison i f c (p + c) P := sorry

end Scheme.DeRham.Gysin
end AlgebraicGeometry

end
