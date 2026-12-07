module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Sections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Differentials
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.OpenImmersion

/-!
# The conormal sequence of an immersion of algebraic spaces

For an immersion `i : Z ⟶ X` of algebraic spaces over `B`, the canonical
conormal map induced by `d_{X/B}` and the canonical comparison on relative
differentials form a right-exact sequence

  `C_{Z/X} ⟶ i^* Ω_{X/B} ⟶ Ω_{Z/B} ⟶ 0`.

`C_{Z/X}` is the coborder pullback of `I / I²` along `IsImmersion.liftCoborder i`.
The first arrow is induced on that closed immersion by `d_{U/B}`, then
transported to `i^* Ω_{X/B}` along the explicit étale-restriction inverse of
the open-immersion differentials comparison, `pullbackCompIso`, and `eqToIso` of
`liftCoborder_comp`. The second arrow is `Hom.Differentials.comparison` of the
identity square on `B`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open Sheaf.InternalModule
open PresheafOfModules.DifferentialsConstruction

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Conormal.Differentials

open scoped TensorProduct in
open CategoryTheory.MonoidalCategory SheafOfModules.RingedSite in
set_option backward.isDefEq.respectTransparency false in
/-- The left unitor computes scalar multiplication on normalized pure tensor sections. -/
theorem normalizedTensorSection_leftUnitor {S : Scheme.{u}} {X : AlgebraicSpace S}
    (M : RingedSite.ModuleCat.{u} (commRingedSite X))
    (U : (smallEtaleSite X)ᵒᵖ) (r : (commStructureSheaf X).obj.obj U) (x : M.val.obj U) :
    (λ_ M).hom.val.app U
      (tensorSection (commStructureSheaf X) U
        ((unitIsoTensorUnit (J := smallEtaleTopology X)
          (𝒪 := commStructureSheaf X)).hom.val.app U r) x) = r • x := by
  let O := commStructureSheaf X
  let R := (sheafCompose (smallEtaleTopology X) (forget₂ CommRingCat.{u} RingCat.{u})).obj O
  letI : MonoidalCategory (PresheafOfModules.{u} R.obj) :=
    SheafOfModules.RingedSite.Tensor.Presheaf.monoidalCategory O
  let V := SheafOfModules.forget.{u} R
  let T := PresheafOfModules.sheafification.{u} (𝟙 R.obj)
  let e : V ≅ V ⋙ PresheafOfModules.restrictScalars.{u} (𝟙 R.obj) :=
    V.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft V (PresheafOfModules.Restriction.idIso R.obj)
  let a := (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)).ofNatIsoRight e.symm
  letI : T.Monoidal := SheafOfModules.RingedSite.Tensor.sheafificationMonoidal O
  letI : V.LaxMonoidal := a.rightAdjointLaxMonoidal
  have hc : a.counit.app (SheafOfModules.unit R) =
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 R.obj)).counit.app
          (SheafOfModules.unit R) := by
    change T.map (e.hom.app
      (SheafOfModules.unit R)) ≫ _ = _
    have hi : e.hom.app (SheafOfModules.unit R) = 𝟙 _ := by
      ext W
      rfl
    rw [hi, T.map_id, Category.id_comp]
  have hε : Functor.LaxMonoidal.ε V ≫
      (unitIsoTensorUnit (J := smallEtaleTopology X) (𝒪 := O)).inv.val = 𝟙 _ := by
    change (a.unit.app _ ≫ V.map (Functor.OplaxMonoidal.η T)) ≫
      V.map (Functor.LaxMonoidal.ε T ≫
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 R.obj)).counit.app
            (SheafOfModules.unit R)) = _
    rw [← hc, V.map_comp]
    simp only [Category.assoc]
    rw [← V.map_comp_assoc, Functor.Monoidal.η_ε, V.map_id, Category.id_comp]
    exact a.right_triangle_components (SheafOfModules.unit R)
  have he : (Functor.LaxMonoidal.ε V).app U r =
      (unitIsoTensorUnit (J := smallEtaleTopology X) (𝒪 := O)).hom.val.app U r := by
    have h := congrArg (fun k ↦ k.app U r) hε
    have h' := congrArg
      ((unitIsoTensorUnit (J := smallEtaleTopology X) (𝒪 := O)).hom.val.app U) h
    let q := (Functor.LaxMonoidal.ε V).app U r
    have hh := congrArg (fun k ↦ k.val.app U q)
      (unitIsoTensorUnit (J := smallEtaleTopology X) (𝒪 := O)).inv_hom_id
    exact hh.symm.trans h'
  have h := congrArg (fun k ↦ k.app U (r ⊗ₜ[O.obj.obj U] x))
    (Functor.LaxMonoidal.left_unitality V M)
  rw (config := { transparency := .all }) [← he]
  exact h.symm

open CategoryTheory.MonoidalCategory SheafOfModules.RingedSite in
set_option backward.isDefEq.respectTransparency false in
/-- The quotient projection kills the product of an ideal section with a module section. -/
theorem quotientProjection_ideal_smul {S : Scheme.{u}} {X : AlgebraicSpace S} (I : IdealSubobject X)
    (F : X.Modules) (U : (smallEtaleSite X)ᵒᵖ)
    (s : I.toModule.val.obj U) (x : F.val.obj U) :
    (Modules.quotientByIdeal.π I F).val.app U ((I.arrow.val.app U s) • x) = 0 := by
  let J := Modules.toCommSubobject I
  let M := Modules.toComm F
  let s' := (Subobject.underlyingIso (Modules.toCommArrow I)).inv.val.app U s
  have hs : J.arrow.val.app U s' = I.arrow.val.app U s := by
    exact congrArg (fun k ↦ k.val.app U s)
      (Subobject.underlyingIso_arrow (Modules.toCommArrow I))
  have ht : (IdealSheaf.action J M).val.app U
      (tensorSection (commStructureSheaf X) U s' x) = (I.arrow.val.app U s) • x := by
    change (λ_ M).hom.val.app U
      (((unitIsoTensorUnit (J := smallEtaleTopology X)
        (𝒪 := commStructureSheaf X)).hom ▷ M).val.app U
        ((J.arrow ▷ M).val.app U (tensorSection (commStructureSheaf X) U s' x))) = _
    have hn : (J.arrow ▷ M).val.app U (tensorSection (commStructureSheaf X) U s' x) =
        tensorSection (commStructureSheaf X) U (J.arrow.val.app U s') x := by
      simpa using tensorSection_naturality (commStructureSheaf X) J.arrow (𝟙 M) U s' x
    rw (config := { transparency := .all }) [hn]
    have hu : ((unitIsoTensorUnit (J := smallEtaleTopology X)
        (𝒪 := commStructureSheaf X)).hom ▷ M).val.app U
        (tensorSection (commStructureSheaf X) U (J.arrow.val.app U s') x) =
        tensorSection (commStructureSheaf X) U
          ((unitIsoTensorUnit (J := smallEtaleTopology X)
            (𝒪 := commStructureSheaf X)).hom.val.app U (J.arrow.val.app U s')) x := by
      simpa using tensorSection_naturality (commStructureSheaf X)
        (unitIsoTensorUnit (J := smallEtaleTopology X)
          (𝒪 := commStructureSheaf X)).hom (𝟙 M) U (J.arrow.val.app U s') x
    rw (config := { transparency := .all }) [hu]
    rw (config := { transparency := .all }) [normalizedTensorSection_leftUnitor M U, hs]
  have hz := congrArg (fun k ↦ k.val.app U
      (tensorSection (commStructureSheaf X) U s' x))
    (cokernel.condition (Modules.idealAction I F))
  change (Modules.quotientByIdeal.π I F).val.app U
    ((IdealSheaf.action J M).val.app U
      (tensorSection (commStructureSheaf X) U s' x)) = 0 at hz
  rw (config := { transparency := .all }) [ht] at hz
  exact hz

variable {S : Scheme.{u}} {B X Z : AlgebraicSpace S}
variable (i : Z ⟶ X) [IsImmersion i] (f : X ⟶ B)

/-- The `𝒪`-linear map `I ⟶ Ω_{U/B} / I Ω_{U/B}` induced by `d_{U/B}` on the
coborder closed immersion of `i`. -/
def toQuotientDifferentials :
    idealSheaf (IsImmersion.liftCoborder i) ⟶
      Modules.quotientByIdeal (idealSheafSubobject (IsImmersion.liftCoborder i))
        (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f)) :=
  homOfUnderlying (structureSheaf (IsImmersion.coborderRange i).X)
    (((ToInternal.underlying (structureSheaf (IsImmersion.coborderRange i).X)).map
        (idealSheafι (IsImmersion.liftCoborder i))) ≫
      (Modules.unitCarrierIso (IsImmersion.coborderRange i).X).hom ≫
      universalDerivation_typeHom ((IsImmersion.coborderRange i).ι ≫ f) ≫
      ((ToInternal.underlying (structureSheaf (IsImmersion.coborderRange i).X)).map
        (Modules.quotientByIdeal.π (idealSheafSubobject (IsImmersion.liftCoborder i))
          (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f)))))
    (by
      intro U x y
      let p := (Modules.quotientByIdeal.π
        (idealSheafSubobject (IsImmersion.liftCoborder i))
        (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f))).val.app U
      let D := (universalDerivation ((IsImmersion.coborderRange i).ι ≫ f)).d (X := U)
      let j := (idealSheafι (IsImmersion.liftCoborder i)).val.app U
      change p (D (j (x + y))) = p (D (j x)) + p (D (j y))
      rw (config := { transparency := .all }) [map_add j.hom, map_add D, map_add p.hom])
    (by
      intro U r x
      let p := (Modules.quotientByIdeal.π
        (idealSheafSubobject (IsImmersion.liftCoborder i))
        (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f))).val.app U
      let D := (universalDerivation ((IsImmersion.coborderRange i).ι ≫ f)).d (X := U)
      let j := (idealSheafι (IsImmersion.liftCoborder i)).val.app U
      change p (D (j (r • x))) = r • p (D (j x))
      rw (config := { transparency := .all }) [map_smul j.hom,
        (universalDerivation ((IsImmersion.coborderRange i).ι ≫ f)).d_mul,
        map_add p.hom, map_smul p.hom]
      rw (config := { transparency := .all })
        [quotientProjection_ideal_smul (idealSheafSubobject (IsImmersion.liftCoborder i))
          (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f)) U x (D r), add_zero])

/-- The coborder derivation `I ⟶ Ω / IΩ` annihilates the ideal-sheaf action
`I ⊗ I ⟶ I`. -/
theorem toQuotientDifferentials_comp_action :
    Modules.idealAction (idealSheafSubobject (IsImmersion.liftCoborder i))
        (idealSheaf (IsImmersion.liftCoborder i)) ≫
      toQuotientDifferentials i f =
      0 := by
  let I := Modules.toCommSubobject (idealSheafSubobject (IsImmersion.liftCoborder i))
  let M := Modules.toComm (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f))
  let Q := Modules.toComm (Modules.quotientByIdeal
    (idealSheafSubobject (IsImmersion.liftCoborder i))
    (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f)))
  let π : M ⟶ Q := Modules.toCommMap (Modules.quotientByIdeal.π
    (idealSheafSubobject (IsImmersion.liftCoborder i))
    (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f)))
  haveI : Epi π := by
    change Epi (cokernel.π (Modules.idealAction
      (idealSheafSubobject (IsImmersion.liftCoborder i))
      (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f))))
    infer_instance
  have hπ : SheafOfModules.RingedSite.IdealSheaf.action I M ≫ π = 0 := by
    exact cokernel.condition (Modules.idealAction
      (idealSheafSubobject (IsImmersion.liftCoborder i))
      (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f)))
  have hQ : SheafOfModules.RingedSite.IdealSheaf.action I Q = 0 := by
    let T := MonoidalCategory.tensorLeft
      (I : RingedSite.ModuleCat.{u} (commRingedSite (IsImmersion.coborderRange i).X))
    apply (cancel_epi (T.map π)).mp
    exact (SheafOfModules.RingedSite.IdealSheaf.action_naturality I π).trans
      (hπ.trans (comp_zero (f := T.map π) (Z := Q)).symm)
  change SheafOfModules.RingedSite.IdealSheaf.action I
      (Modules.toComm (idealSheaf (IsImmersion.liftCoborder i))) ≫
    Modules.toCommMap (toQuotientDifferentials i f) = 0
  let q := Modules.toCommMap (toQuotientDifferentials i f)
  let T := MonoidalCategory.tensorLeft
    (I : RingedSite.ModuleCat.{u} (commRingedSite (IsImmersion.coborderRange i).X))
  calc
    SheafOfModules.RingedSite.IdealSheaf.action I
        (Modules.toComm (idealSheaf (IsImmersion.liftCoborder i))) ≫ q =
        T.map q ≫ SheafOfModules.RingedSite.IdealSheaf.action I Q :=
      (SheafOfModules.RingedSite.IdealSheaf.action_naturality I q).symm
    _ = T.map q ≫ 0 := congrArg (fun a ↦ T.map q ≫ a) hQ
    _ = 0 := comp_zero

/-- The coborder quotient map `I / I² ⟶ Ω_{U/B} / I Ω_{U/B}` induced by
`d_{U/B}`. -/
def coborderQuotientMap :
    Modules.quotientByIdeal (idealSheafSubobject (IsImmersion.liftCoborder i))
        (idealSheaf (IsImmersion.liftCoborder i)) ⟶
      Modules.quotientByIdeal (idealSheafSubobject (IsImmersion.liftCoborder i))
        (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f)) :=
  cokernel.desc
    (Modules.idealAction (idealSheafSubobject (IsImmersion.liftCoborder i))
      (idealSheaf (IsImmersion.liftCoborder i)))
    (toQuotientDifferentials i f) (toQuotientDifferentials_comp_action i f)

/-- `coborderQuotientMap` is cokernel descent of `toQuotientDifferentials`. -/
theorem coborderQuotientMap_eq :
    coborderQuotientMap i f =
      cokernel.desc
        (Modules.idealAction (idealSheafSubobject (IsImmersion.liftCoborder i))
          (idealSheaf (IsImmersion.liftCoborder i)))
        (toQuotientDifferentials i f) (toQuotientDifferentials_comp_action i f) :=
  rfl

/-- The adjoint `C_{Z/X} ⟶ j^* Ω_{U/B}` of the coborder quotient map composed
with `F / I F ⟶ j_* j^* F`. -/
def coborderMap :
    Hom.conormalSheaf i ⟶
      (Modules.pullback (IsImmersion.liftCoborder i)).obj
        (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f)) :=
  ((Modules.pullbackPushforwardAdjunction (IsImmersion.liftCoborder i)).homEquiv
      (Modules.quotientByIdeal (idealSheafSubobject (IsImmersion.liftCoborder i))
        (idealSheaf (IsImmersion.liftCoborder i)))
      ((Modules.pullback (IsImmersion.liftCoborder i)).obj
        (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f)))).symm
    (coborderQuotientMap i f ≫
      Modules.quotientByIdealComparison (IsImmersion.liftCoborder i)
        (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f)))

/-- `coborderMap` is the adjunction transpose of
`coborderQuotientMap ≫ quotientByIdealComparison`. -/
theorem coborderMap_eq :
    coborderMap i f =
      ((Modules.pullbackPushforwardAdjunction (IsImmersion.liftCoborder i)).homEquiv
          (Modules.quotientByIdeal (idealSheafSubobject (IsImmersion.liftCoborder i))
            (idealSheaf (IsImmersion.liftCoborder i)))
          ((Modules.pullback (IsImmersion.liftCoborder i)).obj
            (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f)))).symm
        (coborderQuotientMap i f ≫
          Modules.quotientByIdealComparison (IsImmersion.liftCoborder i)
            (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f))) :=
  rfl

/-- The canonical comparison `i^* Ω_{X/B} ⟶ j^* Ω_{U/B}` along the coborder open
immersion, transported through the successive-pullback isomorphism. -/
def coborderDifferentialsComparison :
    (Modules.pullback i).obj (relativeDifferentials f) ⟶
      (Modules.pullback (IsImmersion.liftCoborder i)).obj
        (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f)) :=
  (eqToIso (congrArg Modules.pullback (IsImmersion.liftCoborder_comp i))).inv.app
      (relativeDifferentials f) ≫
    (Modules.pullbackCompIso (IsImmersion.liftCoborder i)
        (IsImmersion.coborderRange i).ι).inv.app
      (relativeDifferentials f) ≫
    (Modules.pullback (IsImmersion.liftCoborder i)).map
      (Hom.Differentials.comparison
        (IsImmersion.coborderRange i).ι (𝟙 B) f
        ((IsImmersion.coborderRange i).ι ≫ f)
        (Eq.symm (Category.comp_id ((IsImmersion.coborderRange i).ι ≫ f))))

/-- The inverse `Ω_{U/B} ⟶ ι^* Ω_{X/B}` of the coborder open comparison, obtained
by descending `d_{X/B}` through étale restriction and identifying restriction
with pullback. -/
def coborderOpenComparisonInv :
    relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f) ⟶
      (Modules.pullback (IsImmersion.coborderRange i).ι).obj
        (relativeDifferentials f) :=
  let sectionMap :
      ∀ {U : (smallEtaleSite (IsImmersion.coborderRange i).X)ᵒᵖ},
        (commStructureSheaf (IsImmersion.coborderRange i).X).obj.obj U →
          (Modules.restrict (relativeDifferentials f)
            (IsImmersion.coborderRange i).ι).val.obj U :=
    fun {U} t ↦
      (Modules.restrictAppIso (relativeDifferentials f)
          (IsImmersion.coborderRange i).ι U.unop).inv
        ((universalDerivation f).d (cast rfl t))
  let derivation :
      (toCommPresheaf
          (Modules.restrict (relativeDifferentials f)
            (IsImmersion.coborderRange i).ι)).Derivation'
        (commInverseImageStructureSheafMap
          ((IsImmersion.coborderRange i).ι ≫ f)).hom :=
    { d := fun {U} ↦ AddMonoidHom.mk' sectionMap (by
        intro a b
        exact map_add
          ((universalDerivation f).d
            (X := (Modules.restrictPostcompose (IsImmersion.coborderRange i).ι).op.obj U)) a b)
      d_mul := by
        intro U a b
        exact (universalDerivation f).d_mul
          (X := (Modules.restrictPostcompose (IsImmersion.coborderRange i).ι).op.obj U) a b
      d_map := by
        intro U V ρ t
        exact (universalDerivation f).d_map
          (X := (Modules.restrictPostcompose (IsImmersion.coborderRange i).ι).op.obj U)
          (Y := (Modules.restrictPostcompose (IsImmersion.coborderRange i).ι).op.obj V)
          ((Modules.restrictPostcompose (IsImmersion.coborderRange i).ι).op.map ρ) t
      d_app := sorry }
  let descent :
      relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f) ⟶
        Modules.restrict (relativeDifferentials f)
          (IsImmersion.coborderRange i).ι :=
    (PresheafOfModules.sheafificationHomEquiv.{u}
        (𝟙 (structureSheaf (IsImmersion.coborderRange i).X).obj)).symm
      ((isUniversal'
          (commInverseImageStructureSheafMap
            ((IsImmersion.coborderRange i).ι ≫ f)).hom).desc
        (cast rfl derivation))
  descent ≫
    (Modules.restrictIsoPullback (relativeDifferentials f)
        (IsImmersion.coborderRange i).ι).hom

/-- The inverse transport `j^* Ω_{U/B} ⟶ i^* Ω_{X/B}` of the coborder open
comparison, as an explicit composite. -/
def coborderDifferentialsComparisonInv :
    (Modules.pullback (IsImmersion.liftCoborder i)).obj
        (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f)) ⟶
      (Modules.pullback i).obj (relativeDifferentials f) :=
  (Modules.pullback (IsImmersion.liftCoborder i)).map
      (coborderOpenComparisonInv i f) ≫
    (Modules.pullbackCompIso (IsImmersion.liftCoborder i)
        (IsImmersion.coborderRange i).ι).hom.app
      (relativeDifferentials f) ≫
    (eqToIso (congrArg Modules.pullback (IsImmersion.liftCoborder_comp i))).hom.app
      (relativeDifferentials f)

/-- `coborderDifferentialsComparisonInv` is `j^*` of `coborderOpenComparisonInv`,
then `pullbackCompIso` and `eqToIso` of `liftCoborder_comp`. -/
theorem coborderDifferentialsComparisonInv_eq :
    coborderDifferentialsComparisonInv i f =
      (Modules.pullback (IsImmersion.liftCoborder i)).map
          (coborderOpenComparisonInv i f) ≫
        (Modules.pullbackCompIso (IsImmersion.liftCoborder i)
            (IsImmersion.coborderRange i).ι).hom.app
          (relativeDifferentials f) ≫
        (eqToIso (congrArg Modules.pullback (IsImmersion.liftCoborder_comp i))).hom.app
          (relativeDifferentials f) :=
  rfl

/-- The coborder open comparison on relative differentials as explicit isomorphism
data. -/
def coborderDifferentialsComparisonIso :
    (Modules.pullback i).obj (relativeDifferentials f) ≅
      (Modules.pullback (IsImmersion.liftCoborder i)).obj
        (relativeDifferentials ((IsImmersion.coborderRange i).ι ≫ f)) where
  hom := coborderDifferentialsComparison i f
  inv := coborderDifferentialsComparisonInv i f
  hom_inv_id := sorry
  inv_hom_id := sorry

/-- The coborder open comparison on relative differentials is an isomorphism. -/
instance instIsIso_coborderDifferentialsComparison :
    IsIso (coborderDifferentialsComparison i f) :=
  (coborderDifferentialsComparisonIso i f).isIso_hom

/-- The canonical conormal morphism `C_{Z/X} ⟶ i^* Ω_{X/B}` induced by
`d_{X/B}`. -/
def map :
    Hom.conormalSheaf i ⟶
      (Modules.pullback i).obj (relativeDifferentials f) :=
  coborderMap i f ≫ coborderDifferentialsComparisonInv i f

/-- The canonical comparison `i^* Ω_{X/B} ⟶ Ω_{Z/B}` attached to the identity
square on `B`. -/
def comparison :
    (Modules.pullback i).obj (relativeDifferentials f) ⟶
      relativeDifferentials (i ≫ f) :=
  Hom.Differentials.comparison i (𝟙 B) f (i ≫ f)
    (Eq.symm (Category.comp_id (i ≫ f)))

/-- The two canonical arrows in the conormal sequence have zero composite. -/
theorem map_comp_comparison : map i f ≫ comparison i f = 0 :=
  sorry

/-- The canonical conormal short complex associated to an immersion over `B`. -/
def complex : ShortComplex Z.Modules :=
  ShortComplex.mk (map i f) (comparison i f) (map_comp_comparison i f)

/-- `complex` is the short complex on `map` and `comparison`. -/
theorem complex_eq :
    complex i f =
      ShortComplex.mk (map i f) (comparison i f) (map_comp_comparison i f) :=
  rfl

/-- The canonical conormal short complex of an immersion of algebraic spaces is
exact. -/
theorem exact : (complex i f).Exact :=
  sorry

/-- The comparison at the right of the conormal sequence of an immersion is an
epimorphism. -/
instance comparison_epi : Epi (comparison i f) :=
  sorry

/-- For an immersion of algebraic spaces over `B`, the canonical conormal complex
is exact and its right arrow is an epimorphism. -/
theorem exact_and_epi : (complex i f).Exact ∧ Epi (comparison i f) :=
  ⟨exact i f, comparison_epi i f⟩

/-- The second arrow of the conormal sequence is characterized by carrying
universal differentials to differentials of pulled-back sections. -/
theorem comparison_isComparison :
    Hom.Differentials.IsComparison i f (i ≫ f) (comparison i f) :=
  Hom.Differentials.comparison_isComparison i (𝟙 B) f (i ≫ f)
    (Eq.symm (Category.comp_id (i ≫ f)))

/-- `map` is the coborder `d`-induced adjoint of `I / I² ⟶ j_* j^* Ω_{U/B}`,
transported to `i^* Ω_{X/B}` along the explicit coborder open comparison inverse. -/
theorem map_spec :
    map i f = coborderMap i f ≫ coborderDifferentialsComparisonInv i f :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.Hom.Conormal.Differentials
