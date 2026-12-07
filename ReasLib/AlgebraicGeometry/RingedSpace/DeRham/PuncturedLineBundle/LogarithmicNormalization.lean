module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle.Presentation
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle.CanonicalResidue
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham.Wedge
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections

@[expose] public section

open CategoryTheory ComplexShape Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle

variable {S X : Scheme.{u}} (f : X ⟶ S) (ℒ : X.Modules)
variable [Scheme.Modules.Invertible ℒ]
variable (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra ℒ))
variable [Scheme.IsRelativeSpectrumOver P]

namespace WeightZeroDeRham

/-- The canonical weight-zero presentation assembled from the geometric input.

`canonicalPresentation` performs the local-to-global residue gluing and supplies the
actual tautological logarithmic wedge.  This short name is the public facade used by
consumers that need a complete `WeightZeroDeRham` object. -/
noncomputable def canonical : WeightZeroDeRham f ℒ P :=
  canonicalPresentation f ℒ P

@[simp] theorem canonical_complex :
    (canonical f ℒ P).complex = canonicalComplex f ℒ P := rfl

@[simp] theorem canonical_residue :
    (canonical f ℒ P).residue = canonicalResidue f ℒ P := rfl

end WeightZeroDeRham

/-- The actual logarithmic differential `v⁻¹ dv` on the punctured space. -/
def puncturedDlogSection (U : X.Opens)
    (v : ((puncturedOpen ℒ P).toScheme.presheaf.obj
      (op (puncturedProjection ℒ P ⁻¹ᵁ U)))ˣ) :
    (RingedSpace.DeRham.form (puncturedProjection ℒ P ≫ f).toShHom 1).val.obj
      (op (puncturedProjection ℒ P ⁻¹ᵁ U)) :=
  SheafOfModules.RingedSite.DeRham.basicForm
    (RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom)
    1 (op (puncturedProjection ℒ P ⁻¹ᵁ U)) (v⁻¹).val (fun _ => v.val)

set_option backward.isDefEq.respectTransparency false in
/-- The product rule for actual logarithmic differential sections. -/
theorem puncturedDlogSection_mul (U : X.Opens)
    (v w : ((puncturedOpen ℒ P).toScheme.presheaf.obj
      (op (puncturedProjection ℒ P ⁻¹ᵁ U)))ˣ) :
    puncturedDlogSection f ℒ P U (v * w) =
      puncturedDlogSection f ℒ P U v + puncturedDlogSection f ℒ P U w := by
  let φ := RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom
  let V := op (puncturedProjection ℒ P ⁻¹ᵁ U)
  let η := ((SheafOfModules.RingedSite.moduleSheafificationUnit (puncturedOpen ℒ P).toScheme.sheaf).app
    (PresheafOfModules.DeRham.form φ.hom 1)).app V
  change η.hom (CommRingCat.DeRham.basic (φ.hom.app V) 1
      ((v * w)⁻¹).val (fun _ => (v * w).val)) =
    η.hom (CommRingCat.DeRham.basic (φ.hom.app V) 1 (v⁻¹).val (fun _ => v.val)) +
    η.hom (CommRingCat.DeRham.basic (φ.hom.app V) 1 (w⁻¹).val (fun _ => w.val))
  rw [← η.hom.map_add]
  apply congrArg η.hom
  let R := (RingedSpace.DeRham.coefficients
    (puncturedProjection ℒ P ≫ f).toShHom).obj.obj V
  let A := (puncturedOpen ℒ P).toScheme.presheaf.obj V
  letI : Algebra R A := (φ.hom.app V).hom.toAlgebra
  change KaehlerDifferential.DeRham.basic R A 1 ((v * w)⁻¹).val
      (fun _ => (v * w).val) =
    KaehlerDifferential.DeRham.basic R A 1 (v⁻¹).val (fun _ => v.val) +
    KaehlerDifferential.DeRham.basic R A 1 (w⁻¹).val (fun _ => w.val)
  apply KaehlerDifferential.DeRham.toExterior_injective R A 1
  rw [map_add]
  rw [KaehlerDifferential.DeRham.toExterior_basic R A 1 ((v * w)⁻¹).val
    (fun _ => (v * w).val),
    KaehlerDifferential.DeRham.toExterior_basic R A 1 (v⁻¹).val (fun _ => v.val),
    KaehlerDifferential.DeRham.toExterior_basic R A 1 (w⁻¹).val (fun _ => w.val)]
  change ((v * w)⁻¹).val • KaehlerDifferential.D R A ((v * w).val) =
    (v⁻¹).val • KaehlerDifferential.D R A v.val +
    (w⁻¹).val • KaehlerDifferential.D R A w.val
  rw [Units.val_mul, Derivation.leibniz, smul_add, smul_smul, smul_smul]
  have hv : ((v * w)⁻¹).val * v.val = (w⁻¹).val := by
    simp [mul_inv_rev, mul_assoc]
  have hw : ((v * w)⁻¹).val * w.val = (v⁻¹).val := by
    rw [mul_comm v w]
    simp [mul_inv_rev, mul_assoc]
  rw [hv, hw, add_comm]

set_option backward.isDefEq.respectTransparency false in
/-- For a coefficient unit `g`, this is `dlog(gs) = g⁻¹ dg + dlog(s)` on
punctured sections. In particular `s` may be a unit representing a tautological generator. -/
theorem puncturedDlogSection_changeGenerator (U : X.Opens)
    (g : (X.presheaf.obj (op U))ˣ)
    (s : ((puncturedOpen ℒ P).toScheme.presheaf.obj
      (op (puncturedProjection ℒ P ⁻¹ᵁ U)))ˣ) :
    puncturedDlogSection f ℒ P U
        (Units.map
          (N := (puncturedOpen ℒ P).toScheme.presheaf.obj
            (op (puncturedProjection ℒ P ⁻¹ᵁ U)))
          ((puncturedProjection ℒ P).c.app (op U)).hom.toMonoidHom g * s) =
      SheafOfModules.RingedSite.DeRham.basicForm
        (RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom)
        1 (op (puncturedProjection ℒ P ⁻¹ᵁ U))
        (coefficientPullback (puncturedProjection ℒ P) U (g⁻¹).val)
        (fun _ => coefficientPullback (puncturedProjection ℒ P) U g.val) +
      puncturedDlogSection f ℒ P U s :=
  puncturedDlogSection_mul f ℒ P U _ s

/-- Change of the actual tautological frame, rather than an unspecified punctured unit. -/
theorem puncturedDlogSection_changeFrame (U : X.Opens)
    (g : (X.presheaf.obj (op U))ˣ) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) :
    puncturedDlogSection f ℒ P U
        (localFrameUnit ℒ P U (g.val • s) (IsLocalFrame.unit_smul ℒ hs g)) =
      SheafOfModules.RingedSite.DeRham.basicForm
        (RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom)
        1 (op (puncturedProjection ℒ P ⁻¹ᵁ U))
        (coefficientPullback (puncturedProjection ℒ P) U (g⁻¹).val)
        (fun _ => coefficientPullback (puncturedProjection ℒ P) U g.val) +
      puncturedDlogSection f ℒ P U (localFrameUnit ℒ P U s hs) := by
  rw [localFrameUnit_changeFrame]
  exact puncturedDlogSection_changeGenerator f ℒ P U g _

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the ambient representative of any canonical section, residue anticommutes
with the genuine geometric differential. Both sides have ordinary degree `n+1`;
this is precisely the minus sign in the target shift by `-1`. -/
theorem canonicalLocalResidue_d (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (ω : ((WeightZeroDeRham.canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.obj (op U)) :
    frameResidue f ℒ P (n + 1) U s hs
        (frameWeightZeroD f ℒ P n U s hs
          (WeightZeroDeRham.canonicalFrameSection f ℒ P n U ω)) =
      -(RingedSpace.DeRham.d f.toShHom n).val.app (op U)
        (WeightZeroDeRham.canonicalLocalResidue f ℒ P n U s hs ω) :=
  frameResidue_d f ℒ P n U s hs _

/-- Compatibility name for the geometric logarithmic normalization. Every
`WeightZeroDeRham` now carries this identification as a required property. -/
def IsGeometric (D : WeightZeroDeRham f ℒ P) : Prop :=
  IsLogarithmicWedge f ℒ P D.complex D.zeroInclusion D.dlogWedge

/-- A weight-zero presentation uses actual tautological logarithmic forms. -/
theorem WeightZeroDeRham.isGeometric (D : WeightZeroDeRham f ℒ P) :
    IsGeometric f ℒ P D :=
  D.logarithmicNormalization

/-- The positive-sign residue rule on an actual local decomposition. The equality is in
the shifted target; the canonical shift identification sends its right side to `ω`. -/
theorem WeightZeroDeRham.residue_decomposition (D : WeightZeroDeRham f ℒ P)
    (q p : ℤ) (h_qp : q = p + (-1 : ℤ)) (x : X)
    (s : RingedSpace.stalkModuleCat ℒ x) (h_s : IsStalkGenerator ℒ x s)
    (ω' : (stalkFunctor f x).obj ((ordinaryComplex f).X p))
    (ω : (stalkFunctor f x).obj ((ordinaryComplex f).X q)) :
    ((stalkFunctor f x).map (D.residue.f p)).hom
      (((stalkFunctor f x).map (D.ordinaryInclusion.f p)).hom ω' +
        (D.dlogWedge q p h_qp x s h_s).hom ω) =
      (shiftedFormIso f q p h_qp x).inv.hom ω := by
  letI : (stalkFunctor f x).Additive :=
    SheafOfModules.stalkFunctorOfCommRing_additive
      (RingedSpace.DeRham.coefficients f.toShHom) x
  have h := congrArg (fun k => k.f p) D.inclusion_residue
  change D.ordinaryInclusion.f p ≫ D.residue.f p = 0 at h
  have hz := congrArg (fun k => (stalkFunctor f x).map k) h
  rw [Functor.map_comp, Functor.map_zero] at hz
  rw [map_add]
  have ho : ((stalkFunctor f x).map (D.residue.f p)).hom
      (((stalkFunctor f x).map (D.ordinaryInclusion.f p)).hom ω') = 0 := by
    change (((stalkFunctor f x).map (D.ordinaryInclusion.f p) ≫
      (stalkFunctor f x).map (D.residue.f p)).hom) ω' = 0
    rw [hz]
    rfl
  rw [ho, zero_add]
  exact congrArg (fun k => k.hom ω) (D.residue_dlogWedge q p h_qp x s h_s)

end AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle
