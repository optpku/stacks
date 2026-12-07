module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle.GeometryBase
public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.LineBundle.Laurent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.TensorPower
public import Mathlib.CategoryTheory.Subobject.FactorThru
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Symmetric.Lift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham.Wedge
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections

/-!
# Geometric multiplication and restriction of line-bundle forms

The maps below are fixed by the relative-spectrum universal map and the de Rham map
of the punctured-open immersion. They are constructed before any homogeneous pieces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape
open AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle

variable {S X : Scheme.{u}} (f : X ⟶ S) (ℒ : X.Modules)
variable [Scheme.Modules.Invertible ℒ]
variable (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra ℒ))
variable [hP : Scheme.IsRelativeSpectrumOver P]

/-- The commutative square used to push the relative de Rham complex of the total line bundle
to `X`. -/
theorem totalDeRhamSquare :
    CommSq (Scheme.associatedVectorBundleπ ℒ P).toLRSHom.toShHom
      (Scheme.associatedVectorBundleπ ℒ P ≫ f).toLRSHom.toShHom
      f.toLRSHom.toShHom (𝟙 S : S ⟶ S).toLRSHom.toShHom := by
  constructor
  change _ = _ ≫ 𝟙 _
  rw [Category.comp_id]
  rfl

/-- The pushed-forward relative de Rham complex of the total line bundle over `S`. -/
noncomputable def totalPushedForwardDeRham :
    CochainComplex (Modules f.toLRSHom.toShHom) ℤ :=
  ((RingedSpace.DeRham.pushforwardComplex (totalDeRhamSquare f ℒ P)).obj
      (RingedSpace.DeRham.complex
        (Scheme.associatedVectorBundleπ ℒ P ≫ f).toLRSHom.toShHom)).extend embeddingUpNat

/-- The canonical map from ordinary relative forms on `X` to the pushed-forward forms on the
total line bundle. -/
noncomputable def ordinaryToTotalPushedForward :
    (RingedSpace.DeRham.complex f.toLRSHom.toShHom).extend embeddingUpNat ⟶
      totalPushedForwardDeRham f ℒ P :=
  HomologicalComplex.extendMap
    (RingedSpace.DeRham.map (totalDeRhamSquare f ℒ P)) embeddingUpNat

/-- Restriction of scalars from `𝒪_X` to `f⁻¹𝒪_S`, used to compare the geometric
homogeneous `𝒪_X`-modules with the terms of the pushed-forward de Rham complexes. -/
abbrev restrictToBaseModules :
    X.Modules ⥤ Modules f.toLRSHom.toShHom :=
  SheafOfModules.RingedSite.restrictionAlong.{u, u, u, u}
    (RingedSpace.DeRham.structureMap f.toLRSHom.toShHom)

/-- The actual degree-`p` punctured relative form pushed forward to `X` is quasicoherent. -/
theorem puncturedAmbientForm_isQuasicoherent (p : ℕ) :
    ((Scheme.Modules.pushforward (puncturedProjection ℒ P)).obj
      (RingedSpace.DeRham.form
        (puncturedProjection ℒ P ≫ f).toLRSHom.toShHom p)).IsQuasicoherent := sorry

/-- The actual degree-`p` punctured relative form pushed forward to `X`. -/
noncomputable def puncturedAmbientForm (p : ℕ) : Scheme.QCoh X :=
  ⟨(Scheme.Modules.pushforward (puncturedProjection ℒ P)).obj
      (RingedSpace.DeRham.form
        (puncturedProjection ℒ P ≫ f).toLRSHom.toShHom p),
    puncturedAmbientForm_isQuasicoherent f ℒ P p⟩

/-- The actual degree-`p` total-line-bundle relative form pushed forward to `X` is
quasicoherent. -/
theorem totalAmbientForm_isQuasicoherent (p : ℕ) :
    ((Scheme.Modules.pushforward (Scheme.associatedVectorBundleπ ℒ P)).obj
      (RingedSpace.DeRham.form
        (Scheme.associatedVectorBundleπ ℒ P ≫ f).toLRSHom.toShHom p)).IsQuasicoherent := sorry

/-- The actual degree-`p` total-line-bundle relative form pushed forward to `X`. -/
noncomputable def totalAmbientForm (p : ℕ) : Scheme.QCoh X :=
  ⟨(Scheme.Modules.pushforward (Scheme.associatedVectorBundleπ ℒ P)).obj
      (RingedSpace.DeRham.form
        (Scheme.associatedVectorBundleπ ℒ P ≫ f).toLRSHom.toShHom p),
    totalAmbientForm_isQuasicoherent f ℒ P p⟩

/-- The fibrewise linear function corresponding to a section of the line bundle. -/
def totalTautological (U : X.Opens) (s : ℒ.val.obj (Opposite.op U)) :
    P.scheme.presheaf.obj (Opposite.op (P.π ⁻¹ᵁ U)) :=
  (P.universalMap.right.hom.app (Opposite.op U)).hom
    (((Scheme.SymmetricAlgebra.ι ℒ).val.app (Opposite.op U)).hom s)

/-- Restriction of the fibrewise linear function to the complement of the zero section. -/
def puncturedTautological (U : X.Opens) (s : ℒ.val.obj (Opposite.op U)) :
    (puncturedOpen ℒ P).toScheme.presheaf.obj
      (Opposite.op (puncturedProjection ℒ P ⁻¹ᵁ U)) :=
  ((puncturedOpen ℒ P).ι.c.app (Opposite.op (P.π ⁻¹ᵁ U))).hom
    (totalTautological ℒ P U s)

/-- Pullback of ordinary functions to the actual punctured open. -/
def laurentCoefficient (U : X.Opens) :
    X.presheaf.obj (op U) →+*
      (puncturedOpen ℒ P).toScheme.presheaf.obj
        (op (puncturedProjection ℒ P ⁻¹ᵁ U)) :=
  ((puncturedProjection ℒ P).c.app (op U)).hom

/-- A local frame has no zeros on the punctured total space. The endomorphism
is specified before asserting invertibility; its inverse is consequently unique. -/
theorem localFrameMultiplication_isIso (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :
    IsIso (Scheme.AssociatedVectorBundle.Laurent.multiplication
      (puncturedTautological ℒ P U s)) := by sorry

/-- The actual tautological unit of a specified local frame. Its inverse is the
inverse of the fixed multiplication endomorphism applied to `1` (D1). -/
def localFrameUnit (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) :
    ((puncturedOpen ℒ P).toScheme.presheaf.obj
      (op (puncturedProjection ℒ P ⁻¹ᵁ U)))ˣ :=
  letI := localFrameMultiplication_isIso ℒ P U s hs
  Scheme.AssociatedVectorBundle.Laurent.coordinateUnit (puncturedTautological ℒ P U s)

@[simp] theorem localFrameUnit_val (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) :
    (localFrameUnit ℒ P U s hs).val = puncturedTautological ℒ P U s := rfl

/-- The canonical local Laurent ring map, with no comparison isomorphism as input. -/
def localLaurentMap (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) :
    LaurentPolynomial (X.presheaf.obj (op U)) →+*
      (puncturedOpen ℒ P).toScheme.presheaf.obj
        (op (puncturedProjection ℒ P ⁻¹ᵁ U)) :=
  Scheme.AssociatedVectorBundle.Laurent.evaluationOfUnit
    (laurentCoefficient ℒ P U) (localFrameUnit ℒ P U s hs)

@[simp] theorem localLaurentMap_C (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) (a : X.presheaf.obj (op U)) :
    localLaurentMap ℒ P U s hs (LaurentPolynomial.C a) =
      laurentCoefficient ℒ P U a :=
  Scheme.AssociatedVectorBundle.Laurent.evaluationOfUnit_C _ _ _

@[simp] theorem localLaurentMap_T (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) :
    localLaurentMap ℒ P U s hs (LaurentPolynomial.T 1) =
      puncturedTautological ℒ P U s := by
  exact Scheme.AssociatedVectorBundle.Laurent.evaluationOfUnit_T _ _

@[simp] theorem localLaurentMap_T_inv (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) :
    localLaurentMap ℒ P U s hs (LaurentPolynomial.T (-1)) =
      (localFrameUnit ℒ P U s hs)⁻¹.val := by
  exact Scheme.AssociatedVectorBundle.Laurent.evaluationOfUnit_T_inv _ _

/-- The canonical morphism from the actual punctured preimage of `U` to the Laurent
spectrum. It is defined even before `U` is assumed affine. -/
def localLaurentComparison (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) :
    (puncturedProjection ℒ P ⁻¹ᵁ U).toScheme ⟶
      Spec (CommRingCat.of (LaurentPolynomial (X.presheaf.obj (op U)))) :=
  letI := localFrameMultiplication_isIso ℒ P U s hs
  Scheme.AssociatedVectorBundle.Laurent.comparison
    (puncturedProjection ℒ P ⁻¹ᵁ U) (laurentCoefficient ℒ P U)
    (puncturedTautological ℒ P U s)

/-- Pulling back Laurent functions along the actual comparison morphism gives
`localLaurentMap`, including its specified coefficients, coordinate and inverse. -/
theorem localLaurentComparison_appTop (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) :
    (Scheme.ΓSpecIso (CommRingCat.of
      (LaurentPolynomial (X.presheaf.obj (op U))))).inv ≫
        (localLaurentComparison ℒ P U s hs).appTop ≫
          (puncturedProjection ℒ P ⁻¹ᵁ U).topIso.hom =
      CommRingCat.ofHom (localLaurentMap ℒ P U s hs) := by
  letI := localFrameMultiplication_isIso ℒ P U s hs
  exact Scheme.AssociatedVectorBundle.Laurent.comparison_appTop
    (puncturedProjection ℒ P ⁻¹ᵁ U) (laurentCoefficient ℒ P U)
    (puncturedTautological ℒ P U s)

/-- The specified canonical local morphism is an isomorphism on an affine base open.
This is a property of the already defined map, not an existence assertion for charts. -/
theorem localLaurentComparison_isIso (U : X.Opens) (hU : IsAffineOpen U)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :
    IsIso (localLaurentComparison ℒ P U s hs) := by sorry

/-- The local Laurent comparison, with inverse uniquely fixed by its canonical map (D1). -/
def localLaurentIso (U : X.Opens) (hU : IsAffineOpen U)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :
    (puncturedProjection ℒ P ⁻¹ᵁ U).toScheme ≅
      Spec (CommRingCat.of (LaurentPolynomial (X.presheaf.obj (op U)))) :=
  letI := localLaurentComparison_isIso ℒ P U hU s hs
  asIso (localLaurentComparison ℒ P U s hs)

/-- Restricting a linear section and then taking its tautological function agrees
with restricting the actual total-space function. -/
theorem puncturedTautological_restrict {U V : X.Opens} (h : V ≤ U)
    (s : ℒ.val.obj (op U)) :
    (puncturedOpen ℒ P).toScheme.presheaf.map
        (homOfLE ((puncturedProjection ℒ P).preimage_mono h)).op
        (puncturedTautological ℒ P U s) =
      puncturedTautological ℒ P V (ℒ.val.map (homOfLE h).op s) := by
  let t := ((Scheme.SymmetricAlgebra.ι ℒ).val.app (op U)).hom s
  have hi := congrArg (fun k => k.hom
    ((P.universalMap.right.hom.app (op U)).hom t))
    ((puncturedOpen ℒ P).ι.c.naturality (homOfLE (P.π.preimage_mono h)).op)
  have hP := congrArg (fun k => k.hom t)
    (P.universalMap.right.hom.naturality (homOfLE h).op)
  have hs := PresheafOfModules.naturality_apply (Scheme.SymmetricAlgebra.ι ℒ).val
    (homOfLE h).op s
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hi hP
  exact hi.symm.trans (congrArg
    (fun b => ((puncturedOpen ℒ P).ι.c.app (op (P.π ⁻¹ᵁ V))).hom b)
    (hP.symm.trans (congrArg (fun b => (P.universalMap.right.hom.app (op V)).hom b)
      hs.symm)))

/-- The Laurent charts commute with open restriction on every Laurent polynomial.
The coefficient change on the right is ordinary restriction, and the Laurent
coordinate remains the same specified generator. -/
theorem localLaurentMap_restrict {U V : X.Opens} (h : V ≤ U)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (hsV : IsLocalFrame ℒ V (ℒ.val.map (homOfLE h).op s))
    (a : LaurentPolynomial (X.presheaf.obj (op U))) :
    (puncturedOpen ℒ P).toScheme.presheaf.map
        (homOfLE ((puncturedProjection ℒ P).preimage_mono h)).op
        (localLaurentMap ℒ P U s hs a) =
      localLaurentMap ℒ P V (ℒ.val.map (homOfLE h).op s) hsV
        (LaurentPolynomial.eval₂
          ((LaurentPolynomial.C).comp (X.presheaf.map (homOfLE h).op).hom)
          (unitOfInvertible (LaurentPolynomial.T 1)) a) := by
  have hm :
      ((puncturedOpen ℒ P).toScheme.presheaf.map
        (homOfLE ((puncturedProjection ℒ P).preimage_mono h)).op).hom.comp
          (localLaurentMap ℒ P U s hs) =
      (localLaurentMap ℒ P V (ℒ.val.map (homOfLE h).op s) hsV).comp
        (LaurentPolynomial.eval₂
          ((LaurentPolynomial.C).comp (X.presheaf.map (homOfLE h).op).hom)
          (unitOfInvertible (LaurentPolynomial.T 1))) := by
    apply Scheme.AssociatedVectorBundle.Laurent.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, localLaurentMap_C, LaurentPolynomial.eval₂_C]
      exact (congrArg (fun k => k.hom b)
        ((puncturedProjection ℒ P).c.naturality (homOfLE h).op)).symm
    · simpa [RingHom.comp_apply, LaurentPolynomial.eval₂_T] using
        puncturedTautological_restrict ℒ P h s
  exact RingHom.congr_fun hm a

set_option backward.isDefEq.respectTransparency false in
/-- A change of frame `s ↦ g s` changes the actual fibre coordinate by the
pulled-back ordinary unit. -/
theorem puncturedTautological_smul (U : X.Opens)
    (g : X.presheaf.obj (op U)) (s : ℒ.val.obj (op U)) :
    puncturedTautological ℒ P U (g • s) =
      laurentCoefficient ℒ P U g * puncturedTautological ℒ P U s := by
  dsimp only [puncturedTautological, totalTautological]
  rw [map_smul]
  let a : (Scheme.SymmetricAlgebra.qcAlgebra ℒ).obj.right.obj.obj (op U) :=
    ((Scheme.SymmetricAlgebra.ι ℒ).val.app (op U)).hom s
  change ((puncturedOpen ℒ P).ι.c.app (op (P.π ⁻¹ᵁ U))).hom
    ((P.universalMap.right.hom.app (op U)).hom
      (((Scheme.SymmetricAlgebra.qcAlgebra ℒ).obj.hom.hom.app (op U)).hom g * a)) = _
  rw [map_mul, map_mul]
  have hw := congrArg (fun k => k.hom.app (op U)) P.universalMap.w
  have hwg := congrArg (fun k => k.hom g) hw
  change (P.universalMap.right.hom.app (op U)).hom
      (((Scheme.SymmetricAlgebra.qcAlgebra ℒ).obj.hom.hom.app (op U)).hom g) =
    (P.π.c.app (op U)).hom g at hwg
  rw [hwg]
  rfl

/-- The actual tautological unit, including its inverse, restricts to the unit of
the restricted frame. The restricted generator proof is supplied canonically. -/
theorem localFrameUnit_restrict {U V : X.Opens} (h : V ≤ U)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :
    Units.map
        ((puncturedOpen ℒ P).toScheme.presheaf.map
          (homOfLE ((puncturedProjection ℒ P).preimage_mono h)).op).hom.toMonoidHom
        (localFrameUnit ℒ P U s hs) =
      localFrameUnit ℒ P V (ℒ.val.map (homOfLE h).op s)
        (IsLocalFrame.restrict ℒ hs h) := by
  apply Units.ext
  exact puncturedTautological_restrict ℒ P h s

/-- Changing a frame by an ordinary unit changes its tautological unit by the
pulled-back unit. Equality of units also specifies the inverse coordinate. -/
theorem localFrameUnit_changeFrame (U : X.Opens)
    (g : (X.presheaf.obj (op U))ˣ) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) :
    localFrameUnit ℒ P U (g.val • s) (IsLocalFrame.unit_smul ℒ hs g) =
      Units.map (laurentCoefficient ℒ P U).toMonoidHom g *
        localFrameUnit ℒ P U s hs := by
  apply Units.ext
  exact puncturedTautological_smul ℒ P U g.val s

/-- Changing frame acts on the Laurent model by `T ↦ C(g) T`. This statement
specifies the full ring map, including inverse powers. -/
theorem localLaurentMap_changeFrame (U : X.Opens)
    (g : (X.presheaf.obj (op U))ˣ) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) (hgs : IsLocalFrame ℒ U (g.val • s))
    (a : LaurentPolynomial (X.presheaf.obj (op U))) :
    localLaurentMap ℒ P U (g.val • s) hgs a =
      localLaurentMap ℒ P U s hs
        (LaurentPolynomial.eval₂ LaurentPolynomial.C
          ((Units.map LaurentPolynomial.C.toMonoidHom g) *
            unitOfInvertible (LaurentPolynomial.T 1)) a) := by
  have hm : localLaurentMap ℒ P U (g.val • s) hgs =
      (localLaurentMap ℒ P U s hs).comp
        (LaurentPolynomial.eval₂ LaurentPolynomial.C
          ((Units.map LaurentPolynomial.C.toMonoidHom g) *
            unitOfInvertible (LaurentPolynomial.T 1))) := by
    apply Scheme.AssociatedVectorBundle.Laurent.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, LaurentPolynomial.eval₂_C, localLaurentMap_C]
    · simpa [RingHom.comp_apply, LaurentPolynomial.eval₂_T] using
        puncturedTautological_smul ℒ P U g.val s
  exact RingHom.congr_fun hm a

/-- The actual coefficient-ring map defining the local Laurent form module.
Its source is the sections of `f⁻¹𝒪_S`, without a choice of an affine base chart. -/
def localLaurentStructure (U : X.Opens) :
    (RingedSpace.DeRham.coefficients f.toShHom).obj.obj (op U) ⟶
      CommRingCat.of (LaurentPolynomial (X.presheaf.obj (op U))) :=
  (RingedSpace.DeRham.structureMap f.toShHom).hom.app (op U) ≫
    CommRingCat.ofHom LaurentPolynomial.C

/-- The coefficient map is the actual inverse-image base-change map. Together
with Laurent evaluation it commutes with the two relative structure maps. -/
theorem localLaurentFormSquare (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) :
    CommSq
      ((RingedSpace.DeRham.baseChangeMap (deRhamSquare f ℒ P)).hom.app (op U))
      (localLaurentStructure f U)
      ((RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom).hom.app
        (op (puncturedProjection ℒ P ⁻¹ᵁ U)))
      (CommRingCat.ofHom (localLaurentMap ℒ P U s hs)) := by
  constructor
  ext r
  have h := congrArg (fun k => (k.hom.app (op U)).hom r)
    (RingedSpace.DeRham.structureSquare (deRhamSquare f ℒ P)).w
  change ((RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom).hom.app
      (op (puncturedProjection ℒ P ⁻¹ᵁ U))).hom
      (((RingedSpace.DeRham.baseChangeMap (deRhamSquare f ℒ P)).hom.app (op U)).hom r) =
    laurentCoefficient ℒ P U
      (((RingedSpace.DeRham.structureMap f.toShHom).hom.app (op U)).hom r) at h
  change _ = localLaurentMap ℒ P U s hs (LaurentPolynomial.C
    (((RingedSpace.DeRham.structureMap f.toShHom).hom.app (op U)).hom r))
  rw [localLaurentMap_C]
  exact h

/-- Comparison from the full Laurent differential-form module to sections of the
actual geometric form sheaf. The target explicitly restricts scalars along the
specified Laurent evaluation. No decomposition or geometric inverse is used. -/
def localLaurentFormMap (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) (p : ℕ) :
    CommRingCat.DeRham.form (localLaurentStructure f U) p ⟶
      (ModuleCat.restrictScalars (localLaurentMap ℒ P U s hs)).obj
        ((RingedSpace.DeRham.form (puncturedProjection ℒ P ≫ f).toShHom p).val.obj
          (op (puncturedProjection ℒ P ⁻¹ᵁ U))) :=
  CommRingCat.DeRham.formMapApp (localLaurentFormSquare f ℒ P U s hs) p ≫
    (ModuleCat.restrictScalars (localLaurentMap ℒ P U s hs)).map
      ((((SheafOfModules.RingedSite.moduleSheafificationUnit
        (puncturedOpen ℒ P).toScheme.sheaf).app
          (PresheafOfModules.DeRham.form
            (RingedSpace.DeRham.structureMap
              (puncturedProjection ℒ P ≫ f).toShHom).hom p)).app
        (op (puncturedProjection ℒ P ⁻¹ᵁ U))))

/-- Semilinearity is along the pullback of the already specified scheme
comparison, after the canonical global-section identifications. -/
theorem localLaurentFormMap_smul_comparison (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) (p : ℕ)
    (a : LaurentPolynomial (X.presheaf.obj (op U)))
    (x : CommRingCat.DeRham.form (localLaurentStructure f U) p) :
    localLaurentFormMap f ℒ P U s hs p (a • x) =
      (((Scheme.ΓSpecIso (CommRingCat.of
        (LaurentPolynomial (X.presheaf.obj (op U))))).inv ≫
          (localLaurentComparison ℒ P U s hs).appTop ≫
            (puncturedProjection ℒ P ⁻¹ᵁ U).topIso.hom).hom a) •
        localLaurentFormMap f ℒ P U s hs p x := by
  rw [localLaurentComparison_appTop]
  exact (localLaurentFormMap f ℒ P U s hs p).hom.map_smul a x

/-- Every entry of a basic Laurent form is evaluated by the same geometric
pullback, then mapped to the actual sheaf of forms. -/
theorem localLaurentFormMap_basic (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) (p : ℕ)
    (a₀ : LaurentPolynomial (X.presheaf.obj (op U)))
    (as : Fin p → LaurentPolynomial (X.presheaf.obj (op U))) :
    localLaurentFormMap f ℒ P U s hs p
        (CommRingCat.DeRham.basic (localLaurentStructure f U) p a₀ as) =
      SheafOfModules.RingedSite.DeRham.basicForm
        (RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom)
        p (op (puncturedProjection ℒ P ⁻¹ᵁ U))
        (localLaurentMap ℒ P U s hs a₀) (fun i => localLaurentMap ℒ P U s hs (as i)) := by
  change (((SheafOfModules.RingedSite.moduleSheafificationUnit
    (puncturedOpen ℒ P).toScheme.sheaf).app
      (PresheafOfModules.DeRham.form
        (RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom).hom p)).app
      (op (puncturedProjection ℒ P ⁻¹ᵁ U)))
    (CommRingCat.DeRham.formMapApp (localLaurentFormSquare f ℒ P U s hs) p
      (CommRingCat.DeRham.basic (localLaurentStructure f U) p a₀ as)) = _
  rw [CommRingCat.DeRham.formMapApp_basic]
  rfl

/-- Laurent coefficient restriction fixes the specified coordinate. -/
def localLaurentRestriction {U V : X.Opens} (h : V ≤ U) :
    CommRingCat.of (LaurentPolynomial (X.presheaf.obj (op U))) ⟶
      CommRingCat.of (LaurentPolynomial (X.presheaf.obj (op V))) :=
  CommRingCat.ofHom (LaurentPolynomial.eval₂
    (LaurentPolynomial.C.comp (X.presheaf.map (homOfLE h).op).hom)
    (unitOfInvertible (LaurentPolynomial.T 1)))

/-- The ring square defining restriction on all local Laurent forms. -/
theorem localLaurentRestrictionSquare {U V : X.Opens} (h : V ≤ U) :
    CommSq ((RingedSpace.DeRham.coefficients f.toShHom).obj.map (homOfLE h).op)
      (localLaurentStructure f U) (localLaurentStructure f V)
      (localLaurentRestriction h) := by
  constructor
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  have hc := congrArg (fun k => k.hom r)
    ((RingedSpace.DeRham.structureMap f.toShHom).hom.naturality (homOfLE h).op)
  change _ = LaurentPolynomial.eval₂
    (LaurentPolynomial.C.comp (X.presheaf.map (homOfLE h).op).hom)
    (unitOfInvertible (LaurentPolynomial.T 1))
    (LaurentPolynomial.C (((RingedSpace.DeRham.structureMap f.toShHom).hom.app (op U)).hom r))
  rw [LaurentPolynomial.eval₂_C]
  exact congrArg LaurentPolynomial.C hc

/-- The frame-change homomorphism fixes coefficients and sends `T` to `C(g)T`. -/
def localLaurentFrameChange (U : X.Opens) (g : (X.presheaf.obj (op U))ˣ) :
    CommRingCat.of (LaurentPolynomial (X.presheaf.obj (op U))) ⟶
      CommRingCat.of (LaurentPolynomial (X.presheaf.obj (op U))) :=
  CommRingCat.ofHom (LaurentPolynomial.eval₂ LaurentPolynomial.C
    ((Units.map LaurentPolynomial.C.toMonoidHom g) *
      unitOfInvertible (LaurentPolynomial.T 1)))

/-- The ring square defining change of frame on all local Laurent forms. -/
theorem localLaurentFrameChangeSquare (U : X.Opens)
    (g : (X.presheaf.obj (op U))ˣ) :
    CommSq (𝟙 _) (localLaurentStructure f U) (localLaurentStructure f U)
      (localLaurentFrameChange U g) := by
  constructor
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (LaurentPolynomial.eval₂_C LaurentPolynomial.C
    ((Units.map LaurentPolynomial.C.toMonoidHom g) *
      unitOfInvertible (LaurentPolynomial.T 1))
    (((RingedSpace.DeRham.structureMap f.toShHom).hom.app (op U)).hom r)).symm

/-- Although its well-definedness uses the upper ring map, the function on forms
is fixed by the lower map. This also compares composites with different proofs
of coefficient naturality. -/
private theorem formMapApp_congr_total
    {R R' B B' : CommRingCat.{u}} {a a' : R ⟶ R'} {c : R ⟶ B} {c' : R' ⟶ B'}
    {b b' : B ⟶ B'} (sq : CommSq a c c' b) (sq' : CommSq a' c c' b')
    (hb : b = b') (p : ℕ) (x : CommRingCat.DeRham.form c p) :
    CommRingCat.DeRham.formMapApp sq p x = CommRingCat.DeRham.formMapApp sq' p x := by
  subst b'
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The full form-module comparison commutes with restriction of actual forms.
The source restriction is the algebraic de Rham map, in every degree. -/
theorem localLaurentFormMap_restrict {U V : X.Opens} (h : V ≤ U)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) (p : ℕ)
    (x : CommRingCat.DeRham.form (localLaurentStructure f U) p) :
    (RingedSpace.DeRham.form (puncturedProjection ℒ P ≫ f).toShHom p).val.map
        (homOfLE ((puncturedProjection ℒ P).preimage_mono h)).op
        (localLaurentFormMap f ℒ P U s hs p x) =
      localLaurentFormMap f ℒ P V (ℒ.val.map (homOfLE h).op s)
        (IsLocalFrame.restrict ℒ hs h) p
        (CommRingCat.DeRham.formMapApp (localLaurentRestrictionSquare f h) p x) := by
  let φ := RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom
  let i := (homOfLE ((puncturedProjection ℒ P).preimage_mono h)).op
  let η := (SheafOfModules.RingedSite.moduleSheafificationUnit
    (puncturedOpen ℒ P).toScheme.sheaf).app (PresheafOfModules.DeRham.form φ.hom p)
  have hn := PresheafOfModules.naturality_apply η i
    (CommRingCat.DeRham.formMapApp (localLaurentFormSquare f ℒ P U s hs) p x)
  change _ = η.app (op (puncturedProjection ℒ P ⁻¹ᵁ V))
    (CommRingCat.DeRham.formMapApp
      (localLaurentFormSquare f ℒ P V (ℒ.val.map (homOfLE h).op s)
        (IsLocalFrame.restrict ℒ hs h)) p
      (CommRingCat.DeRham.formMapApp (localLaurentRestrictionSquare f h) p x))
  rw [CommRingCat.DeRham.formMapApp_comp_apply]
  refine hn.symm.trans (congrArg (η.app (op (puncturedProjection ℒ P ⁻¹ᵁ V))) ?_)
  change CommRingCat.DeRham.formMapApp (PresheafOfModules.DeRham.square φ.hom i) p
      (CommRingCat.DeRham.formMapApp (localLaurentFormSquare f ℒ P U s hs) p x) = _
  rw [CommRingCat.DeRham.formMapApp_comp_apply]
  apply formMapApp_congr_total
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  exact localLaurentMap_restrict ℒ P h s hs (IsLocalFrame.restrict ℒ hs h) b

/-- Change of frame commutes with the full form comparison, including arbitrary
higher forms and inverse powers, by composition of the actual ring-square maps. -/
theorem localLaurentFormMap_changeFrame (U : X.Opens)
    (g : (X.presheaf.obj (op U))ˣ) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) (p : ℕ)
    (x : CommRingCat.DeRham.form (localLaurentStructure f U) p) :
    localLaurentFormMap f ℒ P U (g.val • s) (IsLocalFrame.unit_smul ℒ hs g) p x =
      localLaurentFormMap f ℒ P U s hs p
        (CommRingCat.DeRham.formMapApp (localLaurentFrameChangeSquare f U g) p x) := by
  let φ := RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom
  let η := (SheafOfModules.RingedSite.moduleSheafificationUnit
    (puncturedOpen ℒ P).toScheme.sheaf).app (PresheafOfModules.DeRham.form φ.hom p)
  change η.app (op (puncturedProjection ℒ P ⁻¹ᵁ U))
      (CommRingCat.DeRham.formMapApp
        (localLaurentFormSquare f ℒ P U (g.val • s) (IsLocalFrame.unit_smul ℒ hs g)) p x) =
    η.app (op (puncturedProjection ℒ P ⁻¹ᵁ U))
      (CommRingCat.DeRham.formMapApp (localLaurentFormSquare f ℒ P U s hs) p
        (CommRingCat.DeRham.formMapApp (localLaurentFrameChangeSquare f U g) p x))
  rw [CommRingCat.DeRham.formMapApp_comp_apply]
  apply congrArg (fun y => η.app (op (puncturedProjection ℒ P ⁻¹ᵁ U)) y)
  apply formMapApp_congr_total
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  exact localLaurentMap_changeFrame ℒ P U g s hs (IsLocalFrame.unit_smul ℒ hs g) b

/-- The image of the differential of a Laurent function is the actual differential
of its evaluated function on the punctured scheme. -/
def localLaurentDifferential (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) (a : LaurentPolynomial (X.presheaf.obj (op U))) :
    (RingedSpace.DeRham.term (puncturedProjection ℒ P ≫ f).toShHom 1).val.obj
      (op (puncturedProjection ℒ P ⁻¹ᵁ U)) :=
  SheafOfModules.RingedSite.DeRham.basic
    (RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom)
    1 (op (puncturedProjection ℒ P ⁻¹ᵁ U)) 1
    (fun _ => localLaurentMap ℒ P U s hs a)

theorem localLaurentDifferential_T (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) :
    localLaurentDifferential f ℒ P U s hs (LaurentPolynomial.T 1) =
      SheafOfModules.RingedSite.DeRham.basic
        (RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom)
        1 (op (puncturedProjection ℒ P ⁻¹ᵁ U)) 1
        (fun _ => puncturedTautological ℒ P U s) := by
  simp only [localLaurentDifferential, localLaurentMap_T]

theorem localLaurentDifferential_T_inv (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) :
    localLaurentDifferential f ℒ P U s hs (LaurentPolynomial.T (-1)) =
      SheafOfModules.RingedSite.DeRham.basic
        (RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom)
        1 (op (puncturedProjection ℒ P ⁻¹ᵁ U)) 1
        (fun _ => (localFrameUnit ℒ P U s hs)⁻¹.val) := by
  simp only [localLaurentDifferential, localLaurentMap_T_inv]

theorem localLaurentDifferential_C (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) (a : X.presheaf.obj (op U)) :
    localLaurentDifferential f ℒ P U s hs (LaurentPolynomial.C a) =
      SheafOfModules.RingedSite.DeRham.basic
        (RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom)
        1 (op (puncturedProjection ℒ P ⁻¹ᵁ U)) 1
        (fun _ => laurentCoefficient ℒ P U a) := by
  simp only [localLaurentDifferential, localLaurentMap_C]

/-- The former function-level differential is the image of the genuine
one-form `da` under the full form-module comparison. -/
theorem localLaurentFormMap_d (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) (a : LaurentPolynomial (X.presheaf.obj (op U))) :
    localLaurentFormMap f ℒ P U s hs 1
        (CommRingCat.DeRham.basic (localLaurentStructure f U) 1 1 (fun _ => a)) =
      localLaurentDifferential f ℒ P U s hs a := by
  rw [localLaurentFormMap_basic, map_one]
  rfl

/-- The image of `dC(a)` is the differential of the pulled-back ordinary function. -/
theorem localLaurentFormMap_dC (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) (a : X.presheaf.obj (op U)) :
    localLaurentFormMap f ℒ P U s hs 1
        (CommRingCat.DeRham.basic (localLaurentStructure f U) 1 1
          (fun _ => LaurentPolynomial.C a)) =
      SheafOfModules.RingedSite.DeRham.basic
        (RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom)
        1 (op (puncturedProjection ℒ P ⁻¹ᵁ U)) 1
        (fun _ => laurentCoefficient ℒ P U a) := by
  rw [localLaurentFormMap_d, localLaurentDifferential_C]

/-- The Laurent coordinate differential is the actual tautological differential. -/
theorem localLaurentFormMap_dT (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) :
    localLaurentFormMap f ℒ P U s hs 1
        (CommRingCat.DeRham.basic (localLaurentStructure f U) 1 1
          (fun _ => LaurentPolynomial.T 1)) =
      SheafOfModules.RingedSite.DeRham.basic
        (RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom)
        1 (op (puncturedProjection ℒ P ⁻¹ᵁ U)) 1
        (fun _ => puncturedTautological ℒ P U s) := by
  rw [localLaurentFormMap_d, localLaurentDifferential_T]

/-- The inverse-coordinate differential is the differential of the actual inverse unit. -/
theorem localLaurentFormMap_dT_inv (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) :
    localLaurentFormMap f ℒ P U s hs 1
        (CommRingCat.DeRham.basic (localLaurentStructure f U) 1 1
          (fun _ => LaurentPolynomial.T (-1))) =
      SheafOfModules.RingedSite.DeRham.basic
        (RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom)
        1 (op (puncturedProjection ℒ P ⁻¹ᵁ U)) 1
        (fun _ => (localFrameUnit ℒ P U s hs)⁻¹.val) := by
  rw [localLaurentFormMap_d, localLaurentDifferential_T_inv]

/-- The image of `T⁻¹ dT` is the actual logarithmic tautological form, with
positive sign and the inverse belonging to the specified frame unit. -/
theorem localLaurentFormMap_dlog (U : X.Opens) (s : ℒ.val.obj (op U))
    (hs : IsLocalFrame ℒ U s) :
    localLaurentFormMap f ℒ P U s hs 1
        (CommRingCat.DeRham.basic (localLaurentStructure f U) 1
          (LaurentPolynomial.T (-1)) (fun _ => LaurentPolynomial.T 1)) =
      SheafOfModules.RingedSite.DeRham.basic
        (RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom)
        1 (op (puncturedProjection ℒ P ⁻¹ᵁ U))
        (localFrameUnit ℒ P U s hs)⁻¹.val (fun _ => puncturedTautological ℒ P U s) := by
  rw [localLaurentFormMap_basic, localLaurentMap_T_inv]
  simp only [localLaurentMap_T]
  rfl

/-- Actual scalar multiplication of a relative form by a tautological linear function. -/
def puncturedScalarAction (p : ℕ) (U : X.Opens)
    (a : (puncturedOpen ℒ P).toScheme.presheaf.obj
      (Opposite.op (puncturedProjection ℒ P ⁻¹ᵁ U)))
    (m : (RingedSpace.DeRham.form (puncturedProjection ℒ P ≫ f).toShHom p).val.obj
      (Opposite.op (puncturedProjection ℒ P ⁻¹ᵁ U))) :
    (puncturedAmbientForm f ℒ P p).obj.val.obj (Opposite.op U) := a • m

set_option backward.isDefEq.respectTransparency false in
/-- Restriction-compatible bilinear multiplication by linear functions. -/
def tautologicalBilinear (p : ℕ) :
    SheafOfModules.RingedSite.SectionBilinearMap.{u, u} X.sheaf
      (puncturedAmbientForm f ℒ P p).obj ℒ (puncturedAmbientForm f ℒ P p).obj where
  app U :=
    { toFun := fun m =>
        { toFun := fun s => puncturedScalarAction f ℒ P p U.unop
            (puncturedTautological ℒ P U.unop s) m
          map_add' := by
            intro s t
            simp only [puncturedScalarAction, puncturedTautological, totalTautological,
              map_add, add_smul]
          map_smul' := by sorry }
      map_add' := by
        intro m m'
        ext s
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
          puncturedScalarAction, smul_add]
      map_smul' := by sorry }
  naturality := by sorry

/-- Tensor descent of geometric multiplication; its section function is fixed above. -/
theorem tautologicalBilinear_apply (p : ℕ) (U : X.Opens)
    (m : (puncturedAmbientForm f ℒ P p).obj.val.obj (Opposite.op U))
    (s : ℒ.val.obj (Opposite.op U)) :
    (tautologicalBilinear f ℒ P p).app (Opposite.op U) m s =
      puncturedScalarAction f ℒ P p U (puncturedTautological ℒ P U s) m := rfl

/-- Tensor descent of geometric multiplication; its section function is fixed above. -/
def tautologicalMultiplication (p : ℕ) :
    (puncturedAmbientForm f ℒ P p).obj ⊗ ℒ ⟶
      (puncturedAmbientForm f ℒ P p).obj :=
  (tautologicalBilinear f ℒ P p).hom

/-- Geometric multiplication sends a pure tensor to multiplication by its linear function. -/
theorem tautologicalMultiplication_tensorSection (p : ℕ) (U : X.Opens)
    (m : (puncturedAmbientForm f ℒ P p).obj.val.obj (Opposite.op U))
    (s : ℒ.val.obj (Opposite.op U)) :
    (tautologicalMultiplication f ℒ P p).val.app (Opposite.op U)
        (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op U) m s) =
      puncturedScalarAction f ℒ P p U (puncturedTautological ℒ P U s) m :=
  SheafOfModules.RingedSite.SectionBilinearMap.hom_tensorSection.{u, u, u}
    (tautologicalBilinear f ℒ P p) (Opposite.op U) m s

/-- Away from the zero section, the tautological trivialization makes multiplication
invertible on all forms. This is a geometric theorem, not an input comparison assumption. -/
instance tautologicalMultiplication_isIso (p : ℕ) :
    IsIso (tautologicalMultiplication f ℒ P p) := by sorry

/-- The actual square of the punctured-open immersion over the base scheme. -/
theorem restrictionSquare :
    CommSq (puncturedOpen ℒ P).ι.toShHom
      (puncturedProjection ℒ P ≫ f).toShHom (P.π ≫ f).toShHom
      (𝟙 S : S ⟶ S).toShHom := by
  constructor
  change _ = _ ≫ 𝟙 _
  rw [Category.comp_id]
  rfl

/-- Pullback of forms along the open immersion, with the actual de Rham map on sections. -/
def openFormRestriction (p : ℕ) :
    RingedSpace.DeRham.form (P.π ≫ f).toShHom p ⟶
      (Scheme.Modules.pushforward (puncturedOpen ℒ P).ι).obj
        (RingedSpace.DeRham.form (puncturedProjection ℒ P ≫ f).toShHom p) where
  val :=
    { app := fun U => ModuleCat.ofHom (R := P.scheme.presheaf.obj U) (X :=
        (RingedSpace.DeRham.form (P.π ≫ f).toShHom p).val.obj U) (Y :=
        ((Scheme.Modules.pushforward (puncturedOpen ℒ P).ι).obj
          (RingedSpace.DeRham.form (puncturedProjection ℒ P ≫ f).toShHom p)).val.obj U) (show
        (RingedSpace.DeRham.form (P.π ≫ f).toShHom p).val.obj U →ₗ[
          P.scheme.presheaf.obj U]
        ((Scheme.Modules.pushforward (puncturedOpen ℒ P).ι).obj
          (RingedSpace.DeRham.form (puncturedProjection ℒ P ≫ f).toShHom p)).val.obj U from
        { toFun := fun m => ((RingedSpace.DeRham.map (restrictionSquare f ℒ P)).f p).val.app U m
          map_add' := by
            intro m m'
            exact (((RingedSpace.DeRham.map (restrictionSquare f ℒ P)).f p).val.app U).hom.map_add m m'
          map_smul' := by sorry })
      naturality := by sorry }

/-- Restriction from total-space to punctured-space forms, pushed forward to `X`. -/
def restrictionAlongPuncturedOpen (p : ℕ) :
    (totalAmbientForm f ℒ P p).obj ⟶ (puncturedAmbientForm f ℒ P p).obj :=
  (Scheme.Modules.pushforward P.π).map (openFormRestriction f ℒ P p) ≫
    (Scheme.Modules.pushforwardComp (puncturedOpen ℒ P).ι P.π).hom.app _

/-- On sections, open restriction is exactly the degreewise de Rham pullback. -/
theorem restrictionAlongPuncturedOpen_apply (p : ℕ) (U : X.Opens)
    (m : (totalAmbientForm f ℒ P p).obj.val.obj (Opposite.op U)) :
    (restrictionAlongPuncturedOpen f ℒ P p).val.app (Opposite.op U) m =
      ((RingedSpace.DeRham.map (restrictionSquare f ℒ P)).f p).val.app
        (Opposite.op (P.π ⁻¹ᵁ U)) m := rfl

/-- Left wedge by the logarithmic differential of a punctured-space unit, applied to a
pulled-back relative form. The differential is concretely the basic form `v⁻¹ dv`. -/
noncomputable def logarithmicWedgeSection (n : ℕ) (U : X.Opens)
    (v : ((puncturedOpen ℒ P).toScheme.presheaf.obj
      (op (puncturedProjection ℒ P ⁻¹ᵁ U)))ˣ)
    (ω : (RingedSpace.DeRham.term f.toLRSHom.toShHom n).val.obj (op U)) :
    (RingedSpace.DeRham.term (puncturedProjection ℒ P ≫ f).toLRSHom.toShHom (1 + n)).val.obj
      (op (puncturedProjection ℒ P ⁻¹ᵁ U)) :=
  let g := (puncturedProjection ℒ P ≫ f).toLRSHom.toShHom
  let V := op (puncturedProjection ℒ P ⁻¹ᵁ U)
  let dlogv := SheafOfModules.RingedSite.DeRham.basic
    (RingedSpace.DeRham.structureMap g) 1 V (v⁻¹).val (fun _ ↦ v.val)
  let pullω := ((RingedSpace.DeRham.map (deRhamSquare f ℒ P)).f n).val.app (op U) ω
  ((SheafOfModules.RingedSite.DeRham.wedgeComponent
    (RingedSpace.DeRham.structureMap g) 1 n).val.app V)
      (SheafOfModules.RingedSite.tensorSection
        (RingedSpace.DeRham.coefficients g) V dlogv pullω)

/-- The existing logarithmic wedge uses precisely the image of `T⁻¹ dT`
under the full Laurent form comparison as its left factor. -/
theorem logarithmicWedgeSection_localLaurentFormMap (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (ω : (RingedSpace.DeRham.term f.toShHom n).val.obj (op U)) :
    logarithmicWedgeSection f ℒ P n U (localFrameUnit ℒ P U s hs) ω =
      ((SheafOfModules.RingedSite.DeRham.wedgeComponent
        (RingedSpace.DeRham.structureMap (puncturedProjection ℒ P ≫ f).toShHom)
        1 n).val.app (op (puncturedProjection ℒ P ⁻¹ᵁ U)))
        (SheafOfModules.RingedSite.tensorSection
          (RingedSpace.DeRham.coefficients (puncturedProjection ℒ P ≫ f).toShHom)
          (op (puncturedProjection ℒ P ⁻¹ᵁ U))
          (localLaurentFormMap f ℒ P U s hs 1
            (CommRingCat.DeRham.basic (localLaurentStructure f U) 1
              (LaurentPolynomial.T (-1)) (fun _ => LaurentPolynomial.T 1)))
          (((RingedSpace.DeRham.map (deRhamSquare f ℒ P)).f n).val.app (op U) ω)) := by
  rw [localLaurentFormMap_dlog]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The specified frame assembles ordinary sections with the logarithmic
factor on the left. This function is defined on genuine sheaf sections in every
positive degree, before any claim about its homogeneous image. -/
def frameZeroAssembly (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (x : (RingedSpace.DeRham.form f.toShHom (n + 1)).val.obj (op U) ×
      (RingedSpace.DeRham.form f.toShHom n).val.obj (op U)) :
    (puncturedAmbientForm f ℒ P (n + 1)).obj.val.obj (op U) :=
  (show (puncturedAmbientForm f ℒ P (n + 1)).obj.val.obj (op U) from
    ((RingedSpace.DeRham.map (deRhamSquare f ℒ P)).f (n + 1)).val.app (op U) x.1) +
    (by
      change (RingedSpace.DeRham.term (puncturedProjection ℒ P ≫ f).toShHom
        (n + 1)).val.obj (op (puncturedProjection ℒ P ⁻¹ᵁ U))
      exact (Nat.add_comm 1 n) ▸
        logarithmicWedgeSection f ℒ P n U (localFrameUnit ℒ P U s hs) x.2)

/-- Linearity of the explicit sheaf-section assembly over ordinary functions.
No splitting or inverse is a hypothesis. -/
theorem frameZeroAssembly_linear (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s) :
    (∀ x y, frameZeroAssembly f ℒ P n U s hs (x + y) =
      frameZeroAssembly f ℒ P n U s hs x + frameZeroAssembly f ℒ P n U s hs y) ∧
    (∀ (a : X.presheaf.obj (op U)) x,
      frameZeroAssembly f ℒ P n U s hs (a • x) =
        a • frameZeroAssembly f ℒ P n U s hs x) := by
  sorry

/-- Restriction uses the restricted specified frame and actual sheaf maps. -/
theorem frameZeroAssembly_restrict (n : ℕ) {U V : X.Opens} (h : V ≤ U)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (x : (RingedSpace.DeRham.form f.toShHom (n + 1)).val.obj (op U) ×
      (RingedSpace.DeRham.form f.toShHom n).val.obj (op U)) :
    (puncturedAmbientForm f ℒ P (n + 1)).obj.val.map (homOfLE h).op
        (frameZeroAssembly f ℒ P n U s hs x) =
      frameZeroAssembly f ℒ P n V (ℒ.val.map (homOfLE h).op s)
        (IsLocalFrame.restrict ℒ hs h)
        ((RingedSpace.DeRham.form f.toShHom (n + 1)).val.map (homOfLE h).op x.1,
          (RingedSpace.DeRham.form f.toShHom n).val.map (homOfLE h).op x.2) := by
  sorry

/-- The genuine geometric differential has matrix `(d,-d)` in this frame.
In particular the second component is not assigned a new differential. -/
theorem frameZeroAssembly_d (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (x : (RingedSpace.DeRham.form f.toShHom (n + 1)).val.obj (op U) ×
      (RingedSpace.DeRham.form f.toShHom n).val.obj (op U)) :
    (RingedSpace.DeRham.d (puncturedProjection ℒ P ≫ f).toShHom (n + 1)).val.app
        (op (puncturedProjection ℒ P ⁻¹ᵁ U)) (frameZeroAssembly f ℒ P n U s hs x) =
      frameZeroAssembly f ℒ P (n + 1) U s hs
        ((RingedSpace.DeRham.d f.toShHom (n + 1)).val.app (op U) x.1,
          -(RingedSpace.DeRham.d f.toShHom n).val.app (op U) x.2) := by
  sorry

/-- A splitting into an ambient complex is normalized by actual tautological `s⁻¹ ds`.
This property is defined before presentations and does not assume a local decomposition. -/
def IsLogarithmicWedge
    (K : CochainComplex (Modules f.toLRSHom.toShHom) ℤ)
    (ι : K ⟶ pushedForwardDeRham f ℒ P)
    (w : ∀ (q p : ℤ) (h_qp : q = p + (-1 : ℤ)) (x : X)
      (s : RingedSpace.stalkModuleCat ℒ x) (hs : IsStalkGenerator ℒ x s),
        (stalkFunctor f x).obj ((ordinaryComplex f).X q) ⟶
          (stalkFunctor f x).obj (K.X p)) : Prop :=
  ∀ (n : ℕ) (U : X.Opens) (x : X) (hx : x ∈ U)
    (s : ℒ.val.obj (op U))
    (hs : IsStalkGenerator ℒ x (TopCat.Presheaf.germ ℒ.val.presheaf U x hx s))
    (v : ((puncturedOpen ℒ P).toScheme.presheaf.obj
      (op (puncturedProjection ℒ P ⁻¹ᵁ U)))ˣ),
    v.val = puncturedTautological ℒ P U s →
    ∀ (ω : (RingedSpace.DeRham.term f.toLRSHom.toShHom n).val.obj (op U)),
      let q : ℤ := n
      let p : ℤ := (1 + n : ℕ)
      let e := (RingedSpace.DeRham.complex f.toLRSHom.toShHom).extendXIso
        embeddingUpNat (show embeddingUpNat.f n = q from rfl)
      let eP := ((RingedSpace.DeRham.pushforwardComplex (deRhamSquare f ℒ P)).obj
        (RingedSpace.DeRham.complex (puncturedProjection ℒ P ≫ f).toLRSHom.toShHom)).extendXIso
          embeddingUpNat (show embeddingUpNat.f (1 + n) = p from rfl)
      ((stalkFunctor f x).map (ι.f p)).hom
        ((w q p (by dsimp [q, p]; omega) x
          (TopCat.Presheaf.germ ℒ.val.presheaf U x hx s) hs).hom
            (TopCat.Presheaf.germ ((ordinaryComplex f).X q).val.presheaf U x hx
              (e.inv.val.app (op U) ω))) =
        TopCat.Presheaf.germ ((pushedForwardDeRham f ℒ P).X p).val.presheaf U x hx
          (eP.inv.val.app (op U) (logarithmicWedgeSection f ℒ P n U v ω))


end AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle
