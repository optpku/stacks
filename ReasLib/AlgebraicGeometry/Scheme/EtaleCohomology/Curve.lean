module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf.LocallyRinged
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Picard.Cohomology
public import ReasLib.Algebra.Category.Ring.Sheaf.Units.Map
import all ReasLib.Algebra.Category.Ring.Sheaf.Units
import all ReasLib.Algebra.Category.Ring.Sheaf.Units.Map
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.Group
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.CommRing
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Kummer
public import ReasLib.AlgebraicGeometry.Scheme.EtaleCohomology.KummerPicardQuotient
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Curve
public import ReasLib.CategoryTheory.Sites.Cohomology.UniverseComparison


@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.AssociatedModule
open AlgebraicGeometry.RelativePicard
open SheafOfModules.RingedSite

noncomputable section
namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]
variable (X : SchemeOverField k) [Curve X] [Smooth X.hom] [Projective X.hom]
variable (n : ℕ)
variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1} (Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})]

/-- The identity étale morphism, used as the terminal object for degree-zero comparison. -/
noncomputable def etaleCohomologyTerminal : X.left.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance

/-- The identity étale morphism is terminal in the small étale site. -/
noncomputable def etaleCohomologyTerminalIsTerminal :
    IsTerminal (etaleCohomologyTerminal X) :=
  MorphismProperty.Over.mkIdTerminal @Etale X.left

omit [IsAlgClosed k] in
/-- Scalar extension on global sections of a connected reduced proper scheme over an
algebraically closed field is invertible. This names the geometric descent obligation. -/
theorem rootsH0ScalarMap_isIso [IsAlgClosed k]
    (Y : SchemeOverField k) [IsReduced Y.left] [ConnectedSpace Y.left]
    [IsProper Y.hom] :
    IsIso (CommRingCat.ofHom (Scheme.Hom.globalSectionsMap Y.hom)) := sorry

/-- The scalar isomorphism uses the specified structure map, so its inverse is unique. -/
noncomputable def rootsH0ScalarIso
    (Y : SchemeOverField k) [IsReduced Y.left] [ConnectedSpace Y.left]
    [IsProper Y.hom] : CommRingCat.of k ≅ CommRingCat.of Γ(Y.left, ⊤) :=
  letI := rootsH0ScalarMap_isIso Y
  asIso (CommRingCat.ofHom (Scheme.Hom.globalSectionsMap Y.hom))

/-- The unit obtained by evaluating a degree-zero Kummer class at the terminal object. -/
noncomputable def rootsH0GlobalUnit
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0) : Γ(X.left, ⊤)ˣ :=
  let rootSection := Sheaf.H.equiv₀
    (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n)
    (etaleCohomologyTerminalIsTerminal X) x
  let unitSection := CategoryTheory.Sheaf.unitsAddSheafUnit
    (smallCommStructureSheaf .etale X.left)
    ((kernel.ι (CategoryTheory.Sheaf.unitsNsmul
      (smallCommStructureSheaf .etale X.left) n)).hom.app
        (op (etaleCohomologyTerminal X)) rootSection)
  Units.map
    (ULift.ringEquiv : ULift.{u + 1, u} Γ(X.left, ⊤) ≃+* Γ(X.left, ⊤)).toMonoidHom
    unitSection

/-- Scalar descent of the evaluated unit along the canonical global-sections isomorphism. -/
noncomputable def rootsH0BaseValue
    [IsAlgClosed k] [IsReduced X.left] [ConnectedSpace X.left] [IsProper X.hom]
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0) : k :=
  (rootsH0ScalarIso X).inv.hom (rootsH0GlobalUnit X n x).val

/-- Descending a global unit and extending it again recovers its value. -/
theorem rootsH0BaseValue_spec
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0) :
    Scheme.Hom.globalSectionsMap X.hom (rootsH0BaseValue X n x) =
      (rootsH0GlobalUnit X n x).val := by
  exact ConcreteCategory.congr_hom (rootsH0ScalarIso X).inv_hom_id _

/-- The evaluated Kummer class descends to a unit of the base field. -/
theorem rootsH0BaseValue_isUnit
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0) :
    IsUnit (rootsH0BaseValue X n x) := by
  exact (rootsH0GlobalUnit X n x).isUnit.map (rootsH0ScalarIso X).inv.hom

/-- The descended unit satisfies the defining `n`th-root equation. -/
theorem rootsH0BaseUnit_pow
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0) :
    Units.mk0 (rootsH0BaseValue X n x)
      (rootsH0BaseValue_isUnit X n x).ne_zero ^ n = 1 := sorry

/-- The canonical forward function from degree-zero Kummer cohomology to base-field roots of
unity. -/
noncomputable def rootsH0ComparisonFunction
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0) :
    Additive (rootsOfUnity n k) :=
  Additive.ofMul
    ⟨Units.mk0 (rootsH0BaseValue X n x) (rootsH0BaseValue_isUnit X n x).ne_zero,
      rootsH0BaseUnit_pow X n x⟩

/-- The degree-zero Kummer comparison preserves addition. -/
theorem rootsH0ComparisonFunction_add
    (x y : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0) :
    rootsH0ComparisonFunction X n (x + y) =
      rootsH0ComparisonFunction X n x + rootsH0ComparisonFunction X n y := sorry

/-- The constant unit section associated to a root in the base field. -/
noncomputable def rootsH0ConstantUnitSection (x : Additive (rootsOfUnity n k)) :
    (CategoryTheory.Sheaf.unitsAddSheaf (smallCommStructureSheaf .etale X.left)).1.obj
      (op (etaleCohomologyTerminal X)) :=
  CategoryTheory.Sheaf.unitsAddSheafSection _
    (Units.map
      ((ULift.ringEquiv : ULift.{u + 1, u} Γ(X.left, ⊤) ≃+* Γ(X.left, ⊤)).symm.toMonoidHom.comp
        (Scheme.Hom.globalSectionsMap X.hom).toMonoidHom) (Additive.toMul x).val)

/-- Constant roots lie in the sectionwise Kummer kernel. -/
theorem rootsH0ConstantUnitSection_mem_kernel (x : Additive (rootsOfUnity n k)) :
    ((CategoryTheory.Sheaf.unitsNsmul (smallCommStructureSheaf .etale X.left) n).hom.app
      (op (etaleCohomologyTerminal X))) (rootsH0ConstantUnitSection X n x) = 0 := by
  rw [CategoryTheory.Sheaf.unitsNsmul_app]
  let f : k →* ULift.{u + 1, u} Γ(X.left, ⊤) :=
    (ULift.ringEquiv : ULift.{u + 1, u} Γ(X.left, ⊤) ≃+* Γ(X.left, ⊤)).symm.toMonoidHom.comp
      (Scheme.Hom.globalSectionsMap X.hom).toMonoidHom
  change Additive.ofMul ((Units.map f (Additive.toMul x).val) ^ n) =
    Additive.ofMul (1 : (ULift.{u + 1, u} Γ(X.left, ⊤))ˣ)
  apply congrArg Additive.ofMul
  rw [← map_pow, show (Additive.toMul x).val ^ n = 1 from (Additive.toMul x).property,
    map_one]

/-- The explicit inverse sends a base-field root to its constant section, then to H⁰. -/
noncomputable def rootsH0ComparisonInverseFunction (x : Additive (rootsOfUnity n k)) :
    (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0 :=
  let E := sheafToPresheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1} ⋙
    (evaluation X.left.Etaleᵒᵖ AddCommGrpCat.{u + 1}).obj (op (etaleCohomologyTerminal X))
  let f := CategoryTheory.Sheaf.unitsNsmul (smallCommStructureSheaf .etale X.left) n
  (Sheaf.H.equiv₀ _ (etaleCohomologyTerminalIsTerminal X)).symm
    ((PreservesKernel.iso E f).inv
      ((AddCommGrpCat.kernelIsoKer (E.map f)).inv
        ⟨rootsH0ConstantUnitSection X n x, rootsH0ConstantUnitSection_mem_kernel X n x⟩))

/-- The constant-section map is a left inverse to scalar descent. -/
theorem rootsH0ComparisonInverseFunction_leftInverse
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0) :
    rootsH0ComparisonInverseFunction X n
        (rootsH0ComparisonFunction X n x) = x := sorry

/-- Scalar descent recovers the input constant root. -/
theorem rootsH0ComparisonInverseFunction_rightInverse
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : Additive (rootsOfUnity n k)) :
    rootsH0ComparisonFunction X n
        (rootsH0ComparisonInverseFunction X n x) = x := sorry

/-- Compatibility with the former inverse-function presentation. -/
theorem rootsH0ComparisonFunction_leftInverse
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0) :
    Function.invFun (rootsH0ComparisonFunction X n)
        (rootsH0ComparisonFunction X n x) = x := by
  exact Function.leftInverse_invFun
    (Function.LeftInverse.injective
      (rootsH0ComparisonInverseFunction_leftInverse X n h_pos h_n)) x

/-- Compatibility with the former inverse-function presentation. -/
theorem rootsH0ComparisonFunction_rightInverse
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) (x : Additive (rootsOfUnity n k)) :
    rootsH0ComparisonFunction X n
        (Function.invFun (rootsH0ComparisonFunction X n) x) = x := by
  exact Function.rightInverse_invFun
    (Function.RightInverse.surjective
      (rootsH0ComparisonInverseFunction_rightInverse X n h_pos h_n)) x

/-- for a smooth projective curve over an algebraically closed
field and an invertible positive integer `n`, `H^0(X, μₙ)` is identified with
the additive presentation of `rootsOfUnity n k`. -/
noncomputable def etaleCohomology_rootsOfUnity_h0
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    ((Sheaf.functorH X.left.smallEtaleTopology 0).obj
        (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
          (smallCommStructureSheaf .etale X.left) n)) ≃+
      Additive (rootsOfUnity n k) where
  toFun := rootsH0ComparisonFunction X n
  invFun := rootsH0ComparisonInverseFunction X n
  left_inv := rootsH0ComparisonInverseFunction_leftInverse X n h_pos h_n
  right_inv := rootsH0ComparisonInverseFunction_rightInverse X n h_pos h_n
  map_add' := rootsH0ComparisonFunction_add X n

/-- The forward map of the canonical degree-zero comparison is evaluation at the small étale
terminal object followed by descent along the global-sections map. -/
theorem etaleCohomology_rootsOfUnity_h0_apply
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0) :
    etaleCohomology_rootsOfUnity_h0 X n h_pos h_n x =
      rootsH0ComparisonFunction X n x := rfl

/-- The inverse of the degree-zero comparison is the explicit constant-section map. -/
theorem etaleCohomology_rootsOfUnity_h0_symm_apply
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) (x : Additive (rootsOfUnity n k)) :
    (etaleCohomology_rootsOfUnity_h0 X n h_pos h_n).symm x =
      rootsH0ComparisonInverseFunction X n x := rfl

/-- An invertible scheme module remains invertible after passage to the small étale site. -/
theorem smallEtaleAssociatedModule_isInvertible
    (L : X.left.Modules) [MonoidalCategory.isInvertibleObject L] :
    MonoidalCategory.isInvertibleObject (smallComm .etale X.left L) := sorry


/-- The canonical function from scheme Picard classes to Picard classes on the small étale
ringed site. Its inverse component is the associated module of the inverse input class;
no inverse object is extracted from `smallEtaleAssociatedModule_isInvertible`. -/
noncomputable def schemePicardToSmallEtalePicardFunction
    (x : X.left.PicardGroup) :
    SheafOfModules.RingedSite.PicardGroup X.left.smallEtaleTopology
      (smallCommStructureSheaf .etale X.left) :=
  letI : Scheme.Modules.Invertible (Scheme.PicardGroup.repr x) :=
    MonoidalCategory.PicardGroup.reprIsInvertible x
  letI : (Scheme.PicardGroup.repr x).IsQuasicoherent :=
    Scheme.Modules.Invertible.instIsQuasicoherent _
  letI : Scheme.Modules.Invertible (Scheme.PicardGroup.repr (-x)) :=
    MonoidalCategory.PicardGroup.reprIsInvertible (-x)
  letI : (Scheme.PicardGroup.repr (-x)).IsQuasicoherent :=
    Scheme.Modules.Invertible.instIsQuasicoherent _
  letI : MonoidalCategory.isInvertibleObject
      (smallComm .etale X.left (Scheme.PicardGroup.repr x)) :=
    smallEtaleAssociatedModule_isInvertible X _
  letI : MonoidalCategory.isInvertibleObject
      (smallComm .etale X.left (Scheme.PicardGroup.repr (-x))) :=
    smallEtaleAssociatedModule_isInvertible X _
  Additive.ofMul <| Units.mk
    (toSkeleton (smallComm .etale X.left (Scheme.PicardGroup.repr x)))
    (toSkeleton (smallComm .etale X.left (Scheme.PicardGroup.repr (-x))))
    (by sorry) (by sorry)

/-- The small-étale Picard comparison sends the neutral class to the neutral class. -/
theorem schemePicardToSmallEtalePicardFunction_zero :
    schemePicardToSmallEtalePicardFunction X 0 = 0 := sorry

/-- The small-étale Picard comparison respects addition. -/
theorem schemePicardToSmallEtalePicardFunction_add
    (x y : X.left.PicardGroup) :
    schemePicardToSmallEtalePicardFunction X (x + y) =
      schemePicardToSmallEtalePicardFunction X x +
        schemePicardToSmallEtalePicardFunction X y := sorry

omit [IsAlgClosed k] [Curve X] [Smooth X.hom] [Projective X.hom]
  [HasExt.{u + 1} (Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})] in
/-- Étale descent for invertible modules makes the canonical Picard comparison bijective. -/
theorem schemePicardToSmallEtalePicardFunction_bijective :
    Function.Bijective (schemePicardToSmallEtalePicardFunction X) := sorry

/-- The specified descent map on Picard groups, lifted to a common universe. -/
noncomputable def schemePicardToSmallEtalePicardHom :
    ULift.{u + 2} X.left.PicardGroup ⟶
      SheafOfModules.RingedSite.PicardGroup X.left.smallEtaleTopology
        (smallCommStructureSheaf .etale X.left) :=
  TypeCat.ofHom fun x => schemePicardToSmallEtalePicardFunction X x.down

omit [IsAlgClosed k] [Curve X] [Smooth X.hom] [Projective X.hom]
  [HasExt.{u + 1} (Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})] in
/-- Descent inverts this specified map, so the inverse is unique. -/
theorem schemePicardToSmallEtalePicardHom_isIso :
    IsIso (schemePicardToSmallEtalePicardHom X) := by
  apply (CategoryTheory.isIso_iff_bijective _).2
  constructor
  · intro x y h
    apply ULift.ext
    exact (schemePicardToSmallEtalePicardFunction_bijective X).1 h
  · intro y
    obtain ⟨x, hx⟩ := (schemePicardToSmallEtalePicardFunction_bijective X).2 y
    exact ⟨ULift.up x, hx⟩

/-- The inverse of the canonical descent map on Picard groups. -/
noncomputable def smallEtalePicardDescentFunction :
    SheafOfModules.RingedSite.PicardGroup X.left.smallEtaleTopology
      (smallCommStructureSheaf .etale X.left) → X.left.PicardGroup := by
  letI := schemePicardToSmallEtalePicardHom_isIso X
  exact fun x => (inv (schemePicardToSmallEtalePicardHom X) x).down

omit [IsAlgClosed k] [Curve X] [Smooth X.hom] [Projective X.hom]
  [HasExt.{u + 1} (Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})] in
/-- Descent recovers the given small-étale Picard class. -/
theorem schemePicard_smallEtalePicardDescent
    (x : SheafOfModules.RingedSite.PicardGroup X.left.smallEtaleTopology
      (smallCommStructureSheaf .etale X.left)) :
    schemePicardToSmallEtalePicardFunction X (smallEtalePicardDescentFunction X x) = x := by
  letI := schemePicardToSmallEtalePicardHom_isIso X
  exact ConcreteCategory.congr_hom
    (IsIso.inv_hom_id (schemePicardToSmallEtalePicardHom X)) x

omit [IsAlgClosed k] [Curve X] [Smooth X.hom] [Projective X.hom]
  [HasExt.{u + 1} (Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})] in
/-- Passing a scheme Picard class to the étale site and descending recovers it. -/
theorem smallEtalePicardDescent_schemePicard (x : X.left.PicardGroup) :
    smallEtalePicardDescentFunction X (schemePicardToSmallEtalePicardFunction X x) = x := by
  letI := schemePicardToSmallEtalePicardHom_isIso X
  have h := ConcreteCategory.congr_hom
    (IsIso.hom_inv_id (schemePicardToSmallEtalePicardHom X))
    (show ULift.{u + 2} X.left.PicardGroup from ULift.up x)
  exact congrArg (fun y : ULift.{u + 2} X.left.PicardGroup => y.down) h

/-- The Picard class underlying a first Kummer cohomology class. -/
noncomputable def rootsH1PicardClassFunction
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 1) : X.left.PicardGroup :=
  smallEtalePicardDescentFunction X
    (PicardGroup.associatedClass (smallCommStructureSheaf .etale X.left)
      (CategoryTheory.Sheaf.Torsor.Cohomology.inverseClassMap
        (CategoryTheory.Sheaf.unitsAddSheaf (smallCommStructureSheaf .etale X.left))
        (Sheaf.H.map
          (kernel.ι (CategoryTheory.Sheaf.unitsNsmul
            (smallCommStructureSheaf .etale X.left) n)) 1 x)))

omit [IsAlgClosed k] [Curve X] [Smooth X.hom] [Projective X.hom] in
/-- The underlying Picard class maps to the image of the Kummer class in `H¹(Gₘ)`. -/
theorem rootsH1PicardClassFunction_spec
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 1) :
    PicardGroup.cohomologyClass (smallCommStructureSheaf .etale X.left)
        (schemePicardToSmallEtalePicardFunction X (rootsH1PicardClassFunction X n x)) =
      Sheaf.H.map (kernel.ι (CategoryTheory.Sheaf.unitsNsmul
        (smallCommStructureSheaf .etale X.left) n)) 1 x := by
  unfold rootsH1PicardClassFunction
  rw [schemePicard_smallEtalePicardDescent]
  rw [PicardGroup.cohomologyClass_apply, PicardGroup.generatorTorsorClass_associatedClass]
  exact CategoryTheory.Sheaf.Torsor.Cohomology.classMap_inverseClassMap
    (CategoryTheory.Sheaf.unitsAddSheaf (smallCommStructureSheaf .etale X.left))
    (Sheaf.H.map (kernel.ι (CategoryTheory.Sheaf.unitsNsmul
      (smallCommStructureSheaf .etale X.left) n)) 1 x)

/-- The Picard class underlying a first Kummer class has degree zero. -/
theorem rootsH1PicardClassFunction_mem_degreeZero
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 1) :
    rootsH1PicardClassFunction X n x ∈ degreeZeroClasses X := sorry

/-- The degree-zero Picard class underlying a first Kummer class is killed by `n`. -/
theorem rootsH1PicardClassFunction_mem_torsion
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 1) :
    (⟨rootsH1PicardClassFunction X n x,
        rootsH1PicardClassFunction_mem_degreeZero X n h_pos h_n x⟩ :
      degreeZeroClasses X) ∈
        AddSubgroup.torsionBy (degreeZeroClasses X) (n : ℤ) := sorry

/-- The canonical forward function from first Kummer cohomology to degree-zero Picard
`n`-torsion. -/
noncomputable def rootsH1ComparisonFunction
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 1) :
    AddSubgroup.torsionBy (degreeZeroClasses X) (n : ℤ) :=
  ⟨⟨rootsH1PicardClassFunction X n x,
      rootsH1PicardClassFunction_mem_degreeZero X n h_pos h_n x⟩,
    rootsH1PicardClassFunction_mem_torsion X n h_pos h_n x⟩

/-- The first Kummer comparison preserves addition. -/
theorem rootsH1ComparisonFunction_add
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x y : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 1) :
    rootsH1ComparisonFunction X n h_pos h_n (x + y) =
      rootsH1ComparisonFunction X n h_pos h_n x +
        rootsH1ComparisonFunction X n h_pos h_n y := sorry

/-- The specified first Kummer comparison, regarded as a morphism of types.
Its additivity is `rootsH1ComparisonFunction_add`. -/
noncomputable def rootsH1ComparisonHom (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 1 ⟶
      AddSubgroup.torsionBy (degreeZeroClasses X) (n : ℤ) :=
  TypeCat.ofHom (rootsH1ComparisonFunction X n h_pos h_n)

/-- Kummer exactness and surjectivity of the power map on the algebraically closed
base field make the specified comparison invertible. -/
theorem rootsH1ComparisonHom_isIso (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    IsIso (rootsH1ComparisonHom X n h_pos h_n) := sorry

/-- The unique inverse of the specified Kummer-to-Picard homomorphism. -/
noncomputable def rootsH1ComparisonInverseFunction
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    AddSubgroup.torsionBy (degreeZeroClasses X) (n : ℤ) →
      (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
        (smallCommStructureSheaf .etale X.left) n).H 1 := by
  letI := rootsH1ComparisonHom_isIso X n h_pos h_n
  exact fun x => (inv (rootsH1ComparisonHom X n h_pos h_n)) x

/-- The specified inverse recovers the input Kummer class. -/
theorem rootsH1ComparisonInverseFunction_leftInverse
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 1) :
    rootsH1ComparisonInverseFunction X n h_pos h_n
      (rootsH1ComparisonFunction X n h_pos h_n x) = x := by
  letI := rootsH1ComparisonHom_isIso X n h_pos h_n
  have h := ConcreteCategory.congr_hom
    (IsIso.hom_inv_id (rootsH1ComparisonHom X n h_pos h_n)) x
  simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply,
    rootsH1ComparisonInverseFunction, rootsH1ComparisonHom, TypeCat.hom_ofHom,
    TypeCat.Fun.mk_apply] using h

/-- The specified inverse recovers the input torsion Picard class. -/
theorem rootsH1ComparisonInverseFunction_rightInverse
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : AddSubgroup.torsionBy (degreeZeroClasses X) (n : ℤ)) :
    rootsH1ComparisonFunction X n h_pos h_n
      (rootsH1ComparisonInverseFunction X n h_pos h_n x) = x := by
  letI := rootsH1ComparisonHom_isIso X n h_pos h_n
  have h := ConcreteCategory.congr_hom
    (IsIso.inv_hom_id (rootsH1ComparisonHom X n h_pos h_n)) x
  simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply,
    rootsH1ComparisonInverseFunction, rootsH1ComparisonHom, TypeCat.hom_ofHom,
    TypeCat.Fun.mk_apply] using h

/-- The inverse-function presentation is a left inverse to the first Kummer comparison. -/
theorem rootsH1ComparisonFunction_leftInverse
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 1) :
    Function.invFun (rootsH1ComparisonFunction X n h_pos h_n)
        (rootsH1ComparisonFunction X n h_pos h_n x) = x := by
  exact Function.leftInverse_invFun
    (Function.LeftInverse.injective
      (rootsH1ComparisonInverseFunction_leftInverse X n h_pos h_n)) x

/-- The inverse-function presentation is a right inverse to the first Kummer comparison. -/
theorem rootsH1ComparisonFunction_rightInverse
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : AddSubgroup.torsionBy (degreeZeroClasses X) (n : ℤ)) :
    rootsH1ComparisonFunction X n h_pos h_n
        (Function.invFun (rootsH1ComparisonFunction X n h_pos h_n) x) = x := by
  exact Function.rightInverse_invFun
    (Function.RightInverse.surjective
      (rootsH1ComparisonInverseFunction_rightInverse X n h_pos h_n)) x

/-- in degree one, étale cohomology with coefficients in
`μₙ` is identified with the `n`-torsion of the degree-zero Picard subgroup. -/
noncomputable def etaleCohomology_rootsOfUnity_h1
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    ((Sheaf.functorH X.left.smallEtaleTopology 1).obj
        (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
          (smallCommStructureSheaf .etale X.left) n)) ≃+
      AddSubgroup.torsionBy (degreeZeroClasses X) (n : ℤ) where
  toFun := rootsH1ComparisonFunction X n h_pos h_n
  invFun := rootsH1ComparisonInverseFunction X n h_pos h_n
  left_inv := rootsH1ComparisonInverseFunction_leftInverse X n h_pos h_n
  right_inv := rootsH1ComparisonInverseFunction_rightInverse X n h_pos h_n
  map_add' := rootsH1ComparisonFunction_add X n h_pos h_n

/-- The forward map of the canonical degree-one comparison is the Kummer-to-Picard map. -/
theorem etaleCohomology_rootsOfUnity_h1_apply
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 1) :
    etaleCohomology_rootsOfUnity_h1 X n h_pos h_n x =
      rootsH1ComparisonFunction X n h_pos h_n x := rfl


/-- The inverse of the public H¹ comparison is the unique inverse of the specified
Kummer-to-Picard homomorphism. -/
theorem etaleCohomology_rootsOfUnity_h1_symm_apply
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : AddSubgroup.torsionBy (degreeZeroClasses X) (n : ℤ)) :
    (etaleCohomology_rootsOfUnity_h1 X n h_pos h_n).symm x =
      rootsH1ComparisonInverseFunction X n h_pos h_n x := rfl

/-- Invertibility of `n` over the base field gives invertibility of its image in global
sections. -/
theorem natCast_isUnit_globalSections (h_n : IsUnit (n : k)) :
    IsUnit (n : Γ(X.left, ⊤)) := by
  simpa only [map_natCast] using h_n.map (Scheme.Hom.globalSectionsMap X.hom)

/-- The additive scheme Picard-to-unit-cohomology comparison. -/
noncomputable def schemePicardCohomologyHom :
    X.left.PicardGroup →+
      (CategoryTheory.Sheaf.unitsAddSheaf (smallCommStructureSheaf .etale X.left)).H 1 :=
  (PicardGroup.cohomologyClass (smallCommStructureSheaf .etale X.left)).comp
    { toFun := schemePicardToSmallEtalePicardFunction X
      map_zero' := schemePicardToSmallEtalePicardFunction_zero X
      map_add' := schemePicardToSmallEtalePicardFunction_add X }

/-- Both canonical Picard comparisons are bijective. -/
theorem schemePicardCohomologyHom_bijective :
    Function.Bijective (schemePicardCohomologyHom X) :=
  (PicardGroup.cohomologyClass_bijective (smallCommStructureSheaf .etale X.left)).comp
    (schemePicardToSmallEtalePicardFunction_bijective X)

/-- The Kummer connecting function from scheme Picard classes to second Kummer cohomology. -/
noncomputable def kummerPicardBoundaryFunction
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : X.left.PicardGroup) :
    (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 2 :=
  let hKummer := kummerSequence_smallEtale_shortExact X.left n h_pos
    (natCast_isUnit_globalSections X n h_n)
  hKummer.extClass.postcomp
    ((constantSheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
    (AddCommGrpCat.of (ULift.{u + 1} ℤ))) (rfl : 1 + 1 = 2)
    (PicardGroup.cohomologyClass
      (smallCommStructureSheaf .etale X.left)
      (schemePicardToSmallEtalePicardFunction X x))

/-- The Kummer boundary sends the neutral Picard class to zero. -/
theorem kummerPicardBoundaryFunction_zero
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    kummerPicardBoundaryFunction X n h_pos h_n 0 = 0 := by
  exact map_zero ((KummerPicardQuotient.boundary
    (smallCommStructureSheaf .etale X.left) n
    (kummerSequence_smallEtale_shortExact X.left n h_pos
      (natCast_isUnit_globalSections X n h_n))).comp (schemePicardCohomologyHom X))

/-- The Kummer boundary respects addition of Picard classes. -/
theorem kummerPicardBoundaryFunction_add
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x y : X.left.PicardGroup) :
    kummerPicardBoundaryFunction X n h_pos h_n (x + y) =
      kummerPicardBoundaryFunction X n h_pos h_n x +
        kummerPicardBoundaryFunction X n h_pos h_n y := by
  exact map_add ((KummerPicardQuotient.boundary
    (smallCommStructureSheaf .etale X.left) n
    (kummerSequence_smallEtale_shortExact X.left n h_pos
      (natCast_isUnit_globalSections X n h_n))).comp (schemePicardCohomologyHom X)) x y

/-- The Kummer boundary as an additive homomorphism. -/
noncomputable def kummerPicardBoundaryHom (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    X.left.PicardGroup →+
      (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
        (smallCommStructureSheaf .etale X.left) n).H 2 where
  toFun := kummerPicardBoundaryFunction X n h_pos h_n
  map_zero' := kummerPicardBoundaryFunction_zero X n h_pos h_n
  map_add' := kummerPicardBoundaryFunction_add X n h_pos h_n

/-- Multiples of Picard classes. -/
def curvePicardNsmulSubgroup : AddSubgroup X.left.PicardGroup :=
  KummerPicardQuotient.nsmulSubgroup X.left.PicardGroup n

/-- The Picard group modulo `n`, with its canonical quotient data. -/
abbrev curvePicardModN := X.left.PicardGroup ⧸ curvePicardNsmulSubgroup X n

/-- Kummer exactness makes the boundary descend to Picard classes modulo `n`. -/
theorem kummerPicardBoundaryHom_nsmulSubgroup_le_ker
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    curvePicardNsmulSubgroup X n ≤ (kummerPicardBoundaryHom X n h_pos h_n).ker :=
  KummerPicardQuotient.nsmulSubgroup_le_ker (smallCommStructureSheaf .etale X.left) n
    (kummerSequence_smallEtale_shortExact X.left n h_pos
      (natCast_isUnit_globalSections X n h_n)) (schemePicardCohomologyHom X)

/-- The induced boundary homomorphism is the canonical quotient lift. -/
noncomputable def kummerPicardBoundaryQuotientHom
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    curvePicardModN X n →+
      (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
        (smallCommStructureSheaf .etale X.left) n).H 2 :=
  QuotientAddGroup.lift (curvePicardNsmulSubgroup X n)
    (kummerPicardBoundaryHom X n h_pos h_n)
    (kummerPicardBoundaryHom_nsmulSubgroup_le_ker X n h_pos h_n)

/-- The specified quotient boundary, regarded as a morphism of abelian groups. -/
noncomputable def kummerPicardBoundaryQuotient
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    AddCommGrpCat.of (curvePicardModN X n) ⟶
      AddCommGrpCat.of ((CategoryTheory.Sheaf.rootsOfUnityAddSheaf
        (smallCommStructureSheaf .etale X.left) n).H 2) :=
  AddCommGrpCat.ofHom (kummerPicardBoundaryQuotientHom X n h_pos h_n)

/-- Evaluation on a Picard representative is the original Kummer boundary. -/
@[simp] theorem kummerPicardBoundaryQuotient_mk
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) (L : X.left.PicardGroup) :
    kummerPicardBoundaryQuotient X n h_pos h_n
      (QuotientAddGroup.mk L) = kummerPicardBoundaryFunction X n h_pos h_n L := rfl

omit [IsAlgClosed k] [Curve X] [Smooth X.hom] [Projective X.hom] in
/-- Vanishing for the lifted unit coefficient used by the Kummer complex.
The existing small-coefficient vanishing theorem requires a coefficient-universe
comparison before it applies to this sheaf. -/
theorem curveKummerUnitsH2_subsingleton [IsAlgClosed k] [Curve X] [Smooth X.hom] :
    Subsingleton ((CategoryTheory.Sheaf.unitsAddSheaf
      (smallCommStructureSheaf .etale X.left)).H 2) := by
  let J := X.left.smallEtaleTopology
  let F := Scheme.Etale.Small.unitsAddSheaf X.left
  let LF := (CategoryTheory.Sheaf.CoefficientUniverse.abelian.{u, u + 1, u, u + 1} J).obj F
  let G := CategoryTheory.Sheaf.unitsAddSheaf
    (smallCommStructureSheaf .etale X.left)
  letI : HasSheafify J AddCommGrpCat.{u} := by infer_instance
  letI : IsGrothendieckAbelian.{u} (Sheaf J AddCommGrpCat.{u}) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X.left AddCommGrpCat.{u}
  letI : HasExt.{u} (Sheaf J AddCommGrpCat.{u}) := hasExt_of_enoughInjectives _
  let e (U : X.left.Etaleᵒᵖ) : LF.obj.obj U ≅ G.obj.obj U := by
    let R : Type u := Γ((Opposite.unop U).left, ⊤)
    let er : R ≃+* ULift.{u + 1} R := (ULift.ringEquiv : ULift.{u + 1} R ≃+* R).symm
    let eu : Units R ≃* Units (ULift.{u + 1} R) := Units.mapEquiv er
    let ea : Additive (Units R) ≃+ Additive (Units (ULift.{u + 1} R)) := eu.toAdditive
    let ea' : ULift.{u + 1} (Additive (Units R)) ≃+ Additive (Units (ULift.{u + 1} R)) :=
      (AddEquiv.ulift : ULift.{u + 1} (Additive (Units R)) ≃+ Additive (Units R)).trans ea
    exact
      { hom := AddCommGrpCat.ofHom ea'.toAddMonoidHom
        inv := AddCommGrpCat.ofHom ea'.symm.toAddMonoidHom
        hom_inv_id := by ext x; exact ea'.left_inv x
        inv_hom_id := by ext x; exact ea'.right_inv x }
  let ei : LF ≅ G :=
    ObjectProperty.isoMk _ (NatIso.ofComponents e (by
      intro U V f
      apply AddCommGrpCat.hom_ext
      ext x
      rfl))
  let hsmall := SchemeOverField.etaleUnitsCohomology_isZero X 2 (by decide)
  let eo := CategoryTheory.Sheaf.CoefficientUniverse.originalCohomologyUniverseEquiv J F 2
  let el := CategoryTheory.Sheaf.CoefficientUniverse.originalCohomologyLiftIso J F 2
  let hsub : Subsingleton (CategoryTheory.Sheaf.CoefficientUniverse.cohomology J F 2) := by
    constructor
    intro x y
    have hxy : el.inv.hom x = el.inv.hom y := by
      apply eo.injective
      exact (AddCommGrpCat.subsingleton_of_isZero hsmall).elim
        (eo (el.inv.hom x)) (eo (el.inv.hom y))
    simpa using congrArg (fun z => el.hom.hom z) hxy
  letI := hsub
  let eh := (Sheaf.functorH.{u + 1, u + 1, u, u + 1} J 2).mapIso ei
  constructor
  intro x y
  have hxy : eh.inv.hom x = eh.inv.hom y := hsub.elim _ _
  have hxy' := congrArg (fun z => eh.hom.hom z) hxy
  have hx : eh.hom.hom (eh.inv.hom x) = x := by
    simpa using congrArg (fun f => f x) eh.hom_inv_id
  have hy : eh.hom.hom (eh.inv.hom y) = y := by
    simpa using congrArg (fun f => f y) eh.hom_inv_id
  exact hx.symm.trans (hxy'.trans hy)

/-- The quotient universal property and the Picard long exact sequence make the
specified quotient boundary invertible. -/
theorem kummerPicardBoundaryQuotient_isIso
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    IsIso (kummerPicardBoundaryQuotient X n h_pos h_n) := by
  have hbij := KummerPicardQuotient.quotient_bijective (smallCommStructureSheaf .etale X.left) n
    (kummerSequence_smallEtale_shortExact X.left n h_pos
      (natCast_isUnit_globalSections X n h_n)) (schemePicardCohomologyHom X)
    (schemePicardCohomologyHom_bijective X) (curveKummerUnitsH2_subsingleton X)
  letI : Mono (kummerPicardBoundaryQuotient X n h_pos h_n) :=
    (AddCommGrpCat.mono_iff_injective _).2 hbij.1
  letI : Epi (kummerPicardBoundaryQuotient X n h_pos h_n) :=
    (AddCommGrpCat.epi_iff_surjective _).2 hbij.2
  exact isIso_of_mono_of_epi (kummerPicardBoundaryQuotient X n h_pos h_n)

/-- The degree of a Picard class on the curve. -/
noncomputable def curvePicardDegreeFunction (x : X.left.PicardGroup) : ℤ :=
  letI : Scheme.Modules.Invertible (Scheme.PicardGroup.repr x) :=
    MonoidalCategory.PicardGroup.reprIsInvertible x
  letI : (Scheme.PicardGroup.repr x).IsQuasicoherent :=
    Scheme.Modules.Invertible.instIsQuasicoherent _
  Scheme.Modules.curveDegreeOfInvertible X.hom
    (topologicalKrullDim_eq_one X).le (Scheme.PicardGroup.repr x)

/-- The degree of the neutral Picard class is zero. -/
theorem curvePicardDegreeFunction_zero : curvePicardDegreeFunction X 0 = 0 := by
  exact curveDegree_picard_zero X.hom (topologicalKrullDim_eq_one X).le

/-- Picard degree is additive. -/
theorem curvePicardDegreeFunction_add (x y : X.left.PicardGroup) :
    curvePicardDegreeFunction X (x + y) =
      curvePicardDegreeFunction X x + curvePicardDegreeFunction X y := by
  exact curveDegree_picard_add X.hom (topologicalKrullDim_eq_one X).le x y

/-- Degree followed by reduction modulo `n`. -/
noncomputable def curvePicardDegreeModNHom : X.left.PicardGroup →+ ZMod n where
  toFun := fun L => (curvePicardDegreeFunction X L : ZMod n)
  map_zero' := by rw [curvePicardDegreeFunction_zero, Int.cast_zero]
  map_add' := by intro L M; rw [curvePicardDegreeFunction_add, Int.cast_add]

/-- Degree modulo `n` kills `n`-fold multiples. -/
theorem curvePicardDegreeModNHom_nsmulSubgroup_le_ker :
    curvePicardNsmulSubgroup X n ≤ (curvePicardDegreeModNHom X n).ker := by
  rintro _ ⟨L, rfl⟩
  change curvePicardDegreeModNHom X n (n • L) = 0
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Degree modulo `n`, induced by the quotient universal property. -/
noncomputable def curvePicardDegreeModN : curvePicardModN X n →+ ZMod n :=
  QuotientAddGroup.lift (curvePicardNsmulSubgroup X n) (curvePicardDegreeModNHom X n)
    (curvePicardDegreeModNHom_nsmulSubgroup_le_ker X n)

/-- The canonical forward function takes degree on Pic/n after the unique inverse
of the specified quotient Kummer boundary. -/
noncomputable def rootsH2ComparisonFunction
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 2) : ZMod n :=
  letI := kummerPicardBoundaryQuotient_isIso X n h_pos h_n
  curvePicardDegreeModN X n ((inv (kummerPicardBoundaryQuotient X n h_pos h_n)) x)

/-- Every Picard lift has the same degree modulo `n`, so the comparison is normalized by
the Kummer boundary, independently of its chosen preimage. -/
theorem rootsH2ComparisonFunction_kummerPicardBoundaryFunction
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) (L : X.left.PicardGroup) :
    rootsH2ComparisonFunction X n h_pos h_n
        (kummerPicardBoundaryFunction X n h_pos h_n L) =
      (curvePicardDegreeFunction X L : ZMod n) := by
  letI := kummerPicardBoundaryQuotient_isIso X n h_pos h_n
  have h := ConcreteCategory.congr_hom
    (IsIso.hom_inv_id (kummerPicardBoundaryQuotient X n h_pos h_n))
    (QuotientAddGroup.mk L)
  exact congrArg (curvePicardDegreeModN X n) h

/-- The second Kummer comparison preserves addition. -/
theorem rootsH2ComparisonFunction_add
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x y : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 2) :
    rootsH2ComparisonFunction X n h_pos h_n (x + y) =
      rootsH2ComparisonFunction X n h_pos h_n x +
        rootsH2ComparisonFunction X n h_pos h_n y := by
  letI := kummerPicardBoundaryQuotient_isIso X n h_pos h_n
  exact map_add ((curvePicardDegreeModN X n).comp
    (inv (kummerPicardBoundaryQuotient X n h_pos h_n)).hom) x y

/-- The inverse-function presentation is a left inverse to the second Kummer comparison. -/
theorem rootsH2ComparisonFunction_leftInverse
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 2) :
    Function.invFun (rootsH2ComparisonFunction X n h_pos h_n)
        (rootsH2ComparisonFunction X n h_pos h_n x) = x := sorry

/-- The inverse-function presentation is a right inverse to the second Kummer comparison. -/
theorem rootsH2ComparisonFunction_rightInverse
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) (x : ZMod n) :
    rootsH2ComparisonFunction X n h_pos h_n
        (Function.invFun (rootsH2ComparisonFunction X n h_pos h_n) x) = x := sorry

/-- the second étale cohomology group with coefficients in
`μₙ` is identified with `ZMod n`. -/
noncomputable def etaleCohomology_rootsOfUnity_h2
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    ((Sheaf.functorH X.left.smallEtaleTopology 2).obj
        (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
          (smallCommStructureSheaf .etale X.left) n)) ≃+
      ZMod n where
  toFun := rootsH2ComparisonFunction X n h_pos h_n
  invFun := Function.invFun (rootsH2ComparisonFunction X n h_pos h_n)
  left_inv := rootsH2ComparisonFunction_leftInverse X n h_pos h_n
  right_inv := rootsH2ComparisonFunction_rightInverse X n h_pos h_n
  map_add' := rootsH2ComparisonFunction_add X n h_pos h_n

/-- The forward map of the canonical degree-two comparison is degree modulo `n` after the
Kummer boundary comparison. -/
theorem etaleCohomology_rootsOfUnity_h2_apply
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 2) :
    etaleCohomology_rootsOfUnity_h2 X n h_pos h_n x =
      rootsH2ComparisonFunction X n h_pos h_n x := rfl

/-- étale cohomology with coefficients in `μₙ` vanishes in
every degree at least three. -/
theorem etaleCohomology_rootsOfUnity_isZero
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) (q : ℕ) (hq : 3 ≤ q) :
    IsZero
      ((Sheaf.functorH X.left.smallEtaleTopology q).obj
        (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
          (smallCommStructureSheaf .etale X.left) n)) := sorry

/-- after identifying `μₙ` with the constant coefficient
sheaf, degree-zero étale cohomology is noncanonically identified with `ZMod n`. -/
theorem etaleCohomology_constantZMod_h0
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    Nonempty
      (((Sheaf.functorH X.left.smallEtaleTopology 0).obj
        ((constantSheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} (ZMod n))))) ≃+
        ZMod n) := sorry

/-- degree-one étale cohomology with constant `ZMod n`
coefficients is noncanonically identified with `(ZMod n)^(2g)`. -/
theorem etaleCohomology_constantZMod_h1
    (g : ℕ) (h_genus : AlgebraicGeometry.Curve.genus X = g)
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    Nonempty
      (((Sheaf.functorH X.left.smallEtaleTopology 1).obj
        ((constantSheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} (ZMod n))))) ≃+
        (Fin (2 * g) → ZMod n)) := sorry

/-- second étale cohomology with constant `ZMod n`
coefficients is noncanonically identified with `ZMod n`. -/
theorem etaleCohomology_constantZMod_h2
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    Nonempty
      (((Sheaf.functorH X.left.smallEtaleTopology 2).obj
        ((constantSheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} (ZMod n))))) ≃+
        ZMod n) := sorry

/-- étale cohomology with constant `ZMod n` coefficients
vanishes in every degree at least three. -/
theorem etaleCohomology_constantZMod_isZero
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) (q : ℕ) (hq : 3 ≤ q) :
    IsZero
      ((Sheaf.functorH X.left.smallEtaleTopology q).obj
        ((constantSheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} (ZMod n))))) := sorry

end AlgebraicGeometry
end

end
