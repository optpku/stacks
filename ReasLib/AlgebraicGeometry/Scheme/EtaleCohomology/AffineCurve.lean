module

public import Mathlib.Algebra.Category.Grp.Kernels
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.Algebra.Category.Ring.Sheaf.Kummer
public import ReasLib.Algebra.Category.Ring.Sheaf.Units.Map
import all ReasLib.Algebra.Category.Ring.Sheaf.Units.Map
import all ReasLib.Algebra.Category.Ring.Sheaf.Units
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.CommRing
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Genus
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.IrreducibleCriteria

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.AssociatedModule
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.EtaleCohomology.AffineCurve

variable {k : Type u} [Field k] [IsAlgClosed k]
variable (X : SchemeOverField k) [Curve X] [Smooth X.hom] [IsAffine X.left]
variable (n : ℕ)
variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1} (Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1})]

/-- The unit of global sections obtained by evaluating a degree-zero Kummer class at the
small étale terminal object. -/
noncomputable def rootsH0GlobalUnit
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0) : Γ(X.left, ⊤)ˣ :=
  let rootSection := Sheaf.H.equiv₀
    (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n)
    (MorphismProperty.Over.mkIdTerminal @Etale X.left) x
  let unitSection := CategoryTheory.Sheaf.unitsAddSheafUnit
    (smallCommStructureSheaf .etale X.left)
    ((kernel.ι (CategoryTheory.Sheaf.unitsNsmul
      (smallCommStructureSheaf .etale X.left) n)).hom.app
        (op (MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance)) rootSection)
  Units.map
    (ULift.ringEquiv : ULift.{u + 1, u} Γ(X.left, ⊤) ≃+* Γ(X.left, ⊤)).toMonoidHom
    unitSection

/-- For positive `n`, the scalar whose global section is the unit read out from a degree-zero
Kummer class. Positivity is needed on an affine curve, whose global units need not be constant. -/
noncomputable def rootsH0BaseValue
    [IsAlgClosed k] [IsReduced X.left] [ConnectedSpace X.left]
    (h_pos : 0 < n)
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0) : k :=
  by
    classical
    exact ∑ a ∈ Polynomial.nthRootsFinset n (1 : k),
      if Scheme.Hom.globalSectionsMap X.hom a = (rootsH0GlobalUnit X n x).1 then a else 0

/-- Scalar descent is characterized by the global-sections image of the evaluated Kummer unit. -/
theorem rootsH0BaseValue_spec
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0) (a : k) :
    Scheme.Hom.globalSectionsMap X.hom a = (rootsH0GlobalUnit X n x).1 ↔
      a = rootsH0BaseValue X n h_pos x := sorry

/-- The scalar descended from a degree-zero Kummer class is a unit in the base field. -/
theorem rootsH0BaseValue_isUnit
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0) :
    IsUnit (rootsH0BaseValue X n h_pos x) := sorry

/-- The deterministically constructed base-field unit satisfies the defining `n`th-root equation. -/
theorem rootsH0BaseUnit_pow
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0) :
    Units.mk0 (rootsH0BaseValue X n h_pos x)
      (rootsH0BaseValue_isUnit X n h_pos h_n x).ne_zero ∈ rootsOfUnity n k := sorry

/-- The forward comparison from degree-zero Kummer cohomology to base-field roots of unity. -/
noncomputable def rootsH0ComparisonFunction
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0) :
    Additive (rootsOfUnity n k) :=
  Additive.ofMul
    ⟨Units.mk0 (rootsH0BaseValue X n h_pos x)
        (rootsH0BaseValue_isUnit X n h_pos h_n x).ne_zero,
      rootsH0BaseUnit_pow X n h_pos h_n x⟩

/-- The degree-zero Kummer comparison preserves addition. -/
theorem rootsH0ComparisonFunction_add
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x y : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0) :
    rootsH0ComparisonFunction X n h_pos h_n (x + y) =
      rootsH0ComparisonFunction X n h_pos h_n x +
        rootsH0ComparisonFunction X n h_pos h_n y := sorry

/-- The constant global unit associated to a base-field root. -/
noncomputable def rootsH0ConstantUnit (a : rootsOfUnity n k) :
    ((smallCommStructureSheaf .etale X.left).obj.obj
      (op (MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance)))ˣ :=
  Units.map (ULift.ringEquiv.symm.toMonoidHom.comp
    (Scheme.Hom.globalSectionsMap X.hom).toMonoidHom) a.1

/-- The additive units section associated to a base-field root. -/
noncomputable def rootsH0ConstantUnitSection (a : rootsOfUnity n k) :=
  CategoryTheory.Sheaf.unitsAddSheafSection
    (smallCommStructureSheaf .etale X.left) (rootsH0ConstantUnit X n a)

/-- The constant root lies in the kernel of multiplication by `n`. -/
theorem rootsH0ConstantUnitSection_mem (a : rootsOfUnity n k) :
    ((CategoryTheory.Sheaf.unitsNsmul (smallCommStructureSheaf .etale X.left) n).hom.app
      (op (MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance))) (rootsH0ConstantUnitSection X n a) = 0 := by
  rw [CategoryTheory.Sheaf.unitsNsmul_app]
  unfold rootsH0ConstantUnitSection CategoryTheory.Sheaf.unitsAddSheafSection
  change Additive.ofMul ((rootsH0ConstantUnit X n a) ^ n) = Additive.ofMul 1
  congr 1
  unfold rootsH0ConstantUnit
  let f := Units.map (ULift.ringEquiv.symm.toMonoidHom.comp
    (Scheme.Hom.globalSectionsMap X.hom).toMonoidHom)
  exact (map_pow f a.1 n).symm.trans
    ((congrArg f ((mem_rootsOfUnity n a.1).mp a.2)).trans (map_one f))

/-- Lift a constant root through the evaluated kernel, then the degree-zero sections equivalence. -/
noncomputable def rootsH0ConstantFunction (a : Additive (rootsOfUnity n k)) :
    (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0 := by
  let U : (MorphismProperty.Over @Etale ⊤ X.left)ᵒᵖ :=
    op (MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance)
  let G := sheafToPresheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1} ⋙
    (evaluation _ AddCommGrpCat.{u + 1}).obj U
  let f := CategoryTheory.Sheaf.unitsNsmul (smallCommStructureSheaf .etale X.left) n
  let e := (AddCommGrpCat.kernelIsLimit (G.map f)).conePointUniqueUpToIso
    (isLimitOfHasKernelOfPreservesLimit G f)
  exact (Sheaf.H.equiv₀ _ (MorphismProperty.Over.mkIdTerminal @Etale X.left)).symm
    (e.hom ⟨rootsH0ConstantUnitSection X n a.toMul, rootsH0ConstantUnitSection_mem X n a.toMul⟩)

/-- The kernel inclusion of the lifted constant root is its constant units section. -/
theorem rootsH0ConstantFunction_section (a : rootsOfUnity n k) :
    (kernel.ι (CategoryTheory.Sheaf.unitsNsmul (smallCommStructureSheaf .etale X.left) n)).hom.app
      (op (MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance))
      (Sheaf.H.equiv₀ _ (MorphismProperty.Over.mkIdTerminal @Etale X.left)
        (rootsH0ConstantFunction X n (Additive.ofMul a))) = rootsH0ConstantUnitSection X n a := by
  simp only [rootsH0ConstantFunction, AddEquiv.apply_symm_apply]
  let U : (MorphismProperty.Over @Etale ⊤ X.left)ᵒᵖ :=
    op (MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance)
  let G := sheafToPresheaf X.left.smallEtaleTopology AddCommGrpCat.{u + 1} ⋙
    (evaluation _ AddCommGrpCat.{u + 1}).obj U
  let f := CategoryTheory.Sheaf.unitsNsmul (smallCommStructureSheaf .etale X.left) n
  exact ConcreteCategory.congr_hom
    (IsLimit.conePointUniqueUpToIso_hom_comp
      (AddCommGrpCat.kernelIsLimit (G.map f))
      (isLimitOfHasKernelOfPreservesLimit G f) WalkingParallelPair.zero)
    ⟨rootsH0ConstantUnitSection X n a, rootsH0ConstantUnitSection_mem X n a⟩

/-- Evaluating the constant degree-zero class recovers the prescribed global unit. -/
theorem rootsH0GlobalUnit_constant (a : rootsOfUnity n k) :
    rootsH0GlobalUnit X n (rootsH0ConstantFunction X n (Additive.ofMul a)) =
      Units.map (Scheme.Hom.globalSectionsMap X.hom).toMonoidHom a.1 := by
  dsimp only [rootsH0GlobalUnit]
  erw [rootsH0ConstantFunction_section, CategoryTheory.Sheaf.unitsAddSheafUnit_section]
  apply Units.ext
  rfl

/-- The constant-section map is a right inverse to scalar descent. -/
theorem rootsH0ConstantFunction_rightInverse
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    Function.RightInverse (rootsH0ConstantFunction X n)
      (rootsH0ComparisonFunction X n h_pos h_n) := by
  intro a
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  change rootsH0BaseValue X n h_pos (rootsH0ConstantFunction X n a) = (a.toMul.1 : k)
  symm
  apply (rootsH0BaseValue_spec X n h_pos h_n _ _).mp
  exact congrArg (fun g : Γ(X.left, ⊤)ˣ ↦ g.1)
    (rootsH0GlobalUnit_constant X n a.toMul).symm

/-- The degree-zero Kummer comparison is injective. -/
theorem rootsH0ComparisonFunction_injective
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    Function.Injective (rootsH0ComparisonFunction X n h_pos h_n) := sorry

/-- The degree-zero Kummer comparison is surjective. -/
theorem rootsH0ComparisonFunction_surjective
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    Function.Surjective (rootsH0ComparisonFunction X n h_pos h_n) :=
  (rootsH0ConstantFunction_rightInverse X n h_pos h_n).surjective

/-- Degree-zero étale cohomology with roots-of-unity coefficients is additively equivalent to
the roots of unity in the base field. -/
noncomputable def rootsH0
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    ((Sheaf.functorH X.left.smallEtaleTopology 0).obj
        (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
          (smallCommStructureSheaf .etale X.left) n)) ≃+
      Additive (rootsOfUnity n k) where
  toFun := rootsH0ComparisonFunction X n h_pos h_n
  invFun := rootsH0ConstantFunction X n
  left_inv := fun x ↦ rootsH0ComparisonFunction_injective X n h_pos h_n
    (rootsH0ConstantFunction_rightInverse X n h_pos h_n
      (rootsH0ComparisonFunction X n h_pos h_n x))
  right_inv := rootsH0ConstantFunction_rightInverse X n h_pos h_n
  map_add' := rootsH0ComparisonFunction_add X n h_pos h_n

/-- Mapping the underlying scalar of the degree-zero comparison back to global sections recovers
the evaluated Kummer unit. -/
theorem rootsH0_apply
    (h_pos : 0 < n) (h_n : IsUnit (n : k))
    (x : (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
      (smallCommStructureSheaf .etale X.left) n).H 0) :
    Scheme.Hom.globalSectionsMap X.hom
        ((rootsH0 X n h_pos h_n x : rootsOfUnity n k).1 : k) =
      (rootsH0GlobalUnit X n x).1 :=
  (rootsH0BaseValue_spec X n h_pos h_n x _).mpr rfl

/-- First étale cohomology with roots-of-unity coefficients is noncanonically equivalent to the
indicated finite product determined by a smooth projective compactification. -/
theorem rootsH1
    (Xbar : SchemeOverField k) [Curve Xbar] [Smooth Xbar.hom] [Projective Xbar.hom]
    (j : X.left ⟶ Xbar.left) [IsOpenImmersion j]
    (h_over : j ≫ Xbar.hom = X.hom)
    (g r : ℕ) (h_genus : AlgebraicGeometry.Curve.genus Xbar = g)
    (h_r : Nat.card {x : Xbar.left | x ∉ j.opensRange} = r)
    (h_finite : {x : Xbar.left | x ∉ j.opensRange}.Finite)
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) :
    Nonempty
      (((Sheaf.functorH X.left.smallEtaleTopology 1).obj
        (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
          (smallCommStructureSheaf .etale X.left) n)) ≃+
        (Fin (2 * g + r - 1) → ZMod n)) := sorry

/-- Étale cohomology with roots-of-unity coefficients vanishes in every degree at least two. -/
theorem roots_isZero
    (h_pos : 0 < n) (h_n : IsUnit (n : k)) (q : ℕ) (hq : 2 ≤ q) :
    IsZero
      ((Sheaf.functorH X.left.smallEtaleTopology q).obj
        (CategoryTheory.Sheaf.rootsOfUnityAddSheaf
          (smallCommStructureSheaf .etale X.left) n)) := sorry

end AlgebraicGeometry.EtaleCohomology.AffineCurve

end

end
