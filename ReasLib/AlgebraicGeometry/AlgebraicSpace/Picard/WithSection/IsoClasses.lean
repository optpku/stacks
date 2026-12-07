module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.CategoryTheory.Fibered.InSetoids.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Dual
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Picard.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Picard.WithSection

/-!
# Isomorphism classes of section-rigidified invertible modules

Under universal preservation of the structure sheaf, rigidification removes
automorphisms, and the classes are the kernels of section pullback.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.AlgebraicSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Picard.WithSection

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- The family of kernels of section pullback, indexed by maps from a fixed test scheme. -/
abbrev KernelClasses (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B) (T : Over S) :=
  Σ h : ofOver T ⟶ B, (sectionPicard f σ hσ (CostructuredArrow.mk h)).ker

/-- The tensor-unit law for the explicit dual used in a Picard class. -/
theorem picardClassOfObj_val_inv {f : X ⟶ B} (x : Picard.Obj f)
    (hinv : isInvertibleObject x.line) :
    toSkeleton x.line *
        toSkeleton (Modules.dual x.line) = 1 := sorry

/-- The reverse tensor-unit law for the explicit dual used in a Picard class. -/
theorem picardClassOfObj_inv_val {f : X ⟶ B} (x : Picard.Obj f)
    (hinv : isInvertibleObject x.line) :
    toSkeleton (Modules.dual x.line) * toSkeleton x.line = 1 := sorry

/-- The Picard class of the actual invertible module stored in a Picard object.

The inverse entry is the explicit compatible-family dual.  Its two tensor-unit laws are
separate named propositions so that this data definition does not obtain an inverse object
from the invertibility proposition by choice. -/
def picardClassOfObj {f : X ⟶ B} (x : Picard.Obj f) :
    (CohStack.fiber f x.σ).PicardGroup :=
  Additive.ofMul <|
    Units.mk (toSkeleton x.line) (toSkeleton (Modules.dual x.line))
      (picardClassOfObj_val_inv x x.invertible)
      (picardClassOfObj_inv_val x x.invertible)

/-- A trivialization along the section makes the underlying Picard class lie in the kernel. -/
theorem isoClassOfFiber_mem_ker {f : X ⟶ B} {σ : B ⟶ X}
    {hσ : σ ≫ f = 𝟙 B} {T : Over S} (x : (p f σ hσ).Fiber T) :
    sectionPicard f σ hσ x.1.toPicard.σ (picardClassOfObj x.1.toPicard) = 0 := sorry

/-- The kernel class of a rigidified object, transported to its fixed test scheme. -/
def isoClassOfFiber {f : X ⟶ B} {σ : B ⟶ X} {hσ : σ ≫ f = 𝟙 B} {T : Over S}
    (x : (p f σ hσ).Fiber T) : KernelClasses f σ hσ T :=
  x.property ▸
    (⟨x.1.toPicard.σ.hom, ⟨picardClassOfObj x.1.toPicard,
      isoClassOfFiber_mem_ker x⟩⟩ : KernelClasses f σ hσ x.1.toPicard.σ.left)

/-- The index of the kernel class is the original base map transported to the fixed test scheme. -/
theorem isoClassOfFiber_hom {f : X ⟶ B} {σ : B ⟶ X} {hσ : σ ≫ f = 𝟙 B}
    {T : Over S} (x : (p f σ hσ).Fiber T) :
    (isoClassOfFiber x).1 =
      eqToHom (congrArg ofOver x.property.symm) ≫ x.1.toPicard.σ.hom := sorry

/-- Isomorphic rigidified fibre objects have the same kernel class. -/
theorem isoClassOfFiber_eq_of_isIsomorphic {f : X ⟶ B} {σ : B ⟶ X}
    {hσ : σ ≫ f = 𝟙 B} {T : Over S} {x y : (p f σ hσ).Fiber T}
    (h : IsIsomorphic x y) : isoClassOfFiber x = isoClassOfFiber y := sorry

/-- The pulled-back representative of a kernel class has zero Picard class. -/
theorem kernelRepresentative_class {f : X ⟶ B} {σ : B ⟶ X} {hσ : σ ≫ f = 𝟙 B}
    {T : Over S} (c : KernelClasses f σ hσ T) :
    Modules.picardClass
      ((Modules.pullback (sectionFiber f σ hσ (CostructuredArrow.mk c.1))).obj
        (PicardGroup.repr c.2.1)) = 0 := by
  rw [← picardPullback_apply_class]
  have hc : Modules.picardClass (PicardGroup.repr c.2.val) = c.2.val := by
    apply Additive.ext
    exact Units.ext (toSkeleton_fromSkeleton_obj (Additive.toMul c.2.val).val)
  exact (congrArg (picardPullback
    (sectionFiber f σ hσ (CostructuredArrow.mk c.1))) hc).trans c.2.property

/-- A trivialization of the actual pulled-back Picard representative of a kernel element. -/
def kernelTrivialization {f : X ⟶ B} {σ : B ⟶ X} {hσ : σ ≫ f = 𝟙 B}
    {T : Over S} (c : KernelClasses f σ hσ T) :
    𝟙_ (ofOver T).Modules ≅
      (Modules.pullback (sectionFiber f σ hσ (CostructuredArrow.mk c.1))).obj
        (PicardGroup.repr c.2.1) :=
  let L :=
    (Modules.pullback (sectionFiber f σ hσ (CostructuredArrow.mk c.1))).obj
      (PicardGroup.repr c.2.1)
  let hL := kernelRepresentative_class c
  (MonoidalCategory.PicardGroup.reprZeroIso (C := (ofOver T).Modules)).symm ≪≫
    eqToIso (congrArg MonoidalCategory.PicardGroup.repr hL.symm) ≪≫
    MonoidalCategory.PicardGroup.reprMkIso L

/-- A rigidified fibre object reconstructed from the representative of a kernel class. -/
@[no_expose] def fiberOfIsoClass {f : X ⟶ B} {σ : B ⟶ X} {hσ : σ ≫ f = 𝟙 B} {T : Over S}
    (c : KernelClasses f σ hσ T) : (p f σ hσ).Fiber T :=
  ⟨ofLine (CostructuredArrow.mk c.1) (PicardGroup.repr c.2.1)
    (kernelTrivialization c), rfl⟩

/-- Reconstruction uses the canonical test object and recovers the supplied Picard class. -/
theorem fiberOfIsoClass_spec {f : X ⟶ B} {σ : B ⟶ X} {hσ : σ ≫ f = 𝟙 B}
    {T : Over S} (c : KernelClasses f σ hσ T) :
    (fiberOfIsoClass c).1.toPicard.σ = CostructuredArrow.mk c.1 ∧
      isoClassOfFiber (fiberOfIsoClass c) = c := sorry

/-- Universal preservation of the structure sheaf makes the rigidified projection fibred in setoids. -/
instance instIsFiberedInSetoids (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    [IsIsoBaseChangeStructurePushforward f] :
    Functor.IsFibered.InSetoids (p f σ hσ) := sorry

/-- The class map forgetting the trivialization descends to isomorphism classes of fibre objects. -/
def isoClassMap (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B) (T : Over S) :
    isomorphismClasses.obj (Cat.of ((p f σ hσ).Fiber T)) → KernelClasses f σ hσ T :=
  Quotient.lift isoClassOfFiber fun _ _ h ↦ isoClassOfFiber_eq_of_isIsomorphic h

/-- Reconstructing the kernel class of a fibre isomorphism class recovers that class. -/
theorem isoClassMap_leftInv (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    [IsIsoBaseChangeStructurePushforward f] (T : Over S) :
    Function.LeftInverse (fun c ↦ Quotient.mk _ (fiberOfIsoClass c))
      (isoClassMap f σ hσ T) := sorry

/-- Taking the kernel class of a reconstructed representative recovers the kernel element. -/
theorem isoClassMap_rightInv (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    [IsIsoBaseChangeStructurePushforward f] (T : Over S) :
    Function.RightInverse (fun c ↦ Quotient.mk _ (fiberOfIsoClass c))
      (isoClassMap f σ hσ T) := sorry

/-- Fibre isomorphism classes of rigidified invertible modules are the family of section kernels. -/
def isoClassEquiv (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    [IsIsoBaseChangeStructurePushforward f] (T : Over S) :
    isomorphismClasses.obj (Cat.of ((p f σ hσ).Fiber T)) ≃ KernelClasses f σ hσ T where
  toFun := isoClassMap f σ hσ T
  invFun c := Quotient.mk _ (fiberOfIsoClass c)
  left_inv := isoClassMap_leftInv f σ hσ T
  right_inv := isoClassMap_rightInv f σ hσ T

/-- The equivalence sends a fibre object's class to its actual kernel class. -/
theorem isoClassEquiv_apply (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    [IsIsoBaseChangeStructurePushforward f] {T : Over S}
    (x : (p f σ hσ).Fiber T) :
    isoClassEquiv f σ hσ T (Quotient.mk _ x) = isoClassOfFiber x := rfl

/-- The inverse equivalence is the class of the specified reconstructed representative. -/
theorem isoClassEquiv_symm_apply (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    [IsIsoBaseChangeStructurePushforward f] {T : Over S}
    (c : KernelClasses f σ hσ T) :
    (isoClassEquiv f σ hσ T).symm c = Quotient.mk _ (fiberOfIsoClass c) := rfl

/-- The kernel class in the fixed `Sch/B` fibre. The line and its explicit dual
are exactly those used by the pointwise classification over `Sch/S`. -/
def fiberKernelClass {f : X ⟶ B} {σ : B ⟶ X} {hσ : σ ≫ f = 𝟙 B}
    {τ : CohStack.SchemesOver B} (x : (toSchemesOver f σ hσ).Fiber τ) :
    (sectionPicard f σ hσ τ).ker :=
  x.property ▸
    (⟨picardClassOfObj x.val.toPicard,
      isoClassOfFiber_mem_ker (⟨x.val, rfl⟩ : (p f σ hσ).Fiber x.val.toPicard.σ.left)⟩ :
      (sectionPicard f σ hσ x.val.toPicard.σ).ker)

/-- A `Sch/B` fibre object also lies in the fibre over its underlying scheme. -/
def fiberToOverFiber {f : X ⟶ B} {σ : B ⟶ X} {hσ : σ ≫ f = 𝟙 B}
    {τ : CohStack.SchemesOver B} (x : (toSchemesOver f σ hσ).Fiber τ) :
    (p f σ hσ).Fiber τ.left :=
  ⟨x.val, congrArg (fun t : CohStack.SchemesOver B ↦ t.left) x.property⟩

/-- The fixed-base class map is the corresponding component of the original
pointwise map, including its original map to `B`. -/
theorem fiberKernelClass_pointwise {f : X ⟶ B} {σ : B ⟶ X} {hσ : σ ≫ f = 𝟙 B}
    {τ : CohStack.SchemesOver B} (x : (toSchemesOver f σ hσ).Fiber τ) :
    isoClassOfFiber (fiberToOverFiber x) = ⟨τ.hom, fiberKernelClass x⟩ := by
  rcases x with ⟨x, rfl⟩
  rfl

/-- The actual class map descends through fibre isomorphisms. -/
theorem fiberKernelClass_eq_of_isIsomorphic {f : X ⟶ B} {σ : B ⟶ X}
    {hσ : σ ≫ f = 𝟙 B} {τ : CohStack.SchemesOver B}
    {x y : (toSchemesOver f σ hσ).Fiber τ} (h : IsIsomorphic x y) :
    fiberKernelClass x = fiberKernelClass y := sorry

/-- Quotient descent of the actual line-class map on the fixed `Sch/B` fibre. -/
def fiberKernelClassMap (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    (τ : CohStack.SchemesOver B) :
    isomorphismClasses.obj (Cat.of ((toSchemesOver f σ hσ).Fiber τ)) →
      (sectionPicard f σ hσ τ).ker :=
  Quotient.lift fiberKernelClass fun _ _ h ↦ fiberKernelClass_eq_of_isIsomorphic h

/-- Reconstruct a fixed-base fibre object from the existing Picard representative
and the existing kernel trivialization; no natural choice of representatives is asserted. -/
def fiberOfKernelClass {f : X ⟶ B} {σ : B ⟶ X} {hσ : σ ≫ f = 𝟙 B}
    {τ : CohStack.SchemesOver B} (c : (sectionPicard f σ hσ τ).ker) :
    (toSchemesOver f σ hσ).Fiber τ :=
  ⟨ofLine τ (PicardGroup.repr c.val) (kernelTrivialization ⟨τ.hom, c⟩), rfl⟩

/-- Reconstruction recovers the kernel class without any structure-pushforward hypothesis. -/
theorem fiberKernelClassMap_rightInv (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    (τ : CohStack.SchemesOver B) :
    Function.RightInverse (fun c ↦ Quotient.mk _ (fiberOfKernelClass c))
      (fiberKernelClassMap f σ hσ τ) := by
  intro c
  apply Subtype.ext
  apply Additive.ext
  apply Units.ext
  change toSkeleton (PicardGroup.repr c.val) = (Additive.toMul c.val).val
  exact toSkeleton_fromSkeleton_obj (Additive.toMul c.val).val

/-- Reconstruction recovers the rigidified fibre class: two trivializations
of a fixed line differ by a base unit, whose pullback scales the line. -/
theorem fiberKernelClassMap_leftInv (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    (τ : CohStack.SchemesOver B) :
    Function.LeftInverse (fun c ↦ Quotient.mk _ (fiberOfKernelClass c))
      (fiberKernelClassMap f σ hσ τ) := sorry

/-- Classification on the fixed `Sch/B` fibre, with both functions specified. -/
def fiberKernelClassEquiv (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    (τ : CohStack.SchemesOver B) :
    isomorphismClasses.obj (Cat.of ((toSchemesOver f σ hσ).Fiber τ)) ≃
      (sectionPicard f σ hσ τ).ker where
  toFun := fiberKernelClassMap f σ hσ τ
  invFun c := Quotient.mk _ (fiberOfKernelClass c)
  left_inv := fiberKernelClassMap_leftInv f σ hσ τ
  right_inv := fiberKernelClassMap_rightInv f σ hσ τ

end AlgebraicGeometry.AlgebraicSpace.Picard.WithSection
