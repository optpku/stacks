module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Extending a partially defined right adjoint

The dual of Stacks, Homology, Lemma `partially-defined-adjoint`, in a
form that takes actual embeddings and representing objects as data.
The extension is a kernel, rather than an object chosen from an existence proof.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction.PartialRightAdjoint

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [HasKernels C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  (F : C ⥤ D) (P : D → D) (R : D → C)
  (e : ∀ A B, (F.obj A ⟶ P B) ≃ (A ⟶ R B))
  (he : ∀ A' A B (a : A' ⟶ A) (g : F.obj A ⟶ P B),
    e A' B (F.map a ≫ g) = a ≫ e A B g)

/-- Transport a map between represented objects, using their universal maps. -/
def map {B B' : D} (d : P B ⟶ P B') : R B ⟶ R B' :=
  e (R B) B' ((e (R B) B).symm (𝟙 _) ≫ d)

include he

omit [HasZeroMorphisms C] [HasKernels C] [Abelian D] in
theorem naturality {A : C} {B B' : D} (g : F.obj A ⟶ P B)
    (d : P B ⟶ P B') :
    e A B' (g ≫ d) = e A B g ≫ map F P R e d := by
  have h := he A (R B) B (e A B g) ((e (R B) B).symm (𝟙 _))
  simp only [Equiv.apply_symm_apply, Category.comp_id] at h
  have h' : F.map (e A B g) ≫ (e (R B) B).symm (𝟙 _) = g :=
    (e A B).injective h
  rw [map, ← he, ← Category.assoc, h']

omit [HasKernels C] in
theorem zero (A : C) (B : D) : e A B 0 = 0 := by
  have h := he A A B 0 0
  simpa only [HasZeroMorphisms.comp_zero, HasZeroMorphisms.zero_comp] using h

variable (ι : ∀ B, B ⟶ P B) [hι : ∀ B, Mono (ι B)]

/-- The canonical two-term presentation obtained by embedding the cokernel
of the first embedding once more. -/
def differential (B : D) : P B ⟶ P (cokernel (ι B)) :=
  cokernel.π (ι B) ≫ ι (cokernel (ι B))

/-- The two-term presentation really has the original object as its kernel. -/
def presentationIsLimit (B : D) :
    IsLimit (KernelFork.ofι (ι B) (show ι B ≫ differential P ι B = 0 by
      simp only [differential, cokernel.condition_assoc, HasZeroMorphisms.zero_comp])) := by
  letI : Mono (ι B) := hι B
  letI : Mono (ι (cokernel (ι B))) := hι (cokernel (ι B))
  exact isKernelCompMono
    (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel (ι B)))
    (ι (cokernel (ι B))) rfl

/-- The kernel representation, including its specified inclusion. -/
def presentationIso (B : D) : B ≅ kernel (differential P ι B) :=
  (presentationIsLimit P ι B).conePointUniqueUpToIso (limit.isLimit _)

/-- The representing object for an arbitrary target is the kernel of the
transported presentation differential. -/
def obj (B : D) : C :=
  kernel (map F P R e (differential P ι B))

omit [∀ B, Mono (ι B)] [HasKernels C] in
theorem toKernel_condition {A : C} {B : D} (g : F.obj A ⟶ B) :
    e A B (g ≫ ι B) ≫ map F P R e (differential P ι B) = 0 := by
  rw [← naturality F P R e he]
  simp only [differential, Category.assoc, cokernel.condition_assoc,
    HasZeroMorphisms.comp_zero, HasZeroMorphisms.zero_comp]
  exact zero F P R e he A _

theorem fromKernel_condition {A : C} {B : D} (g : A ⟶ obj F P R e ι B) :
    (e A B).symm (g ≫ kernel.ι _) ≫ cokernel.π (ι B) = 0 := by
  apply (cancel_mono (ι (cokernel (ι B)))).1
  rw [HasZeroMorphisms.zero_comp, Category.assoc]
  apply (e A (cokernel (ι B))).injective
  change e A _ ((e A B).symm (g ≫ kernel.ι _) ≫ differential P ι B) = e A _ 0
  rw [naturality F P R e he, Equiv.apply_symm_apply, zero F P R e he]
  simp only [Category.assoc, kernel.condition, HasZeroMorphisms.comp_zero]

/-- Both directions of the extended hom-equivalence are kernel lifts. -/
def homEquiv (A : C) (B : D) :
    (F.obj A ⟶ B) ≃ (A ⟶ obj F P R e ι B) where
  toFun g := kernel.lift _ (e A B (g ≫ ι B))
    (toKernel_condition F P R e he ι g)
  invFun g := Abelian.monoLift (ι B) ((e A B).symm (g ≫ kernel.ι _))
    (fromKernel_condition F P R e he ι g)
  left_inv g := by
    apply (cancel_mono (ι B)).1
    simp only [Abelian.monoLift_comp, kernel.lift_ι, Equiv.symm_apply_apply]
  right_inv g := by
    apply (cancel_mono (kernel.ι _)).1
    simp only [kernel.lift_ι, Abelian.monoLift_comp, Equiv.apply_symm_apply]

theorem homEquiv_naturality (A' A : C) (B : D) (a : A' ⟶ A)
    (g : F.obj A ⟶ B) :
    homEquiv F P R e he ι A' B (F.map a ≫ g) =
      a ≫ homEquiv F P R e he ι A B g := by
  apply (cancel_mono (kernel.ι _)).1
  simp only [homEquiv, Equiv.coe_fn_mk, kernel.lift_ι,
    Category.assoc, kernel.lift_ι, he]

/-- An everywhere defined right adjoint built from the given partial
representations and embeddings. No choice of representing objects is made. -/
def functor : D ⥤ C :=
  Adjunction.rightAdjointOfEquiv (homEquiv F P R e he ι)
    (homEquiv_naturality F P R e he ι)

/-- The kernel construction has the adjunction unit and counit, with both
triangle identities supplied by `adjunctionOfEquivRight`. -/
def adjunction : F ⊣ functor F P R e he ι :=
  Adjunction.adjunctionOfEquivRight (homEquiv F P R e he ι)
    (homEquiv_naturality F P R e he ι)

end CategoryTheory.Adjunction.PartialRightAdjoint

end
