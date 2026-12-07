module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import ReasLib.CategoryTheory.Subobject.Cardinal
public import ReasLib.CategoryTheory.Subobject.Kernel
public import ReasLib.CategoryTheory.Subobject.Quotient.Map
public import ReasLib.CategoryTheory.Subobject.Quotient.Intersection

@[expose] public section

/-!
# Subobject Quotients and Subquotients

Reusable infrastructure for quotient maps between subobjects and the subquotient construction.

Given subobjects `X ≤ Y` of an object `A`, we construct:
- `subobjectQuotientMap hXY : cokernel X.arrow ⟶ cokernel Y.arrow`, the canonical map `A/X → A/Y`
- `subobjectSubquotient hXY`, the object `Y/X` realized as the kernel of that map
- `IsSubquotient X Y`, the predicate asserting `X` is isomorphic to some `Y₂/Y₁` inside `Y`
- `subobjectSubquotient_isSubquotient_of_le_chain`, the main transitivity theorem
-/

open CategoryTheory.Limits

universe v u

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

section QuotientMap

variable [HasZeroMorphisms C] [HasCokernels C]

/-- The inclusion `X ≤ Y` identifies `X.arrow` with `Subobject.ofLE X Y hXY ≫ Y.arrow`, so the
cokernel projection of `Y.arrow` annihilates `X.arrow`. -/
theorem subobjectQuotientMapCondition {A : C} {X Y : Subobject A} (hXY : X ≤ Y) :
    X.arrow ≫ cokernel.π Y.arrow = 0 := by
  rw [← Subobject.ofLE_arrow (X := X) (Y := Y) hXY, Category.assoc]
  simp

/-- The canonical morphism `A / X ⟶ A / Y` induced by an inclusion `X ≤ Y` of subobjects. -/
def subobjectQuotientMap {A : C} {X Y : Subobject A} (hXY : X ≤ Y) :
    cokernel X.arrow ⟶ cokernel Y.arrow :=
  cokernel.desc X.arrow (cokernel.π Y.arrow) (subobjectQuotientMapCondition hXY)

@[simp]
theorem subobjectQuotientMap_π {A : C} {X Y : Subobject A} (hXY : X ≤ Y) :
    cokernel.π X.arrow ≫ subobjectQuotientMap hXY = cokernel.π Y.arrow := by
  simp [subobjectQuotientMap]

/-- Quotient maps along a chain of subobjects compose to the direct quotient map. -/
theorem subobjectQuotientMap_comp {A : C} {W X Y : Subobject A}
    (hWX : W ≤ X) (hXY : X ≤ Y) :
    subobjectQuotientMap hWX ≫ subobjectQuotientMap hXY =
      subobjectQuotientMap (hWX.trans hXY) := by
  apply (cancel_epi (cokernel.π W.arrow)).1
  simp [subobjectQuotientMap]

end QuotientMap

section Subquotients

variable [HasZeroMorphisms C] [HasKernels C] [HasCokernels C]

/-- The subquotient `Y / X`, realized as the kernel subobject of the canonical map
`A / X ⟶ A / Y`. -/
def subobjectSubquotient {A : C} {X Y : Subobject A} (hXY : X ≤ Y) : C :=
  kernelSubobject (subobjectQuotientMap hXY)

/-- The canonical subobject of `A / X` whose underlying object is the subquotient
`subobjectSubquotient hXY = Y / X`. -/
abbrev subobjectSubquotientSubobject {A : C} {X Y : Subobject A} (hXY : X ≤ Y) :
    Subobject (cokernel X.arrow) :=
  kernelSubobject (subobjectQuotientMap hXY)

end Subquotients

section IsSubquotient

variable [Abelian C]

/-- An object `X` is a subquotient of `Y` if it is isomorphic to `Y₂ / Y₁` for some subobjects
`Y₁ ≤ Y₂ ≤ Y`. -/
def IsSubquotient (X Y : C) : Prop :=
  ∃ (Y₁ Y₂ : Subobject Y) (hY₁Y₂ : Y₁ ≤ Y₂), Nonempty (X ≅ subobjectSubquotient hY₁Y₂)

namespace IsSubquotient

/-- Transport `IsSubquotient` along an isomorphism on the left object. -/
theorem of_iso {X X' Y : C} (e : X ≅ X') :
    IsSubquotient X' Y → IsSubquotient X Y := by
  rintro ⟨Y₁, Y₂, hY₁Y₂, ⟨i⟩⟩
  exact ⟨Y₁, Y₂, hY₁Y₂, ⟨e ≪≫ i⟩⟩

/-- Transport `IsSubquotient` along an isomorphism of the ambient object. -/
@[stacks 012Q "subquotients under isomorphic ambient objects"]
theorem of_iso_right {X Y Y' : C} (e : Y ≅ Y') :
    IsSubquotient X Y → IsSubquotient X Y' := sorry

end IsSubquotient

/-- Every subobject arrow is the kernel of its quotient projection. -/
private theorem subobject_eq_kernel_cokernel {A : C} (X : Subobject A) :
    X = kernelSubobject (cokernel.π X.arrow) := by
  calc
    X = imageSubobject X.arrow := by
      symm
      simpa using (Limits.imageSubobject_mono X.arrow)
    _ = kernelSubobject (cokernel.π X.arrow) := by
      simpa using
        (ShortComplex.exact_iff_image_eq_kernel
          (ShortComplex.mk X.arrow (cokernel.π X.arrow) (cokernel.condition X.arrow))).1
          (ShortComplex.exact_cokernel X.arrow)

/-- Pushing a subobject forward along a morphism gives the image of the composite with the
ambient arrow. -/
private theorem exists_obj_eq_imageSubobject_comp {X Y : C} (f : X ⟶ Y) (S : Subobject X) :
    (Subobject.exists f).obj S = imageSubobject (S.arrow ≫ f) := by
  apply Subobject.eq_of_comm
    (Subobject.existsIsoImage f S ≪≫ (imageSubobjectIso _).symm)
  calc
    ((Subobject.existsIsoImage f S).hom ≫ (imageSubobjectIso (S.arrow ≫ f)).inv) ≫
        (imageSubobject (S.arrow ≫ f)).arrow
        = (Subobject.existsIsoImage f S).hom ≫ image.ι (S.arrow ≫ f) := by
            simp [Category.assoc]
    _ = ((Subobject.exists f).obj S).arrow := by
          have hw := Over.w ((Subobject.existsCompRepresentativeIso f).app S).hom.hom
          dsimp [Subobject.existsIsoImage] at hw ⊢
          exact hw

/-- Pulling the canonical subquotient `Y / X` back along the quotient map `A ⟶ A / X` recovers
the original subobject `Y ⊆ A`. -/
private theorem pullback_subobjectSubquotient_eq_subobject {A : C} {X Y : Subobject A}
    (hXY : X ≤ Y) :
    (Subobject.pullback (cokernel.π X.arrow)).obj (subobjectSubquotientSubobject hXY) = Y := by
  change (Subobject.pullback (cokernel.π X.arrow)).obj
      (kernelSubobject (subobjectQuotientMap hXY)) = Y
  calc
    (Subobject.pullback (cokernel.π X.arrow)).obj (kernelSubobject (subobjectQuotientMap hXY))
        = kernelSubobject (cokernel.π X.arrow ≫ subobjectQuotientMap hXY) := by
            symm
            exact
              kernelSubobject_comp_eq_pullback (cokernel.π X.arrow) (subobjectQuotientMap hXY)
    _ = kernelSubobject (cokernel.π Y.arrow) := by
          simp [subobjectQuotientMap]
    _ = Y := by
          rw [← subobject_eq_kernel_cokernel Y]

/-- The image of `Y ⟶ A / X` is exactly the canonical subobject representing `Y / X`. -/
private theorem imageSubobjectToQuotient_eq_subobjectSubquotient {A : C} {X Y : Subobject A}
    (hXY : X ≤ Y) :
    imageSubobject (Y.arrow ≫ cokernel.π X.arrow) = subobjectSubquotientSubobject hXY := by
  let π : A ⟶ cokernel X.arrow := cokernel.π X.arrow
  -- Local instance justification (defeq pin): the named quotient projection is used in the
  -- following calculation, while its epimorphism property should not be registered globally.
  letI : Epi π := by
    dsimp [π]
    infer_instance
  calc
    imageSubobject (Y.arrow ≫ π) = (Subobject.exists π).obj Y := by
      symm
      exact exists_obj_eq_imageSubobject_comp π Y
    _ = (Subobject.exists π).obj
          ((Subobject.pullback π).obj (subobjectSubquotientSubobject hXY)) := by
            rw [pullback_subobjectSubquotient_eq_subobject hXY]
    _ = subobjectSubquotientSubobject hXY := by
          exact Subobject.exists_obj_pullback_obj_eq_of_epi π (subobjectSubquotientSubobject hXY)

/-- Inside the ambient quotient `A / W`, the stage `X / W` lies below the stage `Y / W`. -/
private theorem subobjectSubquotientSubobject_le {A : C} {W X Y : Subobject A}
    (hWX : W ≤ X) (hXY : X ≤ Y) :
    subobjectSubquotientSubobject hWX ≤
      subobjectSubquotientSubobject (show W ≤ Y from hWX.trans hXY) := by
  refine le_kernelSubobject _ _ ?_
  rw [← subobjectQuotientMap_comp (hWX := hWX) (hXY := hXY)]
  have hzero := kernelSubobject_arrow_comp (subobjectQuotientMap hWX)
  rw [← Category.assoc, hzero]
  simp

/-- The canonical map `Y ⟶ Y / X`. -/
noncomputable abbrev subobjectToSubquotient {A : C} {X Y : Subobject A} (hXY : X ≤ Y) :
    (Y : C) ⟶ subobjectSubquotient (A := A) (X := X) (Y := Y) hXY :=
  factorThruKernelSubobject
    (subobjectQuotientMap hXY)
    (Y.arrow ≫ cokernel.π X.arrow)
    (by
      calc
        (Y.arrow ≫ cokernel.π X.arrow) ≫ subobjectQuotientMap hXY
            = Y.arrow ≫ (cokernel.π X.arrow ≫ subobjectQuotientMap hXY) := by
                simp [Category.assoc]
        _ = Y.arrow ≫ cokernel.π Y.arrow := by
              simp [subobjectQuotientMap]
        _ = 0 := cokernel.condition Y.arrow)

/-- The canonical map `Y ⟶ Y / X` followed by the subobject inclusion into `A / X` is the
usual quotient map out of `Y`. -/
theorem subobjectToSubquotient_comp_subobjectSubquotientInclusion {A : C}
    {X Y : Subobject A} (hXY : X ≤ Y) :
    subobjectToSubquotient hXY ≫ (subobjectSubquotientSubobject hXY).arrow =
      Y.arrow ≫ cokernel.π X.arrow := by
  change
    factorThruKernelSubobject
      (subobjectQuotientMap hXY)
      (Y.arrow ≫ cokernel.π X.arrow)
      (by
        calc
          (Y.arrow ≫ cokernel.π X.arrow) ≫ subobjectQuotientMap hXY
              = Y.arrow ≫ (cokernel.π X.arrow ≫ subobjectQuotientMap hXY) := by
                  simp [Category.assoc]
          _ = Y.arrow ≫ cokernel.π Y.arrow := by
                simp [subobjectQuotientMap]
          _ = 0 := cokernel.condition Y.arrow) ≫
        (subobjectSubquotientSubobject hXY).arrow =
      Y.arrow ≫ cokernel.π X.arrow
  rw [factorThruKernelSubobject_comp_arrow]

/-- The canonical inclusion of `Y / X` into `A / X` is a monomorphism. -/
instance subobjectSubquotientSubobject_arrow_mono {A : C} {X Y : Subobject A}
    (hXY : X ≤ Y) : Mono (subobjectSubquotientSubobject hXY).arrow := by
  change Mono (kernelSubobject (subobjectQuotientMap hXY)).arrow
  infer_instance

/-- Inside `Y`, the kernel of `Y ⟶ A / X` is exactly the subobject `X ⊆ Y`. -/
private theorem kernelSubobject_toQuotient_eq_subobjectOfLE {A : C} {X Y : Subobject A}
    (hXY : X ≤ Y) :
    kernelSubobject (Y.arrow ≫ cokernel.π X.arrow) = Subobject.mk (Subobject.ofLE X Y hXY) := by
  apply le_antisymm
  · rw [← Subobject.mk_arrow (kernelSubobject (Y.arrow ≫ cokernel.π X.arrow))]
    refine Subobject.mk_le_mk_of_comm
      (X.factorThru ((kernelSubobject (Y.arrow ≫ cokernel.π X.arrow)).arrow ≫ Y.arrow) ?_) ?_
    · have hFactorsKernel : (kernelSubobject (cokernel.π X.arrow)).Factors
          ((kernelSubobject (Y.arrow ≫ cokernel.π X.arrow)).arrow ≫ Y.arrow) := by
        rw [kernelSubobject_factors_iff]
        simpa [Category.assoc] using kernelSubobject_arrow_comp (Y.arrow ≫ cokernel.π X.arrow)
      have hXkernel : X = kernelSubobject (cokernel.π X.arrow) := by
        exact subobject_eq_kernel_cokernel X
      simpa [hXkernel] using hFactorsKernel
    · apply (cancel_mono Y.arrow).1
      simpa [Category.assoc, Subobject.ofLE_arrow] using
        (Subobject.factorThru_arrow X
          ((kernelSubobject (Y.arrow ≫ cokernel.π X.arrow)).arrow ≫ Y.arrow) _)
  · rw [← Subobject.mk_arrow (kernelSubobject (Y.arrow ≫ cokernel.π X.arrow))]
    refine Subobject.mk_le_mk_of_comm
      (factorThruKernelSubobject (Y.arrow ≫ cokernel.π X.arrow) (Subobject.ofLE X Y hXY) ?_) ?_
    · simpa [Category.assoc, Subobject.ofLE_arrow] using cokernel.condition X.arrow
    · rw [factorThruKernelSubobject_comp_arrow]

/-- The canonical map `Y ⟶ Y / X` kills the subobject `X ⊆ Y`. -/
theorem subobjectToSubquotient_comp_zero {A : C} {X Y : Subobject A} (hXY : X ≤ Y) :
    Subobject.ofLE X Y hXY ≫ subobjectToSubquotient hXY = 0 := by
  refine (cancel_mono (subobjectSubquotientSubobject hXY).arrow).1 ?_
  calc
    (Subobject.ofLE X Y hXY ≫ subobjectToSubquotient hXY) ≫
        (subobjectSubquotientSubobject hXY).arrow
        = Subobject.ofLE X Y hXY ≫ (Y.arrow ≫ cokernel.π X.arrow) := by
            rw [Category.assoc, subobjectToSubquotient_comp_subobjectSubquotientInclusion]
    _ = X.arrow ≫ cokernel.π X.arrow := by
          simp
    _ = 0 := cokernel.condition X.arrow
    _ = 0 ≫ (subobjectSubquotientSubobject hXY).arrow := by
          simp

/-- The canonical quotient map `Y ⟶ Y / X` is an epimorphism. -/
theorem subobjectToSubquotient_epi {A : C} {X Y : Subobject A} (hXY : X ≤ Y) :
    Epi (subobjectToSubquotient hXY) := by
  let e :
      (imageSubobject (Y.arrow ≫ cokernel.π X.arrow) : C) ≅ subobjectSubquotient hXY :=
    Subobject.isoOfEq _ _ (imageSubobjectToQuotient_eq_subobjectSubquotient hXY)
  have hComp :
      factorThruImageSubobject (Y.arrow ≫ cokernel.π X.arrow) ≫ e.hom =
        subobjectToSubquotient hXY := by
    have he_arrow :
        e.hom ≫ (subobjectSubquotientSubobject hXY).arrow =
          (imageSubobject (Y.arrow ≫ cokernel.π X.arrow)).arrow := by
      change
        Subobject.ofLE (imageSubobject (Y.arrow ≫ cokernel.π X.arrow))
            (subobjectSubquotientSubobject hXY)
            (imageSubobjectToQuotient_eq_subobjectSubquotient hXY).le ≫
          (subobjectSubquotientSubobject hXY).arrow =
        (imageSubobject (Y.arrow ≫ cokernel.π X.arrow)).arrow
      exact
        Subobject.ofLE_arrow
          (h := (imageSubobjectToQuotient_eq_subobjectSubquotient hXY).le)
    refine (cancel_mono (subobjectSubquotientSubobject hXY).arrow).1 ?_
    calc
      (factorThruImageSubobject (Y.arrow ≫ cokernel.π X.arrow) ≫ e.hom) ≫
          (subobjectSubquotientSubobject hXY).arrow
          = factorThruImageSubobject (Y.arrow ≫ cokernel.π X.arrow) ≫
              (imageSubobject (Y.arrow ≫ cokernel.π X.arrow)).arrow := by
                rw [Category.assoc, he_arrow]
      _ = Y.arrow ≫ cokernel.π X.arrow := by
            rw [imageSubobject_arrow_comp]
      _ = subobjectToSubquotient hXY ≫ (subobjectSubquotientSubobject hXY).arrow := by
            symm
            exact subobjectToSubquotient_comp_subobjectSubquotientInclusion hXY
  -- Local instance justification (proof-local temporary data): these epimorphism facts only
  -- support the final cancellation step and do not define canonical ambient instances.
  letI : Epi (factorThruImageSubobject (Y.arrow ≫ cokernel.π X.arrow)) := inferInstance
  letI : Epi e.hom := inferInstance
  haveI : Epi (factorThruImageSubobject (Y.arrow ≫ cokernel.π X.arrow) ≫ e.hom) := inferInstance
  simpa [hComp]

/-- The canonical quotient map `Y ⟶ Y / X` is available to typeclass search. -/
instance instEpiSubobjectToSubquotient {A : C} {X Y : Subobject A} (hXY : X ≤ Y) :
    Epi (subobjectToSubquotient hXY) :=
  subobjectToSubquotient_epi hXY

/-- The canonical sequence `0 ⟶ X ⟶ Y ⟶ Y / X ⟶ 0` is short exact. -/
theorem subobjectToSubquotient_shortExact {A : C} {X Y : Subobject A} (hXY : X ≤ Y) :
    (ShortComplex.mk (Subobject.ofLE X Y hXY) (subobjectToSubquotient hXY)
      (subobjectToSubquotient_comp_zero hXY)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  rw [ShortComplex.exact_iff_image_eq_kernel]
  have hKernel :
      kernelSubobject (subobjectToSubquotient hXY) = Subobject.mk (Subobject.ofLE X Y hXY) := by
    calc
      kernelSubobject (subobjectToSubquotient hXY)
          = kernelSubobject
              (subobjectToSubquotient hXY ≫ (subobjectSubquotientSubobject hXY).arrow) := by
                have hMono : Mono (subobjectSubquotientSubobject hXY).arrow :=
                  subobjectSubquotientSubobject_arrow_mono hXY
                symm
                exact
                  @Limits.kernelSubobject_comp_mono _ _ _ _ _ (subobjectToSubquotient hXY)
                    inferInstance _ (subobjectSubquotientSubobject hXY).arrow hMono
      _ = kernelSubobject (Y.arrow ≫ cokernel.π X.arrow) := by
            rw [subobjectToSubquotient_comp_subobjectSubquotientInclusion]
      _ = Subobject.mk (Subobject.ofLE X Y hXY) := by
            exact kernelSubobject_toQuotient_eq_subobjectOfLE hXY
  calc
    imageSubobject (Subobject.ofLE X Y hXY) = Subobject.mk (Subobject.ofLE X Y hXY) := by
      simpa using (Limits.imageSubobject_mono (Subobject.ofLE X Y hXY))
    _ = kernelSubobject (subobjectToSubquotient hXY) := by
      symm
      exact hKernel

/-- The canonical map `Y ⟶ Y / X` is a cokernel of the inclusion `X ⟶ Y`. -/
noncomputable def subobjectToSubquotient_isCokernel {A : C} {X Y : Subobject A}
    (hXY : X ≤ Y) :
    IsColimit (CokernelCofork.ofπ (subobjectToSubquotient hXY)
      (subobjectToSubquotient_comp_zero hXY)) := by
  exact (subobjectToSubquotient_shortExact hXY).gIsCokernel

namespace Subobject.Subquotient

/-- The comparison from the kernel representative of a subquotient to its direct cokernel,
constructed from the two cokernel universal properties. -/
noncomputable def isoCokernel {A : C} {X Y : Subobject A} (hXY : X ≤ Y) :
    subobjectSubquotient hXY ≅ cokernel (Subobject.ofLE X Y hXY) :=
  (subobjectToSubquotient_isCokernel hXY).coconePointUniqueUpToIso
    (t := CokernelCofork.ofπ (cokernel.π (Subobject.ofLE X Y hXY))
      (cokernel.condition (Subobject.ofLE X Y hXY)))
    (cokernelIsCokernel (Subobject.ofLE X Y hXY))

@[reassoc (attr := simp)]
theorem isoCokernel_π {A : C} {X Y : Subobject A} (hXY : X ≤ Y) :
    subobjectToSubquotient hXY ≫ (isoCokernel hXY).hom =
      cokernel.π (Subobject.ofLE X Y hXY) := by
  exact (subobjectToSubquotient_isCokernel hXY).comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (Subobject.ofLE X Y hXY)) WalkingParallelPair.one

/-- The kernel-subobject representative of `Y / X` is isomorphic to the direct cokernel of the
inclusion `X ⟶ Y`. -/
@[stacks 012M "subquotient direct-cokernel comparison"]
theorem isIsomorphicCokernel {A : C} {X Y : Subobject A} (hXY : X ≤ Y) :
    IsIsomorphic (subobjectSubquotient hXY) (cokernel (Subobject.ofLE X Y hXY)) :=
  ⟨isoCokernel hXY⟩

/-- There is a comparison isomorphism from the kernel-subobject representative of `Y / X` to
the direct cokernel which carries the canonical quotient map to the cokernel projection. -/
@[stacks 012M "subquotient comparison projection"]
theorem exists_isoCokernel {A : C} {X Y : Subobject A} (hXY : X ≤ Y) :
    ∃ e : subobjectSubquotient hXY ≅ cokernel (Subobject.ofLE X Y hXY),
      subobjectToSubquotient hXY ≫ e.hom = cokernel.π (Subobject.ofLE X Y hXY) :=
  ⟨isoCokernel hXY, isoCokernel_π hXY⟩

end Subobject.Subquotient

/-- Any epi `Y ⟶ T` with kernel `X ⊆ Y` identifies `T` with the canonical subquotient
`Y / X`. -/
private theorem subobjectSubquotientIsoOfEpi {A : C} {X Y : Subobject A} (hXY : X ≤ Y)
    {T : C} (f : (Y : C) ⟶ T) [Epi f]
    (hKernel : kernelSubobject f = Subobject.mk (Subobject.ofLE X Y hXY)) :
    Nonempty (subobjectSubquotient hXY ≅ T) := by
  have hFactors : (kernelSubobject f).Factors (Subobject.ofLE X Y hXY) := by
    simpa [hKernel] using
      (Subobject.mk_factors_self (Subobject.ofLE X Y hXY) :
        (Subobject.mk (Subobject.ofLE X Y hXY)).Factors (Subobject.ofLE X Y hXY))
  have hzero : Subobject.ofLE X Y hXY ≫ f = 0 := by
    exact (kernelSubobject_factors_iff f (Subobject.ofLE X Y hXY)).1 hFactors
  have hExact :
      (ShortComplex.mk (Subobject.ofLE X Y hXY) f hzero).Exact := by
    rw [ShortComplex.exact_iff_image_eq_kernel]
    calc
      imageSubobject (Subobject.ofLE X Y hXY) = Subobject.mk (Subobject.ofLE X Y hXY) := by
        simpa using (Limits.imageSubobject_mono (Subobject.ofLE X Y hXY))
      _ = kernelSubobject f := by
        simpa using hKernel.symm
  have hShort :
      (ShortComplex.mk (Subobject.ofLE X Y hXY) f hzero).ShortExact := by
    exact ShortComplex.ShortExact.mk' hExact inferInstance inferInstance
  exact ⟨IsColimit.coconePointUniqueUpToIso (subobjectToSubquotient_isCokernel hXY)
    (ShortComplex.ShortExact.gIsCokernel hShort)⟩

/-- An epi from a subobject `Q ≤ S` presents its codomain as a subquotient of `S`. -/
private theorem isSubquotient_of_epi_of_le {B T : C} {Q S : Subobject B}
    (hQS : Q ≤ S) (f : (Q : C) ⟶ T) [Epi f] :
    IsSubquotient T (S : C) := by
  let QS : Subobject (S : C) := Subobject.mk (Subobject.ofLE Q S hQS)
  let KS : Subobject (S : C) := Subobject.mk ((kernelSubobject f).arrow ≫ Subobject.ofLE Q S hQS)
  have hKSQS : KS ≤ QS := by
    change Subobject.mk ((kernelSubobject f).arrow ≫ Subobject.ofLE Q S hQS) ≤
        Subobject.mk (Subobject.ofLE Q S hQS)
    exact Subobject.mk_le_mk_of_comm (kernelSubobject f).arrow (by simp)
  let eQ : (QS : C) ≅ (Q : C) := Subobject.underlyingIso (Subobject.ofLE Q S hQS)
  let g : (QS : C) ⟶ T := eQ.hom ≫ f
  -- Local instance justification (defeq pin): this transported epimorphism is needed only for
  -- the kernel comparison below and is not a canonical instance on arbitrary maps.
  letI : Epi g := by
    dsimp [g]
    infer_instance

  let eK : (KS : C) ≅ (kernelSubobject f : C) :=
    Subobject.underlyingIso ((kernelSubobject f).arrow ≫ Subobject.ofLE Q S hQS)
  have hKernel' : Subobject.mk (Subobject.ofLE KS QS hKSQS) = kernelSubobject g := by
    refine Subobject.mk_eq_of_comm (Subobject.ofLE KS QS hKSQS)
      (eK ≪≫ (kernelSubobjectIsoComp eQ.hom f).symm) ?_
    apply (cancel_mono QS.arrow).1
    calc
      ((eK ≪≫ (kernelSubobjectIsoComp eQ.hom f).symm).hom ≫
          (kernelSubobject g).arrow) ≫
          QS.arrow
          = eK.hom ≫ (((kernelSubobjectIsoComp eQ.hom f).symm).hom ≫
              (kernelSubobject g).arrow) ≫
              QS.arrow := by
                simp [Category.assoc]
      _ = eK.hom ≫ ((kernelSubobject f).arrow ≫ eQ.inv) ≫ QS.arrow := by
            simpa [g, Category.assoc] using
              congrArg (fun k => eK.hom ≫ k ≫ QS.arrow)
                (kernelSubobjectIsoComp_inv_arrow (f := eQ.hom) (g := f))
      _ = eK.hom ≫ (kernelSubobject f).arrow ≫ (eQ.inv ≫ QS.arrow) := by
            simp [Category.assoc]
      _ = eK.hom ≫ (kernelSubobject f).arrow ≫ Subobject.ofLE Q S hQS := by
            rw [Subobject.underlyingIso_arrow]
      _ = KS.arrow := by
            simpa [eK, KS] using
              (Subobject.underlyingIso_hom_comp_eq_mk
                ((kernelSubobject f).arrow ≫ Subobject.ofLE Q S hQS))
      _ = Subobject.ofLE KS QS hKSQS ≫ QS.arrow := by
            rw [Subobject.ofLE_arrow]
  have hKernel : kernelSubobject g = Subobject.mk (Subobject.ofLE KS QS hKSQS) := hKernel'.symm
  obtain ⟨e⟩ := subobjectSubquotientIsoOfEpi hKSQS g hKernel
  have hBase : IsSubquotient (subobjectSubquotient hKSQS) (S : C) := by
    exact ⟨KS, QS, hKSQS, ⟨Iso.refl _⟩⟩
  exact IsSubquotient.of_iso e.symm hBase

/-- The quotient map `Y ⟶ Y / X` already kills the smaller subobject `W ⊆ Y` whenever
`W ≤ X ≤ Y`. -/
private theorem subobjectToSubquotient_comp_zero_of_le_chain {A : C} {W X Y : Subobject A}
    (hWX : W ≤ X) (hXY : X ≤ Y) :
    Subobject.ofLE W Y (show W ≤ Y from hWX.trans hXY) ≫ subobjectToSubquotient hXY = 0 := by
  calc
    Subobject.ofLE W Y (show W ≤ Y from hWX.trans hXY) ≫ subobjectToSubquotient hXY
        = (Subobject.ofLE W X hWX ≫ Subobject.ofLE X Y hXY) ≫ subobjectToSubquotient hXY := by
              rw [Subobject.ofLE_comp_ofLE W X Y hWX hXY]
    _ = Subobject.ofLE W X hWX ≫
            (Subobject.ofLE X Y hXY ≫ subobjectToSubquotient hXY) := by
          rw [Category.assoc]
    _ = Subobject.ofLE W X hWX ≫ 0 := by
          rw [subobjectToSubquotient_comp_zero hXY]
    _ = 0 := by
          simp

/-- The quotient map `Y ⟶ Y / X` descends along the quotient `Y ⟶ Y / W` when
`W ≤ X ≤ Y`. -/
private noncomputable def stageToSubobjectSubquotient {A : C} {W X Y : Subobject A}
    (hWX : W ≤ X) (hXY : X ≤ Y) :
    subobjectSubquotient (show W ≤ Y from hWX.trans hXY) ⟶ subobjectSubquotient hXY :=
  (subobjectToSubquotient_isCokernel (show W ≤ Y from hWX.trans hXY)).desc <|
    CokernelCofork.ofπ (subobjectToSubquotient hXY)
      (subobjectToSubquotient_comp_zero_of_le_chain hWX hXY)

/-- The descended map from `Y / W` to `Y / X` composes with the canonical quotient `Y ⟶ Y / W`
to recover the map `Y ⟶ Y / X`. -/
private theorem subobjectToSubquotient_comp_stageToSubobjectSubquotient {A : C}
    {W X Y : Subobject A} (hWX : W ≤ X) (hXY : X ≤ Y) :
    subobjectToSubquotient (show W ≤ Y from hWX.trans hXY) ≫
        stageToSubobjectSubquotient hWX hXY =
      subobjectToSubquotient hXY := by
  have h := (subobjectToSubquotient_isCokernel (show W ≤ Y from hWX.trans hXY)).fac
      (CokernelCofork.ofπ (subobjectToSubquotient hXY)
        (subobjectToSubquotient_comp_zero_of_le_chain hWX hXY))
      WalkingParallelPair.one
  dsimp at h
  exact h

/-- The descended map `Y / W ⟶ Y / X` is an epimorphism. -/
private theorem stageToSubobjectSubquotient_epi {A : C} {W X Y : Subobject A}
    (hWX : W ≤ X) (hXY : X ≤ Y) :
    Epi (stageToSubobjectSubquotient hWX hXY) := by
  exact epi_of_epi_fac (subobjectToSubquotient_comp_stageToSubobjectSubquotient hWX hXY)

/-- If `W ≤ X ≤ Y ≤ Z` are subobjects of `A`, then the intermediate quotient `Y / X` is a
subquotient of the larger quotient `Z / W`. -/
theorem subobjectSubquotient_isSubquotient_of_le_chain {A : C} {W X Y Z : Subobject A}
    (hWX : W ≤ X) (hXY : X ≤ Y) (hYZ : Y ≤ Z) :
    IsSubquotient (subobjectSubquotient hXY)
      (subobjectSubquotient (hWX.trans <| hXY.trans hYZ)) := by
  let hWY : W ≤ Y := show W ≤ Y from hWX.trans hXY
  let hWZ : W ≤ Z := show W ≤ Z from hWX.trans (hXY.trans hYZ)
  have hEpi : Epi (stageToSubobjectSubquotient hWX hXY) := stageToSubobjectSubquotient_epi hWX hXY
  exact
    @isSubquotient_of_epi_of_le C _ _ (cokernel W.arrow) (subobjectSubquotient hXY)
      (subobjectSubquotientSubobject hWY) (subobjectSubquotientSubobject hWZ)
      (subobjectSubquotientSubobject_le hWY hYZ)
      (stageToSubobjectSubquotient hWX hXY) hEpi

end IsSubquotient

namespace Subobject

variable [Abelian C]

set_option backward.isDefEq.respectTransparency false in
/-- Factorization through a subobject can be checked after an epimorphism. -/
theorem factors_comp_epi_iff {X Y T : C} (S : Subobject Y)
    (e : T ⟶ X) [Epi e] (f : X ⟶ Y) : S.Factors (e ≫ f) ↔ S.Factors f := by
  constructor
  · intro h
    have hz : f ≫ cokernel.π S.arrow = 0 := by
      apply (cancel_epi e).1
      rw [comp_zero, ← Category.assoc, ← S.factorThru_arrow (e ≫ f) h,
        Category.assoc, cokernel.condition, comp_zero]
    exact (factors_iff S f).mpr
      ⟨Abelian.monoLift S.arrow f hz, Abelian.monoLift_comp S.arrow f hz⟩
  · exact factors_of_factors_right e

omit [Abelian C] in
/-- Factorization after a monic ambient inclusion is equivalent to factorization in its source. -/
theorem map_factors_comp_iff {X Y T : C} (i : X ⟶ Y) [Mono i]
    (S : Subobject X) (f : T ⟶ X) :
    ((map i).obj S).Factors (f ≫ i) ↔ S.Factors f := by
  have hm : (map i).obj S = mk (S.arrow ≫ i) := by
    calc
      _ = (map i).obj (mk S.arrow) := congrArg (map i).obj (mk_arrow S).symm
      _ = _ := map_mk _ _
  rw [hm, mk_factors_iff, factors_iff S f]
  change (∃ g : T ⟶ (S : C), g ≫ (S.arrow ≫ i) = f ≫ i) ↔
    ∃ g : T ⟶ (S : C), g ≫ S.arrow = f
  simp only [← Category.assoc, cancel_mono i]

omit [Abelian C] in
/-- A pulled-back subobject, regarded in the ambient object, is determined by the
factorizations of maps into the containing subobject. -/
theorem map_pullback_eq_of_factors [HasPullbacks C] {X Y : C} (S : Subobject X)
    (q : (S : C) ⟶ Y) (B : Subobject Y) (T : Subobject X) (hTS : T ≤ S)
    (h : ∀ {A : C} (f : A ⟶ (S : C)), B.Factors (f ≫ q) ↔ T.Factors (f ≫ S.arrow)) :
    (map S.arrow).obj ((pullback q).obj B) = T := by
  let R := (pullback q).obj B
  have hm : (map S.arrow).obj R = mk (R.arrow ≫ S.arrow) := by
    calc
      _ = (map S.arrow).obj (mk R.arrow) := congrArg (map S.arrow).obj (mk_arrow R).symm
      _ = _ := map_mk _ _
  apply le_antisymm
  · rw [hm]
    have hR : T.Factors (R.arrow ≫ S.arrow) := (h R.arrow).mp
      ((pullback_factors_iff q B R.arrow).mp (factors_self R))
    exact mk_le_of_comm (T.factorThru _ hR) (factorThru_arrow _ _ _)
  · apply le_of_factors
    rw [← ofLE_arrow hTS, map_factors_comp_iff]
    apply pullback_factors
    apply (h (ofLE T S hTS)).mpr
    simpa only [ofLE_arrow] using factors_self T

omit [Abelian C] in
/-- Mapping along a subobject inclusion preserves specified nonempty greatest lower bounds. -/
theorem isGLB_map_arrow [HasPullbacks C] {X : C} (S : Subobject X)
    {I : Sort*} [Nonempty I] (A : I → Subobject (S : C)) (Z : Subobject (S : C))
    (hZ : IsGLB (Set.range A) Z) :
    IsGLB (Set.range fun i ↦ (map S.arrow).obj (A i)) ((map S.arrow).obj Z) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (map S.arrow).monotone (hZ.1 (Set.mem_range_self i))
  · intro W hW
    have hWS : W ≤ S := by
      obtain ⟨i⟩ := ‹Nonempty I›
      have h := (hW (Set.mem_range_self i)).trans ((map S.arrow).monotone (le_top (a := A i)))
      simpa only [map_top, mk_arrow] using h
    have hWZ : (pullback S.arrow).obj W ≤ Z := by
      apply hZ.2
      rintro _ ⟨i, rfl⟩
      simpa only [pullback_map_self] using (pullback S.arrow).monotone (hW (Set.mem_range_self i))
    calc
      W = (map S.arrow).obj ((pullback S.arrow).obj W) := by
        rw [← inf_eq_map_pullback, inf_eq_right.mpr hWS]
      _ ≤ (map S.arrow).obj Z := (map S.arrow).monotone hWZ

omit [Abelian C] in
/-- Mapping along a subobject inclusion preserves specified least upper bounds. -/
theorem isLUB_map_arrow [HasPullbacks C] {X : C} (S : Subobject X)
    {I : Sort*} (A : I → Subobject (S : C)) (B : Subobject (S : C))
    (hB : IsLUB (Set.range A) B) :
    IsLUB (Set.range fun i ↦ (map S.arrow).obj (A i)) ((map S.arrow).obj B) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (map S.arrow).monotone (hB.1 (Set.mem_range_self i))
  · intro W hW
    apply leOfHom (((mapPullbackAdj S.arrow).homEquiv B W).symm ?_)
    apply homOfLE
    apply hB.2
    rintro _ ⟨i, rfl⟩
    exact leOfHom (((mapPullbackAdj S.arrow).homEquiv (A i) W) (homOfLE (hW (Set.mem_range_self i))))

omit [Abelian C] in
/-- Mapping a subobject along a monomorphism preserves its underlying object, with the
canonical composite-arrow representative as intermediate. -/
def mapArrowIso {X Y : C} (i : X ⟶ Y) [Mono i] (S : Subobject X) :
    ((map i).obj S : C) ≅ (S : C) :=
  (isoOfEq _ _ (by
    calc
      (map i).obj S = (map i).obj (mk S.arrow) := congrArg (map i).obj (mk_arrow S).symm
      _ = mk (S.arrow ≫ i) := map_mk _ _)) ≪≫ underlyingIso (S.arrow ≫ i)

omit [Abelian C] in
@[reassoc (attr := simp)]
theorem mapArrowIso_hom_arrow {X Y : C} (i : X ⟶ Y) [Mono i] (S : Subobject X) :
    (mapArrowIso i S).hom ≫ S.arrow ≫ i = ((map i).obj S).arrow := by
  simp only [mapArrowIso, Iso.trans_hom, Category.assoc]
  rw [underlyingIso_hom_comp_eq_mk]
  simp [isoOfEq]

/-- The kernel of a morphism lies in the inverse image of every subobject. -/
theorem kernel_le_pullback_obj {X Y : C} (q : X ⟶ Y) (S : Subobject Y) :
    kernelSubobject q ≤ (pullback q).obj S := by
  apply le_of_factors
  apply pullback_factors
  rw [kernelSubobject_arrow_comp]
  exact factors_zero

/-- A subobject containing the kernel of an epimorphism is recovered from its image. -/
theorem pullback_exists_obj_of_kernel_le {X Y : C} (q : X ⟶ Y) [Epi q]
    (S : Subobject X) (hS : kernelSubobject q ≤ S) :
    (pullback q).obj ((«exists» q).obj S) = S := by
  have hk : kernel.ι q ≫ cokernel.π S.arrow = 0 := by
    rw [← kernelSubobject_arrow', Category.assoc]
    rw [← ofLE_arrow hS]
    simp only [Category.assoc, cokernel.condition, comp_zero]
  let g := Abelian.epiDesc q (cokernel.π S.arrow) hk
  have hqg : q ≫ g = cokernel.π S.arrow := Abelian.comp_epiDesc _ _ _
  have hImage : («exists» q).obj S ≤ kernelSubobject g := by
    rw [exists_obj_eq_imageSubobject_comp]
    apply le_kernelSubobject
    apply imageSubobject_arrow_comp_eq_zero
    rw [Category.assoc, hqg, cokernel.condition]
  apply le_antisymm
  · calc
      (pullback q).obj ((«exists» q).obj S) ≤
          (pullback q).obj (kernelSubobject g) := (pullback q).monotone hImage
      _ = kernelSubobject (q ≫ g) := (kernelSubobject_comp_eq_pullback q g).symm
      _ = S := by rw [hqg, ← subobject_eq_kernel_cokernel S]
  · exact leOfHom ((existsPullbackAdj q).unit.app S)

/-- Inverse image along an epimorphism identifies target subobjects with source subobjects
containing its kernel. Both directions are the existing pullback and image functors. -/
def epiPullbackOrderIso {X Y : C} (q : X ⟶ Y) [Epi q] :
    Subobject Y ≃o Set.Ici (kernelSubobject q) where
  toFun S := ⟨(pullback q).obj S, kernel_le_pullback_obj q S⟩
  invFun S := («exists» q).obj S.1
  left_inv S := exists_obj_pullback_obj_eq_of_epi q S
  right_inv S := Subtype.ext (pullback_exists_obj_of_kernel_le q S.1 S.2)
  map_rel_iff' := by
    intro S T
    constructor
    · intro h
      change (pullback q).obj S ≤ (pullback q).obj T at h
      simpa only [exists_obj_pullback_obj_eq_of_epi] using («exists» q).monotone h
    · intro h
      exact (pullback q).monotone h

/-- Inverse image preserves a specified greatest lower bound, without completeness assumptions. -/
theorem isGLB_pullback_of_epi {X Y : C} (q : X ⟶ Y) [Epi q]
    {I : Sort*} (S : I → Subobject Y) (Z : Subobject Y)
    (hZ : IsGLB (Set.range S) Z) :
    IsGLB (Set.range fun i ↦ (pullback q).obj (S i)) ((pullback q).obj Z) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (pullback q).monotone (hZ.1 (Set.mem_range_self i))
  · intro W hW
    have hImage : («exists» q).obj W ≤ Z := by
      apply hZ.2
      rintro _ ⟨i, rfl⟩
      exact leOfHom (((existsPullbackAdj q).homEquiv W (S i)).symm
        (homOfLE (hW (Set.mem_range_self i))))
    exact (leOfHom ((existsPullbackAdj q).unit.app W)).trans
      ((pullback q).monotone hImage)

/-- Inverse image preserves a specified nonempty least upper bound along an epimorphism.
Nonemptiness is necessary, since the inverse image of bottom is the kernel. -/
theorem isLUB_pullback_of_epi {X Y : C} (q : X ⟶ Y) [Epi q]
    {I : Sort*} [Nonempty I] (S : I → Subobject Y) (B : Subobject Y)
    (hB : IsLUB (Set.range S) B) :
    IsLUB (Set.range fun i ↦ (pullback q).obj (S i)) ((pullback q).obj B) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (pullback q).monotone (hB.1 (Set.mem_range_self i))
  · intro W hW
    have hK : kernelSubobject q ≤ W := by
      obtain ⟨i⟩ := ‹Nonempty I›
      exact (kernel_le_pullback_obj q (S i)).trans (hW (Set.mem_range_self i))
    rw [← pullback_exists_obj_of_kernel_le q W hK]
    apply (pullback q).monotone
    apply hB.2
    rintro _ ⟨i, rfl⟩
    rw [← exists_obj_pullback_obj_eq_of_epi q (S i)]
    exact («exists» q).monotone (hW (Set.mem_range_self i))

namespace Quotient

/-- Quotients of subobjects mapped along a mono retain their underlying quotient objects. -/
def isoOfMono {X Y : C} (i : X ⟶ Y) [Mono i] (B Z : Subobject X) :
    Subobject.intersectionQuotient ((Subobject.map i).obj B) ((Subobject.map i).obj Z) ≅
      Subobject.intersectionQuotient B Z :=
  cokernel.mapIso _ _
    (Subobject.isoOfEq _ _ (Subobject.inf_map i B Z).symm ≪≫ Subobject.mapArrowIso i (B ⊓ Z))
    (Subobject.mapArrowIso i Z) (by
      apply (cancel_mono (Z.arrow ≫ i)).1
      simp only [Category.assoc, Subobject.mapArrowIso_hom_arrow,
        Subobject.ofLE_arrow, Iso.trans_hom]
      simp [Subobject.isoOfEq, Category.assoc])

@[reassoc]
theorem isoOfMono_π {X Y : C} (i : X ⟶ Y) [Mono i] (B Z : Subobject X) :
    Subobject.IntersectionQuotient.π ((Subobject.map i).obj B) ((Subobject.map i).obj Z) ≫
        (isoOfMono i B Z).hom =
      (Subobject.mapArrowIso i Z).hom ≫ Subobject.IntersectionQuotient.π B Z := by
  exact cokernel.π_desc _ _ _

/-- The actual epi from a subobject to its image under an ambient map. -/
def imageRestriction {X Y : C} (q : X ⟶ Y) (S : Subobject X) :
    (S : C) ⟶ ((Subobject.«exists» q).obj S : C) :=
  factorThruImage (S.arrow ≫ q) ≫ (Subobject.existsIsoImage q S).inv

@[reassoc (attr := simp)]
theorem imageRestriction_arrow {X Y : C} (q : X ⟶ Y) (S : Subobject X) :
    imageRestriction q S ≫ ((Subobject.«exists» q).obj S).arrow = S.arrow ≫ q := by
  exact (Subobject.imageFactorisation q S).F.fac

instance imageRestriction_epi {X Y : C} (q : X ⟶ Y) (S : Subobject X) :
    Epi (imageRestriction q S) := by
  dsimp [imageRestriction]
  infer_instance

/-- Image restrictions preserve the inclusion between numerator and denominator. -/
theorem imageRestriction_square {X Y : C} (q : X ⟶ Y) {B Z : Subobject X}
    (hBZ : B ≤ Z) :
    Subobject.ofLE B Z hBZ ≫ imageRestriction q Z =
      imageRestriction q B ≫ Subobject.ofLE _ _ ((Subobject.«exists» q).monotone hBZ) := by
  apply (cancel_mono ((Subobject.«exists» q).obj Z).arrow).1
  simp [Category.assoc]

/-- The map between quotients induced by the two image restrictions. -/
def homOfEpi {X Y : C} (q : X ⟶ Y) {B Z : Subobject X} (hBZ : B ≤ Z) :
    cokernel (Subobject.ofLE B Z hBZ) ⟶
      cokernel (Subobject.ofLE _ _ ((Subobject.«exists» q).monotone hBZ)) :=
  cokernel.map _ _ (imageRestriction q B) (imageRestriction q Z)
    (imageRestriction_square q hBZ)

@[reassoc (attr := simp)]
theorem π_homOfEpi {X Y : C} (q : X ⟶ Y) {B Z : Subobject X} (hBZ : B ≤ Z) :
    cokernel.π (Subobject.ofLE B Z hBZ) ≫ homOfEpi q hBZ =
      imageRestriction q Z ≫
        cokernel.π (Subobject.ofLE _ _ ((Subobject.«exists» q).monotone hBZ)) := by
  simp [homOfEpi]

/-- If the ambient kernel lies in the denominator, the quotient projection kills the
kernel of the numerator's image restriction. -/
theorem kernel_imageRestriction_comp_π {X Y : C} (q : X ⟶ Y)
    {B Z : Subobject X} (hBZ : B ≤ Z) (hK : kernelSubobject q ≤ B) :
    kernel.ι (imageRestriction q Z) ≫ cokernel.π (Subobject.ofLE B Z hBZ) = 0 := by
  let k := kernel.ι (imageRestriction q Z)
  have hk : (kernelSubobject q).Factors (k ≫ Z.arrow) := by
    apply kernelSubobject_factors
    rw [Category.assoc, ← imageRestriction_arrow, ← Category.assoc,
      kernel.condition, zero_comp]
  let b := B.factorThru (k ≫ Z.arrow) (Subobject.factors_of_le _ hK hk)
  have hb : b ≫ Subobject.ofLE B Z hBZ = k := by
    apply (cancel_mono Z.arrow).1
    simp [b, Category.assoc]
  change k ≫ cokernel.π (Subobject.ofLE B Z hBZ) = 0
  rw [← hb, Category.assoc, cokernel.condition, comp_zero]

/-- Descend the original quotient projection to the image of the numerator. -/
def imageToQuotient {X Y : C} (q : X ⟶ Y)
    {B Z : Subobject X} (hBZ : B ≤ Z) (hK : kernelSubobject q ≤ B) :
    ((Subobject.«exists» q).obj Z : C) ⟶ cokernel (Subobject.ofLE B Z hBZ) :=
  Abelian.epiDesc (imageRestriction q Z) (cokernel.π (Subobject.ofLE B Z hBZ))
    (kernel_imageRestriction_comp_π q hBZ hK)

@[reassoc (attr := simp)]
theorem imageRestriction_imageToQuotient {X Y : C} (q : X ⟶ Y)
    {B Z : Subobject X} (hBZ : B ≤ Z) (hK : kernelSubobject q ≤ B) :
    imageRestriction q Z ≫ imageToQuotient q hBZ hK =
      cokernel.π (Subobject.ofLE B Z hBZ) := Abelian.comp_epiDesc _ _ _

theorem imageToQuotient_condition {X Y : C} (q : X ⟶ Y)
    {B Z : Subobject X} (hBZ : B ≤ Z) (hK : kernelSubobject q ≤ B) :
    Subobject.ofLE _ _ ((Subobject.«exists» q).monotone hBZ) ≫
      imageToQuotient q hBZ hK = 0 := by
  apply (cancel_epi (imageRestriction q B)).1
  rw [← Category.assoc, ← imageRestriction_square, Category.assoc,
    imageRestriction_imageToQuotient, cokernel.condition, comp_zero]

/-- The reverse quotient map is a second cokernel descent, with a specified numerator map. -/
def invOfEpi {X Y : C} (q : X ⟶ Y)
    {B Z : Subobject X} (hBZ : B ≤ Z) (hK : kernelSubobject q ≤ B) :
    cokernel (Subobject.ofLE _ _ ((Subobject.«exists» q).monotone hBZ)) ⟶
      cokernel (Subobject.ofLE B Z hBZ) :=
  cokernel.desc _ (imageToQuotient q hBZ hK) (imageToQuotient_condition q hBZ hK)

@[reassoc (attr := simp)]
theorem π_invOfEpi {X Y : C} (q : X ⟶ Y)
    {B Z : Subobject X} (hBZ : B ≤ Z) (hK : kernelSubobject q ≤ B) :
    cokernel.π (Subobject.ofLE _ _ ((Subobject.«exists» q).monotone hBZ)) ≫
      invOfEpi q hBZ hK = imageToQuotient q hBZ hK := by
  simp [invOfEpi]

/-- Quotienting by a subobject containing the ambient kernel commutes with taking images.
The inverse is an explicit epi descent, rather than an inverse selected from an IsIso proof. -/
def isoOfEpi {X Y : C} (q : X ⟶ Y) [Epi q]
    {B Z : Subobject X} (hBZ : B ≤ Z) (hK : kernelSubobject q ≤ B) :
    cokernel (Subobject.ofLE B Z hBZ) ≅
      cokernel (Subobject.ofLE _ _ ((Subobject.«exists» q).monotone hBZ)) where
  hom := homOfEpi q hBZ
  inv := invOfEpi q hBZ hK
  hom_inv_id := by
    apply (cancel_epi (cokernel.π (Subobject.ofLE B Z hBZ))).1
    simp
  inv_hom_id := by
    apply (cancel_epi (cokernel.π
      (Subobject.ofLE _ _ ((Subobject.«exists» q).monotone hBZ)))).1
    apply (cancel_epi (imageRestriction q Z)).1
    simp

/-- The canonical comparison is specified on the source's quotient representatives. -/
@[reassoc (attr := simp)]
theorem isoOfEpi_π {X Y : C} (q : X ⟶ Y) [Epi q]
    {B Z : Subobject X} (hBZ : B ≤ Z) (hK : kernelSubobject q ≤ B) :
    cokernel.π (Subobject.ofLE B Z hBZ) ≫ (isoOfEpi q hBZ hK).hom =
      imageRestriction q Z ≫
        cokernel.π (Subobject.ofLE _ _ ((Subobject.«exists» q).monotone hBZ)) :=
  π_homOfEpi q hBZ

/-- The inverse image of an intersection quotient along an epi has the same quotient.
Its hom and inv come from `isoOfEpi` and transport of the two canonical images. -/
def isoOfEpiPullback {X Y : C} (q : X ⟶ Y) [Epi q] (B Z : Subobject Y) :
    Subobject.intersectionQuotient ((Subobject.pullback q).obj B) ((Subobject.pullback q).obj Z) ≅
      Subobject.intersectionQuotient B Z :=
  isoOfEpi q _root_.inf_le_right
      (_root_.le_inf (Subobject.kernel_le_pullback_obj q B) (Subobject.kernel_le_pullback_obj q Z)) ≪≫
    cokernel.mapIso _ _
      (Subobject.isoOfEq _ _ (by
        rw [← Subobject.inf_pullback, Subobject.exists_obj_pullback_obj_eq_of_epi]))
      (Subobject.isoOfEq _ _ (Subobject.exists_obj_pullback_obj_eq_of_epi q Z))
      (by
        apply (cancel_mono Z.arrow).1
        simp [Subobject.isoOfEq])

/-- The map from the pulled-back numerator to the original numerator is its actual image
restriction followed by the canonical image identification. -/
def pullbackNumeratorMap {X Y : C} (q : X ⟶ Y) [Epi q] (Z : Subobject Y) :
    ((Subobject.pullback q).obj Z : C) ⟶ (Z : C) :=
  imageRestriction q ((Subobject.pullback q).obj Z) ≫
    (Subobject.isoOfEq _ _ (Subobject.exists_obj_pullback_obj_eq_of_epi q Z)).hom

@[reassoc (attr := simp)]
theorem pullbackNumeratorMap_arrow {X Y : C} (q : X ⟶ Y) [Epi q] (Z : Subobject Y) :
    pullbackNumeratorMap q Z ≫ Z.arrow = ((Subobject.pullback q).obj Z).arrow ≫ q := by
  simp [pullbackNumeratorMap, Subobject.isoOfEq, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem isoOfEpiPullback_π {X Y : C} (q : X ⟶ Y) [Epi q] (B Z : Subobject Y) :
    Subobject.IntersectionQuotient.π ((Subobject.pullback q).obj B)
        ((Subobject.pullback q).obj Z) ≫ (isoOfEpiPullback q B Z).hom =
      pullbackNumeratorMap q Z ≫ Subobject.IntersectionQuotient.π B Z := by
  simp only [isoOfEpiPullback, Iso.trans_hom, Subobject.IntersectionQuotient.π]
  rw [← Category.assoc, isoOfEpi_π, Category.assoc]
  simp only [cokernel.mapIso_hom, cokernel.map, cokernel.π_desc]
  simp only [pullbackNumeratorMap, Category.assoc]

end Quotient
end Subobject

end CategoryTheory
