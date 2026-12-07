module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.CategoryTheory.Retract

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.QcAlgebraUnder

/-- A quasi-coherent algebra sheaf is of finite presentation when its structure map on
every affine open is a finitely presented ring homomorphism (Stacks, definition preceding
Tag 05JS). This is an affine-local condition on an arbitrary base scheme. -/
abbrev finitelyPresentableProperty (S : Scheme.{u}) :
    ObjectProperty (Under (schemeCommRingSheaf S)) :=
  fun B ↦ qcAlgebraUnderProperty S B ∧
    ∀ (U : S.Opens), IsAffineOpen U →
      ((InducedCategory.Hom.hom B.hom).app (Opposite.op U)).hom.FinitePresentation

/-- For a quasi-coherent algebra, finite presentation is tested on all affine opens. The
ring homomorphism here is the component defining `qcAlgebraStructureMap`. -/
@[simp] theorem finitelyPresentableProperty_iff (S : Scheme.{u}) (A : S.QcAlgebraUnder) :
    finitelyPresentableProperty S A.obj ↔
      ∀ (U : S.Opens), IsAffineOpen U →
        ((InducedCategory.Hom.hom A.obj.hom).app (Opposite.op U)).hom.FinitePresentation :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨A.property, h⟩⟩

/-- A quasi-coherent retract of an algebra of finite presentation is of finite presentation.
No compactness or separation hypothesis on the base is needed. -/
theorem finitelyPresentableProperty_of_retract
    {S : Scheme.{u}} (A : S.QcAlgebraUnder)
    {B : Under (schemeCommRingSheaf S)} (h : Retract A.obj B)
    (hB : finitelyPresentableProperty S B) : finitelyPresentableProperty S A.obj := by
  refine ⟨A.property, fun U hU ↦ ?_⟩
  let a := ((InducedCategory.Hom.hom A.obj.hom).app (Opposite.op U)).hom
  let b := ((InducedCategory.Hom.hom B.hom).app (Opposite.op U)).hom
  let i := (h.i.right.hom.app (Opposite.op U)).hom
  let r := (h.r.right.hom.app (Opposite.op U)).hom
  have hi : i.comp a = b := by
    exact congrArg (fun f : schemeCommRingSheaf S ⟶ B.right ↦
      (f.hom.app (Opposite.op U)).hom) (Under.w h.i)
  have hr : r.comp b = a := by
    exact congrArg (fun f : schemeCommRingSheaf S ⟶ A.obj.right ↦
      (f.hom.app (Opposite.op U)).hom) (Under.w h.r)
  have hir : r.comp i = RingHom.id _ := by
    exact congrArg (fun f : A.obj ⟶ A.obj ↦
      (f.right.hom.app (Opposite.op U)).hom) h.retract
  have hb : b.FinitePresentation := hB.2 U hU
  have hi_finiteType : i.FiniteType :=
    RingHom.FiniteType.of_comp_finiteType
      (hi.symm ▸ RingHom.FiniteType.of_finitePresentation hb)
  have hr_finitePresentation : r.FinitePresentation :=
    RingHom.FinitePresentation.of_comp_finiteType i
      (hir.symm ▸ RingHom.FinitePresentation.id _) hi_finiteType
  change a.FinitePresentation
  rw [← hr]
  exact hr_finitePresentation.comp hb

/-- Every quasi-coherent algebra sheaf on a quasi-compact quasi-separated scheme is a filtered
colimit of quasi-coherent finitely presentable algebra sheaves. -/
theorem finitelyPresentable_ind
    {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S]
    (A : S.QcAlgebraUnder) :
    (finitelyPresentableProperty S).ind.{u} A.obj := sorry

/-- On a quasi-compact quasi-separated scheme, categorical finite presentability implies
finite presentation on every affine open. This direction uses the filtered-colimit
presentation and the stability of finite presentation under retracts. -/
theorem finitelyPresentableProperty_of_isFinitelyPresentable
    {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S]
    (A : S.QcAlgebraUnder) [IsFinitelyPresentable.{u} A.obj] :
    finitelyPresentableProperty S A.obj := by
  obtain ⟨J, _, _, pres, hpres⟩ := finitelyPresentable_ind A
  obtain ⟨j, i, hi⟩ :=
    IsFinitelyPresentable.exists_hom_of_isColimit pres.isColimit (𝟙 A.obj)
  exact finitelyPresentableProperty_of_retract A ⟨i, pres.ι.app j, hi⟩ (hpres j)

end AlgebraicGeometry.Scheme.QcAlgebraUnder

end
