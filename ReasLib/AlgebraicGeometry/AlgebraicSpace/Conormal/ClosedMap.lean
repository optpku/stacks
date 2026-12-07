module
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IdealQuotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSubobject.Pullback
@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace
variable {S : Scheme.{u}}
/-- Module pullback of algebraic spaces is a left adjoint, hence preserves
cokernels. -/
instance instIsLeftAdjoint_modulesPullback {X Y : AlgebraicSpace S} (h : X ⟶ Y) :
    (Modules.pullback h).IsLeftAdjoint :=
  (Modules.pullbackPushforwardAdjunction h).isLeftAdjoint

namespace Hom.Conormal

/-- The pulled-back ideal of a closed immersion vanishes after mapping to
`i_* 𝒪_Z`. -/
theorem pulledIdeal_vanishes {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : CommSq f i i' g) :
    IdealSubobject.pullbackMap (idealSheafSubobject i') g ≫ idealSheafMap i = 0 :=
  sorry

/-- The comparison `g^* I' ⟶ I` of kernel ideals of closed immersions in a
commutative square. -/
noncomputable def pulledIdealToIdeal {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : CommSq f i i' g) :
    (Modules.pullback g).obj (idealSheaf i') ⟶ idealSheaf i :=
  kernel.lift (idealSheafMap i)
    (IdealSubobject.pullbackMap (idealSheafSubobject i') g)
    (pulledIdeal_vanishes sq) ≫
    (idealSheaf_spec i).inv

/-- The pulled ideal-sheaf action followed by `pulledIdealToIdeal ≫ π` is zero. -/
theorem pulledIdealAction_comp_π {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : CommSq f i i' g) :
    (Modules.pullback g).map
          (Modules.idealAction (idealSheafSubobject i') (idealSheaf i')) ≫
        pulledIdealToIdeal sq ≫
          Modules.quotientByIdeal.π (idealSheafSubobject i) (idealSheaf i) =
      0 :=
  sorry

/-- For closed immersions, the source comparison `g^{-1}(I'/(I')²) ⟶ I/I²`. -/
noncomputable def idealQuotientMap {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : CommSq f i i' g) :
    (Modules.pullback g).obj
        (Modules.quotientByIdeal (idealSheafSubobject i') (idealSheaf i')) ⟶
      Modules.quotientByIdeal (idealSheafSubobject i) (idealSheaf i) :=
  (PreservesCokernel.iso (Modules.pullback g)
      (Modules.idealAction (idealSheafSubobject i') (idealSheaf i'))).hom ≫
    cokernel.desc
      ((Modules.pullback g).map
        (Modules.idealAction (idealSheafSubobject i') (idealSheaf i')))
      (pulledIdealToIdeal sq ≫
        Modules.quotientByIdeal.π (idealSheafSubobject i) (idealSheaf i))
      (pulledIdealAction_comp_π sq)

/-- The closed-immersion comparison is cokernel descent of the pulled kernel
inclusion along the ideal-sheaf action. -/
theorem idealQuotientMap_eq {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : CommSq f i i' g) :
    idealQuotientMap sq =
      (PreservesCokernel.iso (Modules.pullback g)
          (Modules.idealAction (idealSheafSubobject i') (idealSheaf i'))).hom ≫
        cokernel.desc
          ((Modules.pullback g).map
            (Modules.idealAction (idealSheafSubobject i') (idealSheaf i')))
          (pulledIdealToIdeal sq ≫
            Modules.quotientByIdeal.π (idealSheafSubobject i) (idealSheaf i))
          (pulledIdealAction_comp_π sq) :=
  rfl


set_option backward.isDefEq.respectTransparency false in
/-- The fixed comparison sends the pulled-back quotient generators to the
classes of the pulled-back kernel sections. -/
@[reassoc (attr := simp)]
theorem π_comp_idealQuotientMap {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : CommSq f i i' g) :
    (Modules.pullback g).map
        (Modules.quotientByIdeal.π (idealSheafSubobject i') (idealSheaf i')) ≫
        idealQuotientMap sq =
      pulledIdealToIdeal sq ≫
        Modules.quotientByIdeal.π (idealSheafSubobject i) (idealSheaf i) := by
  unfold idealQuotientMap Modules.quotientByIdeal.π
  rw [← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.π_desc]

/-- Elementwise form of the quotient-generator computation on an actual chart. -/
theorem idealQuotientMap_generator {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : CommSq f i i' g)
    (U : (smallEtaleSite X)ᵒᵖ)
    (s : ((Modules.pullback g).obj (idealSheaf i')).val.obj U) :
    (idealQuotientMap sq).val.app U
        (((Modules.pullback g).map
          (Modules.quotientByIdeal.π (idealSheafSubobject i') (idealSheaf i'))).val.app U s) =
      (Modules.quotientByIdeal.π (idealSheafSubobject i) (idealSheaf i)).val.app U
        ((pulledIdealToIdeal sq).val.app U s) :=
  congrArg (fun φ ↦ φ.val.app U s) (π_comp_idealQuotientMap sq)

/-- The generator rule is natural under restriction on the actual small étale site. -/
theorem idealQuotientMap_restrict {Z X Z' X' : AlgebraicSpace S}
    {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : CommSq f i i' g)
    {U V : (smallEtaleSite X)ᵒᵖ} (k : U ⟶ V)
    (s : ((Modules.pullback g).obj
      (Modules.quotientByIdeal (idealSheafSubobject i') (idealSheaf i'))).val.obj U) :
    (Modules.quotientByIdeal (idealSheafSubobject i) (idealSheaf i)).val.map k
        ((idealQuotientMap sq).val.app U s) =
      (idealQuotientMap sq).val.app V
        (((Modules.pullback g).obj
          (Modules.quotientByIdeal (idealSheafSubobject i') (idealSheaf i'))).val.map k s) := by
  exact (congrArg (fun φ ↦ φ s) ((idealQuotientMap sq).val.naturality k)).symm


end Hom.Conormal
end AlgebraicGeometry.AlgebraicSpace
