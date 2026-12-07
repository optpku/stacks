module

public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint.PlusModel

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-! The right adjoint of the unbounded derived pushforward and the upper-shriek functor
have different domains.  The former is useful infrastructure, but it is not the latter:
for a general morphism the Stacks Project explicitly avoids calling it `f!`. -/

/-- A specified right adjoint to the unbounded derived pushforward on all module complexes.

This is deliberately named independently of `ExceptionalInverseImage`: it is the ambient
right-adjoint datum used by Brown representability, and carries no bounded-below,
quasi-coherent, or compactification information. -/
structure DerivedModuleRightAdjoint {X Y : Scheme.{u}} (f : X ⟶ Y) where
  /-- The ambient right-adjoint functor on all derived module categories. -/
  functor : RingedSpace.ModuleDerived Y.toRingedSpace ⥤
    RingedSpace.ModuleDerived X.toRingedSpace
  /-- The defining ambient adjunction `R(f)_* ⊣ functor`. -/
  adjunction : RingedSpace.moduleDerivedPushforward f.toShHom ⊣ functor

/-! `ExceptionalInverseImage` is the source-facing upper-shriek interface.  It is only
parameterized for a finite-type separated morphism over a Noetherian base, and it records the
compactification and the bounded-below quasi-coherent right-adjoint model used in the
construction.  The resulting functor is obtained by restricting that model along the chosen
open immersion.  This definition does not assert an ambient all-module adjunction. -/
structure ExceptionalInverseImage {S : Scheme.{u}} [IsNoetherian S]
    {X Y : Scheme.FiniteTypeSeparatedOver S} (f : X ⟶ Y) where
  /-- The chosen compactification of `f` over `Y`. -/
  compactification : Scheme.Compactification.Of Y.obj.left (Over.mk f.hom.left)
  /-- A bounded-below quasi-coherent right-adjoint model for the proper ambient map. -/
  rightAdjoint : Scheme.DerivedQCoh.PlusRightAdjoint
    compactification.obj.right.hom

namespace ExceptionalInverseImage

variable {S : Scheme.{u}} [IsNoetherian S]
  {X Y : Scheme.FiniteTypeSeparatedOver S} {f : X ⟶ Y}

/-- The upper-shriek functor obtained from the recorded compactification and proper model. -/
abbrev functor (E : ExceptionalInverseImage f) :
    Scheme.DerivedQCoh.Plus Y.obj.left ⥤ Scheme.DerivedQCoh.Plus X.obj.left :=
  Scheme.Compactification.Of.upperShriek f E.compactification E.rightAdjoint.plus

/-- The compactification formula `f! = j* ∘ a`, with `a` the proper right adjoint. -/
theorem functor_def (E : ExceptionalInverseImage f) :
    E.functor = E.rightAdjoint.plus ⋙
      @Scheme.DerivedQCoh.OpenImmersion.pullbackPlus _ _
        (Scheme.Compactification.Of.ι E.compactification)
        E.compactification.property.isOpenImmersion := rfl

/-- For a proper morphism, the open interior in any of its compactifications is proper. -/
theorem interior_isProper (E : ExceptionalInverseImage f) [IsProper f.hom.left] :
    IsProper (Scheme.Compactification.Of.ι E.compactification) := by
  change IsProper E.compactification.obj.hom.left
  letI : IsProper E.compactification.obj.right.hom := E.compactification.property.isProper
  letI : IsProper
      (E.compactification.obj.hom.left ≫ E.compactification.obj.right.hom) := by
    rw [Over.w]
    exact inferInstanceAs (IsProper f.hom.left)
  exact IsProper.of_comp E.compactification.obj.hom.left E.compactification.obj.right.hom

/-- The interior of a compactification of a proper morphism is open and closed. -/
theorem interior_range_isClosed (E : ExceptionalInverseImage f) [IsProper f.hom.left] :
    IsClosed ((Scheme.Compactification.Of.ι E.compactification).opensRange :
      Set E.compactification.obj.right.left) := by
  letI := E.interior_isProper
  exact (Scheme.Compactification.Of.ι E.compactification).isClosedMap.isClosed_range

/-- Package explicit compactification and right-adjoint data as an upper-shriek model. -/
def ofCompactification
    (compactification : Scheme.Compactification.Of Y.obj.left (Over.mk f.hom.left))
    (rightAdjoint : Scheme.DerivedQCoh.PlusRightAdjoint
      compactification.obj.right.hom) :
    ExceptionalInverseImage f :=
  ⟨compactification, rightAdjoint⟩

/-- For a proper morphism, choose its identity compactification and the specified
proper right-adjoint model. -/
def ofProper (f : X ⟶ Y) [IsProper f.hom.left]
    (A : Scheme.DerivedQCoh.PlusRightAdjoint f.hom.left) :
    ExceptionalInverseImage f :=
  ofCompactification
    (@Scheme.Compactification.Of.mk Y.obj.left (Over.mk f.hom.left)
      (Over.mk f.hom.left) (𝟙 (Over.mk f.hom.left))
      (inferInstanceAs (IsOpenImmersion (𝟙 X.obj.left)))
      (inferInstanceAs (QuasiCompact (𝟙 X.obj.left)))
      (inferInstanceAs (IsProper f.hom.left))) A

/-- With the identity compactification of a proper morphism, upper shriek is the
specified bounded-below restriction of the right adjoint. -/
def ofProperFunctorIso (f : X ⟶ Y) [IsProper f.hom.left]
    (A : Scheme.DerivedQCoh.PlusRightAdjoint f.hom.left) :
    (ofProper f A).functor ≅ A.plus :=
  Functor.isoWhiskerLeft A.plus
      (Scheme.DerivedQCoh.OpenImmersion.pullbackPlusIdIso X.obj.left) ≪≫
    Functor.rightUnitor A.plus

/-- The proper comparison is restriction along the identity followed by its canonical
identity-pullback map. -/
@[simp]
theorem ofProperFunctorIso_hom_app (f : X ⟶ Y) [IsProper f.hom.left]
    (A : Scheme.DerivedQCoh.PlusRightAdjoint f.hom.left)
    (K : Scheme.DerivedQCoh.Plus Y.obj.left) :
    (ofProperFunctorIso f A).hom.app K =
      (Scheme.DerivedQCoh.OpenImmersion.pullbackPlusIdIso X.obj.left).hom.app
        (A.plus.obj K) := by
  change (Scheme.DerivedQCoh.OpenImmersion.pullbackPlusIdIso X.obj.left).hom.app
    (A.plus.obj K) ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The inverse proper comparison uses the given inverse of identity pullback. -/
@[simp]
theorem ofProperFunctorIso_inv_app (f : X ⟶ Y) [IsProper f.hom.left]
    (A : Scheme.DerivedQCoh.PlusRightAdjoint f.hom.left)
    (K : Scheme.DerivedQCoh.Plus Y.obj.left) :
    (ofProperFunctorIso f A).inv.app K =
      (Scheme.DerivedQCoh.OpenImmersion.pullbackPlusIdIso X.obj.left).inv.app
        (A.plus.obj K) := by
  change 𝟙 _ ≫
    (Scheme.DerivedQCoh.OpenImmersion.pullbackPlusIdIso X.obj.left).inv.app
      (A.plus.obj K) = _
  exact Category.id_comp _

/-- Changing the right-adjoint model for a fixed compactification uses adjunction uniqueness,
then restriction along the same open immersion. -/
def changeRightAdjointIso (E : ExceptionalInverseImage f)
    (A : Scheme.DerivedQCoh.PlusRightAdjoint E.compactification.obj.right.hom) :
    E.functor ≅ (ofCompactification E.compactification A).functor :=
  Functor.isoWhiskerRight (E.rightAdjoint.iso A)
    (@Scheme.DerivedQCoh.OpenImmersion.pullbackPlus _ _
      (Scheme.Compactification.Of.ι E.compactification)
      E.compactification.property.isOpenImmersion)

/-- The forward comparison is the restriction of the canonical right-adjoint uniqueness map. -/
theorem changeRightAdjointIso_hom_app (E : ExceptionalInverseImage f)
    (A : Scheme.DerivedQCoh.PlusRightAdjoint E.compactification.obj.right.hom)
    (K : Scheme.DerivedQCoh.Plus Y.obj.left) :
    (E.changeRightAdjointIso A).hom.app K =
      (@Scheme.DerivedQCoh.OpenImmersion.pullbackPlus _ _
        (Scheme.Compactification.Of.ι E.compactification)
        E.compactification.property.isOpenImmersion).map
        ((E.rightAdjoint.iso A).hom.app K) := rfl

section ProperComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The compactification formula before forgetting quasicoherent cohomology. -/
def restrictionIso (E : ExceptionalInverseImage f) :
    E.functor ⋙ DerivedCategory.Plus.CohomologyIn.toUnbounded
        (RingedSpace.quasiCoherentModuleProperty X.obj.left.toRingedSpace) ≅
      DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty Y.obj.left.toRingedSpace) ⋙
        (E.rightAdjoint.right ⋙ DerivedQCoh.OpenImmersion.pullback E.compactification.ι) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft E.rightAdjoint.plus
      (DerivedQCoh.OpenImmersion.exactPullbackPlusRestrictionIso E.compactification.ι) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight E.rightAdjoint.restrictionIso
      (DerivedQCoh.OpenImmersion.pullback E.compactification.ι) ≪≫
    Functor.associator _ _ _

/-- For a proper morphism, any compactification model on unbounded QCoh is right adjoint
to derived QCoh pushforward: its open interior is also closed. -/
def properAdjunction (E : ExceptionalInverseImage f) [IsProper f.hom.left] :
    DerivedQCoh.pushforwardCohomologyIn f.hom.left ⊣
      E.rightAdjoint.right ⋙ DerivedQCoh.OpenImmersion.pullback E.compactification.ι := by
  let j := E.compactification.ι
  let p := E.compactification.obj.right.hom
  letI : IsProper j := E.interior_isProper
  let aj := DerivedQCoh.OpenImmersion.pushforwardPullbackAdjunction j
    E.interior_range_isClosed
  have hfac : j ≫ p = f.hom.left := Over.w E.compactification.obj.hom
  let e := DerivedQCoh.OpenImmersion.pushforwardCompIso j p ≪≫
    DerivedQCoh.pushforwardCohomologyIn.congrIso hfac
  exact (aj.comp E.rightAdjoint.adjunction).ofNatIsoLeft e

/-- The canonical right-adjoint uniqueness map for the proper compactification model. -/
def properRightAdjointIso (E : ExceptionalInverseImage f) [IsProper f.hom.left]
    (A : DerivedQCoh.PlusRightAdjoint f.hom.left) :
    E.rightAdjoint.right ⋙ DerivedQCoh.OpenImmersion.pullback E.compactification.ι ≅ A.right :=
  (properAdjunction E).rightAdjointUniq A.adjunction

/-- The proper model comparison is characterized by the actual pushforward counits. -/
theorem properRightAdjointIso_hom_app_counit (E : ExceptionalInverseImage f)
    [IsProper f.hom.left] (A : DerivedQCoh.PlusRightAdjoint f.hom.left)
    (K : DerivedQCoh Y.obj.left) :
    (DerivedQCoh.pushforwardCohomologyIn f.hom.left).map
        ((properRightAdjointIso E A).hom.app K) ≫ A.adjunction.counit.app K =
      (properAdjunction E).counit.app K :=
  Adjunction.rightAdjointUniq_hom_app_counit (properAdjunction E) A.adjunction K

/-- Compare the two bounded-below models after forgetting only boundedness. -/
def properComparisonUnbounded (E : ExceptionalInverseImage f) [IsProper f.hom.left]
    (A : DerivedQCoh.PlusRightAdjoint f.hom.left) :
    E.functor ⋙ DerivedCategory.Plus.CohomologyIn.toUnbounded
        (RingedSpace.quasiCoherentModuleProperty X.obj.left.toRingedSpace) ≅
      A.plus ⋙ DerivedCategory.Plus.CohomologyIn.toUnbounded
        (RingedSpace.quasiCoherentModuleProperty X.obj.left.toRingedSpace) :=
  restrictionIso E ≪≫
    Functor.isoWhiskerLeft
      (DerivedCategory.Plus.CohomologyIn.toUnbounded
        (RingedSpace.quasiCoherentModuleProperty Y.obj.left.toRingedSpace))
      (properRightAdjointIso E A) ≪≫
    A.restrictionIso.symm

/-- For proper `f`, identify any chosen compactification model of `f!` with the restriction
of the specified QCoh right adjoint (Stacks, Duality, proper clause). -/
def properFunctorIso (E : ExceptionalInverseImage f) [IsProper f.hom.left]
    (A : DerivedQCoh.PlusRightAdjoint f.hom.left) : E.functor ≅ A.plus :=
  (((ObjectProperty.fullyFaithfulι (DerivedCategory.Plus.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.obj.left.toRingedSpace))).comp
    DerivedCategory.TStructure.t.plus.fullyFaithfulι).whiskeringRight
      (DerivedQCoh.Plus Y.obj.left)).preimageIso
    (Functor.isoWhiskerRight (properComparisonUnbounded E A)
      (DerivedQCoh.inclusion X.obj.left))

/-- The ambient forward map is the lift of the counit-compatible unbounded comparison. -/
theorem properFunctorIso_hom_app (E : ExceptionalInverseImage f) [IsProper f.hom.left]
    (A : DerivedQCoh.PlusRightAdjoint f.hom.left) (K : DerivedQCoh.Plus Y.obj.left) :
    ((properFunctorIso E A).hom.app K).hom.hom =
      ((properComparisonUnbounded E A).hom.app K).hom := rfl

/-- The ambient inverse is lifted from the already constructed inverse comparison. -/
theorem properFunctorIso_inv_app (E : ExceptionalInverseImage f) [IsProper f.hom.left]
    (A : DerivedQCoh.PlusRightAdjoint f.hom.left) (K : DerivedQCoh.Plus Y.obj.left) :
    ((properFunctorIso E A).inv.app K).hom.hom =
      ((properComparisonUnbounded E A).inv.app K).hom := rfl

end ProperComparison

end ExceptionalInverseImage

namespace DerivedModuleRightAdjoint

/-- Construct ambient right-adjoint data from a specified adjunction.

The result is `DerivedModuleRightAdjoint`, not `ExceptionalInverseImage`; this distinction
prevents an arbitrary right adjoint on all modules from being used as `f!`. -/
def ofAdjunction {X Y : Scheme.{u}} (f : X ⟶ Y)
    (functor : RingedSpace.ModuleDerived Y.toRingedSpace ⥤
      RingedSpace.ModuleDerived X.toRingedSpace)
    (adjunction : RingedSpace.moduleDerivedPushforward f.toShHom ⊣ functor) :
    DerivedModuleRightAdjoint f :=
  ⟨functor, adjunction⟩

end DerivedModuleRightAdjoint

namespace ExceptionalInverseImage

/-! Compatibility name retained for existing imports.  It constructs the explicitly named
ambient right-adjoint package and therefore does not identify that package with `f!`. -/
def ofAdjunction {X Y : Scheme.{u}} (f : X ⟶ Y)
    (functor : RingedSpace.ModuleDerived Y.toRingedSpace ⥤
      RingedSpace.ModuleDerived X.toRingedSpace)
    (adjunction : RingedSpace.moduleDerivedPushforward f.toShHom ⊣ functor) :
    DerivedModuleRightAdjoint f :=
  DerivedModuleRightAdjoint.ofAdjunction f functor adjunction

end ExceptionalInverseImage

end AlgebraicGeometry.Scheme
