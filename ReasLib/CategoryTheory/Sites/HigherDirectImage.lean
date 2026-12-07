module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.Composition

/-!
# Higher Direct Images of Abelian Sheaves

This leaf owns the derived pushforward of sheaves of abelian groups along a
continuous functor of sites.  Ringed-site and topological-space specializations
should build on this site-level owner.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.Sheaf

section

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable (u : D ⥤ C) [Functor.IsContinuous u JD JC]
variable [HasSheafify JC AddCommGrpCat.{v}] [HasSheafify JD AddCommGrpCat.{v}]
variable [HasInjectiveResolutions (Sheaf JC AddCommGrpCat.{v})]

/-- The degree-`i` higher direct image functor on abelian sheaves along a continuous functor of
sites. -/
abbrev higherDirectImageFunctor (i : ℕ) :
    Sheaf JC AddCommGrpCat.{v} ⥤ Sheaf JD AddCommGrpCat.{v} :=
  (u.sheafPushforwardContinuous AddCommGrpCat.{v} JD JC).rightDerived i

/-- The degree-`i` higher direct image of an abelian sheaf along a continuous functor of sites. -/
abbrev higherDirectImage (F : Sheaf JC AddCommGrpCat.{v}) (i : ℕ) :
    Sheaf JD AddCommGrpCat.{v} :=
  (higherDirectImageFunctor u i).obj F

/-- The map induced on higher direct images by a morphism of abelian sheaves. -/
abbrev higherDirectImageMap {F G : Sheaf JC AddCommGrpCat.{v}} (f : F ⟶ G) (i : ℕ) :
    @higherDirectImage C _ D _ JC JD u _ _ _ _ F i ⟶
      @higherDirectImage C _ D _ JC JD u _ _ _ _ G i :=
  (higherDirectImageFunctor u i).map f

/- Lean surface notation for the higher direct image `R⁽i⁾[u](F)`. A thin macro keeps instance
search at use sites instead of forcing it during notation elaboration. -/
scoped macro:max "R⁽" i:term "⁾[" u:term "](" F:term ")" : term =>
  `(@higherDirectImage _ _ _ _ _ _ $u _ _ _ _ $F $i)

namespace HigherDirectImage

/-- A chosen injective resolution computes a higher direct image by applying the sheaf pushforward
degreewise and taking homology. -/
@[stacks 071F "higher direct image from an injective resolution"]
noncomputable abbrev isoHomologyPushforward
    (F : Sheaf JC AddCommGrpCat.{v}) (I : InjectiveResolution F) (i : ℕ) :
    higherDirectImage u F i ≅
      (HomologicalComplex.homologyFunctor (Sheaf JD AddCommGrpCat.{v})
        (ComplexShape.up ℕ) i).obj
          (((u.sheafPushforwardContinuous AddCommGrpCat.{v} JD JC).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj I.cocomplex) :=
  I.isoRightDerivedObj (u.sheafPushforwardContinuous AddCommGrpCat.{v} JD JC) i

end HigherDirectImage

end

end CategoryTheory.Sheaf


namespace CategoryTheory.Sheaf.HigherDirectImage.ModuleCoefficients

open Limits Opposite

universe uC vC uD vD r m

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable (R : Type r) [Ring R]
variable [HasSheafify JC (ModuleCat.{m} R)] [HasSheafify JD (ModuleCat.{m} R)]
variable (u : D ⥤ C) [Functor.IsContinuous u JD JC]

/-- Continuous direct image of module-valued sheaves is additive pointwise. -/
instance pushforward_additive :
    (u.sheafPushforwardContinuous (ModuleCat.{m} R) JD JC).Additive where
  map_add := by intros; rfl

variable [HasInjectiveResolutions (Sheaf JC (ModuleCat.{m} R))]

/-- Ordinary higher direct image with a module carrier universe independent of the sites. -/
abbrev functor (p : ℕ) : Sheaf JC (ModuleCat.{m} R) ⥤ Sheaf JD (ModuleCat.{m} R) :=
  (u.sheafPushforwardContinuous (ModuleCat.{m} R) JD JC).rightDerived p

/-- Ordinary module higher direct image is computed by an actual injective resolution. -/
abbrev isoHomologyPushforward
    (F : Sheaf JC (ModuleCat.{m} R)) (K : InjectiveResolution F) (p : ℕ) :
    (functor (JC := JC) (JD := JD) R u p).obj F ≅
      (((u.sheafPushforwardContinuous (ModuleCat.{m} R) JD JC).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K.cocomplex).homology p :=
  K.isoRightDerivedObj (u.sheafPushforwardContinuous (ModuleCat.{m} R) JD JC) p

/-- The object-cohomology presheaf: derive the inclusion into module-valued presheaves.
Evaluation is exact, so its value is ordinary derived evaluation, as recorded below. -/
abbrev cohomologyPresheafFunctor (p : ℕ) :
    Sheaf JC (ModuleCat.{m} R) ⥤ Cᵒᵖ ⥤ ModuleCat.{m} R :=
  (sheafToPresheaf JC (ModuleCat.{m} R)).rightDerived p

/-- Objectwise cohomology is ordinary right-derived module evaluation. -/
def evaluationIso (U : C) (p : ℕ) :
    cohomologyPresheafFunctor (JC := JC) R p ⋙
        (evaluation Cᵒᵖ (ModuleCat.{m} R)).obj (op U) ≅
      (sheafToPresheaf JC (ModuleCat.{m} R) ⋙
        (evaluation Cᵒᵖ (ModuleCat.{m} R)).obj (op U)).rightDerived p :=
  (Functor.RightDerived.postcompIso _ _ p).symm

/-- The presheaf on the target sending `V` to cohomology over `u(V)`. -/
abbrev presheafFunctor (p : ℕ) :
    Sheaf JC (ModuleCat.{m} R) ⥤ Dᵒᵖ ⥤ ModuleCat.{m} R :=
  cohomologyPresheafFunctor (JC := JC) R p ⋙
    (Functor.whiskeringLeft _ _ (ModuleCat.{m} R)).obj u.op

/-- Sheafifying the underlying pushforward presheaf recovers pushforward by the
sheafification counit. No isomorphism is supplied by the caller. -/
def underivedSheafificationIso :
    (sheafToPresheaf JC (ModuleCat.{m} R) ⋙
        (Functor.whiskeringLeft _ _ (ModuleCat.{m} R)).obj u.op) ⋙
      presheafToSheaf JD (ModuleCat.{m} R) ≅
        u.sheafPushforwardContinuous (ModuleCat.{m} R) JD JC :=
  Functor.associator (u.sheafPushforwardContinuous (ModuleCat.{m} R) JD JC)
      (sheafToPresheaf JD (ModuleCat.{m} R)) (presheafToSheaf JD (ModuleCat.{m} R)) ≪≫
    Functor.isoWhiskerLeft (u.sheafPushforwardContinuous (ModuleCat.{m} R) JD JC)
      (sheafificationNatIso JD (ModuleCat.{m} R)).symm ≪≫
    Functor.rightUnitor _

/-- Canonical computation of ordinary module higher direct image by sheafifying
objectwise cohomology (Stacks 072W). The construction uses exact restriction and
exact sheafification, not an arbitrary object isomorphism or colimit preservation. -/
def sheafificationIso (p : ℕ) :
    presheafFunctor (JC := JC) R u p ⋙ presheafToSheaf JD (ModuleCat.{m} R) ≅ functor (JC := JC) (JD := JD) R u p :=
  Functor.isoWhiskerRight
      (Functor.RightDerived.postcompIso
        (sheafToPresheaf JC (ModuleCat.{m} R))
        ((Functor.whiskeringLeft _ _ (ModuleCat.{m} R)).obj u.op) p).symm
      (presheafToSheaf JD (ModuleCat.{m} R)) ≪≫
    (Functor.RightDerived.postcompIso _ (presheafToSheaf JD (ModuleCat.{m} R)) p).symm ≪≫
    NatIso.rightDerived (underivedSheafificationIso (JC := JC) (JD := JD) R u) p

/-- The computation commutes with every coefficient morphism. -/
@[reassoc]
theorem sheafificationIso_naturality (p : ℕ)
    {F G : Sheaf JC (ModuleCat.{m} R)} (f : F ⟶ G) :
    (presheafToSheaf JD (ModuleCat.{m} R)).map ((presheafFunctor (JC := JC) R u p).map f) ≫
        (sheafificationIso (JC := JC) (JD := JD) R u p).hom.app G =
      (sheafificationIso (JC := JC) (JD := JD) R u p).hom.app F ≫ (functor (JC := JC) (JD := JD) R u p).map f :=
  (sheafificationIso (JC := JC) (JD := JD) R u p).hom.naturality f

end CategoryTheory.Sheaf.HigherDirectImage.ModuleCoefficients
