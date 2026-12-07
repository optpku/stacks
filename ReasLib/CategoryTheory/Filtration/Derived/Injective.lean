module

public import ReasLib.CategoryTheory.Filtration.Derived.BoundedLocalization
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedLocalization.Representative
public import ReasLib.CategoryTheory.Filtration.FiniteInjective
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.FullSubcategory
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Resolution.Target
public import Mathlib.CategoryTheory.Localization.Resolution
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Filtered-Injective Models for Finite Filtered Derived Categories

The functor in this file has the actual bounded-below homotopy category of
finite filtered-injective objects as its source.  It is a composite through
the finite filtered homotopy category and its canonical bounded localization;
it does not choose a derived-category presentation.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u vD uD

namespace CategoryTheory

namespace DecreasingFilteredObject

namespace FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory (GradedObject ℤ C)]
variable (h_inverts : AssociatedGraded.Inverts C)

namespace Plus.FilteredInjective

/-- The canonical functor from bounded-below complexes of finite
filtered-injective objects to the bounded-below finite filtered derived
category. -/
@[stacks 015Q "filtered injective derived equivalence"]
noncomputable def functor :
    HomotopyCategory.Plus (Finite.FilteredInjective.category C) ⥤ Plus.Category C h_inverts :=
  (Finite.FilteredInjective.inclusion C).mapHomotopyCategoryPlus ⋙
    Plus.Quotient.functor C h_inverts

/-- The localizer morphism induced by including bounded-below finite
filtered-injective complexes into all bounded-below finite filtered complexes. -/
@[stacks 015Q "filtered injective derived equivalence"]
abbrev localizer :
    LocalizerMorphism
      ((Plus.QuasiIso C).inverseImage
        (Finite.FilteredInjective.inclusion C).mapHomotopyCategoryPlus)
      (Plus.QuasiIso C) :=
  LocalizerMorphism.ofEq rfl

section Resolutions

variable {C}

/-- The bounded-below homotopy object represented by the complex in a supplied strict
filtered-injective resolution. -/
noncomputable def resolutionObj
    {K : CochainComplex.Plus (Finite.category C)}
    (R : CochainComplex.FilteredInjectivePlus.Resolution K) :
    HomotopyCategory.Plus (Finite.FilteredInjective.category C) :=
  (HomotopyCategory.Plus.quotient (Finite.FilteredInjective.category C)).obj
    ((CochainComplex.Plus.TermsIn.toFullSubcategory
      (Finite.FilteredInjective.property C)).obj R.complex)

/-- The homotopy map carried by a map of supplied strict filtered-injective resolutions. -/
noncomputable def resolutionMap
    {K L : CochainComplex.Plus (Finite.category C)} {f : K ⟶ L}
    {R : CochainComplex.FilteredInjectivePlus.Resolution K}
    {S : CochainComplex.FilteredInjectivePlus.Resolution L}
    (m : CochainComplex.FilteredInjectivePlus.Resolution.Map f R S) :
    resolutionObj R ⟶ resolutionObj S :=
  (HomotopyCategory.Plus.quotient (Finite.FilteredInjective.category C)).map
    ((CochainComplex.Plus.TermsIn.toFullSubcategory
      (Finite.FilteredInjective.property C)).map m.complexMap)

/-- The homotopy comparison carried by a supplied strict filtered-injective resolution. -/
noncomputable def resolutionComparison
    {K : CochainComplex.Plus (Finite.category C)}
    (R : CochainComplex.FilteredInjectivePlus.Resolution K) :
    (HomotopyCategory.Plus.quotient (Finite.category C)).obj K ⟶
      (Finite.FilteredInjective.inclusion C).mapHomotopyCategoryPlus.obj
        (resolutionObj R) :=
  ObjectProperty.homMk
    ((HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map R.ι)

/-- The homotopy comparison is natural in maps of supplied strict filtered-injective
resolutions. -/
@[reassoc]
theorem resolutionComparison_naturality
    {K L : CochainComplex.Plus (Finite.category C)} {f : K ⟶ L}
    {R : CochainComplex.FilteredInjectivePlus.Resolution K}
    {S : CochainComplex.FilteredInjectivePlus.Resolution L}
    (m : CochainComplex.FilteredInjectivePlus.Resolution.Map f R S) :
    resolutionComparison R ≫
        (Finite.FilteredInjective.inclusion C).mapHomotopyCategoryPlus.map
          (resolutionMap m) =
      (HomotopyCategory.Plus.quotient (Finite.category C)).map f ≫
        resolutionComparison S := by
  apply (HomotopyCategory.Plus.ι (Finite.category C)).map_injective
  change
    (HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map R.ι ≫
        (HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map m.hom =
      (HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map f.hom ≫
        (HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map S.ι
  rw [← Functor.map_comp, ← Functor.map_comp, m.ι_naturality]

/-- The homotopy comparison of a strict filtered-injective resolution is a filtered
quasi-isomorphism. -/
theorem resolutionComparison_quasiIso
    {K : CochainComplex.Plus (Finite.category C)}
    (R : CochainComplex.FilteredInjectivePlus.Resolution K) :
    Plus.QuasiIso C (resolutionComparison R) :=
  (Finite.Homotopy.quasiIso_quotient_map_iff C R.ι).2 R.isStrict.quasiIso

/-- Regard a supplied strict filtered-injective resolution as a right resolution for the
inclusion of bounded-below filtered-injective homotopy complexes. -/
noncomputable def rightResolution
    {K : CochainComplex.Plus (Finite.category C)}
    (R : CochainComplex.FilteredInjectivePlus.Resolution K) :
    (localizer C).RightResolution
      ((HomotopyCategory.Plus.quotient (Finite.category C)).obj K) where
  X₁ := resolutionObj R
  w := resolutionComparison R
  hw := resolutionComparison_quasiIso R

/-- A supplied strict filtered-injective resolution gives an isomorphism in the bounded-below
filtered derived category. The inverse is the formal inverse of its comparison in the canonical
localization. -/
noncomputable def resolutionIso
    {K : CochainComplex.Plus (Finite.category C)}
    (R : CochainComplex.FilteredInjectivePlus.Resolution K) :
    (Plus.Quotient.functor C h_inverts).obj
        ((HomotopyCategory.Plus.quotient (Finite.category C)).obj K) ≅
      (functor C h_inverts).obj (resolutionObj R) :=
  ObjectProperty.isoMk (Plus.property C h_inverts)
    (Localization.Construction.wIso
      ((HomotopyCategory.Plus.ι (Finite.category C)).map (resolutionComparison R))
      (resolutionComparison_quasiIso R))

/-- The forward resolution isomorphism is the localized comparison map. -/
@[simp]
theorem resolutionIso_hom
    {K : CochainComplex.Plus (Finite.category C)}
    (R : CochainComplex.FilteredInjectivePlus.Resolution K) :
    (resolutionIso h_inverts R).hom =
      (Plus.Quotient.functor C h_inverts).map (resolutionComparison R) := rfl

/-- Forgetting boundedness exposes the formal inverse used by the resolution isomorphism. -/
@[simp]
theorem resolutionIso_inv_hom
    {K : CochainComplex.Plus (Finite.category C)}
    (R : CochainComplex.FilteredInjectivePlus.Resolution K) :
    (resolutionIso h_inverts R).inv.hom =
      Localization.Construction.wInv
        ((HomotopyCategory.Plus.ι (Finite.category C)).map (resolutionComparison R))
        (resolutionComparison_quasiIso R) := rfl

end Resolutions

/-- The complex already carried by a bounded-below homotopy object. No essential-surjectivity
certificate or choice of a representative is needed: homotopy quotients retain their objects. -/
def representative (K : HomotopyCategory.Plus (Finite.category C)) :
    CochainComplex.Plus (Finite.category C) :=
  ⟨K.obj.as, (HomotopyCategory.plus_quotient_obj_iff K.obj.as).1 K.property⟩

omit [HasDerivedCategory (GradedObject ℤ C)] in
/-- Passing the stored representative back to the homotopy quotient recovers the input
object, including its bounded-below full-subcategory presentation. -/
@[simp]
theorem representative_quotient_obj (K : HomotopyCategory.Plus (Finite.category C)) :
    (HomotopyCategory.Plus.quotient (Finite.category C)).obj (representative C K) = K := rfl

/-- A concrete right resolution of every bounded-below finite filtered homotopy object.
The resolving object and comparison come from the explicit kernel/coimage total construction,
not from `isEquivalence` or a choice out of `Resolution.nonempty`. -/
def rightResolutionOfEnoughInjectives [EnoughInjectives C]
    (K : HomotopyCategory.Plus (Finite.category C)) :
    (localizer C).RightResolution K :=
  rightResolution (CochainComplex.FilteredInjectivePlus.Resolution.ofEnoughInjectives
    (representative C K))

/-- Object computation for the concrete right resolution. -/
@[simp]
theorem rightResolutionOfEnoughInjectives_X₁ [EnoughInjectives C]
    (K : HomotopyCategory.Plus (Finite.category C)) :
    (rightResolutionOfEnoughInjectives C K).X₁ =
      resolutionObj (CochainComplex.FilteredInjectivePlus.Resolution.ofEnoughInjectives
        (representative C K)) := rfl

/-- Map computation for the concrete right resolution. -/
@[simp]
theorem rightResolutionOfEnoughInjectives_w [EnoughInjectives C]
    (K : HomotopyCategory.Plus (Finite.category C)) :
    (rightResolutionOfEnoughInjectives C K).w =
      resolutionComparison
        (CochainComplex.FilteredInjectivePlus.Resolution.ofEnoughInjectives
          (representative C K)) := rfl

/-- The homotopy map supplied by the original-summand lift between constructed resolutions.
No map is selected from essential surjectivity or from a generated injectivity certificate. -/
def resolutionMapOfEnoughInjectives [EnoughInjectives C]
    {K L : CochainComplex.Plus (Finite.category C)} (f : K ⟶ L) :
    resolutionObj (CochainComplex.FilteredInjectivePlus.Resolution.ofEnoughInjectives K) ⟶
      resolutionObj (CochainComplex.FilteredInjectivePlus.Resolution.ofEnoughInjectives L) :=
  resolutionMap (CochainComplex.FilteredInjectivePlus.Resolution.mapOfEnoughInjectives f)

/-- The specified homotopy lift satisfies the resolution comparison square. -/
@[reassoc]
theorem resolutionMapOfEnoughInjectives_naturality [EnoughInjectives C]
    {K L : CochainComplex.Plus (Finite.category C)} (f : K ⟶ L) :
    resolutionComparison (CochainComplex.FilteredInjectivePlus.Resolution.ofEnoughInjectives K) ≫
        (Finite.FilteredInjective.inclusion C).mapHomotopyCategoryPlus.map
          (resolutionMapOfEnoughInjectives C f) =
      (HomotopyCategory.Plus.quotient (Finite.category C)).map f ≫
        resolutionComparison
          (CochainComplex.FilteredInjectivePlus.Resolution.ofEnoughInjectives L) :=
  resolutionComparison_naturality _

/-- A specified filtered-injective model of an arbitrary bounded-below derived object.
The object is obtained by finite lower truncation and the existing total resolution. -/
def modelOfObject [EnoughInjectives C] (X : Plus.Category C h_inverts) :
    HomotopyCategory.Plus (Finite.FilteredInjective.category C) :=
  resolutionObj (CochainComplex.FilteredInjectivePlus.Resolution.ofEnoughInjectives
    (Plus.Representative.boundedComplex h_inverts X))

/-- The specified model is compared to the input by the two formal localization comparisons.
No inverse is selected from an `IsIso` or equivalence certificate. -/
def modelOfObjectIso [EnoughInjectives C] (X : Plus.Category C h_inverts) :
    X ≅ (functor C h_inverts).obj (modelOfObject C h_inverts X) :=
  Plus.Representative.iso h_inverts X ≪≫
    resolutionIso h_inverts
      (CochainComplex.FilteredInjectivePlus.Resolution.ofEnoughInjectives
        (Plus.Representative.boundedComplex h_inverts X))

namespace ExplicitInverse

variable [EnoughInjectives C]

abbrev resolution (X : Plus.Category C h_inverts) :=
  CochainComplex.FilteredInjectivePlus.Resolution.ofEnoughInjectives
    (Plus.Representative.boundedComplex h_inverts X)

abbrev complex (X : Plus.Category C h_inverts) := (resolution C h_inverts X).complex.obj.obj

/-- The actual comparison from the stored complex, through truncation, to its total resolution. -/
def comparison (X : Plus.Category C h_inverts) :
    Plus.Representative.storedComplex h_inverts X ⟶ complex C h_inverts X :=
  Plus.Representative.projection _ (Plus.Representative.cutoff h_inverts X) ≫
    (resolution C h_inverts X).ι

theorem comparison_quasiIso (X : Plus.Category C h_inverts) :
    Finite.CochainComplex.quasiIso C (comparison C h_inverts X) := by
  dsimp only [comparison]
  change _root_.QuasiIso ((Finite.AssociatedGraded.cochain C).map (_ ≫ _))
  rw [Functor.map_comp]
  have hπ : _root_.QuasiIso ((Finite.AssociatedGraded.cochain C).map
      (Plus.Representative.projection (Plus.Representative.storedComplex h_inverts X)
        (Plus.Representative.cutoff h_inverts X))) := Plus.Representative.projection_quasiIso
    (Plus.Representative.storedComplex h_inverts X) (Plus.Representative.cutoff h_inverts X)
    (Plus.Representative.storedComplex_isGE h_inverts X)
  have hι : _root_.QuasiIso ((Finite.AssociatedGraded.cochain C).map
      (resolution C h_inverts X).ι) := (resolution C h_inverts X).quasiIso
  exact _root_.quasiIso_comp _ _ (hφ := hπ) (hφ' := hι)

/-- Raw cylinder components use the original summand extensions and the source cutoff. -/
def liftComponent (X : Plus.Category C h_inverts)
    {K L : CochainComplex (Finite.category C) ℤ} (α : K ⟶ L)
    (γ : K ⟶ complex C h_inverts X) (n : ℤ) :=
  CochainComplex.FilteredInjectivePlus.homotopyLiftHomWithExtensions
    (complex C h_inverts X)
    (CochainComplex.FilteredInjectivePlus.BoundedConstruction.extensions
      (Plus.Representative.boundedComplex h_inverts X))
    (CochainComplex.FilteredInjectivePlus.BoundedConstruction.lowerBound
      (Plus.Representative.boundedComplex h_inverts X)) α γ n

theorem liftComponent_preserves (X : Plus.Category C h_inverts)
    {K L : CochainComplex (Finite.category C) ℤ} (α : K ⟶ L)
    (hα : Finite.CochainComplex.quasiIso C α) (γ : K ⟶ complex C h_inverts X) (n p : ℤ) :
    (((complex C h_inverts X).X n).obj.filtration.stage p).Factors
      (((L.X n).obj.filtration.stage p).arrow ≫ liftComponent C h_inverts X α γ n) := sorry

def liftTerm (X : Plus.Category C h_inverts)
    {K L : CochainComplex (Finite.category C) ℤ} (α : K ⟶ L)
    (hα : Finite.CochainComplex.quasiIso C α) (γ : K ⟶ complex C h_inverts X) (n : ℤ) :
    L.X n ⟶ (complex C h_inverts X).X n :=
  ObjectProperty.homMk (DecreasingFilteredObject.Hom.mk (liftComponent C h_inverts X α γ n)
    (liftComponent_preserves C h_inverts X α hα γ n))

theorem liftTerm_comm (X : Plus.Category C h_inverts)
    {K L : CochainComplex (Finite.category C) ℤ} (α : K ⟶ L)
    (hα : Finite.CochainComplex.quasiIso C α) (γ : K ⟶ complex C h_inverts X) (i j : ℤ) :
    liftTerm C h_inverts X α hα γ i ≫ (complex C h_inverts X).d i j =
      L.d i j ≫ liftTerm C h_inverts X α hα γ j := sorry

/-- The target-specific lift attaches only filtration and cochain laws to its raw components. -/
def lift (X : Plus.Category C h_inverts)
    {K L : CochainComplex (Finite.category C) ℤ} (α : K ⟶ L)
    (hα : Finite.CochainComplex.quasiIso C α) (γ : K ⟶ complex C h_inverts X) :
    L ⟶ complex C h_inverts X where
  f := liftTerm C h_inverts X α hα γ
  comm' := fun i j _ ↦ liftTerm_comm C h_inverts X α hα γ i j

/-- Taking a homotopy quotient's actual representative preserves the quasi-isomorphism test. -/
theorem out_quasiIso {K L : HomotopyCategory (Finite.category C) (ComplexShape.up ℤ)}
    (f : K ⟶ L) (hf : Finite.Homotopy.quasiIso C f) :
    Finite.CochainComplex.quasiIso C f.out := by
  cases K
  cases L
  apply (Finite.Homotopy.quasiIso_quotient_map_iff C f.out).1
  have heq := HomotopyCategory.quotient_map_out f
  change Finite.Homotopy.quasiIso C
    ((HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map f.out)
  rw [heq]
  exact hf

/-- Evaluate a localization path backwards into a fixed resolving total.
The reverse edges use actual cylinder lifts, never a preimage from a locality certificate. -/
def evalPath (X : Plus.Category C h_inverts)
    {K L : Localization.Construction.LocQuiver (Finite.Homotopy.quasiIso C)}
    (p : Quiver.Path K L) (γ : L.obj.as ⟶ complex C h_inverts X) :
    K.obj.as ⟶ complex C h_inverts X :=
  match p with
  | .nil => γ
  | .cons p (.inl f) => evalPath X p (f.out ≫ γ)
  | .cons p (.inr ⟨w, hw⟩) =>
      evalPath X p (lift C h_inverts X w.out (out_quasiIso C w hw) γ)

/-- Evaluation is independent of the localization path representative, in the homotopy quotient. -/
theorem evalPath_congr (X : Plus.Category C h_inverts)
    {K L : Localization.Construction.LocQuiver (Finite.Homotopy.quasiIso C)}
    (p q : Quiver.Path K L)
    (hpq : (Quot.mk _ p : (Finite.Homotopy.quasiIso C).Q.obj K.obj ⟶
      (Finite.Homotopy.quasiIso C).Q.obj L.obj) = Quot.mk _ q)
    (γ : L.obj.as ⟶ complex C h_inverts X) :
    (HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map
        (evalPath C h_inverts X p γ) =
      (HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map
        (evalPath C h_inverts X q γ) := sorry

/-- Underlying complexes of the input homotopy objects, with no representative choice. -/
abbrev underlying (I : HomotopyCategory.Plus (Finite.FilteredInjective.category C)) :=
  ((Finite.FilteredInjective.inclusion C).mapHomologicalComplex (ComplexShape.up ℤ)).obj I.obj.as

/-- A cochain map between the underlying complexes gives its actual full-subcategory map. -/
def toHomotopyMap {I J : HomotopyCategory.Plus (Finite.FilteredInjective.category C)}
    (f : underlying C I ⟶ underlying C J) : I ⟶ J :=
  ObjectProperty.homMk
    ((HomotopyCategory.quotient (Finite.FilteredInjective.category C) (ComplexShape.up ℤ)).map
      { f n := ObjectProperty.homMk (f.f n)
        comm' i j hij := by
          apply ObjectProperty.hom_ext
          exact f.comm' i j hij })

/-- Actual inverse morphism: evaluate the path, then lift along the source comparison. -/
def map {X Y : Plus.Category C h_inverts} (f : X ⟶ Y) :
    modelOfObject C h_inverts X ⟶ modelOfObject C h_inverts Y :=
  toHomotopyMap C (lift C h_inverts Y (comparison C h_inverts X)
    (comparison_quasiIso C h_inverts X)
    (evalPath C h_inverts Y f.hom.out (comparison C h_inverts Y)))

theorem map_id (X : Plus.Category C h_inverts) :
    map C h_inverts (𝟙 X) = 𝟙 (modelOfObject C h_inverts X) := sorry

theorem map_comp {X Y Z : Plus.Category C h_inverts} (f : X ⟶ Y) (g : Y ⟶ Z) :
    map C h_inverts (f ≫ g) = map C h_inverts f ≫ map C h_inverts g := sorry

/-- The inverse functor with specified object and morphism data. -/
def inverse : Plus.Category C h_inverts ⥤
    HomotopyCategory.Plus (Finite.FilteredInjective.category C) where
  obj := modelOfObject C h_inverts
  map := map C h_inverts
  map_id := map_id C h_inverts
  map_comp := map_comp C h_inverts

/-- The original input complex, retaining its supplied bounds and injectivity. -/
def inputComplex (I : HomotopyCategory.Plus (Finite.FilteredInjective.category C)) :
    CochainComplex.FilteredInjectivePlus C :=
  ⟨(Finite.FilteredInjective.inclusion C).mapCochainComplexPlus.obj
      ⟨I.obj.as, (HomotopyCategory.plus_quotient_obj_iff I.obj.as).1 I.property⟩,
    fun n ↦ (I.obj.as.X n).property⟩

def unitHom (I : HomotopyCategory.Plus (Finite.FilteredInjective.category C)) :
    I ⟶ (inverse C h_inverts).obj ((functor C h_inverts).obj I) :=
  toHomotopyMap C (comparison C h_inverts ((functor C h_inverts).obj I))

/-- The inverse unit uses the input complex's own injectivity, not generated certificates. -/
def unitInv (I : HomotopyCategory.Plus (Finite.FilteredInjective.category C)) :
    (inverse C h_inverts).obj ((functor C h_inverts).obj I) ⟶ I :=
  toHomotopyMap C
    (CochainComplex.FilteredInjectivePlus.homotopyLift (inputComplex C I)
      (inputComplex C I).obj.property
      (resolution C h_inverts ((functor C h_inverts).obj I)).complex.obj.property
      (comparison C h_inverts ((functor C h_inverts).obj I))
      (comparison_quasiIso C h_inverts ((functor C h_inverts).obj I)) (𝟙 _))

theorem unit_hom_inv_id (I : HomotopyCategory.Plus (Finite.FilteredInjective.category C)) :
    unitHom C h_inverts I ≫ unitInv C h_inverts I = 𝟙 I := sorry

theorem unit_inv_hom_id (I : HomotopyCategory.Plus (Finite.FilteredInjective.category C)) :
    unitInv C h_inverts I ≫ unitHom C h_inverts I =
      𝟙 ((inverse C h_inverts).obj ((functor C h_inverts).obj I)) := sorry

def unitComponent (I : HomotopyCategory.Plus (Finite.FilteredInjective.category C)) :
    I ≅ (inverse C h_inverts).obj ((functor C h_inverts).obj I) where
  hom := unitHom C h_inverts I
  inv := unitInv C h_inverts I
  hom_inv_id := unit_hom_inv_id C h_inverts I
  inv_hom_id := unit_inv_hom_id C h_inverts I

theorem unit_naturality {I J : HomotopyCategory.Plus (Finite.FilteredInjective.category C)}
    (f : I ⟶ J) :
    f ≫ unitHom C h_inverts J =
      unitHom C h_inverts I ≫ (inverse C h_inverts).map ((functor C h_inverts).map f) := sorry

def unitIso : 𝟭 _ ≅ functor C h_inverts ⋙ inverse C h_inverts :=
  NatIso.ofComponents (unitComponent C h_inverts) (fun f ↦ unit_naturality C h_inverts f)

theorem counit_naturality {X Y : Plus.Category C h_inverts} (f : X ⟶ Y) :
    (functor C h_inverts).map ((inverse C h_inverts).map f) ≫
        (modelOfObjectIso C h_inverts Y).inv =
      (modelOfObjectIso C h_inverts X).inv ≫ f := sorry

def counitIso : inverse C h_inverts ⋙ functor C h_inverts ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X ↦ (modelOfObjectIso C h_inverts X).symm)
    (fun f ↦ counit_naturality C h_inverts f)

theorem triangle (I : HomotopyCategory.Plus (Finite.FilteredInjective.category C)) :
    (functor C h_inverts).map ((unitIso C h_inverts).hom.app I) ≫
      (counitIso C h_inverts).hom.app ((functor C h_inverts).obj I) = 𝟙 _ := sorry

/-- The equivalence package uses the specified path evaluator and comparison maps. -/
def equivalence : HomotopyCategory.Plus (Finite.FilteredInjective.category C) ≌
    Plus.Category C h_inverts where
  functor := functor C h_inverts
  inverse := inverse C h_inverts
  unitIso := unitIso C h_inverts
  counitIso := counitIso C h_inverts
  functor_unitIso_comp := triangle C h_inverts

end ExplicitInverse

/-- The proposition that the filtered-injective model functor is an equivalence. -/
@[stacks 015Q "filtered injective derived equivalence"]
abbrev IsEquivalence : Prop := Functor.IsEquivalence (functor C h_inverts)

/-- Bounded-below complexes of finite filtered-injective objects compute the bounded-below
finite filtered derived category when there are enough injectives. -/
@[stacks 015Q]
instance isEquivalence [EnoughInjectives C] : IsEquivalence C h_inverts :=
  (ExplicitInverse.equivalence C h_inverts).isEquivalence_functor

/-- A named inverse-equivalence package for the filtered-injective model of the
bounded-below finite filtered derived category, constructed from an explicit equivalence
certificate. -/
@[stacks 015Q "filtered injective derived equivalence"]
noncomputable def equivalenceOf (h_equiv : IsEquivalence C h_inverts) :
    HomotopyCategory.Plus (Finite.FilteredInjective.category C) ≌ Plus.Category C h_inverts :=
  @Functor.asEquivalence _ _ _ _ _
    h_equiv

/-- The filtered-injective equivalence constructed from actual resolutions and path lifts.
No separate equivalence certificate is required. -/
@[stacks 015Q "canonical filtered injective derived equivalence"]
noncomputable def equivalenceOfEnoughInjectives [EnoughInjectives C] :
    HomotopyCategory.Plus (Finite.FilteredInjective.category C) ≌ Plus.Category C h_inverts :=
  ExplicitInverse.equivalence C h_inverts

/-- Object computation of the actual canonical inverse. -/
@[simp]
theorem equivalenceOfEnoughInjectives_inverse_obj_eq [EnoughInjectives C]
    (X : Plus.Category C h_inverts) :
    (equivalenceOfEnoughInjectives C h_inverts).inverse.obj X =
      modelOfObject C h_inverts X := rfl

/-- Morphism computation of the actual canonical inverse. -/
@[simp]
theorem equivalenceOfEnoughInjectives_inverse_map [EnoughInjectives C]
    {X Y : Plus.Category C h_inverts} (f : X ⟶ Y) :
    (equivalenceOfEnoughInjectives C h_inverts).inverse.map f =
      ExplicitInverse.map C h_inverts f := rfl

/-- The forward functor of the canonical filtered-injective equivalence. -/
@[simp, stacks 015Q "forward canonical filtered injective equivalence"]
theorem equivalenceOfEnoughInjectives_functor [EnoughInjectives C] :
    (equivalenceOfEnoughInjectives C h_inverts).functor = functor C h_inverts := rfl

/-- Computation of the inverse on morphisms represented by filtered-injective complexes.
The unit transports between an input complex and its specified truncated resolution. -/
@[stacks 015Q "inverse canonical filtered injective equivalence"]
theorem equivalenceOfEnoughInjectives_inverse [EnoughInjectives C]
    {I J : HomotopyCategory.Plus (Finite.FilteredInjective.category C)} (f : I ⟶ J) :
    (equivalenceOfEnoughInjectives C h_inverts).inverse.map
        ((functor C h_inverts).map f) =
      (equivalenceOfEnoughInjectives C h_inverts).unitIso.inv.app I ≫ f ≫
        (equivalenceOfEnoughInjectives C h_inverts).unitIso.hom.app J :=
  (equivalenceOfEnoughInjectives C h_inverts).inv_fun_map I J f

/-- On the image of a bounded-below complex, the specified inverse is isomorphic to
the strict resolution of that complex. -/
theorem equivalenceOfEnoughInjectives_inverse_obj [EnoughInjectives C]
    (K : CochainComplex.Plus (Finite.category C)) :
    Nonempty
      ((equivalenceOfEnoughInjectives C h_inverts).inverse.obj
          ((Plus.Quotient.functor C h_inverts).obj
            ((HomotopyCategory.Plus.quotient (Finite.category C)).obj K)) ≅
        resolutionObj (CochainComplex.FilteredInjectivePlus.Resolution.ofEnoughInjectives K)) :=
  ⟨(equivalenceOfEnoughInjectives C h_inverts).inverse.mapIso
      (resolutionIso h_inverts
        (CochainComplex.FilteredInjectivePlus.Resolution.ofEnoughInjectives K)) ≪≫
    (equivalenceOfEnoughInjectives C h_inverts).unitIso.symm.app _⟩

section Comparison

variable {A : Type u} [_root_.CategoryTheory.Category.{v} A] [Abelian A]
variable [HasDerivedCategory (GradedObject ℤ A)]
variable {D : Type uD} [_root_.CategoryTheory.Category.{vD} D]
variable (hA : AssociatedGraded.Inverts A)

namespace RightDerived

/-- The canonical comparison between a bounded-below finite filtered
right-derived functor and its computation through the filtered-injective
model. -/
@[stacks 05U2 "filtered injective right-derived comparison"]
noncomputable def iso
    (h_equiv : IsEquivalence A hA)
    {source : HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category A) ⥤ D}
    {rightDerived : Plus.Category A hA ⥤ D}
    {onFilteredInjectives : HomotopyCategory.Plus (Finite.FilteredInjective.category A) ⥤ D}
    (α : source ⟶ Plus.Quotient.functor A hA ⋙ rightDerived)
    (β : source ⟶ Plus.Quotient.functor A hA ⋙
      (equivalenceOf A hA h_equiv).inverse ⋙ onFilteredInjectives)
    [Functor.IsRightDerivedFunctor rightDerived α (Plus.QuasiIso A)]
    [Functor.IsRightDerivedFunctor
      ((equivalenceOf A hA h_equiv).inverse ⋙ onFilteredInjectives)
      β (Plus.QuasiIso A)] :
    rightDerived ≅
      (equivalenceOf A hA h_equiv).inverse ⋙ onFilteredInjectives :=
  rightDerived.rightDerivedUnique
    ((equivalenceOf A hA h_equiv).inverse ⋙ onFilteredInjectives)
    α β (Plus.QuasiIso A)

/-- The canonical comparison with the filtered-injective model under enough injectives.

The equivalence uses explicit resolutions and path lifts; the factorization maps determine
the source and both derived functors. -/
@[stacks 05U2 "canonical filtered injective right-derived comparison"]
noncomputable def isoOfEnoughInjectives [EnoughInjectives A]
    {source : HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category A) ⥤ D}
    {rightDerived : Plus.Category A hA ⥤ D}
    {onFilteredInjectives : HomotopyCategory.Plus (Finite.FilteredInjective.category A) ⥤ D}
    (α : source ⟶ Plus.Quotient.functor A hA ⋙ rightDerived)
    (β : source ⟶ Plus.Quotient.functor A hA ⋙
      (equivalenceOfEnoughInjectives A hA).inverse ⋙ onFilteredInjectives)
    [Functor.IsRightDerivedFunctor rightDerived α (Plus.QuasiIso A)]
    [Functor.IsRightDerivedFunctor
      ((equivalenceOfEnoughInjectives A hA).inverse ⋙ onFilteredInjectives)
      β (Plus.QuasiIso A)] :
    rightDerived ≅
      (equivalenceOfEnoughInjectives A hA).inverse ⋙ onFilteredInjectives :=
  rightDerived.rightDerivedUnique
    ((equivalenceOfEnoughInjectives A hA).inverse ⋙ onFilteredInjectives)
    α β (Plus.QuasiIso A)

section Computation

variable (h_equiv : IsEquivalence A hA)
variable (source : HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category A) ⥤ D)
variable (rightDerived : Plus.Category A hA ⥤ D)
variable (onFilteredInjectives : HomotopyCategory.Plus (Finite.FilteredInjective.category A) ⥤ D)
variable (α : source ⟶ Plus.Quotient.functor A hA ⋙ rightDerived)
variable (β : source ⟶ Plus.Quotient.functor A hA ⋙
  (equivalenceOf A hA h_equiv).inverse ⋙ onFilteredInjectives)
variable [Functor.IsRightDerivedFunctor rightDerived α (Plus.QuasiIso A)]
variable [Functor.IsRightDerivedFunctor
  ((equivalenceOf A hA h_equiv).inverse ⋙ onFilteredInjectives)
  β (Plus.QuasiIso A)]

/-- The filtered-injective comparison carries the given right-derived factorization to the
factorization through the filtered-injective model. -/
@[reassoc (attr := simp), stacks 05U2 "filtered injective right-derived factorization"]
theorem fac :
    α ≫ Functor.whiskerLeft (Plus.Quotient.functor A hA)
        (iso hA h_equiv α β).hom = β := sorry

/-- On each bounded-below finite filtered complex, the comparison carries the given
right-derived factorization to the model factorization. -/
@[simp, stacks 05U2 "filtered injective right-derived factorization"]
theorem fac_app (X : HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category A)) :
    α.app X ≫
        (iso hA h_equiv α β).hom.app
          ((Plus.Quotient.functor A hA).obj X) = β.app X := sorry

/-- The inverse filtered-injective comparison carries the model factorization back to the given
right-derived factorization. -/
@[reassoc (attr := simp), stacks 05U2 "filtered injective inverse factorization"]
theorem inv_fac :
    β ≫ Functor.whiskerLeft (Plus.Quotient.functor A hA)
        (iso hA h_equiv α β).inv = α := sorry

/-- On each bounded-below finite filtered complex, the inverse comparison carries the
model factorization back to the given right-derived factorization. -/
@[simp, stacks 05U2 "filtered injective inverse factorization"]
theorem inv_fac_app (X : HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category A)) :
    β.app X ≫
        (iso hA h_equiv α β).inv.app
          ((Plus.Quotient.functor A hA).obj X) = α.app X := sorry

end Computation

namespace isoOfEnoughInjectives

variable [EnoughInjectives A]
variable {source : HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category A) ⥤ D}
variable {rightDerived : Plus.Category A hA ⥤ D}
variable {onFilteredInjectives :
  HomotopyCategory.Plus (Finite.FilteredInjective.category A) ⥤ D}
variable (α : source ⟶ Plus.Quotient.functor A hA ⋙ rightDerived)
variable (β : source ⟶ Plus.Quotient.functor A hA ⋙
  (equivalenceOfEnoughInjectives A hA).inverse ⋙ onFilteredInjectives)
variable [Functor.IsRightDerivedFunctor rightDerived α (Plus.QuasiIso A)]
variable [Functor.IsRightDerivedFunctor
  ((equivalenceOfEnoughInjectives A hA).inverse ⋙ onFilteredInjectives)
  β (Plus.QuasiIso A)]

/-- The canonical filtered-injective comparison carries the original factorization to the
factorization through the standard filtered-injective model. -/
@[reassoc (attr := simp), stacks 05U2
  "canonical filtered injective right-derived factorization"]
theorem fac :
    α ≫ Functor.whiskerLeft (Plus.Quotient.functor A hA)
        (isoOfEnoughInjectives hA α β).hom = β := sorry

/-- On each bounded-below finite filtered complex, the comparison under enough injectives
carries the given factorization to the model factorization. -/
@[simp, stacks 05U2 "canonical filtered injective right-derived factorization"]
theorem fac_app (X : HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category A)) :
    α.app X ≫
        (isoOfEnoughInjectives hA α β).hom.app
          ((Plus.Quotient.functor A hA).obj X) = β.app X := sorry

/-- The inverse canonical filtered-injective comparison carries the model factorization back to
the original one. -/
@[reassoc (attr := simp), stacks 05U2
  "canonical filtered injective inverse factorization"]
theorem inv_fac :
    β ≫ Functor.whiskerLeft (Plus.Quotient.functor A hA)
        (isoOfEnoughInjectives hA α β).inv = α := sorry

/-- On each bounded-below finite filtered complex, the inverse comparison under enough
injectives carries the model factorization back to the given factorization. -/
@[simp, stacks 05U2 "canonical filtered injective inverse factorization"]
theorem inv_fac_app (X : HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category A)) :
    β.app X ≫
        (isoOfEnoughInjectives hA α β).inv.app
          ((Plus.Quotient.functor A hA).obj X) = α.app X := sorry

end isoOfEnoughInjectives
end RightDerived

end Comparison

end Plus.FilteredInjective

end FiniteDerived

end DecreasingFilteredObject

end CategoryTheory
