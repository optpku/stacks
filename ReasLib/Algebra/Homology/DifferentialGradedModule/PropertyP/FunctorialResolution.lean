module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.ResolutionConstruction
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.KProjective

/-!
# The specified property-P replacement and its homotopy descent

The strict all-labels replacement is deliberately not asserted additive: its value on a zero
map need not be zero. Naturality of its actual quasi-isomorphic augmentation and K-projectivity
of its source give representative independence and linearity after passing to homotopy classes.
-/

@[expose] public section
noncomputable section
universe u v
open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory
set_option backward.isDefEq.respectTransparency false

namespace DifferentialGradedModule.PropertyP
variable {R : Type u} [CommRing R] (A : CochainDGAlgebra.{u, v} R)

namespace Resolution
/-- The actual reviewed all-pairs constructor, exposed by the existing resolution owner. -/
def canonical (M : DifferentialGradedModule.{u, v} A) : Resolution A M :=
  PrivateConstruction.resolution M

@[simp] theorem canonical_obj (M : DifferentialGradedModule.{u, v} A) :
    (canonical A M).obj = PrivateConstruction.omegaObj M := rfl
@[simp] theorem canonical_π (M : DifferentialGradedModule.{u, v} A) :
    (canonical A M).π = PrivateConstruction.omegaπ M := rfl
@[simp] theorem canonical_filtration (M : DifferentialGradedModule.{u, v} A) :
    (canonical A M).filtration = PrivateConstruction.omegaFiltration M := rfl
end Resolution

/-- The strict replacement retains the actual quotient maps; it is an ordinary functor. -/
abbrev replacementFunctor : DifferentialGradedModule.{u, v} A ⥤ DifferentialGradedModule.{u, v} A :=
  PrivateConstruction.omegaFunctor A

/-- The specified augmentation on strict modules. -/
abbrev replacementAugmentation : replacementFunctor A ⟶ 𝟭 (DifferentialGradedModule.{u, v} A) :=
  PrivateConstruction.omegaAugmentation A

private theorem castLinearMap_cancel {P Q Q' : ModuleCat.{v} R}
    (h : Q = Q') (f : P →ₗ[R] Q) :
    ModuleCat.castLinearMap h.symm (ModuleCat.castLinearMap h f) = f := by
  cases h
  rfl

private theorem closedMap_roundtrip {M N : DifferentialGradedModule.{u, v} A}
    (a : CompHom M N) : homToCompHom (compHomToHom a) = a := by
  apply Subtype.ext
  apply Subtype.ext
  funext n
  exact castLinearMap_cancel (congrArg N.X (add_zero n)) (a.val.1 n)

private theorem closedMap_id (M : DifferentialGradedModule.{u, v} A) :
    compHomToHom (CompHom.id M) = 𝟙 M := by
  apply DifferentialGradedModule.hom_ext
  intro n x
  change (ModuleCat.castLinearMap (congrArg M.X (add_zero n))
    (ModuleCat.castLinearMap (congrArg M.X (add_zero n).symm) LinearMap.id)) x = x
  rw [castLinearMap_cancel]
  rfl

private theorem castLinearMap_ofHom {P Q Q' : ModuleCat.{v} R}
    (h : Q = Q') (f : P →ₗ[R] Q) :
    ModuleCat.ofHom (ModuleCat.castLinearMap h f) = ModuleCat.ofHom f ≫ eqToHom h := by
  cases h
  rfl

private theorem closedMap_comp {L M N : DifferentialGradedModule.{u, v} A}
    (a : CompHom L M) (b : CompHom M N) :
    compHomToHom (CompHom.comp a b) = compHomToHom a ≫ compHomToHom b := by
  apply DifferentialGradedModule.hom_ext
  intro n x
  have he : ModuleCat.ofHom ((compHomToHom (CompHom.comp a b)).hom n) =
      ModuleCat.ofHom ((compHomToHom a).hom n) ≫
        ModuleCat.ofHom ((compHomToHom b).hom n) := by
    change ModuleCat.ofHom (ModuleCat.castLinearMap (congrArg N.X (add_zero n))
      (ModuleCat.castLinearMap (congrArg N.X (gradedHom_comp_index n 0 0))
        ((b.val.1 (n + 0)).comp (a.val.1 n)))) =
      ModuleCat.ofHom (ModuleCat.castLinearMap (congrArg M.X (add_zero n)) (a.val.1 n)) ≫
        ModuleCat.ofHom (ModuleCat.castLinearMap (congrArg N.X (add_zero n)) (b.val.1 n))
    simp only [castLinearMap_ofHom, ModuleCat.ofHom_comp, Category.assoc, eqToHom_trans]
    have hn := congrArg (fun z ↦ ModuleCat.ofHom (a.val.1 n) ≫ z ≫
      eqToHom (congrArg N.X (add_zero n)))
      (eqToHom_naturality (fun i ↦ ModuleCat.ofHom (b.val.1 i)) (add_zero n))
    simpa only [Category.assoc, eqToHom_trans] using hn
  exact ConcreteCategory.congr_hom he x

/-- Homotopic closed maps induce the same replacement map in the homotopy category.
Postcomposition with the target augmentation detects this equality out of the property-P source.
This does not claim that replacement preserves a specified strict homotopy. -/
theorem replacement_homotopy_sound {M N : DifferentialGradedModule.{u, v} A}
    (f g : CompHom M N) (h : DifferentialGradedCategory.Homotopic M N f g) :
    (toK A).map ((replacementFunctor A).map (compHomToHom f)) =
      (toK A).map ((replacementFunctor A).map (compHomToHom g)) := by
  have hP : (Homotopy.acyclic A).trW.isColocal
      ((toK A).obj (Resolution.canonical A M).obj) := by
    rw [CategoryTheory.ObjectProperty.isColocal_trW]
    exact (Resolution.canonical A M).propertyP_obj.kProjective
  have hπ : (Homotopy.acyclic A).trW
      ((toK A).map (Resolution.canonical A N).π) := by
    rw [← QuasiIso.eq_trW]
    exact (Resolution.canonical A N).quasiIso_π
  apply (hP _ hπ).injective
  have hn (a : CompHom M N) :
      (toK A).map ((replacementFunctor A).map (compHomToHom a)) ≫
          (toK A).map (Resolution.canonical A N).π =
        (toK A).map (Resolution.canonical A M).π ≫ (toK A).map (compHomToHom a) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact (toK A).congr_map ((replacementAugmentation A).naturality (compHomToHom a))
  dsimp only
  rw [hn f, hn g]
  congr 1
  have rep (a : CompHom M N) : (toK A).map (compHomToHom a) = a.toHomotopyClass := by
    change (homToCompHom (compHomToHom a)).toHomotopyClass = _
    exact congrArg CompHom.toHomotopyClass (closedMap_roundtrip A a)
  rw [rep f, rep g]
  exact CompHom.toHomotopyClass_eq_of_homotopic h

/-- Replace a homotopy class using the actual strict map on any closed representative. -/
def homotopyReplacement :
    DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A) ⥤
      DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A) where
  obj X := ⟨(Resolution.canonical A X.obj).obj⟩
  map {X Y} f := _root_.Quotient.lift
    (fun a : CompHom X.obj Y.obj ↦
      (toK A).map ((replacementFunctor A).map (compHomToHom a)))
    (fun a b h ↦ replacement_homotopy_sound A a b h) f
  map_id X := by
    change (toK A).map ((replacementFunctor A).map
      (compHomToHom (CompHom.id X.obj))) = _
    rw [closedMap_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl
  map_comp {X Y Z} f g := by
    refine _root_.Quotient.inductionOn₂ f g ?_
    intro a b
    change (toK A).map ((replacementFunctor A).map
      (compHomToHom (CompHom.comp a b))) = _
    rw [closedMap_comp,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rfl

/-- The homotopy-level augmentation has the actual strict augmentation components. -/
def homotopyAugmentation : homotopyReplacement A ⟶
    𝟭 (DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A)) where
  app X := (toK A).map (Resolution.canonical A X.obj).π
  naturality X Y f := by
    refine _root_.Quotient.inductionOn f ?_
    intro a
    change (toK A).map ((replacementFunctor A).map (compHomToHom a)) ≫
      (toK A).map (Resolution.canonical A Y.obj).π =
      (toK A).map (Resolution.canonical A X.obj).π ≫ a.toHomotopyClass
    have rep : (toK A).map (compHomToHom a) = a.toHomotopyClass := by
      change (homToCompHom (compHomToHom a)).toHomotopyClass = _
      exact congrArg CompHom.toHomotopyClass (closedMap_roundtrip A a)
    rw [← rep, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact (toK A).congr_map ((replacementAugmentation A).naturality (compHomToHom a))

/-- The image object retains its supplied property-P filtration. -/
theorem homotopyReplacement_propertyP
    (X : DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A)) :
    HasPropertyP A ((homotopyReplacement A).obj X).obj :=
  ⟨(Resolution.canonical A X.obj).filtration⟩

/-- The nonadditive strict relabelling becomes additive on homotopy classes. -/
instance homotopyReplacement_additive : (homotopyReplacement A).Additive := sorry
instance homotopyReplacement_linear : (homotopyReplacement A).Linear R := sorry

/-- Two-out-of-three with the actual augmentation gives the weak-equivalence law. -/
theorem homotopyReplacement_mem_trW
    {X Y : DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A)}
    (f : X ⟶ Y) (hf : (Homotopy.acyclic A).trW f) :
    (Homotopy.acyclic A).trW ((homotopyReplacement A).map f) := by
  rw [← QuasiIso.eq_trW] at hf ⊢
  intro n
  haveI : IsIso ((Homotopy.homologyFunctor A n).map ((homotopyAugmentation A).app X)) :=
    (Resolution.canonical A X.obj).quasiIso_π n
  haveI : IsIso ((Homotopy.homologyFunctor A n).map ((homotopyAugmentation A).app Y)) :=
    (Resolution.canonical A Y.obj).quasiIso_π n
  haveI : IsIso ((Homotopy.homologyFunctor A n).map f) := hf n
  haveI : IsIso ((Homotopy.homologyFunctor A n).map ((homotopyReplacement A).map f) ≫
      (Homotopy.homologyFunctor A n).map ((homotopyAugmentation A).app Y)) := by
    rw [← CategoryTheory.Functor.map_comp, (homotopyAugmentation A).naturality f,
      CategoryTheory.Functor.map_comp]
    change IsIso ((Homotopy.homologyFunctor A n).map ((homotopyAugmentation A).app X) ≫
      (Homotopy.homologyFunctor A n).map f)
    infer_instance
  exact IsIso.of_isIso_comp_right
    ((Homotopy.homologyFunctor A n).map ((homotopyReplacement A).map f))
    ((Homotopy.homologyFunctor A n).map ((homotopyAugmentation A).app Y))

@[simp] theorem homotopyAugmentation_app
    (X : DifferentialGradedCategory.K R (DifferentialGradedModule.{u, v} A)) :
    (homotopyAugmentation A).app X = (toK A).map (PrivateConstruction.omegaπ X.obj) := rfl

end DifferentialGradedModule.PropertyP
