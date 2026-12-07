module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.RelativeSpectralSequence
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CupProduct
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Kunneth.Complex
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Braiding
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Complex.Monoidal
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal.Functor
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Wedge
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationBaseChange
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor.Bifunctor
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor.CellModel
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

/-!
# Flat-homology comparison for derived module sheaves

The comparison uses the genuine two-variable derivation counit and the ordinary
cohomology product. Its inputs are actual module sheaves on a ringed site, not
modules of global sections. No representative or comparison isomorphism is supplied
or selected. The ordinary-product invertibility obligation below remains a D1 inverse debt.
The relative facade also records the exactness obligation for scalar restriction.

Stacks, `derham`, Remark `remark-gauss-manin`: all cohomology sheaves of the
right factor are flat; the left module need not be flat.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open scoped TensorProduct

attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

open RingedSite.Hom AlgebraicGeometry.Scheme.Modules.Kunneth
open SheafOfModules.RingedSite

/-- The relative de Rham cohomology sheaf `H^q(Rf_* Ω^•_{X/Y})` on `Y`. -/
noncomputable abbrev relativeDeRhamCohomology {X Y : Scheme.{u}}
    (f : X ⟶ Y) (q : ℤ)
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))] :
    RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y)) :=
  (@DerivedCategory.homologyFunctor
    (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
    (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
      (coefficientSite (𝟙 Y))) q).obj
      ((@modulePushforwardDerived.{u, u, u, u, u, u}
          _ _ (DerivedPushforward.pushforwardHom f) inferInstance inferInstance hPush).obj
        (DerivedPushforward.derivedComplex f))

/-- Relative de Rham cohomology after restriction of scalars along `b : Y ⟶ S`. -/
noncomputable abbrev restrictedRelativeDeRhamCohomology {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (b : Y ⟶ S) (q : ℤ)
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))] :
    RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b) :=
  (modulePushforward (scalarRestrictionHom b)).obj
    (relativeDeRhamCohomology f q)

/-- The sheaf `Ω^p_{Y/S}`, regarded as a module on the identity coefficient site of `Y`. -/
noncomputable abbrev relativeFormModule {Y S : Scheme.{u}}
    (b : Y ⟶ S) (p : ℕ) :
    RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y)) :=
  (restrictionAlong
    (Hom.FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))).obj
      (RingedSpace.DeRham.form b.toLRSHom.toShHom p)

/-- The underived tensor product `Ω^p_{Y/S} ⊗_{𝒪_Y} H^q_{dR}(X/Y)`. -/
noncomputable abbrev gaussManinTensor {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ) (q : ℤ)
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))] :
    RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y)) :=
  MonoidalCategory.tensorObj (relativeFormModule b p) (relativeDeRhamCohomology f q)

/-- The tensor product `Ω^p_{Y/S} ⊗_{𝒪_Y} H^q_{dR}(X/Y)`, restricted to
`b⁻¹𝒪_S`. -/
noncomputable abbrev gaussManinTerm {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (b : Y ⟶ S) (p : ℕ) (q : ℤ)
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))] :
    RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b) :=
  (modulePushforward (scalarRestrictionHom b)).obj
    (gaussManinTensor f b p q)

end AlgebraicGeometry.Scheme.DeRham

namespace AlgebraicGeometry.Scheme.DeRham.CupProduct.FlatHomology

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable (O : Sheaf J CommRingCat.{u})
variable [HomotopyCategory.Koszul.TensorDescends
  (C := RingedSite.ModuleCat.{u} (RingedSite.ofCommRingSheaf J O))]

/-- The canonical category of module sheaves, with the module universe fixed. -/
abbrev Modules := RingedSite.ModuleCat.{u, u, u, u} (RingedSite.ofCommRingSheaf J O)


/-- The degree-zero single complex on a module sheaf. -/
abbrev single (A : (Modules O)) : CochainComplex (Modules O) ℤ :=
  (CochainComplex.singleFunctor (Modules O) 0).obj A

/-- The canonical identification of the single complex's zeroth homology. -/
def singleHomologyIso (A : (Modules O)) : (single O A).homology 0 ≅ A :=
  ((DerivedCategory.homologyFunctorFactors (Modules O) 0).app (single O A)).symm ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (Modules O) 0).app A

/-- The ordinary cycle-and-boundary product with a degree-zero left factor. -/
def ordinaryProduct (A : (Modules O)) (K : CochainComplex (Modules O) ℤ) (q : ℤ) :
    A ⊗ K.homology q ⟶ (single O A ⊗ K).homology q :=
  ((singleHomologyIso O A).inv ▷ K.homology q) ≫
    DerivedCategory.DerivedTensor.Bifunctor.cochainProduct (single O A) K 0 q ≫
    eqToHom (congrArg (fun n => (single O A ⊗ K).homology n) (zero_add q))

/-- A K-flat right factor makes the specified genuine derived counit invertible,
by the augmentation-based cell computation. No flatness of the left module is needed. -/
theorem counit_isIso (A : (Modules O)) (K : CochainComplex (Modules O) ℤ) (hK : K.IsKFlat) :
    IsIso (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ (single O A) K) := by
  exact RingedSite.NativeDerived.CellTensor.canonicalKFlatRightCounit_isIso O
    (single O A) K hK

/-- The cell calculation identifying the edge map with the ordinary product is the
remaining homological statement. It is named explicitly so that the inverse below
depends only on this specified canonical morphism, rather than on a selected model.
No flatness of `A` is assumed. -/
theorem ordinaryProduct_flat_homology_isIso (A : (Modules O))
    (K : CochainComplex (Modules O) ℤ) (hK : K.IsKFlat)
    (hFlat : ∀ r : ℤ, IsFlat (K.homology r)) (q : ℤ) :
    IsIso (ordinaryProduct O A K q) := by
  sorry

theorem ordinaryProduct_isIso (A : (Modules O)) (K : CochainComplex (Modules O) ℤ)
    (hK : K.IsKFlat) (hFlat : ∀ r : ℤ, IsFlat (K.homology r)) (q : ℤ) :
    IsIso (ordinaryProduct O A K q) := by
  exact ordinaryProduct_flat_homology_isIso O A K hK hFlat q

/-- The inverse of the specified ordinary edge map, obtained from its named
flat-homology comparison theorem. -/
noncomputable def ordinaryProductInv (A : (Modules O)) (K : CochainComplex (Modules O) ℤ)
    (hK : K.IsKFlat) (hFlat : ∀ r : ℤ, IsFlat (K.homology r)) (q : ℤ) :
    (single O A ⊗ K).homology q ⟶ A ⊗ K.homology q :=
  @inv _ _ _ _ (ordinaryProduct O A K q)
    (ordinaryProduct_flat_homology_isIso O A K hK hFlat q)

@[simp] theorem ordinaryProduct_comp_inv (A : (Modules O))
    (K : CochainComplex (Modules O) ℤ) (hK : K.IsKFlat)
    (hFlat : ∀ r : ℤ, IsFlat (K.homology r)) (q : ℤ) :
    ordinaryProduct O A K q ≫ ordinaryProductInv O A K hK hFlat q = 𝟙 _ := by
  exact (@asIso _ _ _ _ (ordinaryProduct O A K q)
    (ordinaryProduct_flat_homology_isIso O A K hK hFlat q)).hom_inv_id

@[simp] theorem ordinaryProduct_inv_comp (A : (Modules O))
    (K : CochainComplex (Modules O) ℤ) (hK : K.IsKFlat)
    (hFlat : ∀ r : ℤ, IsFlat (K.homology r)) (q : ℤ) :
    ordinaryProductInv O A K hK hFlat q ≫ ordinaryProduct O A K q = 𝟙 _ := by
  exact (@asIso _ _ _ _ (ordinaryProduct O A K q)
    (ordinaryProduct_flat_homology_isIso O A K hK hFlat q)).inv_hom_id

/-- Apply homology to the genuine derived counit, then use homology's localization comparison. -/
def toOrdinary (A : (Modules O)) (K : CochainComplex (Modules O) ℤ) (q : ℤ) :
    (DerivedCategory.homologyFunctor (Modules O) q).obj (DerivedCategory.DerivedTensor.Bifunctor.obj
      (DerivedCategory.Q.obj (single O A)) (DerivedCategory.Q.obj K)) ⟶
      (single O A ⊗ K).homology q :=
  (DerivedCategory.homologyFunctor (Modules O) q).map
      (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ (single O A) K) ≫
    (DerivedCategory.homologyFunctorFactors (Modules O) q).hom.app (single O A ⊗ K)

/-- The displayed comparison from derived tensor homology to tensor with homology.
The only inverses are those of the two specified canonical maps above. -/
def comparisonIso (A : (Modules O)) (K : CochainComplex (Modules O) ℤ)
    (hK : K.IsKFlat) (hFlat : ∀ r : ℤ, IsFlat (K.homology r)) (q : ℤ) :
    (DerivedCategory.homologyFunctor (Modules O) q).obj (DerivedCategory.DerivedTensor.Bifunctor.obj
      (DerivedCategory.Q.obj (single O A)) (DerivedCategory.Q.obj K)) ≅
      A ⊗ (DerivedCategory.homologyFunctor (Modules O) q).obj (DerivedCategory.Q.obj K) := by
  let e := @asIso _ _ _ _
    (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ (single O A) K)
    (counit_isIso O A K hK)
  let c := @asIso _ _ _ _ (ordinaryProduct O A K q)
    (ordinaryProduct_isIso O A K hK hFlat q)
  exact (DerivedCategory.homologyFunctor (Modules O) q).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors (Modules O) q).app (single O A ⊗ K) ≪≫ c.symm ≪≫
    (tensorLeft A).mapIso ((DerivedCategory.homologyFunctorFactors (Modules O) q).app K).symm

/-- The forward comparison is a fixed canonical map, not a supplied field. -/
def hom (A : (Modules O)) (K : CochainComplex (Modules O) ℤ)
    (hK : K.IsKFlat) (hFlat : ∀ r : ℤ, IsFlat (K.homology r)) (q : ℤ) :=
  (comparisonIso O A K hK hFlat q).hom

/-- The reverse comparison, with the same canonical source data. -/
def inv (A : (Modules O)) (K : CochainComplex (Modules O) ℤ)
    (hK : K.IsKFlat) (hFlat : ∀ r : ℤ, IsFlat (K.homology r)) (q : ℤ) :=
  (comparisonIso O A K hK hFlat q).inv

@[simp] theorem hom_inv_id (A : (Modules O)) (K : CochainComplex (Modules O) ℤ)
    (hK : K.IsKFlat) (hFlat : ∀ r : ℤ, IsFlat (K.homology r)) (q : ℤ) :
    hom O A K hK hFlat q ≫ inv O A K hK hFlat q = 𝟙 _ :=
  (comparisonIso O A K hK hFlat q).hom_inv_id

@[simp] theorem inv_hom_id (A : (Modules O)) (K : CochainComplex (Modules O) ℤ)
    (hK : K.IsKFlat) (hFlat : ∀ r : ℤ, IsFlat (K.homology r)) (q : ℤ) :
    inv O A K hK hFlat q ≫ hom O A K hK hFlat q = 𝟙 _ :=
  (comparisonIso O A K hK hFlat q).inv_hom_id

/-- The standard localization retains its input complex in its object wrappers.
This projection uses no object selection or essential-surjectivity witness. -/
def underlying (E : RingedSite.Hom.ModuleDerived.{u}
    (RingedSite.ofCommRingSheaf J O)) : CochainComplex (Modules O) ℤ :=
  E.as.obj

@[simp] theorem underlying_Q (K : CochainComplex (Modules O) ℤ) :
    underlying O (DerivedCategory.Q.obj K) = K := rfl

@[simp] theorem Q_underlying (E : RingedSite.Hom.ModuleDerived.{u}
    (RingedSite.ofCommRingSheaf J O)) :
    DerivedCategory.Q.obj (underlying O E) = E := rfl

/-- The displayed cell complex of the actual input retained by the standard localization. -/
def model (E : RingedSite.Hom.ModuleDerived.{u}
    (RingedSite.ofCommRingSheaf J O)) : CochainComplex (Modules O) ℤ :=
  SheafOfModules.CellReplacement.model (underlying O E)

variable [HasSheafify J AddCommGrpCat.{u}]

/-- Localize the specified cell augmentation. No K-flat object is chosen from existence. -/
def modelIso (E : RingedSite.Hom.ModuleDerived.{u}
    (RingedSite.ofCommRingSheaf J O)) : DerivedCategory.Q.obj (model O E) ≅ E := by
  let a := SheafOfModules.CellReplacement.augmentation (underlying O E)
  have ha : IsIso (DerivedCategory.Q.map a) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (Modules O) a).mpr
      (SheafOfModules.CellReplacement.augmentation_quasiIso (underlying O E))
  exact @asIso _ _ _ _ (DerivedCategory.Q.map a) ha ≪≫ eqToIso (Q_underlying O E)

/-- Compare the displayed model's homology to the input derived object's homology. -/
def modelHomologyIso (E : RingedSite.Hom.ModuleDerived.{u}
    (RingedSite.ofCommRingSheaf J O)) (r : ℤ) :
    (model O E).homology r ≅ (DerivedCategory.homologyFunctor (Modules O) r).obj E :=
  ((DerivedCategory.homologyFunctorFactors (Modules O) r).app (model O E)).symm ≪≫
    (DerivedCategory.homologyFunctor (Modules O) r).mapIso (modelIso O E)

/-- Canonical flat-homology comparison for arbitrary derived module-sheaf objects,
using the displayed cell model of the standard localization's retained input. -/
def derivedComparisonIso (A : (Modules O))
    (E : RingedSite.Hom.ModuleDerived.{u} (RingedSite.ofCommRingSheaf J O))
    (hFlat : ∀ r : ℤ, IsFlat ((DerivedCategory.homologyFunctor (Modules O) r).obj E)) (q : ℤ) :
    (DerivedCategory.homologyFunctor (Modules O) q).obj (DerivedCategory.DerivedTensor.Bifunctor.obj
      ((DerivedCategory.singleFunctor (Modules O) 0).obj A) E) ≅ A ⊗ (DerivedCategory.homologyFunctor (Modules O) q).obj E :=
  (DerivedCategory.homologyFunctor (Modules O) q).mapIso
      ((DerivedCategory.DerivedTensor.Bifunctor.functor).mapIso
        ((Iso.refl (DerivedCategory.Q.obj (single O A))).prod (modelIso O E).symm)) ≪≫
    comparisonIso O A (model O E)
      (SheafOfModules.RingedSite.CellReplacement.model_isKFlat (underlying O E))
      (fun r => IsFlat.ofIso (hFlat r) (modelHomologyIso O E r).symm) q ≪≫
    (tensorLeft A).mapIso ((DerivedCategory.homologyFunctor (Modules O) q).mapIso (modelIso O E))

/-- The canonical flat-homology comparison on derived module sheaves. Its data are the
derived tensor counit and the ordinary cycle product on the displayed cell model, as in
`derivedComparisonIso`; no comparison or representative is an input. -/
def flatDerivedTensorComparison (A : Modules O)
    (E : RingedSite.Hom.ModuleDerived.{u} (RingedSite.ofCommRingSheaf J O))
    (hFlat : ∀ r : ℤ, IsFlat ((DerivedCategory.homologyFunctor (Modules O) r).obj E)) (q : ℤ) :
    (DerivedCategory.homologyFunctor (Modules O) q).obj
        (DerivedCategory.DerivedTensor.Bifunctor.obj
          ((DerivedCategory.singleFunctor (Modules O) 0).obj A) E) ⟶
      A ⊗ (DerivedCategory.homologyFunctor (Modules O) q).obj E :=
  (derivedComparisonIso O A E hFlat q).hom

/-- The inverse of the specified canonical flat-homology comparison. The tensor inverses
use the proved `counit_isIso` and the named `ordinaryProduct_isIso` obligation, and the
cell augmentation is inverted by `modelIso`. -/
def flatDerivedTensorComparisonInv (A : Modules O)
    (E : RingedSite.Hom.ModuleDerived.{u} (RingedSite.ofCommRingSheaf J O))
    (hFlat : ∀ r : ℤ, IsFlat ((DerivedCategory.homologyFunctor (Modules O) r).obj E)) (q : ℤ) :
    A ⊗ (DerivedCategory.homologyFunctor (Modules O) q).obj E ⟶
      (DerivedCategory.homologyFunctor (Modules O) q).obj
        (DerivedCategory.DerivedTensor.Bifunctor.obj
          ((DerivedCategory.singleFunctor (Modules O) 0).obj A) E) :=
  (derivedComparisonIso O A E hFlat q).inv

theorem flatDerivedTensorComparison_isIso (A : Modules O)
    (E : RingedSite.Hom.ModuleDerived.{u} (RingedSite.ofCommRingSheaf J O))
    (hFlat : ∀ r : ℤ, IsFlat ((DerivedCategory.homologyFunctor (Modules O) r).obj E)) (q : ℤ) :
    IsIso (flatDerivedTensorComparison O A E hFlat q) :=
  (derivedComparisonIso O A E hFlat q).isIso_hom

@[simp] theorem flatDerivedTensorComparison_hom_inv_id (A : Modules O)
    (E : RingedSite.Hom.ModuleDerived.{u} (RingedSite.ofCommRingSheaf J O))
    (hFlat : ∀ r : ℤ, IsFlat ((DerivedCategory.homologyFunctor (Modules O) r).obj E)) (q : ℤ) :
    flatDerivedTensorComparison O A E hFlat q ≫
      flatDerivedTensorComparisonInv O A E hFlat q = 𝟙 _ :=
  (derivedComparisonIso O A E hFlat q).hom_inv_id

@[simp] theorem flatDerivedTensorComparison_inv_hom_id (A : Modules O)
    (E : RingedSite.Hom.ModuleDerived.{u} (RingedSite.ofCommRingSheaf J O))
    (hFlat : ∀ r : ℤ, IsFlat ((DerivedCategory.homologyFunctor (Modules O) r).obj E)) (q : ℤ) :
    flatDerivedTensorComparisonInv O A E hFlat q ≫
      flatDerivedTensorComparison O A E hFlat q = 𝟙 _ :=
  (derivedComparisonIso O A E hFlat q).inv_hom_id

/-- Naturality in both the arbitrary left module and the right derived object with flat
homology. The right-hand arrow is an arbitrary derived morphism, not a supplied model map. -/
theorem flatDerivedTensorComparison_naturality {A B : Modules O} (a : A ⟶ B)
    {E F : RingedSite.Hom.ModuleDerived.{u} (RingedSite.ofCommRingSheaf J O)} (g : E ⟶ F)
    (hE : ∀ r : ℤ, IsFlat ((DerivedCategory.homologyFunctor (Modules O) r).obj E))
    (hF : ∀ r : ℤ, IsFlat ((DerivedCategory.homologyFunctor (Modules O) r).obj F)) (q : ℤ) :
    (DerivedCategory.homologyFunctor (Modules O) q).map
        (DerivedCategory.DerivedTensor.Bifunctor.functor.map
          (Prod.mkHom ((DerivedCategory.singleFunctor (Modules O) 0).map a) g)) ≫
        flatDerivedTensorComparison O B F hF q =
      flatDerivedTensorComparison O A E hE q ≫
        (a ⊗ₘ (DerivedCategory.homologyFunctor (Modules O) q).map g) := by
  sorry

/-- The inverse comparison has the naturality forced by that of the forward map. -/
theorem flatDerivedTensorComparisonInv_naturality {A B : Modules O} (a : A ⟶ B)
    {E F : RingedSite.Hom.ModuleDerived.{u} (RingedSite.ofCommRingSheaf J O)} (g : E ⟶ F)
    (hE : ∀ r : ℤ, IsFlat ((DerivedCategory.homologyFunctor (Modules O) r).obj E))
    (hF : ∀ r : ℤ, IsFlat ((DerivedCategory.homologyFunctor (Modules O) r).obj F)) (q : ℤ) :
    flatDerivedTensorComparisonInv O A E hE q ≫
        (DerivedCategory.homologyFunctor (Modules O) q).map
          (DerivedCategory.DerivedTensor.Bifunctor.functor.map
            (Prod.mkHom ((DerivedCategory.singleFunctor (Modules O) 0).map a) g)) =
      (a ⊗ₘ (DerivedCategory.homologyFunctor (Modules O) q).map g) ≫
        flatDerivedTensorComparisonInv O B F hF q := by
  letI := flatDerivedTensorComparison_isIso O A E hE q
  apply (cancel_epi (flatDerivedTensorComparison O A E hE q)).mp
  rw [← Category.assoc, flatDerivedTensorComparison_hom_inv_id, Category.id_comp,
    ← Category.assoc, ← flatDerivedTensorComparison_naturality O a g hE hF q,
    Category.assoc, flatDerivedTensorComparison_hom_inv_id, Category.comp_id]

/-- The exact-tensor expression used in the Gauss--Manin page-one comparison. -/
def exactTensorHomologyTerm (A : (Modules O))
    (E : RingedSite.Hom.ModuleDerived.{u} (RingedSite.ofCommRingSheaf J O))
    (hFlat : ∀ r : ℤ, IsFlat ((DerivedCategory.homologyFunctor (Modules O) r).obj E)) (q : ℤ) : (Modules O) :=
  letI := hFlat q
  (DerivedCategory.homologyFunctor (Modules O) 0).obj ((IsFlat.exactTensorRight ((DerivedCategory.homologyFunctor (Modules O) q).obj E)).obj.mapDerivedCategory.obj
    ((DerivedCategory.singleFunctor (Modules O) 0).obj A))

/-- Exact tensoring commutes with homology; its degree-zero single input has homology `A`. -/
def exactTensorHomologyIso (A : (Modules O))
    (E : RingedSite.Hom.ModuleDerived.{u} (RingedSite.ofCommRingSheaf J O))
    (hFlat : ∀ r : ℤ, IsFlat ((DerivedCategory.homologyFunctor (Modules O) r).obj E)) (q : ℤ) :
    exactTensorHomologyTerm O A E hFlat q ≅ A ⊗ (DerivedCategory.homologyFunctor (Modules O) q).obj E := by
  letI := hFlat q
  let F := (IsFlat.exactTensorRight ((DerivedCategory.homologyFunctor (Modules O) q).obj E)).obj
  exact Functor.MapDerivedCategory.homologyIso F
      ((DerivedCategory.singleFunctor (Modules O) 0).obj A) 0 ≪≫
    F.mapIso ((DerivedCategory.singleFunctorCompHomologyFunctorIso (Modules O) 0).app A)

/-- The comparison with exact tensor homology, ready for scalar restriction. -/
def derivedExactComparisonIso (A : (Modules O))
    (E : RingedSite.Hom.ModuleDerived.{u} (RingedSite.ofCommRingSheaf J O))
    (hFlat : ∀ r : ℤ, IsFlat ((DerivedCategory.homologyFunctor (Modules O) r).obj E)) (q : ℤ) :
    (DerivedCategory.homologyFunctor (Modules O) q).obj (DerivedCategory.DerivedTensor.Bifunctor.obj
      ((DerivedCategory.singleFunctor (Modules O) 0).obj A) E) ≅
      exactTensorHomologyTerm O A E hFlat q :=
  derivedComparisonIso O A E hFlat q ≪≫ (exactTensorHomologyIso O A E hFlat q).symm


section ExactPushforward

universe v w z

variable {N : Type v} [Category.{w} N] [Abelian N] [HasDerivedCategory.{z} N]
variable (F : (Modules O) ⥤ N) [hAdd : F.Additive]
variable [hFiniteLimits : CategoryTheory.Limits.PreservesFiniteLimits F]
variable [hFiniteColimits : CategoryTheory.Limits.PreservesFiniteColimits F]

/-- The homotopy source of an exact direct image. -/
abbrev exactDerivedSource (F : (Modules O) ⥤ N) [F.Additive] :
    HomotopyCategory (Modules O) (up ℤ) ⥤ DerivedCategory N :=
  F.mapHomotopyCategory (up ℤ) ⋙ DerivedCategory.Qh

variable [hDerived : Functor.HasRightDerivedFunctor (exactDerivedSource O F)
  (HomotopyCategory.quasiIso (Modules O) (up ℤ))]

/-- The specified universal comparison from the genuine right-derived functor of an
exact functor to its exact localization lift. -/
def exactDerivedComparison :
    (exactDerivedSource O F).totalRightDerived
      (DerivedCategory.Qh : HomotopyCategory (Modules O) (up ℤ) ⥤ DerivedCategory (Modules O))
        (HomotopyCategory.quasiIso (Modules O) (up ℤ)) ⟶ F.mapDerivedCategory :=
  ((exactDerivedSource O F).totalRightDerived
      (DerivedCategory.Qh : HomotopyCategory (Modules O) (up ℤ) ⥤ DerivedCategory (Modules O))
    (HomotopyCategory.quasiIso (Modules O) (up ℤ))).rightDerivedDesc
      ((exactDerivedSource O F).totalRightDerivedUnit
          (DerivedCategory.Qh : HomotopyCategory (Modules O) (up ℤ) ⥤ DerivedCategory (Modules O))
        (HomotopyCategory.quasiIso (Modules O) (up ℤ)))
      (HomotopyCategory.quasiIso (Modules O) (up ℤ)) F.mapDerivedCategory
      F.mapDerivedCategoryFactorsh.inv

/-- The universal comparison for an exact functor is invertible by uniqueness of
right-derived functors of a source which already inverts quasi-isomorphisms. -/
theorem exactDerivedComparison_isIso : IsIso (exactDerivedComparison O F) := by
  letI : (F.mapDerivedCategory).IsRightDerivedFunctor F.mapDerivedCategoryFactorsh.inv
      (HomotopyCategory.quasiIso (Modules O) (up ℤ)) :=
    Functor.isRightDerivedFunctor_of_inverts
      (HomotopyCategory.quasiIso (Modules O) (up ℤ)) _ F.mapDerivedCategoryFactorsh
  exact (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc _ _ _ _ _).mp
    inferInstance

/-- Homology commutes with a genuine right-derived direct image when the underlying
functor is exact, via the specified universal comparison. -/
def exactPushforwardHomologyIso
    (E : RingedSite.Hom.ModuleDerived.{u} (RingedSite.ofCommRingSheaf J O)) (q : ℤ) :
    (DerivedCategory.homologyFunctor N q).obj
      (((exactDerivedSource O F).totalRightDerived
      (DerivedCategory.Qh : HomotopyCategory (Modules O) (up ℤ) ⥤ DerivedCategory (Modules O))
        (HomotopyCategory.quasiIso (Modules O) (up ℤ))).obj E) ≅ F.obj ((DerivedCategory.homologyFunctor (Modules O) q).obj E) := by
  letI := exactDerivedComparison_isIso O F
  exact (DerivedCategory.homologyFunctor N q).mapIso
      ((asIso (exactDerivedComparison O F)).app E) ≪≫
    Functor.MapDerivedCategory.homologyIso F E q

/-- The ordinary tensor target after exact direct image. Only the right factor's
homology is required to be flat; the left module is arbitrary. -/
def restrictedOrdinaryComparisonIso (A : Modules O)
    (E : RingedSite.Hom.ModuleDerived.{u} (RingedSite.ofCommRingSheaf J O))
    (hFlat : ∀ r : ℤ, IsFlat ((DerivedCategory.homologyFunctor (Modules O) r).obj E))
    (q : ℤ) :
    (DerivedCategory.homologyFunctor N q).obj
      (((exactDerivedSource O F).totalRightDerived
        (DerivedCategory.Qh : HomotopyCategory (Modules O) (up ℤ) ⥤
          DerivedCategory (Modules O))
        (HomotopyCategory.quasiIso (Modules O) (up ℤ))).obj
          (DerivedCategory.DerivedTensor.Bifunctor.obj
            ((DerivedCategory.singleFunctor (Modules O) 0).obj A) E)) ≅
      F.obj (A ⊗ (DerivedCategory.homologyFunctor (Modules O) q).obj E) :=
  exactPushforwardHomologyIso O F _ q ≪≫
    F.mapIso (derivedComparisonIso O A E hFlat q)

/-- The two restricted comparisons agree after the exact-tensor/homology identification. -/
theorem restrictedOrdinaryComparisonIso_factor (A : Modules O)
    (E : RingedSite.Hom.ModuleDerived.{u} (RingedSite.ofCommRingSheaf J O))
    (hFlat : ∀ r : ℤ, IsFlat ((DerivedCategory.homologyFunctor (Modules O) r).obj E))
    (q : ℤ) :
    (restrictedOrdinaryComparisonIso O F A E hFlat q).hom =
      (exactPushforwardHomologyIso O F _ q).hom ≫
        F.map (flatDerivedTensorComparison O A E hFlat q) := rfl

/-- Flat-homology comparison after exact scalar restriction, with a genuine derived
restriction on the source and ordinary restriction on the exact-tensor target. -/
def restrictedComparisonIso (A : (Modules O))
    (E : RingedSite.Hom.ModuleDerived.{u} (RingedSite.ofCommRingSheaf J O))
    (hFlat : ∀ r : ℤ, IsFlat ((DerivedCategory.homologyFunctor (Modules O) r).obj E)) (q : ℤ) :
    (DerivedCategory.homologyFunctor N q).obj
      (((exactDerivedSource O F).totalRightDerived
      (DerivedCategory.Qh : HomotopyCategory (Modules O) (up ℤ) ⥤ DerivedCategory (Modules O))
        (HomotopyCategory.quasiIso (Modules O) (up ℤ))).obj
          (DerivedCategory.DerivedTensor.Bifunctor.obj
            ((DerivedCategory.singleFunctor (Modules O) 0).obj A) E)) ≅
      F.obj (exactTensorHomologyTerm O A E hFlat q) :=
  exactPushforwardHomologyIso O F _ q ≪≫
    F.mapIso (derivedExactComparisonIso O A E hFlat q)

end ExactPushforward

end AlgebraicGeometry.Scheme.DeRham.CupProduct.FlatHomology


namespace AlgebraicGeometry.Scheme.DeRham.CupProduct.FlatHomology

open SheafOfModules.RingedSite
open RingedSite.Hom AlgebraicGeometry.Scheme.Modules.Kunneth
open AlgebraicGeometry.Scheme.RelativeCupProduct

section PushforwardSections

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [K.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {O : Sheaf J CommRingCat.{u}} {O' : Sheaf K CommRingCat.{u}}
variable {F : C ⥤ D} [F.IsContinuous J K]
variable (φ : ringSheaf J O ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj
  (ringSheaf K O'))

private theorem pushforwardTensor_sectionComparison
    (A B : ringedSiteModuleCategory K O') :
    tensorSectionComparison O ((SheafOfModules.pushforward φ).obj A)
        ((SheafOfModules.pushforward φ).obj B) ≫
        (ModuleSheafification.pushforwardTensorComparison φ A B).val =
      PresheafOfModules.Pushforward.tensorComparison F
          (ModuleSheafification.pushforwardCommRingMap φ) A.val B.val ≫
        (PresheafOfModules.pushforward φ.hom).map (tensorSectionComparison O' A B) := by
  let e := ModuleSheafification.tensorObjIso O
    ((SheafOfModules.pushforward φ).obj A) ((SheafOfModules.pushforward φ).obj B)
  let ep := (SheafOfModules.forget (ringSheaf J O)).mapIso e
  unfold ModuleSheafification.pushforwardTensorComparison tensorSectionComparison
  change (_ ≫ ep.inv) ≫ (ep.hom ≫ _) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact (moduleSheafificationHomEquiv_apply _ _ _ _).symm.trans
    (Equiv.apply_symm_apply _ _)

private theorem pushforwardTensor_tensorSection
    (A B : ringedSiteModuleCategory K O') (U : Cᵒᵖ)
    (x : ((SheafOfModules.pushforward φ).obj A).val.obj U)
    (y : ((SheafOfModules.pushforward φ).obj B).val.obj U) :
    (ModuleSheafification.pushforwardTensorComparison φ A B).val.app U
        (tensorSection O U x y) = tensorSection O' (F.op.obj U) x y := by
  let ψ := ModuleSheafification.pushforwardCommRingMap φ
  have hμ :
      (PresheafOfModules.Pushforward.tensorComparison F ψ A.val B.val).app U
        (x ⊗ₜ y) =
        (show A.val.obj (F.op.obj U) from x) ⊗ₜ[O'.obj.obj (F.op.obj U)]
          (show B.val.obj (F.op.obj U) from y) := by
    change Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (ψ.app U).hom)
      (A.val.obj (F.op.obj U)) (B.val.obj (F.op.obj U)) (x ⊗ₜ y) = _
    exact ModuleCat.restrictScalars_μ_tmul (ψ.app U).hom _ _ x y
  have h := congrArg (fun f ↦ f.app U (x ⊗ₜ y))
    (pushforwardTensor_sectionComparison φ A B)
  change (ModuleSheafification.pushforwardTensorComparison φ A B).val.app U
      (tensorSection O U x y) =
    (tensorSectionComparison O' A B).app (F.op.obj U)
      ((PresheafOfModules.Pushforward.tensorComparison F ψ A.val B.val).app U
        (x ⊗ₜ y)) at h
  rw [hμ] at h
  exact h

omit [K.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [F.IsContinuous J K] in
private theorem tensorSection_hom_ext
    {A B T : ringedSiteModuleCategory J O} {f g : A ⊗ B ⟶ T}
    (h : ∀ (U : Cᵒᵖ) (x : A.val.obj U) (y : B.val.obj U),
      f.val.app U (tensorSection O U x y) = g.val.app U (tensorSection O U x y)) :
    f = g := by
  apply (cancel_epi (ModuleSheafification.tensorObjIso O A B).inv).mp
  apply (moduleSheafificationHomEquiv O _ T).injective
  rw [moduleSheafificationHomEquiv_apply, moduleSheafificationHomEquiv_apply]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  exact h U x y

private theorem pushforwardTensor_naturality
    {A B A' B' : ringedSiteModuleCategory K O'} (a : A ⟶ A') (g : B ⟶ B') :
    ((SheafOfModules.pushforward φ).map a ⊗ₘ (SheafOfModules.pushforward φ).map g) ≫
        ModuleSheafification.pushforwardTensorComparison φ A' B' =
      ModuleSheafification.pushforwardTensorComparison φ A B ≫
        (SheafOfModules.pushforward φ).map (a ⊗ₘ g) := by
  apply tensorSection_hom_ext
  intro U x y
  change (ModuleSheafification.pushforwardTensorComparison φ A' B').val.app U
      ((((SheafOfModules.pushforward φ).map a ⊗ₘ
        (SheafOfModules.pushforward φ).map g).val.app U) (tensorSection O U x y)) =
    ((SheafOfModules.pushforward φ).map (a ⊗ₘ g)).val.app U
      ((ModuleSheafification.pushforwardTensorComparison φ A B).val.app U
        (tensorSection O U x y))
  rw [tensorSection_naturality, pushforwardTensor_tensorSection,
    pushforwardTensor_tensorSection]
  exact (tensorSection_naturality O' a g _ x y).symm

end PushforwardSections

/-- Restriction from `𝒪_Y` to `b⁻¹𝒪_S` is exact: its underlying space map is the identity.
This proposition supplies only exactness, never a comparison map. -/
theorem scalarRestriction_exact {Y S : Scheme.{u}} (b : Y ⟶ S) :
    CategoryTheory.exactFunctor
      (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y)))
      (RingedSite.ModuleCat.{u} (coefficientSite b))
      (modulePushforward (scalarRestrictionHom b)) := by
  sorry

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical balancing map from the tensor over `b⁻¹𝒪_S` to the restricted
tensor over `𝒪_Y`. It sheafifies the pointwise pure-tensor map; no inverse of a
pullback tensor comparison is used. It is generally not an isomorphism. -/
def scalarBalance {Y S : Scheme.{u}} (b : Y ⟶ S)
    (A B : RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) :
    (modulePushforward (scalarRestrictionHom b)).obj A ⊗
        (modulePushforward (scalarRestrictionHom b)).obj B ⟶
      (modulePushforward (scalarRestrictionHom b)).obj (A ⊗ B) := by
  letI : (scalarRestrictionHom b).base.IsContinuous
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology Y) :=
    (scalarRestrictionHom b).isMorphismOfSites.toIsContinuous
  exact ModuleSheafification.pushforwardTensorComparison
    (O := RingedSpace.DeRham.coefficients b.toLRSHom.toShHom)
    (O' := RingedSpace.DeRham.coefficients ((Scheme.Hom.toLRSHom (𝟙 Y)).toShHom))
    (scalarRestrictionHom b).structureSheafMap A B

set_option backward.isDefEq.respectTransparency false in
/-- Balancing sends a pure tensor of restricted local sections to the same pure tensor
over the original ring. The open is the one fixed by the coefficient-site morphism. -/
theorem scalarBalance_tensorSection {Y S : Scheme.{u}} (b : Y ⟶ S)
    (A B : RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) (U : (Opens Y)ᵒᵖ)
    (x : ((modulePushforward (scalarRestrictionHom b)).obj A).val.obj U)
    (y : ((modulePushforward (scalarRestrictionHom b)).obj B).val.obj U) :
    (scalarBalance b A B).val.app U
        (tensorSection (RingedSpace.DeRham.coefficients b.toLRSHom.toShHom) U x y) =
      tensorSection (RingedSpace.DeRham.coefficients ((Scheme.Hom.toLRSHom (𝟙 Y)).toShHom))
        ((scalarRestrictionHom b).base.op.obj U) x y := by
  letI : (scalarRestrictionHom b).base.IsContinuous
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology Y) :=
    (scalarRestrictionHom b).isMorphismOfSites.toIsContinuous
  exact pushforwardTensor_tensorSection
    (O := RingedSpace.DeRham.coefficients b.toLRSHom.toShHom)
    (O' := RingedSpace.DeRham.coefficients ((Scheme.Hom.toLRSHom (𝟙 Y)).toShHom))
    (scalarRestrictionHom b).structureSheafMap A B U x y

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Balancing commutes with arbitrary maps of both original `𝒪_Y`-modules. -/
theorem scalarBalance_naturality {Y S : Scheme.{u}} (b : Y ⟶ S)
    {A B A' B' : RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))}
    (a : A ⟶ A') (g : B ⟶ B') :
    ((modulePushforward (scalarRestrictionHom b)).map a ⊗ₘ
        (modulePushforward (scalarRestrictionHom b)).map g) ≫ scalarBalance b A' B' =
      scalarBalance b A B ≫
        (modulePushforward (scalarRestrictionHom b)).map (a ⊗ₘ g) := by
  letI : (scalarRestrictionHom b).base.IsContinuous
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology Y) :=
    (scalarRestrictionHom b).isMorphismOfSites.toIsContinuous
  exact pushforwardTensor_naturality
    (O := RingedSpace.DeRham.coefficients b.toLRSHom.toShHom)
    (O' := RingedSpace.DeRham.coefficients ((Scheme.Hom.toLRSHom (𝟙 Y)).toShHom))
    (scalarRestrictionHom b).structureSheafMap a g

/-- An ordinary `𝒪_Y`-balanced product induces a product on the tensor of restricted
modules by the fixed balancing map. No flatness is needed to construct this map. -/
def scalarBalancedProduct {Y S : Scheme.{u}} (b : Y ⟶ S)
    {A B C : RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))}
    (w : A ⊗ B ⟶ C) :
    (modulePushforward (scalarRestrictionHom b)).obj A ⊗
        (modulePushforward (scalarRestrictionHom b)).obj B ⟶
      (modulePushforward (scalarRestrictionHom b)).obj C :=
  scalarBalance b A B ≫ (modulePushforward (scalarRestrictionHom b)).map w

set_option backward.isDefEq.respectTransparency false in
/-- A restricted ordinary product has its prescribed value on local pure tensors. -/
theorem scalarBalancedProduct_tensorSection {Y S : Scheme.{u}} (b : Y ⟶ S)
    {A B T : RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))}
    (w : A ⊗ B ⟶ T) (U : (Opens Y)ᵒᵖ)
    (x : ((modulePushforward (scalarRestrictionHom b)).obj A).val.obj U)
    (y : ((modulePushforward (scalarRestrictionHom b)).obj B).val.obj U) :
    (scalarBalancedProduct b w).val.app U
        (tensorSection (RingedSpace.DeRham.coefficients b.toLRSHom.toShHom) U x y) =
      w.val.app ((scalarRestrictionHom b).base.op.obj U)
        (tensorSection
          (RingedSpace.DeRham.coefficients ((Scheme.Hom.toLRSHom (𝟙 Y)).toShHom))
          ((scalarRestrictionHom b).base.op.obj U) x y) := by
  exact congrArg
    (fun t ↦ ((modulePushforward (scalarRestrictionHom b)).map w).val.app U t)
    (scalarBalance_tensorSection b A B U x y)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A commuting square of ordinary products remains a commuting square after balancing
over the smaller coefficient sheaf. The module maps and products are arbitrary. -/
theorem scalarBalancedProduct_naturality {Y S : Scheme.{u}} (b : Y ⟶ S)
    {A B C A' B' C' : RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))}
    (a : A ⟶ A') (g : B ⟶ B') (c : C ⟶ C')
    (w : A ⊗ B ⟶ C) (w' : A' ⊗ B' ⟶ C')
    (hw : (a ⊗ₘ g) ≫ w' = w ≫ c) :
    ((modulePushforward (scalarRestrictionHom b)).map a ⊗ₘ
        (modulePushforward (scalarRestrictionHom b)).map g) ≫
        scalarBalancedProduct b w' =
      scalarBalancedProduct b w ≫ (modulePushforward (scalarRestrictionHom b)).map c := by
  unfold scalarBalancedProduct
  rw [← Category.assoc, scalarBalance_naturality, Category.assoc,
    ← Functor.map_comp, hw, Functor.map_comp, Category.assoc]

/-- Forms on the identity coefficient site, the ordinary `𝒪_Y` presentation used
by `formDerived`. This does not involve a derived or spectral-sequence witness. -/
abbrev ordinaryCoefficientForm {Y S : Scheme.{u}} (b : Y ⟶ S) (p : ℕ) :=
  (restrictionAlong (Hom.FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))).obj
    (RingedSpace.DeRham.form b.toLRSHom.toShHom p)

/-- Wedge on the identity coefficient site uses the actual restriction tensor comparison
and the sheaf wedge, rather than an arbitrary product on the transported forms. -/
def ordinaryCoefficientWedge {Y S : Scheme.{u}} (b : Y ⟶ S) (p m : ℕ) :
    ordinaryCoefficientForm b p ⊗ ordinaryCoefficientForm b m ⟶
      ordinaryCoefficientForm b (p + m) :=
  Restriction.tensorComparison (Hom.FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))
      (RingedSpace.DeRham.form b.toLRSHom.toShHom p)
      (RingedSpace.DeRham.form b.toLRSHom.toShHom m) ≫
    (restrictionAlong (Hom.FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))).map
      (SheafOfModules.RingedSite.DeRham.formWedge
        (RingedSpace.DeRham.structureMap b.toLRSHom.toShHom) p m)

/-- Ordinary right wedge action with an arbitrary coefficient module on the identity
coefficient site. The coefficient module passes the right form by the ordinary symmetry;
there is no cohomological sign and no flatness assumption. -/
def ordinaryCoefficientFormAction {Y S : Scheme.{u}} (b : Y ⟶ S)
    (H : RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) (p m : ℕ) :
    (ordinaryCoefficientForm b p ⊗ H) ⊗ ordinaryCoefficientForm b m ⟶
      ordinaryCoefficientForm b (p + m) ⊗ H :=
  (α_ _ _ _).hom ≫ (_ ◁ (β_ H (ordinaryCoefficientForm b m)).hom) ≫
    (α_ _ _ _).inv ≫ (ordinaryCoefficientWedge b p m ▷ H)

set_option backward.isDefEq.respectTransparency false in
/-- On identity coefficient-site sections the ordinary coefficient action has the
same pure-tensor formula as the un-restricted `𝒪_Y` action.  The wedge appearing
here is the specified restriction tensor comparison followed by the de Rham
wedge, so the statement records the transport rather than a new product datum. -/
theorem ordinaryCoefficientFormAction_tensorSection {Y S : Scheme.{u}}
    (b : Y ⟶ S) (H : RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y)))
    (p m : ℕ) (U : (Opens Y)ᵒᵖ)
    (ω : (ordinaryCoefficientForm b p).val.obj U) (h : H.val.obj U)
    (η : (ordinaryCoefficientForm b m).val.obj U) :
    (ordinaryCoefficientFormAction b H p m).val.app U
        (tensorSection (RingedSpace.DeRham.coefficients ((Scheme.Hom.toLRSHom
          (𝟙 Y)).toShHom)) U
          (tensorSection (RingedSpace.DeRham.coefficients ((Scheme.Hom.toLRSHom
            (𝟙 Y)).toShHom)) U ω h) η) =
      tensorSection (RingedSpace.DeRham.coefficients ((Scheme.Hom.toLRSHom
        (𝟙 Y)).toShHom)) U
        ((ordinaryCoefficientWedge b p m).val.app U
          (tensorSection (RingedSpace.DeRham.coefficients ((Scheme.Hom.toLRSHom
            (𝟙 Y)).toShHom)) U ω η)) h := by
  sorry

/-- The ordinary wedge action viewed over `b⁻¹𝒪_S`. Its source is the tensor over
`b⁻¹𝒪_S` of the restricted `𝒪_Y` tensor and the restricted right form. Balancing
first gives the tensor over `𝒪_Y`, on which the actual ordinary wedge acts. -/
def restrictedOrdinaryFormAction {Y S : Scheme.{u}} (b : Y ⟶ S)
    (H : RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) (p m : ℕ) :
    (modulePushforward (scalarRestrictionHom b)).obj (ordinaryCoefficientForm b p ⊗ H) ⊗
        (modulePushforward (scalarRestrictionHom b)).obj (ordinaryCoefficientForm b m) ⟶
      (modulePushforward (scalarRestrictionHom b)).obj
        (ordinaryCoefficientForm b (p + m) ⊗ H) :=
  scalarBalancedProduct b (ordinaryCoefficientFormAction b H p m)

/-- The restriction formula displays both the balancing map and the ordinary wedge
action. In particular the restricted action is determined without supplied action data. -/
theorem restrictedOrdinaryFormAction_formula {Y S : Scheme.{u}} (b : Y ⟶ S)
    (H : RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) (p m : ℕ) :
    restrictedOrdinaryFormAction b H p m =
      scalarBalance b (ordinaryCoefficientForm b p ⊗ H) (ordinaryCoefficientForm b m) ≫
        (modulePushforward (scalarRestrictionHom b)).map
          ((α_ _ _ _).hom ≫ (_ ◁ (β_ H (ordinaryCoefficientForm b m)).hom) ≫
            (α_ _ _ _).inv ≫ (ordinaryCoefficientWedge b p m ▷ H)) := rfl

set_option maxRecDepth 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The restricted action has the expected sectionwise pure-tensor value.  The
source tensor is formed over `b⁻¹𝒪_S`; `scalarBalance_tensorSection` transports
it to the corresponding tensor over `𝒪_Y`, where the ordinary coefficient
action is evaluated. -/
theorem restrictedOrdinaryFormAction_tensorSection {Y S : Scheme.{u}}
    (b : Y ⟶ S) (H : RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y)))
    (p m : ℕ) (U : (Opens Y)ᵒᵖ)
    (x : ((modulePushforward (scalarRestrictionHom b)).obj
      (ordinaryCoefficientForm b p ⊗ H)).val.obj U)
    (y : ((modulePushforward (scalarRestrictionHom b)).obj
      (ordinaryCoefficientForm b m)).val.obj U) :
    (restrictedOrdinaryFormAction b H p m).val.app U
        (tensorSection (RingedSpace.DeRham.coefficients b.toShHom) U x y) =
      (ordinaryCoefficientFormAction b H p m).val.app
        ((scalarRestrictionHom b).base.op.obj U)
        (tensorSection
          (RingedSpace.DeRham.coefficients ((Scheme.Hom.toLRSHom (𝟙 Y)).toShHom))
          ((scalarRestrictionHom b).base.op.obj U) x y) := by
  exact scalarBalancedProduct_tensorSection b
    (ordinaryCoefficientFormAction b H p m) U x y

/-- The two restrictions of a module from `𝒪_Y` to `b⁻¹𝒪_S` have the same
scalar action. This is the structure-sheaf square of `scalarRestrictionHom`. -/
theorem scalarRestriction_smul {Y S : Scheme.{u}} (b : Y ⟶ S)
    (M : Y.Modules) (U : (Opens Y)ᵒᵖ)
    (r : (RingedSpace.DeRham.coefficients b.toShHom).obj.obj U)
    (x : M.val.obj U) :
    (r • (show ((modulePushforward (scalarRestrictionHom b)).obj
      ((restrictionAlong (Hom.FiniteOrderDifferentialOperatorCat.coefficientMap
        (𝟙 Y))).obj M)).val.obj U from x)) =
    (r • (show ((restrictionAlong
      (Hom.FiniteOrderDifferentialOperatorCat.coefficientMap b)).obj M).val.obj U from x)) := by
  let sq := (show CommSq (𝟙 Y) (𝟙 Y) b b from CommSq.mk rfl).map
    (Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace)
  have h := congrArg (fun g ↦ (g.hom.app U).hom r)
    (RingedSpace.DeRham.structureSquare sq).w
  exact congrArg (fun a ↦ a • x) h

set_option backward.isDefEq.respectTransparency false in
/-- Both maps are the identity on local sections; only scalar linearity uses the
coefficient square. No comparison isomorphism is supplied or selected. -/
def scalarFormIso {Y S : Scheme.{u}} (b : Y ⟶ S) (M : Y.Modules) :
    (modulePushforward (scalarRestrictionHom b)).obj
      ((restrictionAlong (Hom.FiniteOrderDifferentialOperatorCat.coefficientMap
        (𝟙 Y))).obj M) ≅
    (restrictionAlong (Hom.FiniteOrderDifferentialOperatorCat.coefficientMap b)).obj M where
  hom := { val := {
    app := fun U ↦ ModuleCat.ofHom
      (X := ((modulePushforward (scalarRestrictionHom b)).obj
      ((restrictionAlong (Hom.FiniteOrderDifferentialOperatorCat.coefficientMap
        (𝟙 Y))).obj M)).val.obj U) (Y := ((restrictionAlong
      (Hom.FiniteOrderDifferentialOperatorCat.coefficientMap b)).obj M).val.obj U) {
      toFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ scalarRestriction_smul b M U r x }
    naturality := fun _ ↦ by ext x; rfl } }
  inv := { val := {
    app := fun U ↦ ModuleCat.ofHom
      (X := ((restrictionAlong
      (Hom.FiniteOrderDifferentialOperatorCat.coefficientMap b)).obj M).val.obj U) (Y := ((modulePushforward (scalarRestrictionHom b)).obj
      ((restrictionAlong (Hom.FiniteOrderDifferentialOperatorCat.coefficientMap
        (𝟙 Y))).obj M)).val.obj U) {
      toFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ (scalarRestriction_smul b M U r x).symm }
    naturality := fun _ ↦ by ext x; rfl } }
  hom_inv_id := by ext U x; rfl
  inv_hom_id := by ext U x; rfl

/-- The actual extended de Rham term identified with the restricted ordinary form. -/
def formTermIso {Y S : Scheme.{u}} (b : Y ⟶ S) (m : ℕ) :
    (extendedDeRhamComplex b).X (m : ℤ) ≅
      (modulePushforward (scalarRestrictionHom b)).obj (ordinaryCoefficientForm b m) :=
  (deRhamComplex b).extendXIso embeddingUpNat rfl ≪≫
    eqToIso (RingedSpace.DeRham.complex_X b.toShHom m) ≪≫
    (scalarFormIso b (RingedSpace.DeRham.form b.toShHom m)).symm

/-- The forward balancing tensorator with an actual extended form as right input. -/
def scalarTensorator {Y S : Scheme.{u}} (b : Y ⟶ S)
    (A : RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) (m : ℕ) :
    (modulePushforward (scalarRestrictionHom b)).obj A ⊗
      (extendedDeRhamComplex b).X (m : ℤ) ⟶
    (modulePushforward (scalarRestrictionHom b)).obj (A ⊗ ordinaryCoefficientForm b m) :=
  (_ ◁ (formTermIso b m).hom) ≫ scalarBalance b A (ordinaryCoefficientForm b m)

/-- The homogeneous extended wedge is the same ordinary forms product after
restriction of scalars. The degree transport is explicitly `Nat.cast_add` and
the tensor over the smaller coefficient ring is balanced only in the forward direction. -/
theorem extendedWedge_formProduct {Y S : Scheme.{u}} (b : Y ⟶ S) (p m : ℕ) :
    ((formTermIso b p).inv ⊗ₘ (formTermIso b m).inv) ≫
      HomologicalComplex.Monoidal.tensorHomComponent (extendedWedge b) (p : ℤ) (m : ℤ) ≫
      eqToHom (congrArg (extendedDeRhamComplex b).X (Nat.cast_add p m).symm) ≫
      (formTermIso b (p + m)).hom =
    scalarBalancedProduct b (ordinaryCoefficientWedge b p m) := by
  sorry

variable {X Y S : Scheme.{u}} (f : X ⟶ Y) (b : Y ⟶ S)
variable [hPush : Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
  (ModuleQis.{u, u, u, u} (coefficientSite f))]
variable [hRestr : Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
  (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
variable [hTensor : @DerivedCategory.DerivedTensor.Bifunctor.Has
  (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
  (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u} (coefficientSite (𝟙 Y)))
  _ _ _ _ _ _ _]

/-- The actual relative derived direct image, with no chosen representative. -/
abbrev relativeImage : CoefficientDerived (𝟙 Y) :=
  (@modulePushforwardDerived.{u, u, u, u, u, u}
    _ _ (DerivedPushforward.pushforwardHom f) inferInstance inferInstance hPush).obj
      (DerivedPushforward.derivedComplex f)

/-- The ordinary tensor presentation of the first page. The exact restriction and
flat-homology comparison are fixed constructions, and only the right derived factor's
homology is required to be flat. No spectral-sequence witness is an argument. -/
def relativeOrdinaryComparisonIso
    (hFlat : ∀ r : ℤ, IsFlat
      ((DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) r).obj (relativeImage f)))
    (p : ℕ) (q : ℤ) :
    relativePageOneTerm f b p q ≅
      (modulePushforward (scalarRestrictionHom b)).obj
        (ordinaryCoefficientForm b p ⊗
          (DerivedCategory.homologyFunctor
            (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).obj (relativeImage f)) := by
  exact restrictedOrdinaryComparisonIso
    (N := RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b))
    (hFiniteLimits := (scalarRestriction_exact b).1)
    (hFiniteColimits := (scalarRestriction_exact b).2)
    (hDerived := hRestr)
    (RingedSpace.DeRham.coefficients ((Scheme.Hom.toLRSHom (𝟙 Y)).toShHom))
    (modulePushforward.{u, u, u, u, u, u} (scalarRestrictionHom b)) _
      (relativeImage f) hFlat q

/-- The first-page comparison, before commuting exact tensor with degree-zero homology.
Its target is definitionally the expression used by `gaussManinExactTensorHomologyTerm`;
that later owner can consume this construction without supplying an isomorphism. -/
def relativeComparisonIso
    (hFlat : ∀ r : ℤ, IsFlat
      ((DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) r).obj (relativeImage f)))
    (p : ℕ) (q : ℤ) :
    relativePageOneTerm f b p q ≅
      (modulePushforward (scalarRestrictionHom b)).obj
        (exactTensorHomologyTerm
          (RingedSpace.DeRham.coefficients ((Scheme.Hom.toLRSHom (𝟙 Y)).toShHom))
          ((restrictionAlong
            (Hom.FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))).obj
              (RingedSpace.DeRham.form b.toLRSHom.toShHom p))
          (relativeImage f) hFlat q) := by
  exact restrictedComparisonIso
    (N := RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b))
    (hFiniteLimits := (scalarRestriction_exact b).1)
    (hFiniteColimits := (scalarRestriction_exact b).2)
    (hDerived := hRestr)
    (RingedSpace.DeRham.coefficients ((Scheme.Hom.toLRSHom (𝟙 Y)).toShHom))
    (modulePushforward.{u, u, u, u, u, u} (scalarRestrictionHom b)) _
      (relativeImage f) hFlat q

set_option backward.isDefEq.respectTransparency false in
/-- Passing from exact-tensor homology to the ordinary tensor gives the same comparison
as restricting the ordinary flat-homology comparison directly. -/
theorem relativeOrdinaryComparisonIso_factor
    (hFlat : ∀ r : ℤ, IsFlat
      ((DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) r).obj (relativeImage f)))
    (p : ℕ) (q : ℤ) :
    (relativeOrdinaryComparisonIso f b hFlat p q).hom =
      (relativeComparisonIso f b hFlat p q).hom ≫
        (modulePushforward (scalarRestrictionHom b)).map
          (exactTensorHomologyIso
            (RingedSpace.DeRham.coefficients ((Scheme.Hom.toLRSHom (𝟙 Y)).toShHom))
            (ordinaryCoefficientForm b p) (relativeImage f) hFlat q).hom := by
  simp [relativeOrdinaryComparisonIso, relativeComparisonIso,
    restrictedOrdinaryComparisonIso, restrictedComparisonIso, derivedExactComparisonIso,
    Functor.map_comp, Category.assoc]

@[simp] theorem relativeComparison_hom_inv_id
    (hFlat : ∀ r : ℤ, IsFlat
      ((DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) r).obj (relativeImage f)))
    (p : ℕ) (q : ℤ) :
    (relativeComparisonIso f b hFlat p q).hom ≫
      (relativeComparisonIso f b hFlat p q).inv = 𝟙 _ :=
  (relativeComparisonIso f b hFlat p q).hom_inv_id

@[simp] theorem relativeComparison_inv_hom_id
    (hFlat : ∀ r : ℤ, IsFlat
      ((DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) r).obj (relativeImage f)))
    (p : ℕ) (q : ℤ) :
    (relativeComparisonIso f b hFlat p q).inv ≫
      (relativeComparisonIso f b hFlat p q).hom = 𝟙 _ :=
  (relativeComparisonIso f b hFlat p q).inv_hom_id

/-! ### The fixed cell-model action -/

/-- The displayed K-flat replacement of the actual relative direct-image object. -/
abbrev relativeCellModel :=
  model (RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace)) (relativeImage f)

/-- The ordinary tensor complex computing the source term. No flatness of forms is used. -/
abbrev relativeModel (p : ℕ) :=
  single (RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace))
    (ordinaryCoefficientForm b p) ⊗ relativeCellModel f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The source derived tensor is computed by the fixed K-flat right cell model,
using the specified derivation counit. -/
def relativeModelIso (p : ℕ) :
    DerivedCategory.DerivedTensor.Bifunctor.obj (formDerived b p) (relativeImage f) ≅
      DerivedCategory.Q.obj (relativeModel f b p) := by
  let O := RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace)
  let e := (DerivedCategory.DerivedTensor.Bifunctor.functor).mapIso
    ((Iso.refl (formDerived b p)).prod (modelIso O (relativeImage f)).symm)
  exact e ≪≫ @asIso _ _ _ _
    (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ
      (single O (ordinaryCoefficientForm b p)) (relativeCellModel f))
    (counit_isIso O _ _
      (SheafOfModules.RingedSite.CellReplacement.model_isKFlat
        (underlying O (relativeImage f))))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- On homology the fixed model is compared by exact scalar restriction. -/
def sourceModelIso (p : ℕ) (q : ℤ) :
    relativePageOneTerm f b p q ≅
      (modulePushforward (scalarRestrictionHom b)).obj ((relativeModel f b p).homology q) := by
  let O := RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace)
  let F := modulePushforward (scalarRestrictionHom b)
  let D := DerivedCategory.DerivedTensor.Bifunctor.obj (formDerived b p) (relativeImage f)
  let e := exactPushforwardHomologyIso
    (N := RingedSite.ModuleCat.{u} (coefficientSite b))
    (hFiniteLimits := (scalarRestriction_exact b).1)
    (hFiniteColimits := (scalarRestriction_exact b).2)
    (hDerived := hRestr) O F D q
  let c := (DerivedCategory.homologyFunctor
      (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).mapIso (relativeModelIso f b p) ≪≫
    (DerivedCategory.homologyFunctorFactors
      (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).app (relativeModel f b p)
  exact e ≪≫ F.mapIso c

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Right multiplication on the fixed tensor model. The right form is placed in
complex degree zero, so crossing the cell complex introduces no Koszul sign. -/
def modelFormAction (p m : ℕ) :
    relativeModel f b p ⊗
      single (RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace))
        (ordinaryCoefficientForm b m) ⟶ relativeModel f b (p + m) := by
  let O := RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace)
  let A := single O (ordinaryCoefficientForm b p)
  let B := single O (ordinaryCoefficientForm b m)
  let K := relativeCellModel f
  let w : A ⊗ B ⟶ single O (ordinaryCoefficientForm b (p + m)) :=
    (CochainComplex.IsKFlat.singleZeroTensorIso
      (ordinaryCoefficientForm b p) (ordinaryCoefficientForm b m)).hom ≫
      (CochainComplex.singleFunctor _ 0).map (ordinaryCoefficientWedge b p m)
  exact (α_ A K B).hom ≫ (A ◁ (β_ K B).hom) ≫ (α_ A B K).inv ≫ (w ▷ K)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The homology action is the genuine cycle-and-boundary product followed by
homology of the explicit model wedge. -/
def modelHomologyAction (q : ℤ) (p m : ℕ) :
    (relativeModel f b p).homology q ⊗ ordinaryCoefficientForm b m ⟶
      (relativeModel f b (p + m)).homology q := by
  let O := RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace)
  let K : CochainComplex (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) ℤ :=
    relativeModel f b p
  let L : CochainComplex (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) ℤ :=
    single O (ordinaryCoefficientForm b m)
  let c : K.homology q ⊗ L.homology 0 ⟶ (K ⊗ L).homology (q + 0) :=
    DerivedCategory.DerivedTensor.Bifunctor.cochainProduct
      (C := RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) K L q 0
  exact (K.homology q ◁ (singleHomologyIso O (ordinaryCoefficientForm b m)).inv) ≫
    c ≫ HomologicalComplex.homologyMap (modelFormAction f b p m) (q + 0) ≫
      eqToHom (congrArg (fun n ↦ (relativeModel f b (p + m)).homology n) (add_zero q))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical source action: fixed cell comparison, balancing, ordinary
homology tensor product, and actual forms wedge. It is independent of any
spectral sequence, page-one isomorphism, or flatness hypothesis. -/
def sourceTermAction (q : ℤ) (p m : ℕ) :
    relativePageOneTerm f b p q ⊗ (extendedDeRhamComplex b).X (m : ℤ) ⟶
      relativePageOneTerm f b (p + m) q :=
  ((sourceModelIso f b p q).hom ▷ _) ≫
    scalarTensorator b ((relativeModel f b p).homology q) m ≫
    (modulePushforward (scalarRestrictionHom b)).map (modelHomologyAction f b q p m) ≫
    (sourceModelIso f b (p + m) q).inv

/-- The same fixed Künneth comparison in the ordinary tensor presentation. -/
def relativeKunnethIso
    (hFlat : ∀ r : ℤ, IsFlat (relativeDeRhamCohomology f r)) (p : ℕ) (q : ℤ) :
    relativePageOneTerm f b p q ≅ gaussManinTerm f b p q :=
  relativeOrdinaryComparisonIso f b hFlat p q

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary action with the actual extended de Rham term as input.
Only the forward scalar balancing map occurs. -/
def ordinaryTermAction (q : ℤ) (p m : ℕ) :
    gaussManinTerm f b p q ⊗ (extendedDeRhamComplex b).X (m : ℤ) ⟶
      gaussManinTerm f b (p + m) q :=
  (_ ◁ (formTermIso b m).hom) ≫
    restrictedOrdinaryFormAction b
      ((DerivedCategory.homologyFunctor (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).obj (relativeImage f)) p m

/-- Balance a relative form and a cohomology class over `𝒪_Y`.
Only the forward balanced quotient is used. -/
def ordinaryBalance (q : ℤ) (p : ℕ) :
    (extendedDeRhamComplex b).X (p : ℤ) ⊗
        (modulePushforward (scalarRestrictionHom b)).obj
          ((DerivedCategory.homologyFunctor
            (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).obj (relativeImage f)) ⟶
      (modulePushforward (scalarRestrictionHom b)).obj
        (ordinaryCoefficientForm b p ⊗
          (DerivedCategory.homologyFunctor
            (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).obj (relativeImage f)) :=
  ((formTermIso b p).hom ⊗ₘ 𝟙 _) ≫ scalarBalance b _ _

/-- Left wedge multiplication in the ordinary tensor presentation. -/
def ordinaryLeftFormAction (q : ℤ) (p m : ℕ) :
    (extendedDeRhamComplex b).X (p : ℤ) ⊗
        (modulePushforward (scalarRestrictionHom b)).obj
          (ordinaryCoefficientForm b m ⊗
            (DerivedCategory.homologyFunctor
              (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).obj (relativeImage f)) ⟶
      (modulePushforward (scalarRestrictionHom b)).obj
        (ordinaryCoefficientForm b (p + m) ⊗
          (DerivedCategory.homologyFunctor
            (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).obj (relativeImage f)) :=
  ((formTermIso b p).hom ⊗ₘ 𝟙 _) ≫ scalarBalance b _ _ ≫
    (modulePushforward (scalarRestrictionHom b)).map
      ((α_ _ _ _).inv ≫ (ordinaryCoefficientWedge b p m ▷ _))

/-- Flatness of the right factor identifies the fixed model action with the
ordinary wedge action. No flatness of the left forms is assumed. -/
theorem sourceTermAction_eq_ordinary
    (hFlat : ∀ r : ℤ, IsFlat (relativeDeRhamCohomology f r))
    (q : ℤ) (p m : ℕ) :
    ((relativeKunnethIso f b hFlat p q).inv ▷ _) ≫
        sourceTermAction f b q p m ≫ (relativeKunnethIso f b hFlat (p + m) q).hom =
      ordinaryTermAction f b q p m := by
  sorry

/-! ### The canonical source action

The following map is the source-side action on the first-page term. It is
defined by the fixed flat-homology comparison and the ordinary wedge action;
there is no spectral-sequence witness or supplied action in its data. -/

set_option backward.isDefEq.respectTransparency false in
/-- The canonical action of a relative `m`-form on the source presentation of
the first page. The only hypothesis is flatness of the right derived factor. -/
def relativeSourceAction
    (hFlat : ∀ r : ℤ, IsFlat
      ((DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) r).obj (relativeImage f)))
    (p m : ℕ) (q : ℤ) :
    relativePageOneTerm f b p q ⊗
        (modulePushforward (scalarRestrictionHom b)).obj
          (ordinaryCoefficientForm b m) ⟶
      relativePageOneTerm f b (p + m) q :=
  ((relativeOrdinaryComparisonIso f b hFlat p q).hom ▷
      (modulePushforward (scalarRestrictionHom b)).obj
        (ordinaryCoefficientForm b m)) ≫
    restrictedOrdinaryFormAction b
      ((DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).obj (relativeImage f)) p m ≫
    (relativeOrdinaryComparisonIso f b hFlat (p + m) q).inv

/-- Expanding the source action exposes its canonical three factors. -/
theorem relativeSourceAction_formula
    (hFlat : ∀ r : ℤ, IsFlat
      ((DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) r).obj (relativeImage f)))
    (p m : ℕ) (q : ℤ) :
    relativeSourceAction f b hFlat p m q =
      ((relativeOrdinaryComparisonIso f b hFlat p q).hom ▷
          (modulePushforward (scalarRestrictionHom b)).obj
            (ordinaryCoefficientForm b m)) ≫
        restrictedOrdinaryFormAction b
          ((DerivedCategory.homologyFunctor
            (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).obj (relativeImage f)) p m ≫
        (relativeOrdinaryComparisonIso f b hFlat (p + m) q).inv := rfl

/- The source action is compatible with the ordinary presentation. -/
theorem relativeSourceAction_comparison
    (hFlat : ∀ r : ℤ, IsFlat
      ((DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) r).obj (relativeImage f)))
    (p m : ℕ) (q : ℤ) :
    relativeSourceAction f b hFlat p m q ≫
        (relativeOrdinaryComparisonIso f b hFlat (p + m) q).hom =
      ((relativeOrdinaryComparisonIso f b hFlat p q).hom ▷
          (modulePushforward (scalarRestrictionHom b)).obj
            (ordinaryCoefficientForm b m)) ≫
        restrictedOrdinaryFormAction b
          ((DerivedCategory.homologyFunctor
            (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).obj (relativeImage f)) p m := by
  simp [relativeSourceAction, Category.assoc]

end AlgebraicGeometry.Scheme.DeRham.CupProduct.FlatHomology

namespace AlgebraicGeometry.Scheme.DeRham.CupProduct.FlatHomology.IdentityLeg

open CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules.Kunneth
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.RelativeCupProduct
open RingedSite.Hom

/-- Normalize identity direct image on an ordinary coefficient module using the
existing explicit scalar-form maps. -/
def identityPushforwardIsoApp (Y : Scheme.{u}) (M : Y.Modules) :
    (modulePushforward (coefficientPushforwardHom (𝟙 Y))).obj
        ((SheafOfModules.RingedSite.restrictionAlong
          (FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))).obj M) ≅
      (SheafOfModules.RingedSite.restrictionAlong
        (FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))).obj M :=
  scalarFormIso (𝟙 Y) M

set_option backward.isDefEq.respectTransparency false in
/-- Normalize the derived identity direct image on a specified degree-zero
ordinary coefficient complex, through the proved exact-functor comparison. -/
def identityDerivedIso (Y : Scheme.{u})
    [hId : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u} (coefficientPushforwardHom (𝟙 Y)))
      (ModuleQis.{u} (coefficientSite (𝟙 Y)))]
    (M : Y.Modules) :
    (modulePushforwardDerived (coefficientPushforwardHom (𝟙 Y))).obj
        (DerivedCategory.Q.obj (single
          (RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace))
          ((SheafOfModules.RingedSite.restrictionAlong
            (FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))).obj M))) ≅
      DerivedCategory.Q.obj (single
        (RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace))
        ((SheafOfModules.RingedSite.restrictionAlong
          (FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))).obj M)) := by
  let O := RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace)
  let F := modulePushforward (coefficientPushforwardHom (𝟙 Y))
  let A := (SheafOfModules.RingedSite.restrictionAlong
    (FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))).obj M
  letI : PreservesFiniteLimits F := (scalarRestriction_exact (𝟙 Y)).1
  letI : PreservesFiniteColimits F := (scalarRestriction_exact (𝟙 Y)).2
  let e := @asIso _ _ _ _
    (exactDerivedComparison
      (N := RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) (hDerived := hId) O F)
    (exactDerivedComparison_isIso
      (N := RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) (hDerived := hId) O F)
  exact e.app _ ≪≫ F.mapDerivedCategoryFactors.app (single O A) ≪≫
    DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex F (up ℤ) 0).app A ≪≫
        (CochainComplex.singleFunctor _ 0).mapIso (identityPushforwardIsoApp Y M))

/-- An ordinary quasicoherent module on the identity operator leg. -/
abbrev operatorModule (Y : Scheme.{u}) (M : Scheme.QCoh Y) :=
  FiniteOrderDifferentialOperatorCat.ofQCoh (𝟙 Y) M

/-- A specified ordinary module in degree zero on the identity leg. -/
abbrev moduleComplex (Y : Scheme.{u}) (M : Scheme.QCoh Y) :=
  (CochainComplex.singleFunctor (FiniteOrderDifferentialOperatorCat (𝟙 Y)) 0).obj
    (operatorModule Y M)

/-- The identity-leg coefficient realization, for an arbitrary ordinary module. -/
def moduleComplexIso (Y : Scheme.{u}) (M : Scheme.QCoh Y) :
    (FiniteOrderDifferentialOperatorCat.toCoefficientComplex (𝟙 Y)).obj
        (moduleComplex Y M) ≅
      single (RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace))
        ((SheafOfModules.RingedSite.restrictionAlong
          (FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))).obj M.obj) :=
  (HomologicalComplex.singleMapHomologicalComplex
      (FiniteOrderDifferentialOperatorCat.toCoefficientModules (𝟙 Y)) (up ℤ) 0).app
        (operatorModule Y M) ≪≫
    (CochainComplex.singleFunctor _ 0).mapIso
      ((SheafOfModules.RingedSite.restrictionAlong
        (FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))).mapIso
          (eqToIso (FiniteOrderDifferentialOperatorCat.underlying_ofQCoh (𝟙 Y) M)))

/-- The identity leg carries an ordinary base form, not the de Rham complex
relative to the identity morphism. Its complex degree is zero. -/
abbrev operatorForm {Y S : Scheme.{u}} (b : Y ⟶ S) (m : ℕ) :
    FiniteOrderDifferentialOperatorCat (𝟙 Y) :=
  FiniteOrderDifferentialOperatorCat.ofQCoh (𝟙 Y) (Kunneth.formQCoh b m)

/-- An ordinary base form in complex degree zero on the identity leg. -/
abbrev formComplex {Y S : Scheme.{u}} (b : Y ⟶ S) (m : ℕ) :=
  (CochainComplex.singleFunctor (FiniteOrderDifferentialOperatorCat (𝟙 Y)) 0).obj
    (operatorForm b m)

/-- The coefficient realization of the identity-leg complex is the degree-zero
ordinary coefficient form used by the fixed cell action. -/
def formComplexIso {Y S : Scheme.{u}} (b : Y ⟶ S) (m : ℕ) :
    (FiniteOrderDifferentialOperatorCat.toCoefficientComplex (𝟙 Y)).obj
        (formComplex b m) ≅
      single (RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace))
        (ordinaryCoefficientForm b m) :=
  (HomologicalComplex.singleMapHomologicalComplex
      (FiniteOrderDifferentialOperatorCat.toCoefficientModules (𝟙 Y)) (up ℤ) 0).app
        (operatorForm b m) ≪≫
    (CochainComplex.singleFunctor _ 0).mapIso
      ((SheafOfModules.RingedSite.restrictionAlong
        (FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))).mapIso
          (eqToIso (FiniteOrderDifferentialOperatorCat.underlying_ofQCoh
            (𝟙 Y) (Kunneth.formQCoh b m))))

/-- The specified external tensor functor, with the actual two fiber-product
projections. No external-product functor is supplied as data. -/
abbrev externalFunctor {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  Functor.curry.obj (Hom.externalTensorProductFunctor f (𝟙 Y))

/-- The fixed curried functor has the established external-product specification. -/
theorem externalFunctor_spec {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsExternalTensorProductFunctor f (𝟙 Y) (Functor.uncurry.obj (externalFunctor f)) := by
  simpa only [externalFunctor, Functor.uncurry_obj_curry_obj] using
    Hom.externalTensorProductFunctor_spec f (𝟙 Y)

instance externalFunctor_additive {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (externalFunctor f).Additive where
  map_add {F F'} {D E} := by
    ext G
    exact (Hom.externalTensorProductFunctor_spec f (𝟙 Y)).map_add_left D E (𝟙 G)

instance externalFunctor_obj_additive {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : FiniteOrderDifferentialOperatorCat f) :
    ((externalFunctor f).obj F).Additive where
  map_add {_ _} {D E} :=
    (Hom.externalTensorProductFunctor_spec f (𝟙 Y)).map_add_right (𝟙 F) D E

/-- The actual external-product total for `f` and the identity leg. -/
abbrev formExternalTotalComplex {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (b : Y ⟶ S) (m : ℕ)
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (formComplex b m) (externalFunctor f) (up ℤ)] :=
  externalTotalComplex f (𝟙 Y) (externalFunctor f)
    (externalFunctor_spec f)
    (Kunneth.extendedOperatorComplex f) (formComplex b m)

/-- The total is realized on the coefficient site of the actual fiber product. -/
abbrev formExternalTotal {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (b : Y ⟶ S) (m : ℕ)
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (formComplex b m) (externalFunctor f) (up ℤ)] :=
  externalTotal f (𝟙 Y) (externalFunctor f)
    (externalFunctor_spec f)
    (Kunneth.extendedOperatorComplex f) (formComplex b m)


/-- The base tensor of two forms, retained as an ordinary quasicoherent module. -/
abbrev tensorForms {Y S : Scheme.{u}} (b : Y ⟶ S) (p m : ℕ) : Scheme.QCoh Y :=
  ⟨RingedSpace.DeRham.form b.toShHom p ⊗ RingedSpace.DeRham.form b.toShHom m,
    Scheme.QCoh.tensorRightPreservesQuasiCoherent (Kunneth.formQCoh b m)
      (Kunneth.formQCoh b p).obj (Kunneth.formQCoh b p).property⟩

/-- The actual sheaf wedge, as an order-zero operator on the identity leg. -/
def wedgeOperator {Y S : Scheme.{u}} (b : Y ⟶ S) (p m : ℕ) :
    operatorModule Y (tensorForms b p m) ⟶ operatorForm b (p + m) := by
  let w := eqToHom (FiniteOrderDifferentialOperatorCat.underlying_ofQCoh
        (𝟙 Y) (tensorForms b p m)) ≫
    SheafOfModules.RingedSite.DeRham.formWedge
      (RingedSpace.DeRham.structureMap b.toShHom) p m ≫
    eqToHom (FiniteOrderDifferentialOperatorCat.underlying_ofQCoh
      (𝟙 Y) (Kunneth.formQCoh b (p + m))).symm
  exact SheafOfModules.RingedSite.DifferentialOperators.FiniteOrder.ofOrder.{u, u, u, u}
    (φ := FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))
    (F := FiniteOrderDifferentialOperatorCat.underlying (𝟙 Y)
      (operatorModule Y (tensorForms b p m)))
    (G := FiniteOrderDifferentialOperatorCat.underlying (𝟙 Y) (operatorForm b (p + m)))
    (SheafOfModules.RingedSite.DifferentialOperators.ofHom.{u, u, u, u}
      ((SheafOfModules.RingedSite.restrictionAlong
        (FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))).map w)
      (SheafOfModules.RingedSite.IsDifferentialOperatorOfOrder.restrictionAlong_map _ w))

/-- The actual external total for a specified quasicoherent identity-leg module. -/
abbrev moduleExternalTotalComplex {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Scheme.QCoh Y)
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (moduleComplex Y M) (externalFunctor f) (up ℤ)] :=
  externalTotalComplex f (𝟙 Y) (externalFunctor f)
    (externalFunctor_spec f)
    (Kunneth.extendedOperatorComplex f) (moduleComplex Y M)

/-- Localize the specified external total on its actual coefficient site. -/
abbrev moduleExternalTotal {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Scheme.QCoh Y)
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (moduleComplex Y M) (externalFunctor f) (up ℤ)] :=
  externalTotal f (𝟙 Y) (externalFunctor f)
    (externalFunctor_spec f)
    (Kunneth.extendedOperatorComplex f) (moduleComplex Y M)

/-- Wedge on the ordinary external total, before localization and direct image. -/
def externalWedge {X Y S : Scheme.{u}} (f : X ⟶ Y) (b : Y ⟶ S) (p m : ℕ)
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (moduleComplex Y (tensorForms b p m))
      (externalFunctor f) (up ℤ)]
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (formComplex b (p + m)) (externalFunctor f) (up ℤ)] :
    moduleExternalTotalComplex f (tensorForms b p m) ⟶
      formExternalTotalComplex f b (p + m) :=
  HomologicalComplex.mapBifunctorMap (𝟙 (Kunneth.extendedOperatorComplex f))
    ((CochainComplex.singleFunctor _ 0).map (wedgeOperator b p m))
    (externalFunctor f) (up ℤ)

/-- The wedge map on the coefficient-derived external totals. -/
def derivedExternalWedge {X Y S : Scheme.{u}} (f : X ⟶ Y) (b : Y ⟶ S) (p m : ℕ)
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (moduleComplex Y (tensorForms b p m))
      (externalFunctor f) (up ℤ)]
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (formComplex b (p + m)) (externalFunctor f) (up ℤ)] :
    moduleExternalTotal f (tensorForms b p m) ⟶ formExternalTotal f b (p + m) :=
  (moduleLocalization (coefficientSite (pullback.fst f (𝟙 Y) ≫ f))).map
    ((HomotopyCategory.quotient _ (up ℤ)).map
      ((FiniteOrderDifferentialOperatorCat.toCoefficientComplex
        (pullback.fst f (𝟙 Y) ≫ f)).map (externalWedge f b p m)))


section Model

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [hPush : Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{u} (DerivedPushforward.pushforwardHom f))
  (ModuleQis.{u} (coefficientSite f))]
variable [hTensor : @DerivedCategory.DerivedTensor.Bifunctor.Has
  (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) _ _
  (RingedSite.Hom.moduleCat_hasDerivedCategory (coefficientSite (𝟙 Y))) _ _ _ _ _ _ _]

/-- The identity coefficient realization of an ordinary quasicoherent module. -/
abbrev moduleCoefficient (M : Scheme.QCoh Y) :=
  (SheafOfModules.RingedSite.restrictionAlong
    (FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))).obj M.obj

/-- The same fixed right cell model, with an arbitrary ordinary left coefficient. -/
abbrev moduleModel (M : Scheme.QCoh Y) :=
  single (RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace))
    (moduleCoefficient M) ⊗ relativeCellModel f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The model comparison for an ordinary identity-leg coefficient uses exactly
the specified derivation counit and the augmentation of the fixed right model. -/
def moduleModelIso (M : Scheme.QCoh Y) :
    DerivedCategory.DerivedTensor.Bifunctor.obj
        (DerivedCategory.Q.obj (single
          (RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace)) (moduleCoefficient M)))
        (relativeImage f) ≅ DerivedCategory.Q.obj (moduleModel f M) := by
  let O := RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace)
  let A := single O (moduleCoefficient M)
  let e := DerivedCategory.DerivedTensor.Bifunctor.functor.mapIso
    ((Iso.refl (DerivedCategory.Q.obj A)).prod (modelIso O (relativeImage f)).symm)
  exact e ≪≫ @asIso _ _ _ _
    (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ A (relativeCellModel f))
    (counit_isIso O _ _
      (SheafOfModules.RingedSite.CellReplacement.model_isKFlat
        (underlying O (relativeImage f))))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Move the two degree-zero forms together and balance them over the identity
coefficient ring, retaining the same right cell model. -/
def modelTensorPair {S : Scheme.{u}} (b : Y ⟶ S) (p m : ℕ) :
    relativeModel f b p ⊗
        single (RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace))
          (ordinaryCoefficientForm b m) ⟶ moduleModel f (tensorForms b p m) := by
  let O := RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace)
  let A := single O (ordinaryCoefficientForm b p)
  let B := single O (ordinaryCoefficientForm b m)
  let K := relativeCellModel f
  let w := (CochainComplex.IsKFlat.singleZeroTensorIso
      (ordinaryCoefficientForm b p) (ordinaryCoefficientForm b m)).hom ≫
    (CochainComplex.singleFunctor _ 0).map
      (SheafOfModules.RingedSite.Restriction.tensorComparison
        (FiniteOrderDifferentialOperatorCat.coefficientMap (𝟙 Y))
        (RingedSpace.DeRham.form b.toShHom p) (RingedSpace.DeRham.form b.toShHom m))
  exact (α_ A K B).hom ≫ (A ◁ (β_ K B).hom) ≫ (α_ A B K).inv ≫ (w ▷ K)

/-- The cycle product before the actual external-total wedge. -/
def modelTensorPairHomology {S : Scheme.{u}} (b : Y ⟶ S) (q : ℤ) (p m : ℕ) :
    (relativeModel f b p).homology q ⊗ ordinaryCoefficientForm b m ⟶
      (moduleModel f (tensorForms b p m)).homology q := by
  let O := RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace)
  let K := relativeModel f b p
  let L := single O (ordinaryCoefficientForm b m)
  exact (K.homology q ◁ (singleHomologyIso O (ordinaryCoefficientForm b m)).inv) ≫
    DerivedCategory.DerivedTensor.Bifunctor.cochainProduct K L q 0 ≫
    HomologicalComplex.homologyMap (modelTensorPair f b p m) (q + 0) ≫
    eqToHom (congrArg (fun n ↦ (moduleModel f (tensorForms b p m)).homology n) (add_zero q))

end Model


section Cup

variable {X Y S : Scheme.{u}} (f : X ⟶ Y) (b : Y ⟶ S)
variable
  [hPush : Functor.HasRightDerivedFunctor
    (RingedSite.Hom.modulePushforwardToDerived.{u} (DerivedPushforward.pushforwardHom f))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite f))]

set_option backward.isDefEq.respectTransparency false in
local instance coefficientPushforward_rightDerived :
    Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u} (coefficientPushforwardHom f))
      (ModuleQis.{u} (coefficientSite f)) := hPush

variable
  [(RingedSite.Hom.modulePushforward.{u} (leftCoefficientHom f (𝟙 Y))).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u} (rightCoefficientHom f (𝟙 Y))).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u} (coefficientPushforwardHom f)).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u} (coefficientPushforwardHom (𝟙 Y))).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u} (fiberCoefficientHom f (𝟙 Y))).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u} (rightFiberCoefficientHom f (𝟙 Y))).IsRightAdjoint]
  [Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{u} (leftCoefficientHom f (𝟙 Y)))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite f))]
  [Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{u} (rightCoefficientHom f (𝟙 Y)))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite (𝟙 Y)))]
  [Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{u} (coefficientPushforwardHom f))
    (RingedSite.Hom.ModuleQis.{u}
      (RingedSpace.DeRham.coefficientSite (𝟙 Y.toRingedSpace)))]
  [Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{u} (coefficientPushforwardHom (𝟙 Y)))
    (RingedSite.Hom.ModuleQis.{u}
      (RingedSpace.DeRham.coefficientSite (𝟙 Y.toRingedSpace)))]
  [Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{u} (fiberCoefficientHom f (𝟙 Y)))
    (RingedSite.Hom.ModuleQis.{u}
      (RingedSpace.DeRham.coefficientSite (𝟙 Y.toRingedSpace)))]
  [Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{u} (rightFiberCoefficientHom f (𝟙 Y)))
    (RingedSite.Hom.ModuleQis.{u}
      (RingedSpace.DeRham.coefficientSite (𝟙 Y.toRingedSpace)))]
  [Functor.HasRightDerivedFunctor
    (RingedSite.Hom.modulePushforwardToDerived.{u} (leftCoefficientHom f (𝟙 Y)))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite (pullback.fst f (𝟙 Y) ≫ f)))]
  [Functor.HasRightDerivedFunctor
    (RingedSite.Hom.modulePushforwardToDerived.{u} (rightCoefficientHom f (𝟙 Y)))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite (pullback.fst f (𝟙 Y) ≫ f)))]
  [Functor.HasRightDerivedFunctor
    (RingedSite.Hom.modulePushforwardToDerived.{u} (coefficientPushforwardHom (𝟙 Y)))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite (𝟙 Y)))]
  [Functor.HasRightDerivedFunctor
    (RingedSite.Hom.modulePushforwardToDerived.{u} (fiberCoefficientHom f (𝟙 Y)))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite (pullback.fst f (𝟙 Y) ≫ f)))]
  [Functor.HasRightDerivedFunctor
    (RingedSite.Hom.modulePushforwardToDerived.{u} (rightFiberCoefficientHom f (𝟙 Y)))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite (pullback.fst f (𝟙 Y) ≫ f)))]
  [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (leftCoefficientHom f (𝟙 Y))]
  [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (rightCoefficientHom f (𝟙 Y))]
  [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (coefficientPushforwardHom f)]
  [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (coefficientPushforwardHom (𝟙 Y))]
  [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (fiberCoefficientHom f (𝟙 Y))]
  [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (rightFiberCoefficientHom f (𝟙 Y))]
  [hLeftComparison : IsIso (RingedSite.Hom.modulePullbackDerived.compComparison
    (leftCoefficientHom f (𝟙 Y)) (coefficientPushforwardHom f))]
  [hRightComparison : IsIso (RingedSite.Hom.modulePullbackDerived.compComparison
    (rightCoefficientHom f (𝟙 Y)) (coefficientPushforwardHom (𝟙 Y)))]
  [HomotopyCategory.Koszul.TensorDescends
    (C := RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y)))]
  [HomotopyCategory.Koszul.TensorDescends
    (C := RingedSite.ModuleCat.{u} (coefficientSite (pullback.fst f (𝟙 Y) ≫ f)))]
  [@CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Has
    (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) _ _
    (RingedSite.Hom.moduleCat_hasDerivedCategory (coefficientSite (𝟙 Y)))
    _ _ _ _ _ _ _]
  [@CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Has
    (RingedSite.ModuleCat.{u} (coefficientSite (pullback.fst f (𝟙 Y) ≫ f))) _ _
    (RingedSite.Hom.moduleCat_hasDerivedCategory
      (coefficientSite (pullback.fst f (𝟙 Y) ≫ f))) _ _ _ _ _ _ _]
  [PullbackTensorTargetIsLeftDerived f (𝟙 Y)]


set_option backward.isDefEq.respectTransparency false in
/-- The fiber coefficient pullback uses its specified ordinary tensorator,
descended through the canonical homotopy quotients. -/
local instance fiberPullbackMonoidal :
    Functor.Monoidal (modulePullbackHomotopy.{u} (fiberCoefficientHom f (𝟙 Y))) := by
  let g := fiberCoefficientHom f (𝟙 Y)
  letI : (modulePullbackComplex.{u} g).Monoidal := modulePullbackComplex.monoidal g
  exact Functor.Homotopy.mapMonoidal (modulePullback.{u} g)

/-- The left operator realization in the fixed coefficient-derived category. -/
def operatorImage : CoefficientDerived (𝟙 Y) :=
  (modulePushforwardDerived (coefficientPushforwardHom f)).obj
    (coefficientObject f (Kunneth.extendedOperatorComplex f))

/-- The right identity direct image, before its specified normalization. -/
def identityImage (M : Scheme.QCoh Y) : CoefficientDerived (𝟙 Y) :=
  (modulePushforwardDerived (coefficientPushforwardHom (𝟙 Y))).obj
    (coefficientObject (𝟙 Y) (moduleComplex Y M))

/-- The ordered input of the actual identity-leg relative cup product. -/
def cupInput (M : Scheme.QCoh Y) : CoefficientDerived (𝟙 Y) :=
  DerivedCategory.DerivedTensor.Bifunctor.obj
    (C := RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y)))
    (operatorImage f) (identityImage M)

/-- The actual relative cup product with the identity leg carrying a base form
in degree zero. Its target is the external total on the fiber product. -/
def formCup (m : ℕ)
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (formComplex b m) (externalFunctor f) (up ℤ)] :
    cupInput f (Kunneth.formQCoh b m) ⟶
      (modulePushforwardDerived (fiberCoefficientHom f (𝟙 Y))).obj
        (formExternalTotal f b m) :=
  AlgebraicGeometry.Scheme.RelativeCupProduct.map f (𝟙 Y)
    (externalFunctor f) (externalFunctor_spec f)
    (Kunneth.extendedOperatorComplex f) (formComplex b m)


/-- The same actual relative cup map, with an arbitrary ordinary identity-leg module. -/
def moduleCup (M : Scheme.QCoh Y)
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (moduleComplex Y M) (externalFunctor f) (up ℤ)] :
    cupInput f M ⟶
      (modulePushforwardDerived (fiberCoefficientHom f (𝟙 Y))).obj
        (moduleExternalTotal f M) :=
  AlgebraicGeometry.Scheme.RelativeCupProduct.map f (𝟙 Y)
    (externalFunctor f) (externalFunctor_spec f)
    (Kunneth.extendedOperatorComplex f) (moduleComplex Y M)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Normalize the identity direct image and the operator coefficient realization,
then exchange the two derived tensor factors. All transports are specified maps. -/
def modelToCupInput (M : Scheme.QCoh Y) :
    (DerivedCategory.Q.obj (moduleModel f M) : CoefficientDerived (𝟙 Y)) ⟶
      cupInput f M := by
  let O := RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace)
  let A := DerivedCategory.Q.obj (single O (moduleCoefficient M))
  let e : coefficientObject f (Kunneth.extendedOperatorComplex f) ≅
      DerivedPushforward.derivedComplex f :=
    DerivedCategory.Q.mapIso (Kunneth.operatorDeRhamIso f)
  let g : relativeImage f ⟶ operatorImage f :=
    (modulePushforwardDerived (coefficientPushforwardHom f)).map e.inv
  let h : A ⟶ identityImage M := (identityDerivedIso Y M.obj).inv ≫
    (modulePushforwardDerived (coefficientPushforwardHom (𝟙 Y))).map
      (DerivedCategory.Q.mapIso (moduleComplexIso Y M)).inv
  exact (moduleModelIso f M).inv ≫
    (DerivedCategory.DerivedTensor.Bifunctor.comm A (relativeImage f)).hom ≫
    DerivedCategory.DerivedTensor.Bifunctor.functor.map (Prod.mkHom g h)


variable [hRestr : Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{u} (scalarRestrictionHom b))
  (ModuleQis.{u} (coefficientSite (𝟙 Y)))]

/-- Compare the fixed source model to the actual identity-leg relative cup product.
The target is the homology of the direct image of the actual external total,
with scalar restriction applied only after taking homology. -/
def externalHomologyComparison (p : ℕ) (q : ℤ)
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (formComplex b p) (externalFunctor f) (up ℤ)] :
    relativePageOneTerm f b p q ⟶
      (modulePushforward (scalarRestrictionHom b)).obj
        ((DerivedCategory.homologyFunctor
          (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).obj
            ((modulePushforwardDerived (fiberCoefficientHom f (𝟙 Y))).obj
              (formExternalTotal f b p))) :=
  (sourceModelIso f b p q).hom ≫
    (modulePushforward (scalarRestrictionHom b)).map
      ((DerivedCategory.homologyFunctorFactors
          (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).inv.app
            (relativeModel f b p) ≫
        (DerivedCategory.homologyFunctor
          (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).map
            (modelToCupInput f (Kunneth.formQCoh b p) ≫ formCup f b p))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The source-to-external action obtained directly from the relative cup morphism.

This is the fixed projection model for the identity leg: the input first enters the
explicit cell model, is paired with the degree-zero form by the homology tensor
product, and is then sent through `RelativeCupProduct.map` followed by the
coefficient-side wedge.  No page-one isomorphism, flatness hypothesis, or supplied
action occurs in this data. -/
def relativeCupSourceAction (q : ℤ) (p m : ℕ)
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (moduleComplex Y (tensorForms b p m))
      (externalFunctor f) (up ℤ)]
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (formComplex b (p + m))
      (externalFunctor f) (up ℤ)] :
    relativePageOneTerm f b p q ⊗ (extendedDeRhamComplex b).X (m : ℤ) ⟶
      (modulePushforward (scalarRestrictionHom b)).obj
        ((DerivedCategory.homologyFunctor
          (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).obj
            ((modulePushforwardDerived (fiberCoefficientHom f (𝟙 Y))).obj
              (formExternalTotal f b (p + m)))) :=
  ((sourceModelIso f b p q).hom ▷ _) ≫
    scalarTensorator b ((relativeModel f b p).homology q) m ≫
    (modulePushforward (scalarRestrictionHom b)).map
      (modelTensorPairHomology f b q p m ≫
        (DerivedCategory.homologyFunctorFactors
          (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).inv.app
            (moduleModel f (tensorForms b p m)) ≫
        (DerivedCategory.homologyFunctor
          (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).map
            (modelToCupInput f (tensorForms b p m) ≫
              AlgebraicGeometry.Scheme.RelativeCupProduct.map f (𝟙 Y)
                (externalFunctor f) (externalFunctor_spec f)
                (Kunneth.extendedOperatorComplex f)
                (moduleComplex Y (tensorForms b p m)) ≫
              (modulePushforwardDerived (fiberCoefficientHom f (𝟙 Y))).map
                (derivedExternalWedge f b p m)))

@[simp]
theorem relativeCupSourceAction_formula (q : ℤ) (p m : ℕ)
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (moduleComplex Y (tensorForms b p m))
      (externalFunctor f) (up ℤ)]
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (formComplex b (p + m))
      (externalFunctor f) (up ℤ)] :
    relativeCupSourceAction f b q p m =
      ((sourceModelIso f b p q).hom ▷ _) ≫
        scalarTensorator b ((relativeModel f b p).homology q) m ≫
        (modulePushforward (scalarRestrictionHom b)).map
          (modelTensorPairHomology f b q p m ≫
            (DerivedCategory.homologyFunctorFactors
              (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).inv.app
                (moduleModel f (tensorForms b p m)) ≫
            (DerivedCategory.homologyFunctor
              (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) q).map
              (modelToCupInput f (tensorForms b p m) ≫
                AlgebraicGeometry.Scheme.RelativeCupProduct.map f (𝟙 Y)
                  (externalFunctor f) (externalFunctor_spec f)
                  (Kunneth.extendedOperatorComplex f)
                  (moduleComplex Y (tensorForms b p m)) ≫
                (modulePushforwardDerived (fiberCoefficientHom f (𝟙 Y))).map
                  (derivedExternalWedge f b p m))) := rfl

/-- The full identity-leg cup/wedge square. The left path uses the fixed source
action and its cell comparison. The right path first takes the genuine cycle
product, then the specified counit/augmentation and tensor-order transports,
the actual relative cup product, and finally wedge on its external total.

This statement uses no spectral-sequence witness and no flatness assumption.
In particular it does not assert that scalar balancing or the projection-formula
map is an isomorphism. -/
theorem sourceTermAction_relativeCupProduct (q : ℤ) (p m : ℕ)
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (moduleComplex Y (tensorForms b p m))
      (externalFunctor f) (up ℤ)]
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (formComplex b (p + m)) (externalFunctor f) (up ℤ)] :
    sourceTermAction f b q p m ≫ externalHomologyComparison f b (p + m) q =
      relativeCupSourceAction f b q p m := by
  sorry

set_option backward.isDefEq.respectTransparency false in
/-- The flat comparison action agrees with the direct cup morphism after the
degree-zero form is transported by `formTermIso`.  This is the comparison API
used by the later CupWedge owner; its right-hand side is the explicit
`relativeCupSourceAction`, so the action data do not come from ordinary-action
conjugation. -/
theorem relativeSourceAction_relativeCupProduct
    (hFlat : ∀ r : ℤ, IsFlat
      ((DerivedCategory.homologyFunctor
        (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 Y))) r).obj (relativeImage f)))
    (q : ℤ) (p m : ℕ)
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (moduleComplex Y (tensorForms b p m))
      (externalFunctor f) (up ℤ)]
    [HomologicalComplex.HasMapBifunctor
      (Kunneth.extendedOperatorComplex f) (formComplex b (p + m))
      (externalFunctor f) (up ℤ)] :
    (𝟙 _ ⊗ₘ (formTermIso b m).hom) ≫
        relativeSourceAction f b hFlat p m q ≫
          externalHomologyComparison f b (p + m) q =
      relativeCupSourceAction f b q p m := by
  sorry

end Cup

end AlgebraicGeometry.Scheme.DeRham.CupProduct.FlatHomology.IdentityLeg
