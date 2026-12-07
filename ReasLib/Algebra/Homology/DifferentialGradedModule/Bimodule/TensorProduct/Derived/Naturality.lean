module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Ulift
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Naturality
public import ReasLib.CategoryTheory.Functor.Derived.Transformation
public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Linear.Left

/-!
# Naturality of derived tensor product in the bimodule variable

The explicit transformation `sourceK f` induces the canonical transformation between total
left-derived tensor functors. A bimodule quasi-isomorphism is invertible on property-P tensor
models and hence induces an isomorphism of derived functors.
-/

@[expose] public section

noncomputable section

universe u v w x y

open CategoryTheory DifferentialGradedCategory

namespace DifferentialGradedBimodule.Tensor

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R} {B : CochainDGAlgebra.{u, y} R}
/-- A bimodule morphism acts on tensor of the very same public replacement.  The input
module and both DGA carrier universes remain independent. -/
def replacementSourceMap
    {N N' : DifferentialGradedBimodule.{u, w, x, y} A B} (f : N ⟶ N') :
    replacementSourceFunctor.{u, v, w, x, y} N ⟶ replacementSourceFunctor N' :=
  Functor.whiskerLeft
    (DifferentialGradedModule.PropertyP.UniverseLift.homotopyReplacement A)
    (Functor.whiskerRight (sourceK.{u, max x v, w, x, y} f)
      (DifferentialGradedModule.Derived.Q.{u, max x v w, y} B))

@[simp] theorem replacementSourceMap_app
    {N N' : DifferentialGradedBimodule.{u, w, x, y} A B} (f : N ⟶ N')
    (M : DifferentialGradedModule.{u, v} A) :
    (replacementSourceMap f).app ((DifferentialGradedModule.toK A).obj M) =
      (DifferentialGradedModule.Derived.Q.{u, max x v w, y} B).map
        ((sourceK.{u, max x v, w, x, y} f).app
          ((DifferentialGradedModule.toK A).obj
            (DifferentialGradedModule.PropertyP.UniverseLift.obj A M))) := rfl

/-- Bimodule maps descend using the same replacement, on the actual localization model. -/
def replacementDerivedMap
    {N N' : DifferentialGradedBimodule.{u, w, x, y} A B} (f : N ⟶ N') :
    replacementDerivedFunctor.{u, v, w, x, y} N ⟶ replacementDerivedFunctor N' :=
  Localization.Construction.natTransExtension
    ((eqToIso (replacementDerivedFunctor_fac N)).hom ≫ replacementSourceMap f ≫
      (eqToIso (replacementDerivedFunctor_fac N')).inv)

/-- On localized inputs the descended map is precisely tensor of the original bimodule map
on the specified public replacement. -/
@[simp] theorem replacementDerivedMap_app
    {N N' : DifferentialGradedBimodule.{u, w, x, y} A B} (f : N ⟶ N')
    (X : K R (DifferentialGradedModule.{u, v} A)) :
    (replacementDerivedMap f).app ((DifferentialGradedModule.Derived.Q A).obj X) =
      (replacementSourceMap f).app X := by
  dsimp only [replacementDerivedMap, Localization.Construction.natTransExtension]
  rw [Localization.Construction.NatTransExtension.app_eq]
  change ((𝟙 _) ≫ (replacementSourceMap f).app X) ≫ (𝟙 _) = _
  simp

/-- The bimodule map on the lifted strict input, before replacement. -/
def liftedSourceMap
    {N N' : DifferentialGradedBimodule.{u, w, x, y} A B} (f : N ⟶ N') :
    liftedSourceFunctor.{u, v, w, x, y} N ⟶ liftedSourceFunctor N' :=
  Functor.whiskerLeft
    (DifferentialGradedModule.uliftDgFunctor.{u, v, x, max x v} A).mapK
    (Functor.whiskerRight (sourceK.{u, max x v, w, x, y} f)
      (DifferentialGradedModule.Derived.Q.{u, max x v w, y} B))

/-- Bimodule naturality and the public augmentation form the same comparison square. -/
theorem replacementComparison_naturality
    {N N' : DifferentialGradedBimodule.{u, w, x, y} A B} (f : N ⟶ N') :
    replacementSourceMap.{u, v, w, x, y} f ≫ replacementComparison N' =
      replacementComparison N ≫ liftedSourceMap f := by
  ext X
  exact ((Functor.whiskerRight (sourceK.{u, max x v, w, x, y} f)
    (DifferentialGradedModule.Derived.Q.{u, max x v w, y} B)).naturality
      ((DifferentialGradedModule.PropertyP.UniverseLift.homotopyAugmentation A).app X)).symm

variable {N N' N'' : DifferentialGradedBimodule.{u, w, x, y} A B}

/-- The map between homotopy-level sources of derived tensor product induced covariantly by a
bimodule morphism. -/
@[stacks 09S3 "derived tensor source map in the bimodule variable"]
def derivedSourceMap (f : N ⟶ N') :
    derivedSourceFunctor.{u, v, w, x, y} N ⟶ derivedSourceFunctor.{u, v, w, x, y} N' :=
  Functor.whiskerRight (sourceK.{u, v, w, x, y} f)
    (DifferentialGradedModule.Derived.Q.{u, max v w, y} B)

/-- A component of the derived tensor source map is localization of the explicit homotopy
tensor map. -/
@[simp, stacks 09S3 "component of the derived tensor source map"]
theorem derivedSourceMap_app (f : N ⟶ N')
    (M : K R (DifferentialGradedModule.{u, v} A)) :
    (derivedSourceMap f).app M =
      (DifferentialGradedModule.Derived.Q.{u, max v w, y} B).map
        ((sourceK.{u, v, w, x, y} f).app M) := rfl

/-- The identity bimodule morphism induces the identity map between derived tensor sources. -/
@[simp, stacks 09S3 "identity law for derived tensor source maps"]
theorem derivedSourceMap_id (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    derivedSourceMap (𝟙 N) = 𝟙 (derivedSourceFunctor.{u, v, w, x, y} N) := sorry

/-- Maps between derived tensor sources preserve composition of bimodule morphisms. -/
@[simp, stacks 09S3 "composition law for derived tensor source maps"]
theorem derivedSourceMap_comp (f : N ⟶ N') (g : N' ⟶ N'') :
    derivedSourceMap (f ≫ g) = derivedSourceMap f ≫ derivedSourceMap g := sorry

/-- The zero bimodule morphism induces the zero map between derived tensor sources. -/
@[simp]
theorem derivedSourceMap_zero
    (N N' : DifferentialGradedBimodule.{u, w, x, y} A B) :
    derivedSourceMap (0 : N ⟶ N') = 0 := sorry

/-- Maps between derived tensor sources are additive in the bimodule morphism. -/
@[simp]
theorem derivedSourceMap_add (f g : N ⟶ N') :
    derivedSourceMap (f + g) = derivedSourceMap f + derivedSourceMap g := sorry

/-- Maps between derived tensor sources are `R`-linear in the bimodule morphism. -/
@[simp]
theorem derivedSourceMap_smul (r : R) (f : N ⟶ N') :
    derivedSourceMap (r • f) = r • derivedSourceMap f := sorry

/-- A bimodule isomorphism induces the explicit isomorphism between the homotopy-level sources
of the two derived tensor functors. -/
@[stacks 09S3 "derived tensor source isomorphism"]
def derivedSourceIso (e : N ≅ N') :
    derivedSourceFunctor.{u, v, w, x, y} N ≅ derivedSourceFunctor.{u, v, w, x, y} N' :=
  Functor.isoWhiskerRight (sourceKIso.{u, v, w, x, y} e)
    (DifferentialGradedModule.Derived.Q.{u, max v w, y} B)

/-- The forward map of the derived tensor source isomorphism is induced by the forward
bimodule map. -/
@[simp, stacks 09S3 "forward derived tensor source isomorphism"]
theorem derivedSourceIso_hom (e : N ≅ N') :
    (derivedSourceIso e).hom = derivedSourceMap e.hom := sorry

/-- The inverse of the source isomorphism is induced by the inverse bimodule morphism. -/
@[simp, stacks 09S3 "inverse derived tensor source isomorphism"]
theorem derivedSourceIso_inv (e : N ≅ N') :
    (derivedSourceIso e).inv = derivedSourceMap e.inv := sorry

variable [∀ n : ℤ, Small.{v} (A.X n)]

/-- Lemma 22.33.3 (09S3) (1): a bimodule morphism induces the canonical covariant natural
transformation between total left-derived tensor functors. -/
@[stacks 09S3 "naturality of derived tensor in the bimodule variable"]
noncomputable def derivedNatTrans (f : N ⟶ N') :
    derivedFunctor.{u, v, w, x, y} N ⟶ derivedFunctor.{u, v, w, x, y} N' :=
  ReplacementModel.coefficientMap.{u, v, w, x, y} f

/-- The derived tensor transformation is characterized by the universal comparison square with
the explicit homotopy-level tensor transformation. -/
@[reassoc (attr := simp), stacks 09S3 "derived tensor naturality comparison square"]
theorem derivedNatTrans_fac (f : N ⟶ N') :
    Functor.whiskerLeft (DifferentialGradedModule.Derived.Q.{u, v, x} A)
        (derivedNatTrans.{u, v, w, x, y} f) ≫
        derivedCounit.{u, v, w, x, y} N' =
      derivedCounit.{u, v, w, x, y} N ≫ derivedSourceMap f := sorry

/-- The identity bimodule morphism induces the identity derived tensor transformation. -/
@[simp, stacks 09S3 "identity law for derived tensor transformations"]
theorem derivedNatTrans_id (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    derivedNatTrans.{u, v, w, x, y} (𝟙 N) = 𝟙 (derivedFunctor.{u, v, w, x, y} N) := sorry

/-- Derived tensor transformations preserve composition of bimodule morphisms. -/
@[simp, stacks 09S3 "composition law for derived tensor transformations"]
theorem derivedNatTrans_comp (f : N ⟶ N') (g : N' ⟶ N'') :
    derivedNatTrans.{u, v, w, x, y} (f ≫ g) = derivedNatTrans.{u, v, w, x, y} f ≫ derivedNatTrans.{u, v, w, x, y} g := sorry

/-- The zero bimodule morphism induces the zero derived tensor transformation. -/
@[simp]
theorem derivedNatTrans_zero
    (N N' : DifferentialGradedBimodule.{u, w, x, y} A B) :
    derivedNatTrans.{u, v, w, x, y} (0 : N ⟶ N') = 0 := sorry

/-- Derived tensor transformations are additive in the bimodule morphism. -/
@[simp]
theorem derivedNatTrans_add (f g : N ⟶ N') :
    derivedNatTrans.{u, v, w, x, y} (f + g) = derivedNatTrans.{u, v, w, x, y} f + derivedNatTrans.{u, v, w, x, y} g := sorry

/-- Derived tensor transformations are `R`-linear in the bimodule morphism. -/
@[simp]
theorem derivedNatTrans_smul (r : R) (f : N ⟶ N') :
    derivedNatTrans.{u, v, w, x, y} (r • f) = r • derivedNatTrans.{u, v, w, x, y} f := sorry

section

omit [∀ n : ℤ, Small.{v} (A.X n)]

/-- Total derived tensor is a functor covariant in its bimodule parameter. -/
@[stacks 09S3 "derived tensor as a functor of the bimodule"]
noncomputable def derivedBimoduleFunctor (A : CochainDGAlgebra.{u, x} R)
    (B : CochainDGAlgebra.{u, y} R) :
    DifferentialGradedBimodule.{u, w, x, y} A B ⥤
      (DifferentialGradedModule.Derived.Category.{u, max v w x} A ⥤
        DifferentialGradedModule.Derived.Category.{u, max v w x} B) where
  obj N := derivedFunctor.{u, max v w x, w, x, y} N
  map f := derivedNatTrans.{u, max v w x, w, x, y} f
  map_id := sorry
  map_comp := sorry

/-- Evaluating the derived tensor parameter functor gives tensoring by the fixed bimodule. -/
@[simp, stacks 09S3 "object formula for the derived tensor parameter functor"]
theorem derivedBimoduleFunctor_obj (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    (derivedBimoduleFunctor.{u, v, w, x, y} A B).obj N = derivedFunctor.{u, max v w x, w, x, y} N := rfl

/-- The derived tensor parameter functor maps a bimodule morphism by its canonical derived
transformation. -/
@[simp, stacks 09S3 "map formula for the derived tensor parameter functor"]
theorem derivedBimoduleFunctor_map
    {N N' : DifferentialGradedBimodule.{u, w, x, y} A B} (f : N ⟶ N') :
    (derivedBimoduleFunctor.{u, v, w, x, y} A B).map f = derivedNatTrans.{u, max v w x, w, x, y} f := rfl

/-- The derived tensor parameter functor is additive. -/
@[stacks 09S3 "additive derived tensor parameter functor"]
instance derivedBimoduleFunctorAdditive :
    (derivedBimoduleFunctor.{u, v, w, x, y} A B).Additive := sorry

/-- The derived tensor parameter functor is `R`-linear. -/
@[stacks 09S3 "linear derived tensor parameter functor"]
instance derivedBimoduleFunctorLinear :
    Functor.Linear R (derivedBimoduleFunctor.{u, v, w, x, y} A B) := sorry

end

/-- A strict bimodule isomorphism induces a natural isomorphism between total left-derived
tensor functors. -/
@[stacks 09S3 "derived tensor natural isomorphism in the bimodule variable"]
noncomputable def derivedNatIso (e : N ≅ N') :
    derivedFunctor.{u, v, w, x, y} N ≅ derivedFunctor.{u, v, w, x, y} N' where
  hom := derivedNatTrans e.hom
  inv := derivedNatTrans e.inv
  hom_inv_id := by rw [← derivedNatTrans_comp, e.hom_inv_id, derivedNatTrans_id]
  inv_hom_id := by rw [← derivedNatTrans_comp, e.inv_hom_id, derivedNatTrans_id]

/-- The forward map of the derived tensor isomorphism is the canonical transformation induced
by the forward bimodule morphism. -/
@[simp, stacks 09S3 "forward derived tensor natural isomorphism"]
theorem derivedNatIso_hom (e : N ≅ N') :
    (derivedNatIso.{u, v, w, x, y} e).hom = derivedNatTrans.{u, v, w, x, y} e.hom := rfl

/-- The inverse of the derived tensor isomorphism is induced by the inverse bimodule map. -/
@[simp, stacks 09S3 "inverse derived tensor natural isomorphism"]
theorem derivedNatIso_inv (e : N ≅ N') :
    (derivedNatIso.{u, v, w, x, y} e).inv = derivedNatTrans.{u, v, w, x, y} e.inv := rfl

section PropertyP

variable {A₀ : CochainDGAlgebra.{u, v} R}
variable [∀ n : ℤ, Small.{v} (A₀.X n)]
variable {S S' : DifferentialGradedBimodule.{u, w, v, y} A₀ B}

/-- On a property-P representative, a bimodule quasi-isomorphism gives an isomorphism between
the localized underived tensor values. -/
@[stacks 09S3 "property-P derived tensor source isomorphism"]
theorem derivedSourceMap_app_isIso_of_hasPropertyP (f : S ⟶ S')
    (hf : DifferentialGradedBimodule.quasiIso A₀ B f)
    {M : DifferentialGradedModule.{u, v} A₀}
    (hM : DifferentialGradedModule.HasPropertyP A₀ M) :
    IsIso ((derivedSourceMap f).app ((DifferentialGradedModule.toK A₀).obj M)) := sorry

/-- At the derived image of a property-P representative, the derived tensor transformation of
a bimodule quasi-isomorphism is an isomorphism. -/
@[stacks 09S3 "property-P derived tensor transformation isomorphism"]
theorem derivedNatTrans_app_isIso_of_hasPropertyP (f : S ⟶ S')
    (hf : DifferentialGradedBimodule.quasiIso A₀ B f)
    {M : DifferentialGradedModule.{u, v} A₀}
    (hM : DifferentialGradedModule.HasPropertyP A₀ M) :
    IsIso ((derivedNatTrans.{u, max v w, w, v, y} f).app
      ((DifferentialGradedModule.Derived.Q A₀).obj
        ((DifferentialGradedModule.uliftDgFunctor.{u, v, v, w} A₀).mapK.obj
          ((DifferentialGradedModule.toK A₀).obj M)))) := sorry

end PropertyP

/-- Lemma 22.33.3 (09S3) (2): a bimodule quasi-isomorphism induces an isomorphism between
the corresponding total left-derived tensor functors. -/
@[stacks 09S3 "derived tensor inverts bimodule quasi-isomorphisms",
  stacks 0FTJ "quasi-isomorphic bimodules induce isomorphic derived tensor functors"]
theorem derivedNatTrans_isIso_of_quasiIso (f : N ⟶ N')
    (hf : DifferentialGradedBimodule.quasiIso A B f) :
    IsIso (derivedNatTrans.{u, v, w, x, y} f) := sorry

/-- The derived tensor parameter functor inverts all bimodule quasi-isomorphisms. -/
@[stacks 09S3 "derived tensor descends along bimodule quasi-isomorphisms"]
theorem derivedBimoduleFunctor_inverts (A : CochainDGAlgebra.{u, x} R)
    (B : CochainDGAlgebra.{u, y} R)
    :
    (DifferentialGradedBimodule.quasiIso A B).IsInvertedBy
      (derivedBimoduleFunctor.{u, v, w, x, y} A B) := sorry

#synth (derivedBimoduleFunctor.{u, v, w, x, y} A B).Additive
#synth Functor.Linear R (derivedBimoduleFunctor.{u, v, w, x, y} A B)

end DifferentialGradedBimodule.Tensor
