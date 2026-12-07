module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.QuasiIso
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Naturality of relative tensor product in the bimodule variable

A morphism of differential graded `(A, B)`-bimodules induces the concrete map
`M ⊗_A N ⟶ M ⊗_A N'`. These maps assemble into natural transformations on the closed and
intrinsic homotopy categories. On a property-P source, a bimodule quasi-isomorphism induces a
quasi-isomorphism of tensor products.
-/

@[expose] public section

noncomputable section

universe u v w x y

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedBimodule.Tensor

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R} {B : CochainDGAlgebra.{u, y} R}
variable {N N' N'' : DifferentialGradedBimodule.{u, w, x, y} A B}

private theorem naturality_family_ext (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, w, x, y} A B) {n : ℤ}
    {P : ModuleCat.{max v w} R} {f g : family M N n →ₗ[R] P}
    (h : ∀ (p q : ℤ) (hpq : p + q = n) (m : M.X p) (x : N.X q),
      f (cast (congrArg (fun t : ℤ ↦ (family M N t : Type (max v w))) hpq)
        (tmul M N m x)) =
      g (cast (congrArg (fun t : ℤ ↦ (family M N t : Type (max v w))) hpq)
        (tmul M N m x))) : f = g := by
  apply Submodule.linearMap_qext
  have heq : ModuleCat.ofHom (f.comp (mk M N n)) =
      ModuleCat.ofHom (g.comp (mk M N n)) := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q hpq
    apply ModuleCat.hom_ext
    apply _root_.TensorProduct.ext'
    intro m x
    subst n
    exact h p q rfl m x
  exact congrArg (fun t : rawTerm M N n ⟶ P ↦ t.hom) heq

/-- A bimodule morphism induces the ordinary right DG `B`-module map
`M ⊗_A N ⟶ M ⊗_A N'` by acting on the second tensor factor. -/
@[stacks 09S3 "underived tensor map in the bimodule variable"]
def mapBimodule (M : DifferentialGradedModule.{u, v} A) (f : N ⟶ N') :
    obj M N ⟶ obj M N' where
  hom n := DifferentialGradedModule.TensorProduct.mapLeftLinear M
    (DifferentialGradedBimodule.Hom.toLeftHom f) n
  comm_d := by
    intro n z
    have h := (DifferentialGradedModule.TensorProduct.mapLeft M
      (DifferentialGradedBimodule.Hom.toLeftHom f)).comm n (n + 1)
    rw [DifferentialGradedModule.TensorProduct.complex_d,
      DifferentialGradedModule.TensorProduct.complex_d] at h
    exact (congrArg (fun k ↦ k z) h).symm
  comm_smul := sorry

/-- The map induced by a bimodule morphism sends a pure tensor to the pure tensor obtained by
applying that morphism in the second factor. -/
@[simp]
theorem mapBimodule_tmul (M : DifferentialGradedModule.{u, v} A) (f : N ⟶ N')
    (p q : ℤ) (m : M.X p) (x : N.X q) :
    (mapBimodule M f).hom (p + q) (tmul M N m x) =
      tmul M N' m (f.hom q x) := by
  exact DifferentialGradedModule.TensorProduct.mapLeft_tmul M
    (DifferentialGradedBimodule.Hom.toLeftHom f) p q m x

/-- Acting by the identity bimodule morphism gives the identity tensor map. -/
@[simp]
theorem mapBimodule_id (M : DifferentialGradedModule.{u, v} A)
    (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    mapBimodule M (𝟙 N) = 𝟙 (obj M N) := by
  apply DifferentialGradedModule.hom_ext
  intro n z
  exact congrArg (fun k ↦ (k.f n) z)
    ((DifferentialGradedModule.TensorProduct.leftModuleFunctor M).map_id N.toLeftModule)

/-- Acting on the bimodule factor preserves composition. -/
@[simp]
theorem mapBimodule_comp (M : DifferentialGradedModule.{u, v} A)
    (f : N ⟶ N') (g : N' ⟶ N'') :
    mapBimodule M (f ≫ g) = mapBimodule M f ≫ mapBimodule M g := by
  apply DifferentialGradedModule.hom_ext
  intro n z
  exact congrArg (fun k ↦ (k.f n) z)
    ((DifferentialGradedModule.TensorProduct.leftModuleFunctor M).map_comp (DifferentialGradedBimodule.Hom.toLeftHom f)
      (DifferentialGradedBimodule.Hom.toLeftHom g))

/-- Tensoring a sum of bimodule morphisms acts by the sum of the induced maps. -/
@[simp]
theorem mapBimodule_add (M : DifferentialGradedModule.{u, v} A)
    (f g : N ⟶ N') :
    mapBimodule M (f + g) = mapBimodule M f + mapBimodule M g := by
  apply DifferentialGradedModule.hom_ext
  intro n z
  have h :
      (mapBimodule M (f + g)).hom n =
        (mapBimodule M f).hom n + (mapBimodule M g).hom n := by
    apply naturality_family_ext M N (n := n)
    rintro p q rfl m x
    change (mapBimodule M (f + g)).hom (p + q) (tmul M N m x) =
      ((mapBimodule M f).hom (p + q) + (mapBimodule M g).hom (p + q))
        (tmul M N m x)
    simp only [LinearMap.add_apply]
    rw [mapBimodule_tmul M (f + g) p q m x,
      mapBimodule_tmul M f p q m x, mapBimodule_tmul M g p q m x]
    exact (tmulRight M N' m).map_add (f.hom q x) (g.hom q x)
  exact congrArg (fun k ↦ k z) h

/-- Tensoring a scalar multiple of a bimodule morphism acts by the corresponding scalar
multiple. -/
@[simp]
theorem mapBimodule_smul (M : DifferentialGradedModule.{u, v} A)
    (r : R) (f : N ⟶ N') :
    mapBimodule M (r • f) = r • mapBimodule M f := by
  apply DifferentialGradedModule.hom_ext
  intro n z
  have h :
      (mapBimodule M (r • f)).hom n = r • (mapBimodule M f).hom n := by
    apply naturality_family_ext M N (n := n)
    rintro p q rfl m x
    change (mapBimodule M (r • f)).hom (p + q) (tmul M N m x) =
      (r • (mapBimodule M f).hom (p + q)) (tmul M N m x)
    simp only [LinearMap.smul_apply]
    rw [mapBimodule_tmul M (r • f) p q m x,
      mapBimodule_tmul M f p q m x]
    exact (tmulRight M N' m).map_smul r (f.hom q x)
  exact congrArg (fun k ↦ k z) h

/-- The tensor maps in the bimodule variable are natural in closed degree-zero morphisms of the
first tensor factor. -/
@[stacks 09LN "naturality of closed tensor maps in the bimodule"]
theorem sourceComp_naturality (f : N ⟶ N')
    {M M' : Comp R (DifferentialGradedModule.{u, v} A)} (g : M ⟶ M') :
    (dgFunctor.{u, v, w, x, y} N).mapComp.map g ≫
        DifferentialGradedModule.homToCompHom (mapBimodule M'.obj f) =
      DifferentialGradedModule.homToCompHom (mapBimodule M.obj f) ≫
        (dgFunctor.{u, v, w, x, y} N').mapComp.map g := sorry

/-- A bimodule morphism induces a natural transformation between the corresponding tensor
functors on closed degree-zero morphisms. -/
@[stacks 09LN "closed tensor transformation in the bimodule variable"]
def sourceComp (f : N ⟶ N') :
    (dgFunctor.{u, v, w, x, y} N).mapComp ⟶ (dgFunctor.{u, v, w, x, y} N').mapComp where
  app M := DifferentialGradedModule.homToCompHom (mapBimodule M.obj f)
  naturality := fun {M M'} g ↦
    sourceComp_naturality (N := N) (N' := N') f (M := M) (M' := M') g

/-- A component of the closed tensor transformation is represented by the explicit map on the
bimodule tensor factor. -/
@[simp, stacks 09LN "component of the closed tensor transformation"]
theorem sourceComp_app (f : N ⟶ N')
    (M : Comp R (DifferentialGradedModule.{u, v} A)) :
    (sourceComp f).app M =
      DifferentialGradedModule.homToCompHom (mapBimodule M.obj f) := rfl

/-- The component on an intrinsic homotopy-category object induced by a bimodule morphism.
Keeping this representative-level datum separate lets downstream natural transformations reuse
the same explicit homotopy class without unfolding the closed tensor functors. -/
@[stacks 09LT "component of the homotopy tensor transformation"]
def sourceKApp (f : N ⟶ N')
    (M : K R (DifferentialGradedModule.{u, v} A)) :
    (dgFunctor.{u, v, w, x, y} N).mapK.obj M ⟶ (dgFunctor.{u, v, w, x, y} N').mapK.obj M :=
  (DifferentialGradedModule.homToCompHom (mapBimodule M.obj f)).inK

/-- The explicit homotopy component agrees with the component obtained from the closed tensor
transformation. -/
@[simp]
theorem sourceKApp_eq_sourceComp (f : N ⟶ N')
    (M : K R (DifferentialGradedModule.{u, v} A)) :
    sourceKApp f M = ((sourceComp f).app
      (⟨M.obj⟩ : Comp R (DifferentialGradedModule.{u, v} A))).inK := rfl

/-- The tensor maps in the bimodule variable remain natural after passing to homotopy classes.
-/
@[stacks 09LT "naturality of homotopy tensor maps in the bimodule"]
theorem sourceK_naturality (f : N ⟶ N')
    {M M' : K R (DifferentialGradedModule.{u, v} A)} (g : M ⟶ M') :
    (dgFunctor.{u, v, w, x, y} N).mapK.map g ≫ sourceKApp f M' =
      sourceKApp f M ≫ (dgFunctor.{u, v, w, x, y} N').mapK.map g := by
  refine Quotient.inductionOn g ?_
  intro g
  exact congrArg (fun t ↦ t.toHomotopyClass)
    (sourceComp_naturality f (M := ⟨M.obj⟩) (M' := ⟨M'.obj⟩) g)

/-- A bimodule morphism induces a natural transformation between the corresponding tensor
functors on intrinsic DG homotopy categories. -/
@[stacks 09LT "homotopy tensor transformation in the bimodule variable"]
def sourceK (f : N ⟶ N') : (dgFunctor.{u, v, w, x, y} N).mapK ⟶ (dgFunctor.{u, v, w, x, y} N').mapK where
  app M := sourceKApp f M
  naturality := fun {M M'} g ↦
    sourceK_naturality (N := N) (N' := N') f (M := M) (M' := M') g

/-- The homotopy-category component of the tensor transformation is represented by the
concrete closed tensor map. -/
@[simp]
theorem sourceK_app (f : N ⟶ N')
    (M : K R (DifferentialGradedModule.{u, v} A)) :
    (sourceK f).app M = sourceKApp f M := rfl

/-- On a represented DG module, the homotopy tensor transformation is the homotopy class of
the explicit tensor map. -/
@[simp]
theorem sourceK_app_toK (f : N ⟶ N')
    (M : DifferentialGradedModule.{u, v} A) :
    (sourceK f).app ((DifferentialGradedModule.toK A).obj M) =
      (DifferentialGradedModule.toK B).map (mapBimodule M f) := rfl

/-- The identity bimodule morphism induces the identity closed tensor transformation. -/
@[simp]
theorem sourceComp_id (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    sourceComp (𝟙 N) = 𝟙 (dgFunctor.{u, v, w, x, y} N).mapComp := by
  apply NatTrans.ext
  funext M
  change (DifferentialGradedModule.toComp B).map (mapBimodule M.obj _ ) = _
  rw [mapBimodule_id]
  exact (DifferentialGradedModule.toComp B).map_id _

/-- Closed tensor transformations preserve composition of bimodule morphisms. -/
@[simp]
theorem sourceComp_comp (f : N ⟶ N') (g : N' ⟶ N'') :
    sourceComp (f ≫ g) = sourceComp f ≫ sourceComp g := by
  apply NatTrans.ext
  funext M
  change (DifferentialGradedModule.toComp B).map (mapBimodule M.obj _ ) = _
  rw [mapBimodule_comp]
  exact (DifferentialGradedModule.toComp B).map_comp _ _

/-- Closed tensor transformations are additive in the bimodule morphism. -/
@[simp]
theorem sourceComp_add (f g : N ⟶ N') :
    sourceComp (f + g) = sourceComp f + sourceComp g := by
  apply NatTrans.ext
  funext M
  change (DifferentialGradedModule.toComp B).map (mapBimodule M.obj _ ) = _
  rw [mapBimodule_add]
  exact (DifferentialGradedModule.toComp B).map_add

/-- Closed tensor transformations are `R`-linear in the bimodule morphism. -/
@[simp]
theorem sourceComp_smul (r : R) (f : N ⟶ N') :
    sourceComp (r • f) = r • sourceComp f := by
  apply NatTrans.ext
  funext M
  change (DifferentialGradedModule.toComp B).map (mapBimodule M.obj (r • f)) =
    r • (DifferentialGradedModule.toComp B).map (mapBimodule M.obj f)
  rw [mapBimodule_smul]
  change DifferentialGradedModule.homToCompHom (r • mapBimodule M.obj f) =
    r • DifferentialGradedModule.homToCompHom (mapBimodule M.obj f)
  apply DifferentialGradedCategory.CompHom.ext
  apply DifferentialGradedModule.gradedHom_ext
  intro n z
  let h : (obj M.obj N').X n = (obj M.obj N').X (n + 0) :=
    congrArg (obj M.obj N').X (add_zero n).symm
  change
    (ModuleCat.castLinearMap
      h
      ((r • mapBimodule M.obj f).hom n)) z =
      r • (ModuleCat.castLinearMap
        h
        ((mapBimodule M.obj f).hom n) z)
  rw [DifferentialGradedModule.smul_hom]
  have cast_smul_aux {U V W : ModuleCat R} (hVW : V = W)
      (s : R) (g : U →ₗ[R] V) :
      ModuleCat.castLinearMap hVW (s • g) = s • ModuleCat.castLinearMap hVW g := by
    cases hVW
    rfl
  have hcast :
      ModuleCat.castLinearMap
          h
          ((r • mapBimodule M.obj f).hom n) =
        r • ModuleCat.castLinearMap
          h
          ((mapBimodule M.obj f).hom n) := by
    exact cast_smul_aux h r ((mapBimodule M.obj f).hom n)
  exact congrArg (fun k ↦ k z) hcast


/-- The identity bimodule morphism induces the identity homotopy tensor transformation. -/
@[simp]
theorem sourceK_id (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    sourceK (𝟙 N) = 𝟙 (dgFunctor.{u, v, w, x, y} N).mapK := by
  apply NatTrans.ext
  funext M
  exact congrArg (fun t ↦ (t.app (⟨M.obj⟩ : Comp R
    (DifferentialGradedModule A))).inK) (sourceComp_id N)

/-- Homotopy tensor transformations preserve composition of bimodule morphisms. -/
@[simp]
theorem sourceK_comp (f : N ⟶ N') (g : N' ⟶ N'') :
    sourceK (f ≫ g) = sourceK f ≫ sourceK g := by
  apply NatTrans.ext
  funext M
  exact congrArg (fun t ↦ (t.app (⟨M.obj⟩ : Comp R
    (DifferentialGradedModule A))).inK) (sourceComp_comp f g)

/-- Homotopy tensor transformations are additive in the bimodule morphism. -/
@[simp]
theorem sourceK_add (f g : N ⟶ N') :
    sourceK (f + g) = sourceK f + sourceK g := by
  apply NatTrans.ext
  funext M
  exact congrArg (fun t ↦ (t.app (⟨M.obj⟩ : Comp R
    (DifferentialGradedModule A))).inK) (sourceComp_add f g)

/-- Homotopy tensor transformations are `R`-linear in the bimodule morphism. -/
@[simp]
theorem sourceK_smul (r : R) (f : N ⟶ N') :
    sourceK (r • f) = r • sourceK f := by
  apply NatTrans.ext
  funext M
  exact congrArg (fun t ↦ (t.app (⟨M.obj⟩ : Comp R
    (DifferentialGradedModule A))).inK) (sourceComp_smul r f)

namespace Closed

/-- Closed tensor functors, functorially parametrized by the differential graded bimodule. -/
@[stacks 09LN "closed DG tensor functor parametrized by the bimodule"]
def bimoduleFunctor :
    DifferentialGradedBimodule.{u, w, x, y} A B ⥤
      (Comp R (DifferentialGradedModule.{u, v} A) ⥤
        Comp R (DifferentialGradedModule.{u, max v w} B)) where
  obj N := (dgFunctor.{u, v, w, x, y} N).mapComp
  map f := sourceComp f
  map_id := sourceComp_id
  map_comp := sourceComp_comp

/-- Evaluating the closed bimodule-parameter tensor functor gives the fixed-bimodule functor. -/
@[simp]
theorem bimoduleFunctor_obj (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    (bimoduleFunctor (A := A) (B := B)).obj N = (dgFunctor.{u, v, w, x, y} N).mapComp := rfl

/-- The closed bimodule-parameter tensor functor maps a morphism by `sourceComp`. -/
@[simp]
theorem bimoduleFunctor_map {N N' : DifferentialGradedBimodule.{u, w, x, y} A B} (f : N ⟶ N') :
    (bimoduleFunctor (A := A) (B := B)).map f = sourceComp f := rfl

/-- The closed tensor parameter functor preserves addition of bimodule morphisms. -/
@[simp]
theorem bimoduleFunctor_map_add
    {N N' : DifferentialGradedBimodule.{u, w, x, y} A B} (f g : N ⟶ N') :
    (bimoduleFunctor (A := A) (B := B)).map (f + g) =
      (bimoduleFunctor (A := A) (B := B)).map f +
        (bimoduleFunctor (A := A) (B := B)).map g := sourceComp_add f g

/-- The closed tensor parameter functor is additive. -/
@[stacks 09LN "additive closed DG tensor parameter functor"]
instance bimoduleFunctorAdditive :
    (bimoduleFunctor (A := A) (B := B)).Additive := ⟨fun {X Y} {f g} ↦ sourceComp_add f g⟩

/-- The closed tensor parameter functor preserves scalar multiplication of bimodule
morphisms. -/
@[simp]
theorem bimoduleFunctor_map_smul
    {N N' : DifferentialGradedBimodule.{u, w, x, y} A B} (r : R) (f : N ⟶ N') :
    (bimoduleFunctor (A := A) (B := B)).map (r • f) =
      r • (bimoduleFunctor (A := A) (B := B)).map f := sourceComp_smul r f

/-- The closed tensor parameter functor is `R`-linear. -/
@[stacks 09LN "linear closed DG tensor parameter functor"]
instance bimoduleFunctorLinear :
    Functor.Linear R (bimoduleFunctor (A := A) (B := B)) := ⟨fun f r ↦ sourceComp_smul r f⟩

end Closed

namespace Homotopy

/-- Homotopy tensor functors, functorially parametrized by the differential graded bimodule. -/
@[stacks 09LT "homotopy DG tensor functor parametrized by the bimodule"]
def bimoduleFunctor :
    DifferentialGradedBimodule.{u, w, x, y} A B ⥤
      (K R (DifferentialGradedModule.{u, v} A) ⥤
        K R (DifferentialGradedModule.{u, max v w} B)) where
  obj N := (dgFunctor.{u, v, w, x, y} N).mapK
  map f := sourceK f
  map_id := sourceK_id
  map_comp := sourceK_comp

/-- Evaluating the homotopy bimodule-parameter tensor functor gives the fixed-bimodule functor. -/
@[simp]
theorem bimoduleFunctor_obj (N : DifferentialGradedBimodule.{u, w, x, y} A B) :
    (bimoduleFunctor (A := A) (B := B)).obj N = (dgFunctor.{u, v, w, x, y} N).mapK := rfl

/-- The homotopy bimodule-parameter tensor functor maps a morphism by `sourceK`. -/
@[simp]
theorem bimoduleFunctor_map {N N' : DifferentialGradedBimodule.{u, w, x, y} A B} (f : N ⟶ N') :
    (bimoduleFunctor (A := A) (B := B)).map f = sourceK f := rfl

/-- The homotopy tensor parameter functor preserves addition of bimodule morphisms. -/
@[simp]
theorem bimoduleFunctor_map_add
    {N N' : DifferentialGradedBimodule.{u, w, x, y} A B} (f g : N ⟶ N') :
    (bimoduleFunctor (A := A) (B := B)).map (f + g) =
      (bimoduleFunctor (A := A) (B := B)).map f +
        (bimoduleFunctor (A := A) (B := B)).map g := sourceK_add f g

/-- The homotopy tensor parameter functor is additive. -/
@[stacks 09LT "additive homotopy DG tensor parameter functor"]
instance bimoduleFunctorAdditive :
    (bimoduleFunctor (A := A) (B := B)).Additive := ⟨fun {X Y} {f g} ↦ sourceK_add f g⟩

/-- The homotopy tensor parameter functor preserves scalar multiplication of bimodule
morphisms. -/
@[simp]
theorem bimoduleFunctor_map_smul
    {N N' : DifferentialGradedBimodule.{u, w, x, y} A B} (r : R) (f : N ⟶ N') :
    (bimoduleFunctor (A := A) (B := B)).map (r • f) =
      r • (bimoduleFunctor (A := A) (B := B)).map f := sourceK_smul r f

/-- The homotopy tensor parameter functor is `R`-linear. -/
@[stacks 09LT "linear homotopy DG tensor parameter functor"]
instance bimoduleFunctorLinear :
    Functor.Linear R (bimoduleFunctor (A := A) (B := B)) := ⟨fun f r ↦ sourceK_smul r f⟩

end Homotopy

/-- The closed tensor transformations induced by the two maps of a bimodule isomorphism are
inverse. -/
theorem sourceCompIso_hom_inv_id (e : N ≅ N') :
    sourceComp e.hom ≫ sourceComp e.inv = 𝟙 (dgFunctor.{u, v, w, x, y} N).mapComp := by
  rw [← sourceComp_comp, e.hom_inv_id, sourceComp_id]

/-- The inverse and forward closed tensor transformations induced by a bimodule isomorphism are
inverse. -/
theorem sourceCompIso_inv_hom_id (e : N ≅ N') :
    sourceComp e.inv ≫ sourceComp e.hom = 𝟙 (dgFunctor.{u, v, w, x, y} N').mapComp := by
  rw [← sourceComp_comp, e.inv_hom_id, sourceComp_id]

/-- A bimodule isomorphism induces a natural isomorphism between tensor functors on closed
degree-zero morphisms. -/
@[stacks 09LN "closed tensor isomorphism in the bimodule variable"]
def sourceCompIso (e : N ≅ N') : (dgFunctor.{u, v, w, x, y} N).mapComp ≅ (dgFunctor.{u, v, w, x, y} N').mapComp where
  hom := sourceComp e.hom
  inv := sourceComp e.inv
  hom_inv_id := sourceCompIso_hom_inv_id e
  inv_hom_id := sourceCompIso_inv_hom_id e

/-- The homotopy tensor transformations induced by the two maps of a bimodule isomorphism are
inverse. -/
theorem sourceKIso_hom_inv_id (e : N ≅ N') :
    sourceK e.hom ≫ sourceK e.inv = 𝟙 (dgFunctor.{u, v, w, x, y} N).mapK := by
  rw [← sourceK_comp, e.hom_inv_id, sourceK_id]

/-- The inverse and forward homotopy tensor transformations induced by a bimodule isomorphism
are inverse. -/
theorem sourceKIso_inv_hom_id (e : N ≅ N') :
    sourceK e.inv ≫ sourceK e.hom = 𝟙 (dgFunctor.{u, v, w, x, y} N').mapK := by
  rw [← sourceK_comp, e.inv_hom_id, sourceK_id]

/-- A bimodule isomorphism induces a natural isomorphism between tensor functors on intrinsic
DG homotopy categories. -/
@[stacks 09LT "homotopy tensor isomorphism in the bimodule variable"]
def sourceKIso (e : N ≅ N') : (dgFunctor.{u, v, w, x, y} N).mapK ≅ (dgFunctor.{u, v, w, x, y} N').mapK where
  hom := sourceK e.hom
  inv := sourceK e.inv
  hom_inv_id := sourceKIso_hom_inv_id e
  inv_hom_id := sourceKIso_inv_hom_id e

section PropertyP

variable {S S' : DifferentialGradedBimodule.{u, w, x, y} A B}

/-- Tensoring a property-P right DG `A`-module with a bimodule quasi-isomorphism produces a
quasi-isomorphism of right DG `B`-modules. -/
@[stacks 09LT "property-P tensoring preserves bimodule quasi-isomorphisms"]
theorem mapBimodule_quasiIso_of_hasPropertyP (f : S ⟶ S')
    (hf : DifferentialGradedBimodule.quasiIso A B f)
    {M : DifferentialGradedModule.{u, x} A}
    (hM : DifferentialGradedModule.HasPropertyP A M) :
    DifferentialGradedModule.quasiIso B
      ((DifferentialGradedModule.toK B).map (mapBimodule M f)) := sorry

/-- On a property-P representative, the homotopy tensor transformation induced by a bimodule
quasi-isomorphism belongs to the target quasi-isomorphism class. -/
@[stacks 09LT "property-P homotopy tensor comparison is a quasi-isomorphism"]
theorem sourceK_app_quasiIso_of_hasPropertyP (f : S ⟶ S')
    (hf : DifferentialGradedBimodule.quasiIso A B f)
    {M : DifferentialGradedModule.{u, x} A}
    (hM : DifferentialGradedModule.HasPropertyP A M) :
    DifferentialGradedModule.quasiIso B
      ((sourceK f).app ((DifferentialGradedModule.toK A).obj M)) := by
  rw [sourceK_app_toK]
  exact mapBimodule_quasiIso_of_hasPropertyP f hf hM

end PropertyP

#synth (Closed.bimoduleFunctor (A := A) (B := B)).Additive
#synth Functor.Linear R (Closed.bimoduleFunctor (A := A) (B := B))
#synth (Homotopy.bimoduleFunctor (A := A) (B := B)).Additive
#synth Functor.Linear R (Homotopy.bimoduleFunctor (A := A) (B := B))

end DifferentialGradedBimodule.Tensor
