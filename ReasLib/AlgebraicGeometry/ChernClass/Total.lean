module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import ReasLib.AlgebraicGeometry.ChernClass.ProjectiveBundle
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.RankLocus
public import ReasLib.AlgebraicGeometry.ChernClass.Theory
public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w x

namespace AlgebraicGeometry.ChernClass

/-- The vector bundle represented by a Picard class. -/
noncomputable def picardVectorBundle (X : Scheme.{u}) (L : X.PicardGroup) :
    ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) :=
  ⟨Scheme.PicardGroup.repr L,
    @Scheme.Modules.isFiniteLocallyFree_of_isFiniteLocallyFreeOfRank
      X 1 (Scheme.PicardGroup.repr L)
      (@Scheme.Modules.isFiniteLocallyFreeOfRankOne_of_invertible
        X inferInstance (Scheme.PicardGroup.repr L) inferInstance)⟩

/-- The underlying module of the vector bundle represented by a Picard class is its canonical
representative. -/
theorem picardVectorBundle_obj (X : Scheme.{u}) (L : X.PicardGroup) :
    (picardVectorBundle X L).obj = Scheme.PicardGroup.repr L := rfl

/-- The class in `K₀(Vect(X))` of the invertible module represented by a Picard class. -/
noncomputable def picardK0Class (X : Scheme.{u}) (L : X.PicardGroup) :
    Scheme.VectorBundleK0 X :=
  ObjectProperty.GrothendieckGroup.of
    (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)
    (picardVectorBundle X L)

/-- The `K₀` class of a Picard class is represented by its canonical invertible module. -/
theorem picardK0Class_eq (X : Scheme.{u}) (L : X.PicardGroup) :
    picardK0Class X L =
      ObjectProperty.GrothendieckGroup.of
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)
        (picardVectorBundle X L) := rfl

/-- A total Chern class with values in the product of the homogeneous pieces of a graded
cohomology ring. The coefficient condition realizes that product inside power series. -/
structure TotalChernClass
    {C : Type u} [Category.{v} C] (toScheme : C ⥤ Scheme.{w})
    (A : Cᵒᵖ ⥤ RingCat.{x})
    (Agrade : ∀ X, ℕ → Submodule ℤ (A.obj (Opposite.op X)))
    (firstChernClass : ∀ X, (toScheme.obj X).PicardGroup →+ Agrade X 1) where
  /-- The total Chern class on the vector-bundle Grothendieck group. -/
  app : ∀ X, Scheme.VectorBundleK0 (toScheme.obj X) →
    PowerSeries (A.obj (Opposite.op X))
  /-- Total Chern classes turn addition in `K₀` into multiplication. -/
  map_add : ∀ X (alpha beta : Scheme.VectorBundleK0 (toScheme.obj X)),
    app X (alpha + beta) = app X alpha * app X beta
  /-- The zero `K₀`-class has total Chern class one. -/
  map_zero : ∀ X, app X 0 = 1
  /-- The coefficient of degree `i` belongs to the degree-`i` part of cohomology. -/
  coeff_mem : ∀ X (alpha : Scheme.VectorBundleK0 (toScheme.obj X)) (i : ℕ),
    PowerSeries.coeff i (app X alpha) ∈ Agrade X i
  /-- Total Chern classes commute with pullback. -/
  naturality : ∀ {X' X : C} (f : X' ⟶ X)
      (alpha : Scheme.VectorBundleK0 (toScheme.obj X)),
    PowerSeries.map (A.map f.op).hom (app X alpha) =
      app X' (Scheme.VectorBundleK0.pullback (toScheme.map f) alpha)
  /-- On a Picard class `L`, the total class is `1 + c₁(L)`. -/
  lineBundle : ∀ (X : C) (L : (toScheme.obj X).PicardGroup),
    app X (picardK0Class (toScheme.obj X) L) =
      1 + PowerSeries.monomial 1
        (firstChernClass X L : A.obj (Opposite.op X))

namespace TotalChernClass

variable {C : Type u} [Category.{v} C] {toScheme : C ⥤ Scheme.{w}}
  {A : Cᵒᵖ ⥤ RingCat.{x}}
  {Agrade : ∀ X, ℕ → Submodule ℤ (A.obj (Opposite.op X))}
  {firstChernClass : ∀ X, (toScheme.obj X).PicardGroup →+ Agrade X 1}

/-- The value on the negative virtual bundle is an explicit right inverse. -/
theorem app_mul_app_neg (c : TotalChernClass toScheme A Agrade firstChernClass)
    (X : C) (alpha : Scheme.VectorBundleK0 (toScheme.obj X)) :
    c.app X alpha * c.app X (-alpha) = 1 := by
  rw [← c.map_add, add_neg_cancel, c.map_zero]

/-- The same formula supplies the left inverse, also for noncommutative targets. -/
theorem app_neg_mul_app (c : TotalChernClass toScheme A Agrade firstChernClass)
    (X : C) (alpha : Scheme.VectorBundleK0 (toScheme.obj X)) :
    c.app X (-alpha) * c.app X alpha = 1 := by
  rw [← c.map_add, neg_add_cancel, c.map_zero]

/-- The unit-valued total Chern class with inverse given by `c(-alpha)`.
Both maps are supplied explicitly, so formal inversion requires no choice of
a unit witness or extraction from an existence theorem. -/
def appUnit (c : TotalChernClass toScheme A Agrade firstChernClass)
    (X : C) (alpha : Scheme.VectorBundleK0 (toScheme.obj X)) :
    (PowerSeries (A.obj (Opposite.op X)))ˣ where
  val := c.app X alpha
  inv := c.app X (-alpha)
  val_inv := c.app_mul_app_neg X alpha
  inv_val := c.app_neg_mul_app X alpha

@[simp] theorem coe_appUnit (c : TotalChernClass toScheme A Agrade firstChernClass)
    (X : C) (alpha : Scheme.VectorBundleK0 (toScheme.obj X)) :
    (↑(c.appUnit X alpha) : PowerSeries (A.obj (Opposite.op X))) = c.app X alpha := rfl

@[simp] theorem coe_appUnit_inv (c : TotalChernClass toScheme A Agrade firstChernClass)
    (X : C) (alpha : Scheme.VectorBundleK0 (toScheme.obj X)) :
    (↑((c.appUnit X alpha)⁻¹) : PowerSeries (A.obj (Opposite.op X))) =
      c.app X (-alpha) := rfl

@[simp] theorem appUnit_zero (c : TotalChernClass toScheme A Agrade firstChernClass)
    (X : C) : c.appUnit X 0 = 1 := by
  apply Units.ext
  exact c.map_zero X

theorem appUnit_add (c : TotalChernClass toScheme A Agrade firstChernClass)
    (X : C) (alpha beta : Scheme.VectorBundleK0 (toScheme.obj X)) :
    c.appUnit X (alpha + beta) = c.appUnit X alpha * c.appUnit X beta := by
  apply Units.ext
  exact c.map_add X alpha beta

@[simp] theorem appUnit_neg (c : TotalChernClass toScheme A Agrade firstChernClass)
    (X : C) (alpha : Scheme.VectorBundleK0 (toScheme.obj X)) :
    c.appUnit X (-alpha) = (c.appUnit X alpha)⁻¹ := by
  apply Units.ext
  rfl

/-- Total Chern classes as a homomorphism to units, retaining the explicit
inverse on negative virtual bundles. -/
def appUnitHom (c : TotalChernClass toScheme A Agrade firstChernClass) (X : C) :
    Multiplicative (Scheme.VectorBundleK0 (toScheme.obj X)) →*
      (PowerSeries (A.obj (Opposite.op X)))ˣ where
  toFun alpha := c.appUnit X alpha.toAdd
  map_one' := c.appUnit_zero X
  map_mul' alpha beta := c.appUnit_add X alpha.toAdd beta.toAdd

/-- The explicit unit-valued construction commutes with pullback. -/
theorem appUnit_naturality (c : TotalChernClass toScheme A Agrade firstChernClass)
    {X' X : C} (f : X' ⟶ X) (alpha : Scheme.VectorBundleK0 (toScheme.obj X)) :
    Units.map (PowerSeries.map (A.map f.op).hom).toMonoidHom (c.appUnit X alpha) =
      c.appUnit X' (Scheme.VectorBundleK0.pullback (toScheme.map f) alpha) := by
  apply Units.ext
  exact c.naturality f alpha

end TotalChernClass

namespace CohomologyTheory

variable {C : Type u} [Category.{v} C] {toScheme : C ⥤ Scheme.{w}}
  [toScheme.Faithful] {A : Cᵒᵖ ⥤ RingCat.{x}}
  {Agrade : ∀ X, ℕ → Submodule ℤ (A.obj (Opposite.op X))}
  [∀ X, GradedAlgebra (Agrade X)] {D : Domain toScheme}
  (S : CohomologyTheory toScheme D A Agrade)

/-- Glue the actual projective-bundle coefficients across rank loci using the inverse
of the canonical restriction morphism (the unique-inverse debt of D1). -/
def chernBundleCoeff (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
    (i : ℕ) : A.obj (Opposite.op X) :=
  letI := S.chernRankRestriction_isIso X E
  (inv (S.chernRankRestriction X E)) (fun r ↦
    S.chernBranchCoeff (S.chernRankObject X E r)
      (Scheme.VectorBundleK0.pullbackObj (toScheme.map (S.chernRankInclusion X E r)) E)
      r (S.chernRankBundle_rank X E r) i)

/-- Clopen gluing preserves the degree-zero coefficient, including empty branches. -/
@[simp] theorem chernBundleCoeff_zero (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules)) :
    S.chernBundleCoeff X E 0 = 1 := by
  letI := S.chernRankRestriction_isIso X E
  unfold chernBundleCoeff
  simp only [chernBranchCoeff_zero]
  exact map_one _

/-- The glued coefficient restricts to the constructed coefficient on every rank branch. -/
theorem chernBundleCoeff_restrict (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
    (r i : ℕ) :
    A.map (S.chernRankInclusion X E r).op (S.chernBundleCoeff X E i) =
      S.chernBranchCoeff (S.chernRankObject X E r)
        (Scheme.VectorBundleK0.pullbackObj (toScheme.map (S.chernRankInclusion X E r)) E)
        r (S.chernRankBundle_rank X E r) i := by
  letI := S.chernRankRestriction_isIso X E
  exact congrFun (ConcreteCategory.congr_hom (IsIso.inv_hom_id
    (S.chernRankRestriction X E)) (fun r ↦
      S.chernBranchCoeff (S.chernRankObject X E r)
        (Scheme.VectorBundleK0.pullbackObj (toScheme.map (S.chernRankInclusion X E r)) E)
        r (S.chernRankBundle_rank X E r) i)) r

/-- Centrality follows from the projective-bundle relation and clopen descent. -/
theorem chernBundleCoeff_mem_center (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
    (i : ℕ) : S.chernBundleCoeff X E i ∈ Subring.center (A.obj (Opposite.op X)) := by
  letI := S.chernRankRestriction_isIso X E
  apply Subring.mem_center_iff.mpr
  intro a
  apply (ConcreteCategory.bijective_of_isIso (S.chernRankRestriction X E)).injective
  ext r
  change A.map (S.chernRankInclusion X E r).op (a * S.chernBundleCoeff X E i) =
    A.map (S.chernRankInclusion X E r).op (S.chernBundleCoeff X E i * a)
  simp only [map_mul, S.chernBundleCoeff_restrict]
  exact Subring.mem_center_iff.mp
    (S.chernBranchCoeff_mem_center (S.chernRankObject X E r)
      (Scheme.VectorBundleK0.pullbackObj (toScheme.map (S.chernRankInclusion X E r)) E)
      r (S.chernRankBundle_rank X E r) i) _

/-- Work in the center to descend from a free abelian group even when `A(X)`
is noncommutative. The coefficients remain the actual glued coefficients. -/
def chernBundleSeries (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules)) :
    PowerSeries (Subring.center (A.obj (Opposite.op X))) :=
  PowerSeries.mk fun i ↦ ⟨S.chernBundleCoeff X E i, S.chernBundleCoeff_mem_center X E i⟩

/-- Normalization of the assembled series, including rank zero. -/
theorem chernBundleSeries_constantCoeff (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules)) :
    PowerSeries.constantCoeff (S.chernBundleSeries X E) = 1 := by
  apply Subtype.ext
  exact S.chernBundleCoeff_zero X E

/-- An explicit formal inverse: `invOfUnit` recursively computes its coefficients
from the specified constant unit `1`, without selecting an inverse witness. -/
def chernBundleUnit (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules)) :
    (PowerSeries (Subring.center (A.obj (Opposite.op X))))ˣ where
  val := S.chernBundleSeries X E
  inv := PowerSeries.invOfUnit (S.chernBundleSeries X E) 1
  val_inv := PowerSeries.mul_invOfUnit _ _ (S.chernBundleSeries_constantCoeff X E)
  inv_val := PowerSeries.invOfUnit_mul _ _ (S.chernBundleSeries_constantCoeff X E)

/-- The assembled invariant kills exactly the Grothendieck short-exact relations.
This is the Whitney formula obligation; no new field is added to the theory. -/
theorem chernBundleUnit_relations (X : C) :
    ObjectProperty.GrothendieckGroup.relations
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules) ≤
      (FreeAbelianGroup.lift fun E ↦ Additive.ofMul (S.chernBundleUnit X E)).ker := sorry

/-- Descent through the actual Grothendieck presentation. -/
def canonicalChernHom (X : C) :
    Scheme.VectorBundleK0 (toScheme.obj X) →+
      Additive (PowerSeries (Subring.center (A.obj (Opposite.op X))))ˣ :=
  ObjectProperty.GrothendieckGroup.lift
    (fun E ↦ Additive.ofMul (S.chernBundleUnit X E)) (S.chernBundleUnit_relations X)

/-- The canonical total-Chern application, constructed from rank loci and the
projective-bundle relation, then descended to virtual bundles. -/
def canonicalChernApp (X : C) (alpha : Scheme.VectorBundleK0 (toScheme.obj X)) :
    PowerSeries (A.obj (Opposite.op X)) :=
  PowerSeries.map (Subring.center (A.obj (Opposite.op X))).subtype
    (↑((S.canonicalChernHom X alpha).toMul) :
      PowerSeries (Subring.center (A.obj (Opposite.op X))))

/-- Computation on vector-bundle generators. -/
theorem canonicalChernApp_of (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules)) :
    S.canonicalChernApp X (ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules) E) =
    PowerSeries.map (Subring.center (A.obj (Opposite.op X))).subtype
      (S.chernBundleSeries X E) := by
  simp [canonicalChernApp, canonicalChernHom, ObjectProperty.GrothendieckGroup.lift,
    ObjectProperty.GrothendieckGroup.of, chernBundleUnit]

/-- Coefficients of the total Chern class of a bundle are the glued coefficients. -/
theorem canonicalChernApp_of_coeff (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules))
    (i : ℕ) :
    PowerSeries.coeff i (S.canonicalChernApp X (ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules) E)) =
      S.chernBundleCoeff X E i := by
  rw [S.canonicalChernApp_of]
  simp [chernBundleSeries]

/-- A negative generator is computed by the explicit recursive formal inverse. -/
theorem canonicalChernApp_neg_of (X : C)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules)) :
    S.canonicalChernApp X (-ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty (toScheme.obj X).Modules) E) =
    PowerSeries.map (Subring.center (A.obj (Opposite.op X))).subtype
      (PowerSeries.invOfUnit (S.chernBundleSeries X E) 1) := by
  simp [canonicalChernApp, canonicalChernHom, ObjectProperty.GrothendieckGroup.lift,
    ObjectProperty.GrothendieckGroup.of, chernBundleUnit]

/-- Addition of virtual bundles becomes multiplication. -/
theorem canonicalChernApp_add (X : C)
    (a b : Scheme.VectorBundleK0 (toScheme.obj X)) :
    S.canonicalChernApp X (a + b) = S.canonicalChernApp X a * S.canonicalChernApp X b := by
  simp [canonicalChernApp, map_add]

@[simp] theorem canonicalChernApp_zero (X : C) : S.canonicalChernApp X 0 = 1 := by
  simp [canonicalChernApp]

/-- Grading of the descended series, including inverse series. -/
theorem canonicalChernApp_coeff_mem (X : C)
    (a : Scheme.VectorBundleK0 (toScheme.obj X)) (i : ℕ) :
    PowerSeries.coeff i (S.canonicalChernApp X a) ∈ Agrade X i := sorry

/-- Naturality of the constructed application. -/
theorem canonicalChernApp_naturality {X' X : C} (f : X' ⟶ X)
    (a : Scheme.VectorBundleK0 (toScheme.obj X)) :
    PowerSeries.map (A.map f.op).hom (S.canonicalChernApp X a) =
      S.canonicalChernApp X' (Scheme.VectorBundleK0.pullback (toScheme.map f) a) := sorry

/-- Normalization on the canonical representative of a Picard class. -/
theorem canonicalChernApp_lineBundle (X : C) (L : (toScheme.obj X).PicardGroup) :
    S.canonicalChernApp X (picardK0Class (toScheme.obj X) L) =
      1 + PowerSeries.monomial 1 (S.firstChernClass X L : A.obj (Opposite.op X)) := sorry

/-- The canonical total Chern class. Its application is constructed above, independently
of the existence-and-uniqueness theorem. All remaining obligations are named propositions. -/
def canonicalTotalChernClass : TotalChernClass toScheme A Agrade S.firstChernClass where
  app := S.canonicalChernApp
  map_add := S.canonicalChernApp_add
  map_zero := S.canonicalChernApp_zero
  coeff_mem := S.canonicalChernApp_coeff_mem
  naturality := S.canonicalChernApp_naturality
  lineBundle := S.canonicalChernApp_lineBundle

/-- Uniqueness is a property of the explicit construction, never its data source. -/
theorem canonicalTotalChernClass_unique
    (c : TotalChernClass toScheme A Agrade S.firstChernClass) :
    c = S.canonicalTotalChernClass := sorry

end CohomologyTheory

/-- A graded cohomology theory satisfying the Chern-class axioms has a unique total Chern class
on the Grothendieck groups of finite locally free modules. The faithful functor to schemes
expresses the category-of-schemes convention of Stacks 0FI4: geometric commutative diagrams
also commute in the source category, so the cohomology functor respects them. -/
theorem existsUniqueTotalChernClass
    {C : Type u} [Category.{v} C] (toScheme : C ⥤ Scheme.{w})
    [toScheme.Faithful]
    (A : Cᵒᵖ ⥤ RingCat.{x})
    (Agrade : ∀ X, ℕ → Submodule ℤ (A.obj (Opposite.op X)))
    [∀ X, GradedAlgebra (Agrade X)] {D : Domain toScheme} (S : CohomologyTheory toScheme D A Agrade) :
    ∃ c : TotalChernClass toScheme A Agrade S.firstChernClass,
      ∀ c', c' = c :=
  ⟨S.canonicalTotalChernClass, S.canonicalTotalChernClass_unique⟩

end AlgebraicGeometry.ChernClass
