module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Small
public import ReasLib.CategoryTheory.Fibered.Groupoids.KernelPair.Operations
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Basic.Construction

/-!
# Recovering an arrow from the kernel pair of a quotient atlas

The prestack of a groupoid in algebraic spaces has sheaves of morphisms. Its
stackification is therefore fully faithful. We lift the inverse of the kernel-pair
comparison through that actual functor and extract its underlying `R`-point.
The first kernel-pair projection is the target and the second is the source.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open FiberedCategoryOver.Groupoids Opposite BasedNatIso
open BasedCategory.PseudoPullback
open CategoryTheory.Functor.StackificationConstruction
open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace.SmallQuotient

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)

section ArrowDescent

set_option backward.isDefEq.respectTransparency false

local instance (T : Over S) : Groupoid (G.U.left.functorOfPoints.obj (op T)) :=
  G.functorPointGroupoid T

/-- Endpoint transport changes no underlying arrow section. -/
theorem comp_eqToHom_arrow {T : Over S}
    {x y z : G.functorPoints T}
    (h : y = z) (f : x ⟶ y) :
    (f ≫ eqToHom h).arrow = f.arrow := by
  subst z
  simpa only [eqToHom_refl] using congrArg FunctorPointHom.arrow (Category.comp_id f)

/-- Endpoint transport changes no underlying arrow section. -/
theorem eqToHom_comp_arrow {T : Over S}
    {x y z : G.functorPoints T}
    (h : x = y) (f : y ⟶ z) :
    (eqToHom h ≫ f).arrow = f.arrow := by
  subst y
  simpa only [eqToHom_refl] using congrArg FunctorPointHom.arrow (Category.id_comp f)

#check @comp_eqToHom_arrow
#check @eqToHom_comp_arrow
/-- Native restrictions of parallel arrows over the same base agree if their composites agree. -/
theorem nativeRestriction_eq {a b : (preQuotient G).total} (f g : a ⟶ b)
    (hb : f.base = g.base) {T : Over S} (k : T ⟶ a.base)
    (h : cartesianLift a.fiber k ≫ f = cartesianLift a.fiber k ≫ g) :
    G.R.left.functorOfPoints.map k.op f.fiber.arrow =
      G.R.left.functorOfPoints.map k.op g.fiber.arrow := by
  rcases f with ⟨f, φ⟩
  rcases g with ⟨g, ψ⟩
  change f = g at hb
  subst g
  have hh := CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.congr h
  simp only [categoryStruct_comp_fiber, cartesianLift, Category.id_comp,
    Functor.toPseudofunctor'_mapComp, eqToIso.inv, Cat.eqToHom_app,
    eqToHom_refl, Category.comp_id] at hh
  have ha := congrArg FunctorPointHom.arrow hh
  simp only [comp_eqToHom_arrow G] at ha
  exact ha

/-- Local equality of the original R sections is equality. -/
theorem stackificationLocallyEqual_eq
    (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total} (f g : a ⟶ b)
    (h : LocallyEqual (Scheme.fppfTopology.over S) (preQuotient G).p χ f g) :
    f = g := by
  have hb : f.base = g.base := h.1
  rcases f with ⟨f, φ⟩
  rcases g with ⟨g, ψ⟩
  change f = g at hb
  subst g
  suffices φ = ψ by cases this; rfl
  apply FunctorPointHom.ext
  apply ((isSheaf_iff_isSheaf_of_type _ _).mp G.R.left.isSheaf _ h.2).isSeparatedFor.ext
  intro T k hk
  let lift := χ.reindexLift k (⟨a, rfl⟩ : (preQuotient G).p.Fiber a.base)
  letI := lift.isStronglyCartesian
  letI : (preQuotient G).p.IsHomLift k (cartesianLift a.fiber k) :=
    Functor.IsHomLift.map (p := (preQuotient G).p) (cartesianLift a.fiber k)
  let factor := Functor.IsStronglyCartesian.map (preQuotient G).p k lift.hom
    (g := 𝟙 T) (Category.id_comp k).symm (cartesianLift a.fiber k)
  have fac : factor ≫ lift.hom = cartesianLift a.fiber k :=
    Functor.IsStronglyCartesian.fac (preQuotient G).p k lift.hom _ _
  have localEq : lift.hom ≫ { base := f, fiber := φ } =
      lift.hom ≫ { base := f, fiber := ψ } := hk
  apply nativeRestriction_eq G ({base := f, fiber := φ} : a ⟶ b)
    ({base := f, fiber := ψ} : a ⟶ b) rfl k
  calc
    _ = (factor ≫ lift.hom) ≫ { base := f, fiber := φ } := by rw [fac]
    _ = (factor ≫ lift.hom) ≫ { base := f, fiber := ψ } := by rw [Category.assoc, localEq, ← Category.assoc]
    _ = _ := by rw [fac]

/-- Compare the native ordinary restriction with a selected Cartesian restriction. -/
def restrictionComparison (χ : (preQuotient G).p.Cleavage)
    (a : (preQuotient G).total) {T : Over S} (k : T ⟶ a.base) :
    domainCartesianLift a.fiber k ⟶
      sourceRestriction (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ k := by
  let lift := χ.reindexLift k (⟨a, rfl⟩ : (preQuotient G).p.Fiber a.base)
  letI := lift.isStronglyCartesian
  letI : (preQuotient G).p.IsHomLift k (cartesianLift a.fiber k) :=
    Functor.IsHomLift.map (p := (preQuotient G).p) (cartesianLift a.fiber k)
  exact Functor.IsStronglyCartesian.map (preQuotient G).p k lift.hom
    (g := 𝟙 T) (Category.id_comp k).symm (cartesianLift a.fiber k)

theorem restrictionComparison_fac (χ : (preQuotient G).p.Cleavage)
    (a : (preQuotient G).total) {T : Over S} (k : T ⟶ a.base) :
    restrictionComparison G χ a k ≫ χ.cartesianHom k ⟨a, rfl⟩ =
      cartesianLift a.fiber k := by
  exact @Functor.IsStronglyCartesian.fac _ _ _ _ (preQuotient G).p _ _ _ _ k
    (χ.reindexLift k ⟨a, rfl⟩).hom (χ.reindexLift k ⟨a, rfl⟩).isStronglyCartesian
    T (domainCartesianLift a.fiber k) (𝟙 T) k (Category.id_comp k).symm
    (cartesianLift a.fiber k) (isHomLift_cartesianLift a.fiber k)

theorem restrictionComparison_isHomLift (χ : (preQuotient G).p.Cleavage)
    (a : (preQuotient G).total) {T : Over S} (k : T ⟶ a.base) :
    (preQuotient G).p.IsHomLift (𝟙 T) (restrictionComparison G χ a k) := by
  exact @Functor.IsStronglyCartesian.map_isHomLift _ _ _ _ (preQuotient G).p _ _ _ _ k
    (χ.reindexLift k ⟨a, rfl⟩).hom (χ.reindexLift k ⟨a, rfl⟩).isStronglyCartesian
    T (domainCartesianLift a.fiber k) (𝟙 T) k (Category.id_comp k).symm
    (cartesianLift a.fiber k) (isHomLift_cartesianLift a.fiber k)

/-- The ordinary comparison between a two-step and a single restriction. -/
def nativeRefinement (a : (preQuotient G).total) {T W : Over S}
    (k : T ⟶ a.base) (l : W ⟶ T) :
    domainCartesianLift a.fiber (l ≫ k) ⟶ domainCartesianLift a.fiber k where
  base := l
  fiber := ((G.groupoidPresheaf ⋙ Grpd.forgetToCat).toPseudofunctor'.mapComp
    k.op.toLoc l.op.toLoc).hom.toNatTrans.app a.fiber

theorem nativeRefinement_fac (a : (preQuotient G).total) {T W : Over S}
    (k : T ⟶ a.base) (l : W ⟶ T) :
    nativeRefinement G a k l ≫ cartesianLift a.fiber k =
      cartesianLift a.fiber (l ≫ k) := by
  refine CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.ext
    (nativeRefinement G a k l ≫ cartesianLift a.fiber k)
    (cartesianLift a.fiber (l ≫ k)) rfl ?_
  simp [nativeRefinement, cartesianLift, categoryStruct_comp_fiber]

theorem nativeRefinement_arrow (a : (preQuotient G).total) {T W : Over S}
    (k : T ⟶ a.base) (l : W ⟶ T) {b : (preQuotient G).total}
    (f : domainCartesianLift a.fiber k ⟶ b) :
    (nativeRefinement G a k l ≫ f).fiber.arrow =
      G.R.left.functorOfPoints.map l.op f.fiber.arrow := by
  simp only [categoryStruct_comp_fiber, nativeRefinement,
    Functor.toPseudofunctor'_mapComp, eqToIso.hom, eqToIso.inv,
    Cat.eqToHom_app, comp_eqToHom_arrow G, eqToHom_comp_arrow G]
  rfl

theorem refinementArrow_fac (χ : (preQuotient G).p.Cleavage)
    (a : (preQuotient G).total) {T W : Over S} (k : T ⟶ a.base) (l : W ⟶ T) :
    refinementArrow (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ k l ≫
      χ.cartesianHom k ⟨a, rfl⟩ = χ.cartesianHom (l ≫ k) ⟨a, rfl⟩ := by
  exact @Functor.IsStronglyCartesian.fac _ _ _ _ (preQuotient G).p _ _ _ _ k
    (χ.reindexLift k ⟨a, rfl⟩).hom (χ.reindexLift k ⟨a, rfl⟩).isStronglyCartesian
    W (χ.reindexLift (l ≫ k) ⟨a, rfl⟩).source l (l ≫ k) rfl
    (χ.reindexLift (l ≫ k) ⟨a, rfl⟩).hom
    (χ.reindexLift (l ≫ k) ⟨a, rfl⟩).isStronglyCartesian.toIsHomLift

/-- Uniqueness of Cartesian factors aligns the two restriction procedures. -/
theorem restrictionComparison_refinement (χ : (preQuotient G).p.Cleavage)
    (a : (preQuotient G).total) {T W : Over S} (k : T ⟶ a.base) (l : W ⟶ T) :
    restrictionComparison G χ a (l ≫ k) ≫
        refinementArrow (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ k l =
      nativeRefinement G a k l ≫ restrictionComparison G χ a k := by
  letI := restrictionComparison_isHomLift G χ a (l ≫ k)
  letI := restrictionComparison_isHomLift G χ a k
  letI := refinementArrow_isHomLift (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ k l
  letI : (preQuotient G).p.IsHomLift l (nativeRefinement G a k l) :=
    Functor.IsHomLift.map (p := (preQuotient G).p) (nativeRefinement G a k l)
  letI : (preQuotient G).p.IsHomLift l (restrictionComparison G χ a (l ≫ k) ≫
      refinementArrow (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ k l) := inferInstance
  letI : (preQuotient G).p.IsHomLift l (nativeRefinement G a k l ≫
      restrictionComparison G χ a k) := inferInstance
  let lift := χ.reindexLift k (⟨a, rfl⟩ : (preQuotient G).p.Fiber a.base)
  letI := lift.isStronglyCartesian
  apply Functor.IsStronglyCartesian.ext (preQuotient G).p k lift.hom l
  change (_ ≫ _) ≫ χ.cartesianHom k ⟨a, rfl⟩ = (_ ≫ _) ≫ χ.cartesianHom k ⟨a, rfl⟩
  rw [Category.assoc, refinementArrow_fac, restrictionComparison_fac,
    Category.assoc, restrictionComparison_fac, nativeRefinement_fac]

/-- Eliminate the separated quotient using separatedness of the actual R sheaf. -/
def separatedPreimage (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total}
    (f : (Separated.ofOriginal (Scheme.fppfTopology.over S) (preQuotient G).p χ).obj a ⟶
      (Separated.ofOriginal (Scheme.fppfTopology.over S) (preQuotient G).p χ).obj b) : a ⟶ b :=
  Quotient.lift (fun f ↦ f) (fun f g h ↦ stackificationLocallyEqual_eq G χ f g h) f

theorem separatedPreimage_map (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total}
    (f : (Separated.ofOriginal (Scheme.fppfTopology.over S) (preQuotient G).p χ).obj a ⟶
      (Separated.ofOriginal (Scheme.fppfTopology.over S) (preQuotient G).p χ).obj b) :
    (Separated.ofOriginal (Scheme.fppfTopology.over S) (preQuotient G).p χ).map
      (separatedPreimage G χ f) = f := by
  exact Quotient.inductionOn f (fun _ ↦ rfl)

theorem separated_map_injective (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total} :
    Function.Injective ((Separated.ofOriginal (Scheme.fppfTopology.over S)
      (preQuotient G).p χ).map : (a ⟶ b) → _) := by
  intro f g h
  exact stackificationLocallyEqual_eq G χ f g (Quotient.exact h)

/-- A component is decoded only after comparison with ordinary restriction. -/
def stackificationLocalArrow (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total}
    (φ : LocalArrow (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ ⟨b⟩)
    (I : φ.cover.Arrow) : domainCartesianLift a.fiber I.f ⟶ b :=
  separatedPreimage G χ
    ((Separated.ofOriginal (Scheme.fppfTopology.over S) (preQuotient G).p χ).map
      (restrictionComparison G χ a I.f) ≫ φ.component I)

theorem stackificationLocalArrow_map (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total}
    (φ : LocalArrow (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ ⟨b⟩)
    (I : φ.cover.Arrow) :
    (Separated.ofOriginal (Scheme.fppfTopology.over S) (preQuotient G).p χ).map
      (stackificationLocalArrow G χ φ I) =
    (Separated.ofOriginal (Scheme.fppfTopology.over S) (preQuotient G).p χ).map
      (restrictionComparison G χ a I.f) ≫ φ.component I :=
  separatedPreimage_map G χ _

theorem stackificationLocalArrow_restrict (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total}
    (φ : LocalArrow (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ ⟨b⟩)
    (I : φ.cover.Arrow) {T : Over S} (k : T ⟶ I.Y) :
    nativeRefinement G a I.f k ≫ stackificationLocalArrow G χ φ I =
      stackificationLocalArrow G χ φ (I.precomp k) := by
  apply separated_map_injective G χ
  rw [Functor.map_comp, stackificationLocalArrow_map,
    stackificationLocalArrow_map, ← Category.assoc, ← Functor.map_comp,
    ← restrictionComparison_refinement, Functor.map_comp, Category.assoc,
    φ.compatibility]
  rfl

/-- The actual R-valued family on the representative's stored cover. -/
def stackificationArrowFamily (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total}
    (φ : LocalArrow (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ ⟨b⟩) :
    Presieve.FamilyOfElements G.R.left.functorOfPoints φ.cover.1.arrows :=
  fun T k hk ↦ (stackificationLocalArrow G χ φ ⟨T, k, hk⟩).fiber.arrow

/-- Compatibility follows from the input compatibility and uniqueness of Cartesian factors. -/
theorem stackificationArrowFamily_compatible (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total}
    (φ : LocalArrow (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ ⟨b⟩) :
    (stackificationArrowFamily G χ φ).Compatible := by
  rw [Presieve.compatible_iff_sieveCompatible]
  intro T W k l hk
  have h := stackificationLocalArrow_restrict G χ φ ⟨T, k, hk⟩ l
  have ha : (nativeRefinement G a k l ≫
      stackificationLocalArrow G χ φ ⟨T, k, hk⟩).fiber.arrow =
      (stackificationLocalArrow G χ φ ((⟨T, k, hk⟩ : φ.cover.Arrow).precomp l)).fiber.arrow := by
    exact congrArg (fun f : domainCartesianLift a.fiber (l ≫ k) ⟶ b ↦ f.fiber.arrow) h
  exact ha.symm.trans (nativeRefinement_arrow G a k l _)

/-- Decoding a separated arrow preserves its given base lift. -/
theorem separatedPreimage_isHomLift (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total} {T W : Over S} (k : T ⟶ W)
    (f : (Separated.ofOriginal (Scheme.fppfTopology.over S) (preQuotient G).p χ).obj a ⟶
      (Separated.ofOriginal (Scheme.fppfTopology.over S) (preQuotient G).p χ).obj b)
    (hf : (Separated.projection (Scheme.fppfTopology.over S) (preQuotient G).p χ).IsHomLift k f) :
    (preQuotient G).p.IsHomLift k (separatedPreimage G χ f) := by
  let q := Separated.projection (Scheme.fppfTopology.over S) (preQuotient G).p χ
  have h := congrArg q.map (separatedPreimage_map G χ f)
  change (preQuotient G).p.map (separatedPreimage G χ f) = q.map f at h
  letI := hf
  exact IsHomLift.of_fac' (preQuotient G).p k _
    (IsHomLift.domain_eq q k f) (IsHomLift.codomain_eq q k f)
    (h.trans (IsHomLift.fac' q k f))

/-- Normalized components have the representative's specified base. -/
theorem stackificationLocalArrow_base (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total}
    (φ : LocalArrow (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ ⟨b⟩)
    (I : φ.cover.Arrow) :
    (stackificationLocalArrow G χ φ I).base = I.f ≫ φ.base := by
  let e := Separated.ofOriginal (Scheme.fppfTopology.over S) (preQuotient G).p χ
  let q := Separated.projection (Scheme.fppfTopology.over S) (preQuotient G).p χ
  let r := restrictionComparison G χ a I.f
  have hr : q.IsHomLift (𝟙 I.Y) (e.map r) := by
    letI := restrictionComparison_isHomLift G χ a I.f
    exact IsHomLift.of_fac' q (𝟙 I.Y) (e.map r)
      (IsHomLift.domain_eq (preQuotient G).p (𝟙 I.Y) r) (IsHomLift.codomain_eq (preQuotient G).p (𝟙 I.Y) r)
      (IsHomLift.fac' (preQuotient G).p (𝟙 I.Y) r)
  letI := hr
  letI := φ.isHomLift I
  have h := separatedPreimage_isHomLift G χ (I.f ≫ φ.base)
    (e.map r ≫ φ.component I)
    (inferInstance : q.IsHomLift (I.f ≫ φ.base) (e.map r ≫ φ.component I))
  letI : (preQuotient G).p.IsHomLift (I.f ≫ φ.base) (stackificationLocalArrow G χ φ I) := h
  have hf := IsHomLift.fac' (preQuotient G).p (I.f ≫ φ.base)
    (stackificationLocalArrow G χ φ I)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf
  exact hf

/-- Glue the compatible family using the supplied sheaf of R points. -/
def stackificationArrowSection (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total}
    (φ : LocalArrow (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ ⟨b⟩) :
    G.R.left.functorOfPoints.obj (op a.base) :=
  ((isSheaf_iff_isSheaf_of_type _ _).mp G.R.left.isSheaf φ.cover.1 φ.cover.2).amalgamate
    (stackificationArrowFamily G χ φ) (stackificationArrowFamily_compatible G χ φ)

theorem stackificationArrowSection_restrict (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total}
    (φ : LocalArrow (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ ⟨b⟩)
    (I : φ.cover.Arrow) :
    G.R.left.functorOfPoints.map I.f.op (stackificationArrowSection G χ φ) =
      (stackificationLocalArrow G χ φ I).fiber.arrow :=
  Presieve.IsSheafFor.valid_glue _ _ I.f I.hf

theorem stackificationArrowSection_source (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total}
    (φ : LocalArrow (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ ⟨b⟩) :
    G.s.left.app (op a.base) (stackificationArrowSection G χ φ) = a.fiber := by
  apply ((isSheaf_iff_isSheaf_of_type _ _).mp G.U.left.isSheaf φ.cover.1 φ.cover.2).isSeparatedFor.ext
  intro T k hk
  calc
    _ = G.s.left.app (op T) (G.R.left.functorOfPoints.map k.op
        (stackificationArrowSection G χ φ)) :=
      (ConcreteCategory.congr_hom (G.s.left.naturality k.op) _).symm
    _ = _ := by rw [stackificationArrowSection_restrict G χ φ ⟨T, k, hk⟩]
    _ = _ := (stackificationLocalArrow G χ φ ⟨T, k, hk⟩).fiber.source

theorem stackificationArrowSection_target (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total}
    (φ : LocalArrow (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ ⟨b⟩) :
    G.t.left.app (op a.base) (stackificationArrowSection G χ φ) =
      G.U.left.functorOfPoints.map φ.base.op b.fiber := by
  apply ((isSheaf_iff_isSheaf_of_type _ _).mp G.U.left.isSheaf φ.cover.1 φ.cover.2).isSeparatedFor.ext
  intro T k hk
  have hn := (ConcreteCategory.congr_hom (G.t.left.naturality k.op)
    (stackificationArrowSection G χ φ)).symm
  change G.U.left.functorOfPoints.map k.op (G.t.left.app (op a.base) _) =
    G.t.left.app (op T) (G.R.left.functorOfPoints.map k.op _) at hn
  rw [stackificationArrowSection_restrict G χ φ ⟨T, k, hk⟩] at hn
  apply hn.trans
  have h := (stackificationLocalArrow G χ φ ⟨T, k, hk⟩).fiber.target
  change G.t.left.app (op T) _ =
    G.U.left.functorOfPoints.map (stackificationLocalArrow G χ φ ⟨T, k, hk⟩).base.op b.fiber at h
  refine h.trans ?_
  have hb := stackificationLocalArrow_base G χ φ ⟨T, k, hk⟩
  refine (congrArg (fun f : T ⟶ b.base ↦ G.U.left.functorOfPoints.map f.op b.fiber) hb).trans ?_
  exact ConcreteCategory.congr_hom (G.U.left.functorOfPoints.map_comp φ.base.op k.op) b.fiber

/-- The glued R section has the required endpoints and the original base map. -/
def stackificationArrow (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total}
    (φ : LocalArrow (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ ⟨b⟩) : a ⟶ b where
  base := φ.base
  fiber := FunctorPointHom.ofArrow (stackificationArrowSection G χ φ)
    (stackificationArrowSection_source G χ φ) (stackificationArrowSection_target G χ φ)

/-- A total arrow is determined by its base and its R section. -/
theorem preQuotient_hom_ext {a b : (preQuotient G).total} (f g : a ⟶ b)
    (hb : f.base = g.base) (hr : f.fiber.arrow = g.fiber.arrow) : f = g := by
  rcases f with ⟨f, φ⟩
  rcases g with ⟨g, ψ⟩
  change f = g at hb
  subst g
  have h : φ = ψ := FunctorPointHom.ext hr
  cases h
  rfl

/-- Composing with the native restriction restricts the actual R section. -/
theorem nativeRestriction_arrow {a b : (preQuotient G).total} (f : a ⟶ b)
    {T : Over S} (k : T ⟶ a.base) :
    (cartesianLift a.fiber k ≫ f).fiber.arrow =
      G.R.left.functorOfPoints.map k.op f.fiber.arrow := by
  simp only [categoryStruct_comp_fiber, cartesianLift, Category.id_comp,
    Functor.toPseudofunctor'_mapComp, eqToIso.inv, Cat.eqToHom_app,
    comp_eqToHom_arrow G]
  rfl

/-- The glued arrow restricts to the actual normalized component. -/
theorem stackificationArrow_restrict (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total}
    (φ : LocalArrow (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ ⟨b⟩)
    (I : φ.cover.Arrow) :
    cartesianLift a.fiber I.f ≫ stackificationArrow G χ φ =
      stackificationLocalArrow G χ φ I := by
  apply preQuotient_hom_ext G
  · exact (stackificationLocalArrow_base G χ φ I).symm
  · rw [nativeRestriction_arrow]
    exact stackificationArrowSection_restrict G χ φ I

/-- The restriction comparison lies over an identity, hence is an isomorphism. -/
theorem restrictionComparison_isIso (χ : (preQuotient G).p.Cleavage)
    (a : (preQuotient G).total) {T : Over S} (k : T ⟶ a.base) :
    IsIso (restrictionComparison G χ a k) := by
  let r := restrictionComparison G χ a k
  letI : (preQuotient G).p.IsStronglyCartesian (𝟙 T) r :=
    originalStrong (preQuotient G).p inferInstance (𝟙 T) r
      (restrictionComparison_isHomLift G χ a k)
  exact Functor.IsStronglyCartesian.isIso_of_base_isIso (preQuotient G).p (𝟙 T) r

/-- The original selected restriction of the glued arrow is the input component. -/
theorem stackificationArrow_component (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total}
    (φ : LocalArrow (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ ⟨b⟩)
    (I : φ.cover.Arrow) :
    (Separated.ofOriginal (Scheme.fppfTopology.over S) (preQuotient G).p χ).map
        (χ.cartesianHom I.f ⟨a, rfl⟩) ≫
      (Separated.ofOriginal (Scheme.fppfTopology.over S) (preQuotient G).p χ).map
        (stackificationArrow G χ φ) = φ.component I := by
  let e := Separated.ofOriginal (Scheme.fppfTopology.over S) (preQuotient G).p χ
  letI := restrictionComparison_isIso G χ a I.f
  apply (cancel_epi (e.map (restrictionComparison G χ a I.f))).mp
  rw [← Functor.map_comp_assoc, restrictionComparison_fac, ← Functor.map_comp,
    stackificationArrow_restrict, stackificationLocalArrow_map]

/-- Every local-arrow representative is the image of its actual glued original arrow. -/
theorem stackificationArrow_map (χ : (preQuotient G).p.Cleavage)
    {a b : (preQuotient G).total}
    (φ : LocalArrow (Scheme.fppfTopology.over S) (preQuotient G).p χ ⟨a⟩ ⟨b⟩) :
    (Localized.fromOriginal (Scheme.fppfTopology.over S) (preQuotient G).p χ).map
      (stackificationArrow G χ φ) = Quotient.mk'' φ := by
  let e := Separated.ofOriginal (Scheme.fppfTopology.over S) (preQuotient G).p χ
  apply Quotient.sound
  refine ⟨rfl, ?_⟩
  intro I L T k l h
  rw [(LocalArrow.ofSeparated (Scheme.fppfTopology.over S) (preQuotient G).p χ (e.map (stackificationArrow G χ φ))).compatibility]
  erw [φ.compatibility L l]
  rw [← stackificationArrow_component G χ φ (L.precomp l)]
  exact LocalArrow.component_congr (Scheme.fppfTopology.over S) (preQuotient G).p χ
    (LocalArrow.ofSeparated (Scheme.fppfTopology.over S) (preQuotient G).p χ (e.map (stackificationArrow G χ φ))) h trivial trivial

/-- The local-arrow stage is surjective on original Hom sets by actual R-sheaf gluing. -/
theorem localized_map_surjective (χ : (preQuotient G).p.Cleavage)
    (a b : (preQuotient G).total) :
    Function.Surjective ((Localized.fromOriginal (Scheme.fppfTopology.over S)
      (preQuotient G).p χ).map : (a ⟶ b) → _) := by
  intro φ
  refine Quotient.inductionOn φ ?_
  intro φ
  exact ⟨stackificationArrow G χ φ, stackificationArrow_map G χ φ⟩

/-- The local-arrow stage detects original arrows; the maximal cover contains the identity. -/
theorem localized_map_injective (χ : (preQuotient G).p.Cleavage)
    (a b : (preQuotient G).total) :
    Function.Injective ((Localized.fromOriginal (Scheme.fppfTopology.over S)
      (preQuotient G).p χ).map : (a ⟶ b) → _) := by
  intro f g h
  let e := Separated.ofOriginal (Scheme.fppfTopology.over S) (preQuotient G).p χ
  have he : LocalArrow.Equivalent (Scheme.fppfTopology.over S) (preQuotient G).p χ (LocalArrow.ofSeparated (Scheme.fppfTopology.over S) (preQuotient G).p χ (e.map f))
      (LocalArrow.ofSeparated (Scheme.fppfTopology.over S) (preQuotient G).p χ (e.map g)) := Quotient.exact h
  let I : (⊤ : (Scheme.fppfTopology.over S).Cover a.base).Arrow := ⟨a.base, 𝟙 _, trivial⟩
  have hh := he.2 I I (𝟙 a.base) (𝟙 a.base) rfl
  rw [(LocalArrow.ofSeparated (Scheme.fppfTopology.over S) (preQuotient G).p χ (e.map f)).compatibility,
    (LocalArrow.ofSeparated (Scheme.fppfTopology.over S) (preQuotient G).p χ (e.map g)).compatibility] at hh
  simp only [eqToHom_refl, Category.id_comp] at hh
  let lift := χ.reindexLift (𝟙 a.base ≫ 𝟙 a.base) (⟨a, rfl⟩ : (preQuotient G).p.Fiber a.base)
  letI : (preQuotient G).p.IsStronglyCartesian (𝟙 a.base ≫ 𝟙 a.base) lift.hom := lift.isStronglyCartesian
  letI : IsIso lift.hom := Functor.IsStronglyCartesian.isIso_of_base_isIso (preQuotient G).p
    (𝟙 a.base ≫ 𝟙 a.base) lift.hom
  apply separated_map_injective G χ
  exact (cancel_epi (e.map lift.hom)).mp hh

end ArrowDescent

set_option backward.isDefEq.respectTransparency false in
/-- Stackification of the groupoid prestack is bijective on each total-category Hom set:
its morphism presheaves are sheaves because `R` is an algebraic space. -/
theorem stackificationHom_map_bijective (a b : (preQuotient G).total) :
    Function.Bijective
      ((toFunctor (stackificationHom G)).map : (a ⟶ b) →
        ((toFunctor (stackificationHom G)).obj a ⟶
          (toFunctor (stackificationHom G)).obj b)) := by
  let p := (preQuotient G).p
  let χ := Functor.Cleavage.ofIsFibered p
  let J := Scheme.fppfTopology.over S
  let e := ShrinkHoms.equivalence.{u} (AlgebraicGeometry.GroupoidsOver.Stackification.largeTotal p χ)
  have h₁ : Function.Bijective ((Localized.fromOriginal J p χ).map : (a ⟶ b) → _) :=
    ⟨localized_map_injective G χ a b, localized_map_surjective G χ a b⟩
  have h₂ := realization_map_bijective J p χ
    ((Localized.fromOriginal J p χ).obj a) ((Localized.fromOriginal J p χ).obj b)
  have h₃ : Function.Bijective (e.functor.map :
      ((realizationFunctor J p χ).obj ((Localized.fromOriginal J p χ).obj a) ⟶
        (realizationFunctor J p χ).obj ((Localized.fromOriginal J p χ).obj b)) → _) :=
    ⟨e.functor.map_injective, e.functor.map_surjective⟩
  exact h₃.comp (h₂.comp h₁)

/-- The Hom equivalence of the actual stackification functor, with its specified forward map. -/
def stackificationHomEquiv (a b : (preQuotient G).total) :
    (a ⟶ b) ≃ ((toFunctor (stackificationHom G)).obj a ⟶
      (toFunctor (stackificationHom G)).obj b) :=
  Equiv.ofBijective _ ((stackificationHom_map_bijective G) a b)

/-- Lifting and then applying stackification returns the supplied morphism. -/
theorem stackificationHomEquiv_symm_spec {a b : (preQuotient G).total}
    (f : (toFunctor (stackificationHom G)).obj a ⟶
      (toFunctor (stackificationHom G)).obj b) :
    (toFunctor (stackificationHom G)).map ((stackificationHomEquiv G a b).symm f) = f :=
  Equiv.apply_symm_apply (stackificationHomEquiv G a b) f

/-- The uniquely determined prestack arrow from the second point to the first point of the
kernel pair. Its stacked image is the inverse of the stored comparison isomorphism. -/
def quotientKernelPreArrow (x : (KernelPair.kernelPair.{u + 1, u, u + 1} (atlas G)).total) :
    (atlasToPreQuotientFunctor G).obj (sndObj x) ⟶
      (atlasToPreQuotientFunctor G).obj (fstObj x) :=
  (stackificationHomEquiv G _ _).symm (comparisonIsoApp x).inv

/-- The recovered prestack arrow has exactly the original kernel-pair comparison as image. -/
theorem quotientKernelPreArrow_spec (x : (KernelPair.kernelPair.{u + 1, u, u + 1} (atlas G)).total) :
    (toFunctor (stackificationHom G)).map (quotientKernelPreArrow G x) =
      (comparisonIsoApp x).inv :=
  (stackificationHomEquiv_symm_spec G) _

/-- The recovered arrow is independent of any inverse-choice implementation. -/
theorem quotientKernelPreArrow_unique (x : (KernelPair.kernelPair.{u + 1, u, u + 1} (atlas G)).total)
    (f : (atlasToPreQuotientFunctor G).obj (sndObj x) ⟶
      (atlasToPreQuotientFunctor G).obj (fstObj x))
    (hf : (toFunctor (stackificationHom G)).map f = (comparisonIsoApp x).inv) :
    f = quotientKernelPreArrow G x := by
  apply (stackificationHom_map_bijective G _ _).1
  exact hf.trans (quotientKernelPreArrow_spec G x).symm

/-- The `R`-point extracted from the lifted prestack arrow, over the second point's base. -/
def quotientKernelArrowObj (x : (KernelPair.kernelPair.{u + 1, u, u + 1} (atlas G)).total) :
    G.R.left.toGroupoids.total :=
  op ⟨(sndObj x).unop.fst, (quotientKernelPreArrow G x).fiber.arrow⟩

/-- A morphism of kernel-pair points restricts the recovered arrow along its second base map. -/
def quotientKernelArrowMap {x y : (KernelPair.kernelPair.{u + 1, u, u + 1} (atlas G)).total} (f : x ⟶ y) :
    quotientKernelArrowObj G x ⟶ quotientKernelArrowObj G y :=
  Quiver.Hom.op ⟨(sndMap f).unop.val, sorry⟩

/-- Arrow recovery as a functor of total categories. Both its objects and maps are explicit. -/
def quotientKernelArrowFunctor : (KernelPair.kernelPair.{u + 1, u, u + 1} (atlas G)).total ⥤
    G.R.left.toGroupoids.total where
  obj := (quotientKernelArrowObj G)
  map := (quotientKernelArrowMap G)
  map_id := sorry
  map_comp := sorry

/-- The reverse comparison `U ×_[U/R] U ⟶ R`, obtained by lifting and extracting arrows. -/
def quotientKernelToArrow : KernelPair.kernelPair.{u + 1, u, u + 1} (atlas G) ⟶ G.R.left.toGroupoids :=
  ofBasedFunctor { toFunctor := (quotientKernelArrowFunctor G), w := sorry }

/-- The source of the extracted arrow is the second kernel-pair point, over the identity. -/
def quotientKernelToArrowSourceApp (x : (KernelPair.kernelPair.{u + 1, u, u + 1} (atlas G)).total) :
    (toFunctor (quotientKernelToArrow G ≫ toGroupoids.map G.s.left)).obj x ≅
      (toFunctor (KernelPair.pr1.{u + 1, u, u + 1} (atlas G))).obj x where
  hom := Quiver.Hom.op ⟨𝟙 _, sorry⟩
  inv := Quiver.Hom.op ⟨𝟙 _, sorry⟩
  hom_inv_id := sorry
  inv_hom_id := sorry

/-- The target of the extracted arrow is the first point, transported by the two stored base
equalities of the kernel pair. These are equalities of bases, not of representing spaces. -/
def quotientKernelToArrowTargetApp (x : (KernelPair.kernelPair.{u + 1, u, u + 1} (atlas G)).total) :
    (toFunctor (quotientKernelToArrow G ≫ toGroupoids.map G.t.left)).obj x ≅
      (toFunctor (KernelPair.pr0.{u + 1, u, u + 1} (atlas G))).obj x where
  hom := Quiver.Hom.op
    ⟨((sndBaseIso x ≪≫ (fstBaseIso x).symm).hom).op, sorry⟩
  inv := Quiver.Hom.op
    ⟨((sndBaseIso x ≪≫ (fstBaseIso x).symm).inv).op, sorry⟩
  hom_inv_id := sorry
  inv_hom_id := sorry

/-- The reverse comparison preserves the second projection as the actual source map. -/
def quotientKernelToArrow_sourceIso :
    quotientKernelToArrow G ≫ toGroupoids.map G.s.left ≅ KernelPair.pr1.{u + 1, u, u + 1} (atlas G) :=
  BasedFunctorIso.lift
    (ofComponents ((quotientKernelToArrowSourceApp G)) (fun {_ _} _ ↦ sorry) (fun _ ↦ sorry))

/-- The reverse comparison preserves the first projection as the actual target map. -/
def quotientKernelToArrow_targetIso :
    quotientKernelToArrow G ≫ toGroupoids.map G.t.left ≅ KernelPair.pr0.{u + 1, u, u + 1} (atlas G) :=
  BasedFunctorIso.lift
    (ofComponents ((quotientKernelToArrowTargetApp G)) (fun {_ _} _ ↦ sorry) (fun _ ↦ sorry))

end AlgebraicGeometry.GroupoidAlgebraicSpace.SmallQuotient
