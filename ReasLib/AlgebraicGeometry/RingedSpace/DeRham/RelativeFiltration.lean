module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Wedge
public import ReasLib.Topology.Sheaves.Algebraic.DeRham.InverseImage
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.Topology.Sheaves.Stalks

/-!
# The relative wedge image filtration

For `X → Y → S`, work over `(X → S)⁻¹𝒪_S`. The intermediate ring
is `f⁻¹𝒪_Y`, and the map to it includes the canonical composition
comparison for inverse images. Thus `baseForms` is the inverse-image
model of `Ω(Y/S)`, not the de Rham complex of `X/Y`.

The stages below are images of actual wedge chain maps. No splitting of
relative differentials or choice of a spectral sequence enters the data.
The comparison with relative tensor complexes is induced by wedge, descending
through the canonical relative quotient. Its construction uses no splitting.
-/

@[expose] public section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits ComplexShape TopologicalSpace
open CategoryTheory.MonoidalCategory
open ZeroObject

noncomputable section

universe u v

namespace AlgebraicGeometry.RingedSpace.DeRham.RelativeFiltration

section Truncation

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The terms of the brutal truncation, retaining degrees at least `k`. -/
abbrev brutalTerm (K : CochainComplex C ℕ) (k n : ℕ) : C :=
  if k ≤ n then K.X n else 0

/-- The differential is the ambient differential on the retained terms. -/
def brutalD (K : CochainComplex C ℕ) (k n : ℕ) :
    brutalTerm K k n ⟶ brutalTerm K k (n + 1) :=
  if h : k ≤ n then
    eqToHom (if_pos h) ≫ K.d n (n + 1) ≫
      eqToHom (if_pos (h.trans (Nat.le_succ n))).symm
  else 0

theorem brutalD_sq (K : CochainComplex C ℕ) (k n : ℕ) :
    brutalD K k n ≫ brutalD K k (n + 1) = 0 := by
  by_cases h : k ≤ n
  · simp only [brutalD, dif_pos h, dif_pos (h.trans (Nat.le_succ n))]
    simp
  · simp [brutalD, h]

/-- Brutal lower truncation as an explicit complex, including its cutoff term. -/
abbrev brutal (K : CochainComplex C ℕ) (k : ℕ) : CochainComplex C ℕ :=
  CochainComplex.of (brutalTerm K k) (brutalD K k) (brutalD_sq K k)

/-- The termwise inclusion is identity in retained degrees and zero otherwise. -/
def brutalInclusionApp (K : CochainComplex C ℕ) (k n : ℕ) :
    brutalTerm K k n ⟶ K.X n :=
  if h : k ≤ n then eqToHom (if_pos h) else 0

theorem brutalInclusionApp_comm (K : CochainComplex C ℕ) (k i j : ℕ)
    (hij : (up ℕ).Rel i j) :
    brutalInclusionApp K k i ≫ K.d i j =
      (brutal K k).d i j ≫ brutalInclusionApp K k j := by
  have hj : j = i + 1 := hij.symm
  subst j
  change brutalInclusionApp K k i ≫ K.d i (i + 1) =
    CochainComplex.of.d (brutalTerm K k) (brutalD K k) i (i + 1) ≫
      brutalInclusionApp K k (i + 1)
  rw [CochainComplex.of_d]
  by_cases h : k ≤ i
  · simp [brutalInclusionApp, brutalD, brutalTerm, h, h.trans (Nat.le_succ i)]

  · simp [brutalInclusionApp, brutalD, brutalTerm, h]

/-- Inclusion of the brutal truncation into the ambient complex. -/
def brutalInclusion (K : CochainComplex C ℕ) (k : ℕ) : brutal K k ⟶ K where
  f := brutalInclusionApp K k
  comm' := brutalInclusionApp_comm K k

/-- The explicit comparison between two brutal truncations. -/
def brutalComparisonApp (K : CochainComplex C ℕ) {p q : ℕ} (hpq : p ≤ q) (n : ℕ) :
    brutalTerm K q n ⟶ brutalTerm K p n :=
  if h : q ≤ n then
    eqToHom (if_pos h) ≫ eqToHom (if_pos (hpq.trans h)).symm
  else 0

theorem brutalComparisonApp_comm (K : CochainComplex C ℕ) {p q : ℕ}
    (hpq : p ≤ q) (i j : ℕ) (hij : (up ℕ).Rel i j) :
    brutalComparisonApp K hpq i ≫ (brutal K p).d i j =
      (brutal K q).d i j ≫ brutalComparisonApp K hpq j := by
  have hj : j = i + 1 := hij.symm
  subst j
  change brutalComparisonApp K hpq i ≫
      CochainComplex.of.d (brutalTerm K p) (brutalD K p) i (i + 1) =
    CochainComplex.of.d (brutalTerm K q) (brutalD K q) i (i + 1) ≫
      brutalComparisonApp K hpq (i + 1)
  rw [CochainComplex.of_d, CochainComplex.of_d]
  by_cases h : q ≤ i
  · simp [brutalComparisonApp, brutalD, brutalTerm, h, hpq.trans h,
      h.trans (Nat.le_succ i), (hpq.trans h).trans (Nat.le_succ i)]

  · simp [brutalComparisonApp, brutalD, brutalTerm, h]

/-- Comparison of brutal truncations, with no existence-based choice of map. -/
def brutalComparison (K : CochainComplex C ℕ) {p q : ℕ} (hpq : p ≤ q) :
    brutal K q ⟶ brutal K p where
  f := brutalComparisonApp K hpq
  comm' := brutalComparisonApp_comm K hpq

theorem brutalComparison_inclusion (K : CochainComplex C ℕ) {p q : ℕ}
    (hpq : p ≤ q) :
    brutalComparison K hpq ≫ brutalInclusion K p = brutalInclusion K q := by
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases h : q ≤ n
  · simp [brutalComparison, brutalComparisonApp, brutalInclusion,
      brutalInclusionApp, h, hpq.trans h]
  · simp [brutalComparison, brutalComparisonApp, brutalInclusion,
      brutalInclusionApp, h]

/-- Apply a chain map to the retained terms of the brutal truncation. -/
def brutalMapApp {K L : CochainComplex C ℕ} (g : K ⟶ L) (k n : ℕ) :
    brutalTerm K k n ⟶ brutalTerm L k n :=
  if h : k ≤ n then
    eqToHom (if_pos h) ≫ g.f n ≫ eqToHom (if_pos h).symm
  else 0

theorem brutalMapApp_comm {K L : CochainComplex C ℕ} (g : K ⟶ L)
    (k i j : ℕ) (hij : (up ℕ).Rel i j) :
    brutalMapApp g k i ≫ (brutal L k).d i j =
      (brutal K k).d i j ≫ brutalMapApp g k j := by
  have hj : j = i + 1 := hij.symm
  subst j
  change brutalMapApp g k i ≫
      CochainComplex.of.d (brutalTerm L k) (brutalD L k) i (i + 1) =
    CochainComplex.of.d (brutalTerm K k) (brutalD K k) i (i + 1) ≫
      brutalMapApp g k (i + 1)
  rw [CochainComplex.of_d, CochainComplex.of_d]
  by_cases h : k ≤ i
  · simp [brutalMapApp, brutalD, h, h.trans (Nat.le_succ i), g.comm i (i + 1)]
  · simp [brutalMapApp, brutalD, h]

/-- Functoriality of the explicitly specified truncation. -/
def brutalMap {K L : CochainComplex C ℕ} (g : K ⟶ L) (k : ℕ) :
    brutal K k ⟶ brutal L k where
  f := brutalMapApp g k
  comm' := brutalMapApp_comm g k

variable {D : Type*} [Category D] [Abelian D] (F : C ⥤ D) [F.Additive]

theorem brutalFunctor_eqToHom {A B : C} (h : A = B) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  subst B
  simp

/-- Comparison from the image of a truncation to the truncation of the image.
The discarded terms are sent to zero, without choosing a zero-object isomorphism. -/
def brutalFunctorApp (K : CochainComplex C ℕ) (k n : ℕ) :
    F.obj (brutalTerm K k n) ⟶
      brutalTerm ((F.mapHomologicalComplex (up ℕ)).obj K) k n :=
  if h : k ≤ n then
    eqToHom (congrArg F.obj (if_pos h)) ≫ eqToHom (if_pos h).symm
  else 0

theorem brutalFunctorApp_comm (K : CochainComplex C ℕ) (k i j : ℕ)
    (hij : (up ℕ).Rel i j) :
    brutalFunctorApp F K k i ≫
        (brutal ((F.mapHomologicalComplex (up ℕ)).obj K) k).d i j =
      ((F.mapHomologicalComplex (up ℕ)).obj (brutal K k)).d i j ≫
        brutalFunctorApp F K k j := by
  have hj : j = i + 1 := hij.symm
  subst j
  change brutalFunctorApp F K k i ≫
      CochainComplex.of.d _ _ i (i + 1) =
    F.map (CochainComplex.of.d _ _ i (i + 1)) ≫ brutalFunctorApp F K k (i + 1)
  rw [CochainComplex.of_d, CochainComplex.of_d]
  by_cases h : k ≤ i
  · simp [brutalFunctorApp, brutalD, h, h.trans (Nat.le_succ i),
      brutalFunctor_eqToHom]
  · simp [brutalFunctorApp, brutalD, h]

/-- Additive functors commute canonically with brutal lower truncation. -/
def brutalFunctorComparison (K : CochainComplex C ℕ) (k : ℕ) :
    (F.mapHomologicalComplex (up ℕ)).obj (brutal K k) ⟶
      brutal ((F.mapHomologicalComplex (up ℕ)).obj K) k where
  f := brutalFunctorApp F K k
  comm' := brutalFunctorApp_comm F K k

end Truncation

variable {X Y S : RingedSpace.{u}}

/-- The actual map `(f ≫ b)⁻¹𝒪_S → f⁻¹𝒪_Y`. -/
def baseRingMap (f : X ⟶ Y) (b : Y ⟶ S) :
    coefficients (f ≫ b) ⟶ coefficients f :=
  (RingedSpace.Hom.StructureSheaf.compIso f b).inv ≫
    (TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).map (structureMap b)

/-- The inverse-image structure maps factor through the intermediate base. -/
theorem baseRingMap_factor (f : X ⟶ Y) (b : Y ⟶ S) :
    baseRingMap f b ≫ structureMap f = structureMap (f ≫ b) := by
  change ((RingedSpace.Hom.StructureSheaf.compIso f b).inv ≫
    RingedSpace.Hom.StructureSheaf.pullbackMap f b) ≫ _ = _
  rw [Category.assoc]
  change (RingedSpace.Hom.StructureSheaf.compIso f b).inv ≫
    RingedSpace.Hom.StructureSheaf.compositeMap f b = _
  rw [RingedSpace.Hom.StructureSheaf.compositeMap_eq]
  simp

variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat]

/-- Inverse-image base forms, using the canonical composition of coefficient sheaves. -/
abbrev baseForms (f : X ⟶ Y) (b : Y ⟶ S) :
    CochainComplex (Modules (f ≫ b)) ℕ :=
  SheafOfModules.RingedSite.DeRham.complex.{u, u} (J := Opens.grothendieckTopology X) (baseRingMap f b)

/-- The square sending inverse-image base forms to total relative forms. -/
theorem baseSquare (f : X ⟶ Y) (b : Y ⟶ S) :
    CommSq (𝟙 (coefficients (f ≫ b))) (baseRingMap f b)
      (structureMap (f ≫ b)) (structureMap f) :=
  ⟨by simpa using (baseRingMap_factor f b).symm⟩

/-- The canonical pullback of base forms into total forms. -/
def baseToTotal (f : X ⟶ Y) (b : Y ⟶ S) :
    baseForms f b ⟶ complex (f ≫ b) :=
  SheafOfModules.RingedSite.DeRham.map (J := Opens.grothendieckTopology X) (baseSquare f b) ≫
    (SheafOfModules.RingedSite.DeRham.Restriction.Complex.idIso
      (coefficients (f ≫ b))).inv.app (complex (f ≫ b))

/-- The quotient square changes the base from `S` to `Y`. -/
theorem quotientSquare (f : X ⟶ Y) (b : Y ⟶ S) :
    CommSq (baseRingMap f b) (structureMap (f ≫ b))
      (structureMap f) (𝟙 X.sheaf) :=
  ⟨by simpa using baseRingMap_factor f b⟩

/-- Relative forms over `Y`, with scalars restricted to `(f ≫ b)⁻¹𝒪_S`. -/
abbrev relativeComplex (f : X ⟶ Y) (b : Y ⟶ S) :=
  (SheafOfModules.RingedSite.DeRham.complexRestriction (baseRingMap f b)).obj
    (complex f)

/-- The actual quotient map from forms over `S` to forms over `Y`. -/
def relativeQuotientMap (f : X ⟶ Y) (b : Y ⟶ S) :
    complex (f ≫ b) ⟶ relativeComplex f b :=
  SheafOfModules.RingedSite.DeRham.map (J := Opens.grothendieckTopology X) (quotientSquare f b)

/-- Its kernel complex. This is not used as a replacement for higher wedge stages. -/
def relativeKernelComplex (f : X ⟶ Y) (b : Y ⟶ S) :=
  kernel (relativeQuotientMap f b)

/-- The canonical inclusion of the relative kernel. -/
def relativeKernelInclusion (f : X ⟶ Y) (b : Y ⟶ S) :
    relativeKernelComplex f b ⟶ complex (f ≫ b) :=
  kernel.ι (relativeQuotientMap f b)

/-- Wedge with at least `k` base differentials, as a map of complexes. -/
def wedgeMap (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    HomologicalComplex.tensorObj (brutal (baseForms f b) k) (complex (f ≫ b)) ⟶
      complex (f ≫ b) :=
  HomologicalComplex.tensorHom
      (brutalInclusion (baseForms f b) k ≫ baseToTotal f b) (𝟙 _) ≫
    wedge (f ≫ b)

/-- The actual wedge image subcomplex at level `k`. -/
def stage (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    Subobject (complex (f ≫ b)) :=
  imageSubobject (wedgeMap f b k)

/-- The underlying complex of the wedge image. -/
abbrev stageComplex (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :=
  (stage f b k : CochainComplex (Modules (f ≫ b)) ℕ)

/-- The wedge image inclusion. -/
def stageInclusion (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    stageComplex f b k ⟶ complex (f ≫ b) :=
  (stage f b k).arrow

/-- Comparison between the specified sources of the wedge maps. -/
def wedgeSourceMap (f : X ⟶ Y) (b : Y ⟶ S) {p q : ℕ} (hpq : p ≤ q) :=
  HomologicalComplex.tensorHom (brutalComparison (baseForms f b) hpq)
    (𝟙 (complex (f ≫ b)))

/-- Restriction of the source truncation does not change the actual wedge. -/
theorem wedgeSourceMap_comm (f : X ⟶ Y) (b : Y ⟶ S) {p q : ℕ} (hpq : p ≤ q) :
    wedgeSourceMap f b hpq ≫ wedgeMap f b p = wedgeMap f b q := by
  let T := (curriedTensor (Modules (f ≫ b))).map₂HomologicalComplex (up ℕ) (up ℕ) (up ℕ)
  change (T.map (brutalComparison (baseForms f b) hpq)).app (complex (f ≫ b)) ≫
      ((T.map (brutalInclusion (baseForms f b) p ≫ baseToTotal f b)).app
        (complex (f ≫ b)) ≫ wedge (f ≫ b)) = _
  rw [← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp]
  rw [← Category.assoc, brutalComparison_inclusion]
  rfl

/-- The square of actual wedge maps for two cutoffs. -/
def wedgeArrowMap (f : X ⟶ Y) (b : Y ⟶ S) {p q : ℕ} (hpq : p ≤ q) :
    Arrow.mk (wedgeMap f b q) ⟶ Arrow.mk (wedgeMap f b p) :=
  Arrow.homMk (wedgeSourceMap f b hpq) (𝟙 _)
    (by rw [Category.comp_id]; exact wedgeSourceMap_comm f b hpq)

/-- The map of wedge images induced by the specified square of chain maps. -/
def stageMap (f : X ⟶ Y) (b : Y ⟶ S) {p q : ℕ} (hpq : p ≤ q) :
    stageComplex f b q ⟶ stageComplex f b p :=
  imageSubobjectMap (wedgeArrowMap f b hpq)

theorem stageMap_inclusion (f : X ⟶ Y) (b : Y ⟶ S) {p q : ℕ} (hpq : p ≤ q) :
    stageMap f b hpq ≫ stageInclusion f b p = stageInclusion f b q := by
  change imageSubobjectMap (wedgeArrowMap f b hpq) ≫
    (imageSubobject (wedgeMap f b p)).arrow = (imageSubobject (wedgeMap f b q)).arrow
  simpa only [wedgeArrowMap, Arrow.homMk_right, Arrow.mk_right, Category.comp_id] using
    imageSubobjectMap_arrow (wedgeArrowMap f b hpq)

/-- The images form a decreasing filtration. -/
theorem stage_antitone (f : X ⟶ Y) (b : Y ⟶ S) :
    Antitone (stage f b) := by
  intro p q hpq
  have h := stageMap_inclusion f b hpq
  dsimp only [stageInclusion] at h
  simpa only [Subobject.mk_arrow] using
    Subobject.mk_le_mk_of_comm (stageMap f b hpq) h

/-- The empty base wedge gives all forms. -/
theorem stage_zero (f : X ⟶ Y) (b : Y ⟶ S) :
    stage f b 0 = ⊤ := sorry

/-- Killing base differentials is precisely passage to relative forms over `Y`. -/
theorem stage_one (f : X ⟶ Y) (b : Y ⟶ S) :
    stage f b 1 = kernelSubobject (relativeQuotientMap f b) := sorry

/-- The inclusion between two consecutive actual wedge images. -/
def stageStep (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    stageComplex f b (k + 1) ⟶ stageComplex f b k :=
  stageMap f b (Nat.le_succ k)

/-- The graded complex is the quotient of the actual consecutive wedge images. -/
def gradedPiece (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :=
  cokernel (stageStep f b k)

/-- The tensor complex `Ωᵏ(B/A)[-k] ⊗_B Ω(C/B)`, where
`A = (f ≫ b)⁻¹𝒪_S`, `B = f⁻¹𝒪_Y`, and `C = 𝒪_X`.
The first factor is concentrated in degree `k`, so the right differential has sign `(-1)^k`.
Scalars are restricted to `A` only after taking the tensor product over `B`. -/
abbrev relativeTensorComplex (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :=
  (SheafOfModules.RingedSite.DeRham.complexRestriction (baseRingMap f b)).obj
    (HomologicalComplex.tensorObj
      ((HomologicalComplex.single (Modules f) (up ℕ) k).obj
        (SheafOfModules.RingedSite.DeRham.form.{u, u} (baseRingMap f b) k))
      (complex f))

/-- Projection from absolute forms onto relative forms, followed by the balanced tensor
projection over `B` and the inclusion of its sole nonzero summand. -/
def relativeTensorProjectionComponent (f : X ⟶ Y) (b : Y ⟶ S) (k q : ℕ) :
    (baseForms f b).X k ⊗ (complex (f ≫ b)).X q ⟶
      (relativeTensorComplex f b k).X (k + q) :=
  (𝟙 _ ⊗ₘ (relativeQuotientMap f b).f q) ≫
    SheafOfModules.RingedSite.Restriction.tensorComparison (baseRingMap f b)
      (SheafOfModules.RingedSite.DeRham.form.{u, u} (baseRingMap f b) k)
      ((complex f).X q) ≫
    (SheafOfModules.RingedSite.DeRham.restriction.{u, u} (baseRingMap f b)).map
      (((HomologicalComplex.singleObjXSelf (up ℕ) k
          (SheafOfModules.RingedSite.DeRham.form.{u, u} (baseRingMap f b) k)).inv ⊗ₘ 𝟙 _) ≫
        HomologicalComplex.ιTensorObj _ (complex f) k q (k + q) rfl)

/-- The actual wedge into `Fᵏ/Fᵏ⁺¹`, before descending through relative forms. -/
def gradedWedgeComponent (f : X ⟶ Y) (b : Y ⟶ S) (k q : ℕ) :
    (baseForms f b).X k ⊗ (complex (f ≫ b)).X q ⟶
      (gradedPiece f b k).X (k + q) :=
  (eqToHom (if_pos (Nat.le_refl k)).symm ⊗ₘ 𝟙 _) ≫
    HomologicalComplex.ιTensorObj (brutal (baseForms f b) k)
      (complex (f ≫ b)) k q (k + q) rfl ≫
    (factorThruImageSubobject (wedgeMap f b k)).f (k + q) ≫
    (cokernel.π (stageStep f b k)).f (k + q)

/-- The presentation term is zero below `k`; otherwise it consists of a base `k`-form
and an absolute `(n-k)`-form before balancing over the intermediate ring. -/
abbrev relativeTensorPresentation (f : X ⟶ Y) (b : Y ⟶ S) (k n : ℕ) :=
  if k ≤ n then (baseForms f b).X k ⊗ (complex (f ≫ b)).X (n - k)
  else (0 : Modules (f ≫ b))

/-- The canonical presentation of each relative tensor term. -/
def relativeTensorProjection (f : X ⟶ Y) (b : Y ⟶ S) (k n : ℕ) :
    relativeTensorPresentation f b k n ⟶ (relativeTensorComplex f b k).X n :=
  if h : k ≤ n then
    eqToHom (if_pos h) ≫ relativeTensorProjectionComponent f b k (n - k) ≫
      eqToHom (congrArg (relativeTensorComplex f b k).X (Nat.add_sub_of_le h))
  else 0

/-- Wedge on every presentation term, with the correct zero term below the cutoff. -/
def gradedWedgePresentation (f : X ⟶ Y) (b : Y ⟶ S) (k n : ℕ) :
    relativeTensorPresentation f b k n ⟶ (gradedPiece f b k).X n :=
  if h : k ≤ n then
    eqToHom (if_pos h) ≫ gradedWedgeComponent f b k (n - k) ≫
      eqToHom (congrArg (gradedPiece f b k).X (Nat.add_sub_of_le h))
  else 0

/-- The specified relative tensor term is the cokernel of the relations of its presentation. -/
def relativeTensorCoimageProjection (f : X ⟶ Y) (b : Y ⟶ S) (k n : ℕ) :
    cokernel (kernel.ι (relativeTensorProjection f b k n)) ⟶
      (relativeTensorComplex f b k).X n :=
  cokernel.desc _ (relativeTensorProjection f b k n) (kernel.condition _)

/-- Invertibility of a fixed presentation map, not a choice of an isomorphic object.
This uses surjectivity of the relative-form quotient and of the balanced tensor projection,
including the zero terms below `k`. -/
theorem relativeTensorCoimageProjection_isIso
    (f : X ⟶ Y) (b : Y ⟶ S) (k n : ℕ) :
    IsIso (relativeTensorCoimageProjection f b k n) := sorry

/-- A base differential in the relative-form relations wedges into `Fᵏ⁺¹`.
Balancing a coefficient in `B` leaves the wedge unchanged. -/
theorem gradedWedgePresentation_kernel (f : X ⟶ Y) (b : Y ⟶ S) (k n : ℕ) :
    kernel.ι (relativeTensorProjection f b k n) ≫
      gradedWedgePresentation f b k n = 0 := sorry

/-- The comparison on terms, uniquely induced by the displayed wedge and presentation.
Only the inverse of the specified canonical coimage projection is used (the D1 gate above). -/
def gradedComparisonApp (f : X ⟶ Y) (b : Y ⟶ S) (k n : ℕ) :
    (relativeTensorComplex f b k).X n ⟶ (gradedPiece f b k).X n :=
  letI := relativeTensorCoimageProjection_isIso f b k n
  inv (relativeTensorCoimageProjection f b k n) ≫
    cokernel.desc _ (gradedWedgePresentation f b k n)
      (gradedWedgePresentation_kernel f b k n)

/-- Computation on the fixed presentation characterizes the comparison uniquely. -/
theorem gradedComparisonApp_projection (f : X ⟶ Y) (b : Y ⟶ S) (k n : ℕ) :
    relativeTensorProjection f b k n ≫ gradedComparisonApp f b k n =
      gradedWedgePresentation f b k n := by
  letI := relativeTensorCoimageProjection_isIso f b k n
  have h : cokernel.π (kernel.ι (relativeTensorProjection f b k n)) ≫
      relativeTensorCoimageProjection f b k n = relativeTensorProjection f b k n :=
    cokernel.π_desc _ _ _
  calc
    _ = (cokernel.π (kernel.ι (relativeTensorProjection f b k n)) ≫
        relativeTensorCoimageProjection f b k n) ≫ gradedComparisonApp f b k n := by rw [h]
    _ = _ := by simp [gradedComparisonApp, Category.assoc]

/-- The descended wedge is a chain map: the differential of the base `k`-form
lies in `Fᵏ⁺¹`, and the remaining Leibniz term has sign `(-1)^k`. -/
theorem gradedComparisonApp_comm (f : X ⟶ Y) (b : Y ⟶ S) (k i j : ℕ)
    (hij : (up ℕ).Rel i j) :
    gradedComparisonApp f b k i ≫ (gradedPiece f b k).d i j =
      (relativeTensorComplex f b k).d i j ≫ gradedComparisonApp f b k j := sorry

/-- The actual comparison from the relative tensor complex to the associated graded.
It exists without a smoothness or splitting assumption. -/
def gradedComparison (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    relativeTensorComplex f b k ⟶ gradedPiece f b k where
  f := gradedComparisonApp f b k
  comm' := gradedComparisonApp_comm f b k

/-- The comparison sends a relative tensor represented by absolute forms to their wedge
class in the actual image quotient. -/
theorem gradedComparison_component (f : X ⟶ Y) (b : Y ⟶ S) (k q : ℕ) :
    relativeTensorProjectionComponent f b k q ≫ (gradedComparison f b k).f (k + q) =
      gradedWedgeComponent f b k q := by
  have h := gradedComparisonApp_projection f b k (k + q)
  let e : relativeTensorPresentation f b k (k + q) ⟶
      (baseForms f b).X k ⊗ (complex (f ≫ b)).X q :=
    eqToHom (by simp [relativeTensorPresentation])
  apply (cancel_epi e).mp
  simpa [e, relativeTensorProjection, gradedWedgePresentation, relativeTensorPresentation,
    gradedComparison] using h

/-- The cotangent transitivity sequence is split exact at each stalk.
This is a property of the given ring maps, not a supplied decomposition of forms or
an assumed isomorphism of graded complexes. No splitting is used to define the comparison. -/
def StalkwiseSplitCotangent (f : X ⟶ Y) (b : Y ⟶ S) : Prop :=
  ∀ x : X,
    let R := (TopCat.Presheaf.stalkFunctor CommRingCat x).obj (coefficients (f ≫ b)).obj
    let A := (TopCat.Presheaf.stalkFunctor CommRingCat x).obj (coefficients f).obj
    let B := (TopCat.Presheaf.stalkFunctor CommRingCat x).obj X.sheaf.obj
    let a := ((TopCat.Presheaf.stalkFunctor CommRingCat x).map (baseRingMap f b).hom).hom
    let c := ((TopCat.Presheaf.stalkFunctor CommRingCat x).map (structureMap f).hom).hom
    letI : Algebra R A := a.toAlgebra
    letI : Algebra A B := c.toAlgebra
    letI : Algebra R B := (c.comp a).toAlgebra
    letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
    Function.Injective (KaehlerDifferential.mapBaseChange R A B) ∧
      ∃ s : KaehlerDifferential A B →ₗ[B] KaehlerDifferential R B,
        (KaehlerDifferential.map R A B B).comp s = LinearMap.id

/-- Split exactness of the actual cotangent sequence identifies all graded pieces.
The assumption is only needed for invertibility, not for the comparison map itself. -/
theorem gradedComparison_isIso (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ)
    (h : StalkwiseSplitCotangent f b) : IsIso (gradedComparison f b k) := sorry

/-- The associated graded identification, reversing only the specified wedge comparison. -/
def gradedIso (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ)
    (h : StalkwiseSplitCotangent f b) :
    relativeTensorComplex f b k ≅ gradedPiece f b k :=
  letI := gradedComparison_isIso f b k h
  asIso (gradedComparison f b k)

section InverseImage

variable [HasWeakSheafify (Opens.grothendieckTopology Y) AddCommGrpCat]
variable [(Opens.grothendieckTopology Y).WEqualsLocallyBijective AddCommGrpCat]

/-- Literal module inverse image, with the composition coefficient isomorphism applied. -/
abbrev baseInverseImage (f : X ⟶ Y) (b : Y ⟶ S) :
    Modules b ⥤ Modules (f ≫ b) :=
  SheafOfModules.RingedSite.InverseImage.modulePullback
      (J := Opens.grothendieckTopology Y) (K := Opens.grothendieckTopology X)
      (Opens.map f.hom.base) (coefficients b) ⋙
    SheafOfModules.RingedSite.DeRham.restriction.{u, u}
      (RingedSpace.Hom.StructureSheaf.compIso f b).inv

/-- The actual inverse image of the base de Rham complex. -/
abbrev inverseImageBaseComplex (f : X ⟶ Y) (b : Y ⟶ S) :=
  ((baseInverseImage f b).mapHomologicalComplex (up ℕ)).obj (complex b)

/-- Rebase the pulled-back ring map along the canonical composition isomorphism. -/
theorem pulledBaseSquare (f : X ⟶ Y) (b : Y ⟶ S) :
    CommSq (RingedSpace.Hom.StructureSheaf.compIso f b).hom
      (TopCat.Sheaf.DeRham.InverseImage.ringMap f.hom.base (structureMap b))
      (baseRingMap f b) (𝟙 (coefficients f)) :=
  ⟨by simp [baseRingMap]⟩

/-- Explicit reindexing of base forms. Only the given composition isomorphism is inverted. -/
def pulledBaseToBase (f : X ⟶ Y) (b : Y ⟶ S) :
    (SheafOfModules.RingedSite.DeRham.complexRestriction
      (RingedSpace.Hom.StructureSheaf.compIso f b).inv).obj
        (TopCat.Sheaf.DeRham.complex
          (TopCat.Sheaf.DeRham.InverseImage.ringMap f.hom.base (structureMap b))) ⟶
      baseForms f b :=
  (SheafOfModules.RingedSite.DeRham.complexRestriction
      (RingedSpace.Hom.StructureSheaf.compIso f b).inv).map
      (SheafOfModules.RingedSite.DeRham.map.{u, u}
        (J := Opens.grothendieckTopology X) (pulledBaseSquare f b)) ≫
    (SheafOfModules.RingedSite.DeRham.Restriction.Complex.compIso
      (RingedSpace.Hom.StructureSheaf.compIso f b).inv
      (RingedSpace.Hom.StructureSheaf.compIso f b).hom).hom.app (baseForms f b) ≫
    eqToHom (congrArg (fun a : coefficients (f ≫ b) ⟶ coefficients (f ≫ b) ↦
      (SheafOfModules.RingedSite.DeRham.complexRestriction.{u, u} a).obj (baseForms f b))
        (RingedSpace.Hom.StructureSheaf.compIso f b).inv_hom_id) ≫
    (SheafOfModules.RingedSite.DeRham.Restriction.Complex.idIso
      (coefficients (f ≫ b))).inv.app (baseForms f b)

/-- The canonical chain comparison from the literal module inverse image to `baseForms`. -/
def inverseImageBaseComparison (f : X ⟶ Y) (b : Y ⟶ S) :
    inverseImageBaseComplex f b ⟶ baseForms f b :=
  (SheafOfModules.RingedSite.DeRham.complexRestriction
      (RingedSpace.Hom.StructureSheaf.compIso f b).inv).map
      (TopCat.Sheaf.DeRham.InverseImage.comparison f.hom.base (structureMap b)) ≫
    pulledBaseToBase f b

/-- The specified inverse-image comparison identifies the two base-form models. -/
theorem inverseImageBaseComparison_isIso (f : X ⟶ Y) (b : Y ⟶ S) :
    IsIso (inverseImageBaseComparison f b) := sorry

/-- The literal `f⁻¹σ≥k Ω(Y/S)` maps to the truncation of the base-form model. -/
def inverseImageTruncationComparison (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    ((baseInverseImage f b).mapHomologicalComplex (up ℕ)).obj (brutal (complex b) k) ⟶
      brutal (baseForms f b) k :=
  brutalFunctorComparison (baseInverseImage f b) (complex b) k ≫
    brutalMap (inverseImageBaseComparison f b) k

/-- Truncating the specified inverse-image comparison still gives an isomorphism. -/
theorem inverseImageTruncationComparison_isIso
    (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    IsIso (inverseImageTruncationComparison f b k) := sorry

/-- Wedge whose first factor is literally the module inverse image of the truncated base
de Rham complex, rather than merely an isomorphic ring-sheaf model. -/
def inverseImageWedgeMap (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    HomologicalComplex.tensorObj
      (((baseInverseImage f b).mapHomologicalComplex (up ℕ)).obj (brutal (complex b) k))
      (complex (f ≫ b)) ⟶ complex (f ≫ b) :=
  HomologicalComplex.tensorHom (inverseImageTruncationComparison f b k) (𝟙 _) ≫
    wedgeMap f b k

/-- The literal inverse-image wedge has precisely the previously constructed image. -/
theorem inverseImageWedgeMap_image (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    imageSubobject (inverseImageWedgeMap f b k) = stage f b k := by
  letI := inverseImageTruncationComparison_isIso f b k
  let T := (curriedTensor (Modules (f ≫ b))).map₂HomologicalComplex (up ℕ) (up ℕ) (up ℕ)
  haveI : IsIso (HomologicalComplex.tensorHom
      (inverseImageTruncationComparison f b k) (𝟙 (complex (f ≫ b)))) := by
    change IsIso ((T.map (inverseImageTruncationComparison f b k)).app (complex (f ≫ b)))
    infer_instance
  exact imageSubobject_iso_comp _ _

/-- The base-form sheaf pushed forward as an `𝒪_Y`-module, retaining the top-ring scalars. -/
abbrev pushedBaseForm (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) : Y.Modules :=
  (SheafOfModules.pushforward
    (SheafOfModules.RingedSite.InverseImage.structureMap
      (J := Opens.grothendieckTopology Y) (K := Opens.grothendieckTopology X)
      (Opens.map f.hom.base) Y.sheaf)).obj
        (SheafOfModules.RingedSite.DeRham.form.{u, u} (baseRingMap f b) k)

/-- The function on forms given by the inverse-image adjunction unit, followed by the
same coefficient reindexing used by `inverseImageBaseComparison`. -/
def baseFormAdjointFunction (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) (U : (Opens Y)ᵒᵖ) :
    (form b k).val.obj U → (pushedBaseForm f b k).val.obj U :=
  fun x ↦ (SheafOfModules.RingedSite.DeRham.mapApp.{u, u} (pulledBaseSquare f b) k).val.app
    ((Opens.map f.hom.base).op.obj U)
    ((SheafOfModules.RingedSite.DeRham.comparisonAdjoint
      (J := Opens.grothendieckTopology Y) (K := Opens.grothendieckTopology X)
      (Opens.map f.hom.base) (structureMap b) k).val.app U x)

/-- The inverse-image formula on forms is linear over the top ring, not just over base scalars. -/
theorem baseFormAdjointFunction_smul (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ)
    (U : (Opens Y)ᵒᵖ) (r : Y.sheaf.obj.obj U) (x : (form b k).val.obj U) :
    baseFormAdjointFunction f b k U (r • x) = r • baseFormAdjointFunction f b k U x := sorry

/-- The top-ring-linear adjoint component of the base-form inverse-image comparison. -/
def baseFormAdjointApp (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) (U : (Opens Y)ᵒᵖ) :
    (form b k).val.obj U ⟶ (pushedBaseForm f b k).val.obj U :=
  ModuleCat.ofHom (X := (form b k).val.obj U) (Y := (pushedBaseForm f b k).val.obj U) {
    toFun := baseFormAdjointFunction f b k U
    map_add' := by
      intro x y
      let g := (SheafOfModules.RingedSite.DeRham.comparisonAdjoint
        (J := Opens.grothendieckTopology Y) (K := Opens.grothendieckTopology X)
        (Opens.map f.hom.base) (structureMap b) k).val.app U
      let h := (SheafOfModules.RingedSite.DeRham.mapApp.{u, u}
        (pulledBaseSquare f b) k).val.app ((Opens.map f.hom.base).op.obj U)
      change h.hom (g.hom (x + y)) = h.hom (g.hom x) + h.hom (g.hom y)
      rw [map_add, map_add]
    map_smul' := baseFormAdjointFunction_smul f b k U }

/-- The specified top-ring-linear components commute with restriction of sections. -/
theorem baseFormAdjointApp_naturality (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ)
    {U V : (Opens Y)ᵒᵖ} (i : U ⟶ V) :
    (form b k).val.map i ≫
        (ModuleCat.restrictScalars (((TopCat.Sheaf.ringSheafOfComm Y.sheaf).obj.map i).hom)).map
          (baseFormAdjointApp f b k V) =
      baseFormAdjointApp f b k U ≫ (pushedBaseForm f b k).val.map i := sorry

/-- The adjoint map of base forms, keeping their full `𝒪_Y`-module structure. -/
def baseFormAdjoint (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    form b k ⟶ pushedBaseForm f b k where
  val := { app := baseFormAdjointApp f b k
           naturality := baseFormAdjointApp_naturality f b k }

/-- The literal inverse image of the sheaf of base `k`-forms as a `B`-module. -/
abbrev inverseImageBaseForm (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) : Modules f :=
  (SheafOfModules.RingedSite.InverseImage.modulePullback
    (J := Opens.grothendieckTopology Y) (K := Opens.grothendieckTopology X)
    (Opens.map f.hom.base) Y.sheaf).obj (form b k)

/-- The canonical `B`-linear comparison, obtained by transposing the displayed formula. -/
def inverseImageBaseFormComparison (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    inverseImageBaseForm f b k ⟶
      SheafOfModules.RingedSite.DeRham.form.{u, u} (baseRingMap f b) k :=
  ((SheafOfModules.pullbackPushforwardAdjunction
    (SheafOfModules.RingedSite.InverseImage.structureMap
      (J := Opens.grothendieckTopology Y) (K := Opens.grothendieckTopology X)
      (Opens.map f.hom.base) Y.sheaf)).homEquiv _ _).symm (baseFormAdjoint f b k)

/-- Inverse image identifies base forms with forms of the inverse-image ring map,
also with their full intermediate-ring module structure. -/
theorem inverseImageBaseFormComparison_isIso (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    IsIso (inverseImageBaseFormComparison f b k) := sorry

/-- The literal `f⁻¹Ωᵏ(Y/S)[-k] ⊗_{f⁻¹𝒪_Y} Ω(X/Y)`, restricted to `p⁻¹𝒪_S`. -/
abbrev inverseImageRelativeTensorComplex (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :=
  (SheafOfModules.RingedSite.DeRham.complexRestriction (baseRingMap f b)).obj
    (HomologicalComplex.tensorObj
      ((HomologicalComplex.single (Modules f) (up ℕ) k).obj (inverseImageBaseForm f b k))
      (complex f))

/-- The actual wedge comparison from the literal relative tensor complex to the graded piece. -/
def inverseImageGradedComparison (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    inverseImageRelativeTensorComplex f b k ⟶ gradedPiece f b k :=
  (SheafOfModules.RingedSite.DeRham.complexRestriction (baseRingMap f b)).map
    (HomologicalComplex.tensorHom
      ((HomologicalComplex.single (Modules f) (up ℕ) k).map
        (inverseImageBaseFormComparison f b k)) (𝟙 (complex f))) ≫
    gradedComparison f b k

/-- Under split exactness of the cotangent sequence the specified literal comparison is invertible. -/
theorem inverseImageGradedComparison_isIso (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ)
    (h : StalkwiseSplitCotangent f b) : IsIso (inverseImageGradedComparison f b k) := by
  letI := inverseImageBaseFormComparison_isIso f b k
  letI := gradedComparison_isIso f b k h
  let T := (curriedTensor (Modules f)).map₂HomologicalComplex (up ℕ) (up ℕ) (up ℕ)
  haveI : IsIso (HomologicalComplex.tensorHom
      ((HomologicalComplex.single (Modules f) (up ℕ) k).map
        (inverseImageBaseFormComparison f b k)) (𝟙 (complex f))) := by
    change IsIso ((T.map ((HomologicalComplex.single (Modules f) (up ℕ) k).map
      (inverseImageBaseFormComparison f b k))).app (complex f))
    infer_instance
  dsimp only [inverseImageGradedComparison]
  infer_instance

/-- The literal graded identification; the inverse is the unique inverse of the specified wedge. -/
def inverseImageGradedIso (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ)
    (h : StalkwiseSplitCotangent f b) :
    inverseImageRelativeTensorComplex f b k ≅ gradedPiece f b k :=
  letI := inverseImageGradedComparison_isIso f b k h
  asIso (inverseImageGradedComparison f b k)

end InverseImage

end AlgebraicGeometry.RingedSpace.DeRham.RelativeFiltration
