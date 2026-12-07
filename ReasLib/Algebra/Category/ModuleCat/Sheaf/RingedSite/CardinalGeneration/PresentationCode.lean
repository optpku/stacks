module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.UniverseLift
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Small generator and relation codes

Generators are labelled by a subset of `C × κ.out`, not by an arbitrary type.
Over `X`, a basis element is a labelled generator over `U` together with an
arrow `X ⟶ U`. Coefficients belong to `R(X)`. Relations are a restriction-stable
submodule of this explicit free presheaf; there is no bound on the number of
relations. Decoding takes its cokernel and then sheafifies. In particular no
target module sheaf or presentation of that target is an input to decoding.

The covering code below removes repeated charts and reindexes each retained
generating family by a subset of the actual representative `κ.out`. Its
evaluation map uses restrictions of these sections, and its kernel gives a
presentation code. Comparison of the reconstructed sheaf with the original
sheaf is a separate theorem, not an input to this construction.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

universe u v w

namespace SheafOfModules.RingedSite.CardinalGeneration

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}} {κ : Cardinal.{w}}

/-- Generator labels in the fixed cardinal representative at each site object. -/
abbrev GeneratorLabels (C : Type u) (κ : Cardinal.{w}) := C → Set κ.out

omit [Category.{v} C] in
/-- Each object's generator labels have the required cardinal bound. -/
theorem generatorLabels_bound (G : GeneratorLabels C κ) (U : C) :
    Cardinal.mk (G U) ≤ κ := by
  simpa only [Cardinal.mk_out] using
    (Cardinal.mk_le_of_injective (f := fun i : G U => i.val) Subtype.val_injective)

/-- A basis vector at `X`: a labelled generator over `U` and an arrow `X ⟶ U`. -/
abbrev Basis (G : GeneratorLabels C κ) (X : Cᵒᵖ) :=
  Σ U : C, (G U) × (X.unop ⟶ U)

/-- Restrict a basis vector by composing its site arrow. -/
def restrictBasis (G : GeneratorLabels C κ) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (b : Basis G X) : Basis G Y :=
  ⟨b.1, b.2.1, f.unop ≫ b.2.2⟩

/-- Restrict coefficients by the ring map, and basis labels by composition. -/
def restrictFree (G : GeneratorLabels C κ) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (Basis G X →₀ R.obj.obj X) →ₛₗ[(R.obj.map f).hom]
      (Basis G Y →₀ R.obj.obj Y) :=
  (Finsupp.lmapDomain _ _ (restrictBasis G f)).comp
    (Finsupp.mapRange.linearMap (R.obj.map f).hom.toSemilinearMap)

@[simp]
theorem restrictFree_single (G : GeneratorLabels C κ) {X Y : Cᵒᵖ}
    (f : X ⟶ Y) (b : Basis G X) (r : R.obj.obj X) :
    restrictFree (R := R) G f (Finsupp.single b r) =
      Finsupp.single (restrictBasis G f b) (R.obj.map f r) := by
  simp [restrictFree, Finsupp.lmapDomain_apply]

/-- The free presheaf on the site-labelled generators, in the joint universe. -/
def freePresheaf (G : GeneratorLabels C κ) : PresheafOfModules.{max u v w} R.obj where
  obj X := ModuleCat.of _ (Basis G X →₀ R.obj.obj X)
  map f := ModuleCat.semilinearMapAddEquiv _ _ _ (restrictFree G f)
  map_id X := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro b
    apply LinearMap.ext_ring
    change restrictFree G (𝟙 X) (Finsupp.single b 1) = Finsupp.single b 1
    simp [restrictBasis]
  map_comp {X Y Z} f g := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro b
    apply LinearMap.ext_ring
    change restrictFree G (f ≫ g) (Finsupp.single b 1) =
      restrictFree G g (restrictFree G f (Finsupp.single b 1))
    simp [restrictBasis, Category.assoc]

/-- Evaluate the free presheaf at a specified family of sections. -/
def freeHom (G : GeneratorLabels C κ) (N : PresheafOfModules.{max u v w} R.obj)
    (s : ∀ U, G U → N.obj (op U)) : freePresheaf G ⟶ N where
  app X := ModuleCat.ofHom (Finsupp.linearCombination (R.obj.obj X)
    (fun b : Basis G X => N.map b.2.2.op (s b.1 b.2.1)))
  naturality {X Y} f := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro b
    apply LinearMap.ext_ring
    change Finsupp.linearCombination (R.obj.obj Y)
      (fun c : Basis G Y => N.map c.2.2.op (s c.1 c.2.1))
      (restrictFree G f (Finsupp.single b 1)) =
      N.map f (Finsupp.linearCombination (R.obj.obj X)
        (fun c : Basis G X => N.map c.2.2.op (s c.1 c.2.1)) (Finsupp.single b 1))
    simp only [restrictFree_single, map_one, Finsupp.linearCombination_single, one_smul]
    change N.map (b.2.2.op ≫ f) (s b.1 b.2.1) =
      N.map f (N.map b.2.2.op (s b.1 b.2.1))
    exact N.map_comp_apply b.2.2.op f (s b.1 b.2.1)

@[simp]
theorem freeHom_single (G : GeneratorLabels C κ)
    (N : PresheafOfModules.{max u v w} R.obj) (s : ∀ U, G U → N.obj (op U))
    (X : Cᵒᵖ) (b : Basis G X) (r : R.obj.obj X) :
    (freeHom G N s).app X (Finsupp.single b r) =
      r • N.map b.2.2.op (s b.1 b.2.1) :=
  Finsupp.linearCombination_single _ _ _

/-- A covering without repeated objects, with bounded generator labels.
The covering certificate is a property; all stored data lie in the joint universe. -/
structure GeneratorCover (J : GrothendieckTopology C) (κ : Cardinal.{w}) where
  charts : Set C
  coversTop : J.CoversTop (fun U : charts => U.val)
  labels : GeneratorLabels C κ
  supported : ∀ U, U ∉ charts → labels U = ∅

set_option backward.isDefEq.respectTransparency false in
/-- Finite linear combinations of a fixed family of global generators,
with coefficientwise restriction. -/
def sectionFree (I : Type w) : PresheafOfModules.{w} R.obj where
  obj X := ModuleCat.of _ (I →₀ R.obj.obj X)
  map f := ModuleCat.semilinearMapAddEquiv _ _ _
    (Finsupp.mapRange.linearMap (R.obj.map f).hom.toSemilinearMap)
  map_id X := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    change Finsupp.mapRange.linearMap (R.obj.map (𝟙 X)).hom.toSemilinearMap
      (Finsupp.single i 1) = Finsupp.single i 1
    simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    change Finsupp.mapRange.linearMap (R.obj.map (f ≫ g)).hom.toSemilinearMap
      (Finsupp.single i 1) =
      Finsupp.mapRange.linearMap (R.obj.map g).hom.toSemilinearMap
        (Finsupp.mapRange.linearMap (R.obj.map f).hom.toSemilinearMap
          (Finsupp.single i 1))
    simp

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate finite linear combinations in the supplied global sections. -/
def sectionEvaluation {M : SheafOfModules.{w} R} {I : Type w}
    (s : I → M.sections) : sectionFree (R := R) I ⟶ M.val where
  app X := ModuleCat.ofHom (Finsupp.linearCombination (R.obj.obj X) (fun i => (show M.val.obj X from (s i).val X)))
  naturality {X Y} f := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    change Finsupp.linearCombination (R.obj.obj Y) (fun j => (show M.val.obj Y from (s j).val Y))
      (Finsupp.mapRange.linearMap (R.obj.map f).hom.toSemilinearMap
        (Finsupp.single i 1)) =
      M.val.map f (Finsupp.linearCombination (R.obj.obj X) (fun j => (show M.val.obj X from (s j).val X))
        (Finsupp.single i 1))
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      map_one, Finsupp.linearCombination_single, one_smul]
    change (R.obj.map f).hom 1 • (show M.val.obj Y from (s i).val Y) =
      M.val.map f (show M.val.obj X from (s i).val X)
    rw [map_one, one_smul]
    exact ((s i).property f).symm

@[simp]
theorem sectionEvaluation_single {M : SheafOfModules.{w} R} {I : Type w}
    (s : I → M.sections) (X : Cᵒᵖ) (i : I) (r : R.obj.obj X) :
    (sectionEvaluation s).app X (Finsupp.single i r) =
      r • (show M.val.obj X from (s i).val X) :=
  Finsupp.linearCombination_single _ _ _

section GlobalGenerators

variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

set_option backward.isDefEq.respectTransparency false in
/-- The finite-combination evaluation of generating sections is locally
surjective. Its associated sheaf map is epi by the defining free-sheaf epi;
no pointwise surjectivity of either evaluation is assumed. -/
theorem sectionEvaluation_isLocallySurjective {M : SheafOfModules.{w} R}
    (σ : M.GeneratingSections) :
    PresheafOfModules.IsLocallySurjective J (sectionEvaluation σ.s) := by
  let P := sectionFree (R := R) σ.I
  let a := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  let e : (PresheafOfModules.sheafification (𝟙 R.obj)).obj P ⟶ M :=
    (a.homEquiv P M).symm (sectionEvaluation σ.s)
  haveI : Epi e := by
    constructor
    intro N g h he
    apply (cancel_epi σ.π).mp
    apply N.freeHomEquiv.injective
    funext i
    have h' := congrArg (a.homEquiv P N) he
    rw [a.homEquiv_naturality_right, a.homEquiv_naturality_right] at h'
    dsimp [e] at h'
    rw [Equiv.apply_symm_apply] at h'
    simp only [freeHomEquiv_comp_apply, GeneratingSections.π, Equiv.apply_symm_apply]
    apply Subtype.ext
    funext X
    have hi := congrArg (fun k => k.app X (Finsupp.single i 1)) h'
    change g.val.app X ((sectionEvaluation σ.s).app X (Finsupp.single i 1)) =
      h.val.app X ((sectionEvaluation σ.s).app X (Finsupp.single i 1)) at hi
    rw [sectionEvaluation_single, one_smul] at hi
    exact hi
  letI := UniverseLift.FixedCoefficients.isLocallySurjective_of_epi R e
  have hf : a.unit.app P ≫ e.val = sectionEvaluation σ.s :=
    (a.homEquiv P M).apply_symm_apply _
  letI : PresheafOfModules.IsLocallySurjective J (a.unit.app P) := by
    change Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P.presheaf)
    infer_instance
  rw [← hf]
  change Presheaf.IsLocallySurjective J
    ((PresheafOfModules.toPresheaf R.obj).map (a.unit.app P) ≫
      (PresheafOfModules.toPresheaf R.obj).map e.val)
  infer_instance

end GlobalGenerators

section LocalGenerators

variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {M : SheafOfModules.{w} R} (q : M.LocalGeneratorsData.{u})

namespace LocalGeneratorEncoding

/-- Keep one occurrence of each chart, using its proved range membership.
Only an index of the supplied family is selected, never a new sheaf or an isomorphism. -/
def chartIndex (U : Set.range q.X) : q.I := U.property.choose

theorem chartIndex_spec (U : Set.range q.X) : q.X (chartIndex q U) = U.val :=
  U.property.choose_spec

/-- Transport the entire chosen generating family to the retained site object. -/
def chartGenerators (U : Set.range q.X) : (M.over U.val).GeneratingSections :=
  (chartIndex_spec q U) ▸ q.generators (chartIndex q U)

theorem chartGenerators_bound
    (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ) (U : Set.range q.X) :
    Cardinal.mk (chartGenerators q U).I ≤ κ := by
  have transport : ∀ (A B : C) (e : A = B) (g : (M.over A).GeneratingSections),
      Cardinal.mk (e ▸ g : (M.over B).GeneratingSections).I = Cardinal.mk g.I := by
    intro A B e g
    subst B
    rfl
  rw [chartGenerators, transport]
  exact hq (chartIndex q U)

/-- The cardinal inequality supplies an actual embedding in `κ.out`.
The existence proof is `Cardinal.le_def`, with no admitted obligation. -/
def labelEmbedding (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ)
    (U : Set.range q.X) : (chartGenerators q U).I ↪ κ.out :=
  Classical.choice ((Cardinal.le_def _ _).mp (by
    simpa only [Cardinal.mk_out] using chartGenerators_bound q hq U))

/-- Labels exist only on retained charts and are exactly the embedding's range. -/
def labels (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ) : GeneratorLabels C κ :=
  fun U => {a | ∃ h : U ∈ Set.range q.X, ∃ j : (chartGenerators q ⟨U, h⟩).I,
    labelEmbedding q hq ⟨U, h⟩ j = a}

/-- Decode a label using its range-membership witness. -/
def labelIndex (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ)
    (U : Set.range q.X) (a : labels q hq U.val) : (chartGenerators q U).I :=
  a.property.choose_spec.choose

theorem labelIndex_spec (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ)
    (U : Set.range q.X) (a : labels q hq U.val) :
    labelEmbedding q hq U (labelIndex q hq U a) = a.val :=
  a.property.choose_spec.choose_spec

/-- Encoding and decoding are inverse, including when the original family has
repeated sections. Labels distinguish indices, not values of sections. -/
def labelEquiv (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ)
    (U : Set.range q.X) : (chartGenerators q U).I ≃ labels q hq U.val where
  toFun j := ⟨labelEmbedding q hq U j, U.property, j, rfl⟩
  invFun := labelIndex q hq U
  left_inv j := (labelEmbedding q hq U).injective (labelIndex_spec q hq U _)
  right_inv a := Subtype.ext (labelIndex_spec q hq U a)

/-- The labelled family itself is a generating family, with the original
local epimorphism factored through the relabelling map. -/
def reindexedChartGenerators
    (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ) (U : Set.range q.X) :
    (M.over U.val).GeneratingSections where
  I := labels q hq U.val
  s a := (chartGenerators q U).s ((labelEquiv q hq U).symm a)
  epi := by
    let σ := chartGenerators q U
    let e := labelEquiv q hq U
    let s := fun a => σ.s (e.symm a)
    have h : SheafOfModules.freeMap e ≫ (M.over U.val).freeHomEquiv.symm s = σ.π := by
      apply (M.over U.val).freeHomEquiv.injective
      funext j
      simp only [freeHomEquiv_comp_apply, freeHomEquiv_freeMap, Function.comp_apply]
      rw [sectionsMap_freeHomEquiv_symm_freeSection]
      simp [s, GeneratingSections.π]
    exact epi_of_epi_fac h

/-- Compression does not change the covering sieve, even for repeated charts. -/
theorem coveringSieve_eq (X : C) :
    Sieve.ofObjects (fun U : Set.range q.X => U.val) X = Sieve.ofObjects q.X X := by
  ext Y f
  constructor
  · rintro ⟨U, ⟨g⟩⟩
    obtain ⟨i, hi⟩ := U.property
    exact ⟨i, ⟨g ≫ eqToHom hi.symm⟩⟩
  · rintro ⟨i, ⟨g⟩⟩
    exact ⟨⟨q.X i, i, rfl⟩, ⟨g⟩⟩

/-- Local generator data with no repeated charts. The retained families are
still generating families, rather than merely bounded lists of sections. -/
def compressedData : M.LocalGeneratorsData.{u} where
  I := Set.range q.X
  X := Subtype.val
  coversTop X := by rw [coveringSieve_eq q X]; exact q.coversTop X
  generators := chartGenerators q

theorem compressedData_injective : Function.Injective (compressedData q).X :=
  Subtype.val_injective

theorem compressedData_bound (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ)
    (U : (compressedData q).I) : Cardinal.mk ((compressedData q).generators U).I ≤ κ :=
  chartGenerators_bound q hq U

/-- Local generator data whose chart type is a subset of `C` and whose
individual generator types are the actual subsets of `κ.out` encoded above. -/
def labeledData (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ) :
    M.LocalGeneratorsData.{u} where
  I := Set.range q.X
  X := Subtype.val
  coversTop X := by rw [coveringSieve_eq q X]; exact q.coversTop X
  generators := reindexedChartGenerators q hq

@[simp]
theorem labeledData_generators_I
    (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ) (U : Set.range q.X) :
    ((labeledData q hq).generators U).I = labels q hq U.val := rfl

/-- The actual small covering and generator data associated to `q`. -/
def generatorCover (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ) :
    GeneratorCover J κ where
  charts := Set.range q.X
  coversTop X := by rw [coveringSieve_eq q X]; exact q.coversTop X
  labels := labels q hq
  supported U h := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact h ha.choose

/-- Read a retained generator as an ordinary section at its chart. -/
def generatorSection (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ)
    (U : C) (a : labels q hq U) : M.val.obj (op U) :=
  ((chartGenerators q ⟨U, a.property.choose⟩).s
    (labelIndex q hq ⟨U, a.property.choose⟩ a)).val (op (Over.mk (𝟙 U)))

/-- Reindexing recovers exactly the chosen generating section. -/
@[simp]
theorem generatorSection_labelEquiv (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ)
    (U : Set.range q.X) (j : (chartGenerators q U).I) :
    generatorSection q hq U.val (labelEquiv q hq U j) =
      ((chartGenerators q U).s j).val (op (Over.mk (𝟙 U.val))) := by
  change ((chartGenerators q U).s ((labelEquiv q hq U).symm
    (labelEquiv q hq U j))).val _ = _
  rw [Equiv.symm_apply_apply]

/-- The encoded section has the same restriction as the entire original
slice section. Thus labelling respects all arrows into a retained chart. -/
theorem generatorSection_restriction
    (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ)
    (U : Set.range q.X) (j : (chartGenerators q U).I) {X : C} (f : X ⟶ U.val) :
    M.val.map f.op (generatorSection q hq U.val (labelEquiv q hq U j)) =
      ((chartGenerators q U).s j).val (op (Over.mk f)) := by
  rw [generatorSection_labelEquiv]
  let a : Over.mk f ⟶ Over.mk (𝟙 U.val) := Over.homMk f (by exact Category.comp_id f)
  exact ((chartGenerators q U).s j).property a.op

/-- The original presheaf with its section carriers explicitly lifted to the
joint universe. Restrictions are the original restrictions wrapped in `ULift`. -/
abbrev liftedPresheaf : PresheafOfModules.{max u v w} R.obj :=
  PresheafOfModules.UniverseLift.obj.{w, w, max u v} R.obj M.val

/-- The specified generating morphism: a basis vector is sent to the
restriction of its labelled local section, with the same coefficient. -/
def generatingMap (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ) :
    freePresheaf (labels q hq) ⟶ liftedPresheaf (M := M) :=
  freeHom (labels q hq) (liftedPresheaf (M := M))
    (fun U a => ULift.up (generatorSection q hq U a))

@[simp]
theorem generatingMap_single (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ)
    (X : Cᵒᵖ) (b : Basis (labels q hq) X) (r : R.obj.obj X) :
    (generatingMap q hq).app X (Finsupp.single b r) =
      ULift.up (r • M.val.map b.2.2.op (generatorSection q hq b.1 b.2.1)) := by
  rw [generatingMap, freeHom_single]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A finite combination on a retained chart is sent to the same section
by the site-labelled evaluation. The arrow in each basis vector records its
actual restriction to the current object. -/
theorem generatingMap_chartCombination
    (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ)
    (U : Set.range q.X) {X : C} (f : X ⟶ U.val)
    (l : (chartGenerators q U).I →₀ R.obj.obj (op X)) :
    (generatingMap q hq).app (op X)
        (Finsupp.lmapDomain (R.obj.obj (op X)) (R.obj.obj (op X))
          (fun j => (⟨U.val, labelEquiv q hq U j, f⟩ : Basis (labels q hq) (op X))) l) =
      ULift.up ((sectionEvaluation (chartGenerators q U).s).app (op (Over.mk f)) l) := by
  have h : ((generatingMap q hq).app (op X)).hom.comp
      (Finsupp.lmapDomain (R.obj.obj (op X)) (R.obj.obj (op X))
        (fun j => (⟨U.val, labelEquiv q hq U j, f⟩ : Basis (labels q hq) (op X)))) =
      (ULift.moduleEquiv.symm.toLinearMap).comp
        ((sectionEvaluation (chartGenerators q U).s).app (op (Over.mk f))).hom := by
    apply Finsupp.lhom_ext'
    intro j
    apply LinearMap.ext_ring
    change (generatingMap q hq).app (op X)
        (Finsupp.mapDomain
          (fun j => (⟨U.val, labelEquiv q hq U j, f⟩ : Basis (labels q hq) (op X)))
          (Finsupp.single j 1)) =
      ULift.up ((sectionEvaluation (chartGenerators q U).s).app
        (op (Over.mk f)) (Finsupp.single j 1))
    rw [Finsupp.mapDomain_single, generatingMap_single, sectionEvaluation_single,
      one_smul, one_smul]
    exact congrArg ULift.up (generatorSection_restriction q hq U j f)
  exact LinearMap.congr_fun h l

set_option backward.isDefEq.respectTransparency false in
/-- The specified evaluation map is locally surjective: local generation is
sheaf generation, so pointwise surjectivity is neither asserted nor needed.
Local lifts are combined using the covering of the terminal object. -/
theorem generatingMap_isLocallySurjective
    (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ) :
    PresheafOfModules.IsLocallySurjective J (generatingMap q hq) := by
  constructor
  intro X y
  have hcover : Sieve.ofObjects (fun U : Set.range q.X => U.val) X ∈ J X := by
    rw [coveringSieve_eq q X]
    exact q.coversTop X
  apply J.transitive hcover
  rintro Y f ⟨U, ⟨g⟩⟩
  let σ := chartGenerators q U
  let s : (M.over U.val).val.obj (op (Over.mk g)) := M.val.map f.op y.down
  letI := sectionEvaluation_isLocallySurjective σ
  have hs := Presheaf.imageSieve_mem (J.over U.val)
    ((PresheafOfModules.toPresheaf (R.over U.val).obj).map (sectionEvaluation σ.s)) s
  rw [GrothendieckTopology.mem_over_iff] at hs
  refine J.superset_covering ?_ hs
  change (Presheaf.imageSieve
    ((PresheafOfModules.toPresheaf (R.over U.val).obj).map
      (sectionEvaluation σ.s)) s).functorPushforward (Over.forget U.val) ≤ _
  rw [Sieve.functorPushforward_le_iff_le_functorPullback]
  rintro Z t ⟨l, hl⟩
  refine ⟨Finsupp.lmapDomain (R.obj.obj (op Z.left)) (R.obj.obj (op Z.left))
    (fun j => (⟨U.val, labelEquiv q hq U j, Z.hom⟩ :
      Basis (labels q hq) (op Z.left))) l, ?_⟩
  change (generatingMap q hq).app (op Z.left)
      (Finsupp.lmapDomain (R.obj.obj (op Z.left)) (R.obj.obj (op Z.left))
        (fun j => (⟨U.val, labelEquiv q hq U j, Z.hom⟩ :
          Basis (labels q hq) (op Z.left))) l) =
    ULift.up (M.val.map (t.left ≫ f).op y.down)
  rw [generatingMap_chartCombination]
  change (sectionEvaluation σ.s).app (op Z) l =
    (M.over U.val).val.map t.op s at hl
  change ULift.up ((sectionEvaluation σ.s).app (op Z) l) =
    ULift.up (M.val.map (t.left ≫ f).op y.down)
  rw [hl]
  exact congrArg ULift.up (M.val.map_comp_apply f.op t.left.op y.down).symm

end LocalGeneratorEncoding
end LocalGenerators

/-- A small presentation code. Relations are submodules, so arbitrary ideals
and arbitrarily many relations are allowed even for `κ = 1`. -/
structure PresentationCode (R : Sheaf J RingCat.{w}) (κ : Cardinal.{w}) where
  generators : GeneratorLabels C κ
  relations : (freePresheaf (R := R) generators).Submodule

namespace PresentationCode

/-- Encode the actual kernel of a specified map out of the explicit free
presheaf. The target is used only here, and is not retained by the code. -/
def ofMap (G : GeneratorLabels C κ)
    {N : PresheafOfModules.{max u v w} R.obj} (π : freePresheaf G ⟶ N) :
    PresentationCode R κ where
  generators := G
  relations :=
    { obj X := LinearMap.ker (π.app X).hom
      map f := by
        intro x hx
        change (π.app _) ((freePresheaf G).map f x) = 0
        rw [PresheafOfModules.naturality_apply]
        change (π.app _) x = 0 at hx
        rw [hx]
        exact map_zero (N.map f).hom }

@[simp]
theorem ofMap_relations (G : GeneratorLabels C κ)
    {N : PresheafOfModules.{max u v w} R.obj} (π : freePresheaf G ⟶ N)
    (X : Cᵒᵖ) :
    (ofMap G π).relations.obj X = LinearMap.ker (π.app X).hom := rfl

section LocalGenerators

variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Encode local generators and their actual relations, without requesting an
external presentation map. Cover compression is `LocalGeneratorEncoding.generatorCover`. -/
def ofLocalGenerators {M : SheafOfModules.{w} R} (q : M.LocalGeneratorsData.{u})
    (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ) : PresentationCode R κ :=
  ofMap (LocalGeneratorEncoding.labels q hq) (LocalGeneratorEncoding.generatingMap q hq)

@[simp]
theorem ofLocalGenerators_relations {M : SheafOfModules.{w} R}
    (q : M.LocalGeneratorsData.{u}) (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ)
    (X : Cᵒᵖ) :
    (ofLocalGenerators q hq).relations.obj X =
      LinearMap.ker ((LocalGeneratorEncoding.generatingMap q hq).app X).hom := rfl

end LocalGenerators

/-- The explicitly constructed ambient free presheaf. -/
abbrev free (P : PresentationCode R κ) := freePresheaf (R := R) P.generators

/-- The actual relation inclusion. -/
abbrev relationMap (P : PresentationCode R κ) := P.relations.ι

/-- The quotient presheaf, before imposing the covering relations by sheafification. -/
def quotient (P : PresentationCode R κ) : PresheafOfModules.{max u v w} R.obj :=
  cokernel P.relationMap

/-- The canonical quotient map. -/
abbrev quotientMap (P : PresentationCode R κ) : P.free ⟶ P.quotient :=
  cokernel.π P.relationMap

@[reassoc (attr := simp)]
theorem relationMap_quotientMap (P : PresentationCode R κ) :
    P.relationMap ≫ P.quotientMap = 0 := cokernel.condition _

/-- Descend a map precisely when it kills the encoded relations. -/
def desc (P : PresentationCode R κ) {N : PresheafOfModules.{max u v w} R.obj}
    (f : P.free ⟶ N) (h : P.relationMap ≫ f = 0) : P.quotient ⟶ N :=
  cokernel.desc P.relationMap f h

@[reassoc (attr := simp)]
theorem quotientMap_desc (P : PresentationCode R κ)
    {N : PresheafOfModules.{max u v w} R.obj}
    (f : P.free ⟶ N) (h : P.relationMap ≫ f = 0) :
    P.quotientMap ≫ P.desc f h = f := cokernel.π_desc _ _ _

@[ext]
theorem quotient_hom_ext (P : PresentationCode R κ)
    {N : PresheafOfModules.{max u v w} R.obj} (f g : P.quotient ⟶ N)
    (h : P.quotientMap ≫ f = P.quotientMap ≫ g) : f = g :=
  coequalizer.hom_ext h

/-- The specified map kills exactly the kernel relations used in its code. -/
theorem ofMap_relationMap_comp (G : GeneratorLabels C κ)
    {N : PresheafOfModules.{max u v w} R.obj} (π : freePresheaf G ⟶ N) :
    (ofMap G π).relationMap ≫ π = 0 := by
  ext X x
  exact x.property

/-- The comparison is anchored to the original specified map, not an arbitrary
isomorphism with the target. No surjectivity or inverse is used to define it. -/
def ofMapComparison (G : GeneratorLabels C κ)
    {N : PresheafOfModules.{max u v w} R.obj} (π : freePresheaf G ⟶ N) :
    (ofMap G π).quotient ⟶ N :=
  (ofMap G π).desc π (ofMap_relationMap_comp G π)

@[reassoc (attr := simp)]
theorem quotientMap_ofMapComparison (G : GeneratorLabels C κ)
    {N : PresheafOfModules.{max u v w} R.obj} (π : freePresheaf G ⟶ N) :
    (ofMap G π).quotientMap ≫ ofMapComparison G π = π :=
  (ofMap G π).quotientMap_desc π _

set_option backward.isDefEq.respectTransparency false in
/-- The encoded relation inclusion has the kernel universal property, pointwise. -/
def ofMapKernelIsLimit (G : GeneratorLabels C κ)
    {N : PresheafOfModules.{max u v w} R.obj} (π : freePresheaf G ⟶ N) :
    IsLimit (KernelFork.ofι (ofMap G π).relationMap (ofMap_relationMap_comp G π)) := by
  apply KernelFork.IsLimit.ofι'
  intro A k hk
  refine ⟨{
    app X := ModuleCat.ofHom {
      toFun x := ⟨k.app X x, ?_⟩
      map_add' x y := Subtype.ext (map_add (k.app X).hom x y)
      map_smul' r x := Subtype.ext (map_smul (k.app X).hom r x) }
    naturality := ?_ }, ?_⟩
  · exact congrArg (fun f => f.app X x) hk
  · intro X Y f
    ext x
    apply Subtype.ext
    exact PresheafOfModules.naturality_apply k f x
  · ext X x
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Before sheafification, quotienting by the actual kernel embeds in the target. -/
theorem ofMapComparison_mono (G : GeneratorLabels C κ)
    {N : PresheafOfModules.{max u v w} R.obj} (π : freePresheaf G ⟶ N) :
    Mono (ofMapComparison G π) := by
  let S := ShortComplex.mk (ofMap G π).relationMap π (ofMap_relationMap_comp G π)
  exact (S.exact_of_f_is_kernel (ofMapKernelIsLimit G π)).mono_cokernelDesc

section Sheafification

variable [HasWeakSheafify J AddCommGrpCat.{max u v w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]

/-- Reconstruct the whole module sheaf using the topology of the site. -/
def reconstructed (P : PresentationCode R κ) : SheafOfModules.{max u v w} R :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).obj P.quotient

/-- The canonical map from the quotient to its sheafification. -/
def toReconstructed (P : PresentationCode R κ) :
    P.quotient ⟶ (SheafOfModules.forget R ⋙
      PresheafOfModules.restrictScalars (𝟙 R.obj)).obj P.reconstructed :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P.quotient

/-- Reconstruction has the usual sheafification universal property. -/
def reconstructedHomEquiv (P : PresentationCode R κ)
    (N : SheafOfModules.{max u v w} R) :
    (P.reconstructed ⟶ N) ≃
      (P.quotient ⟶ (SheafOfModules.forget R ⋙
        PresheafOfModules.restrictScalars (𝟙 R.obj)).obj N) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ _

/-- Sheafify the canonical quotient comparison and compose with the sheafification counit. -/
def ofMapReconstructedComparison (G : GeneratorLabels C κ)
    (N : SheafOfModules.{max u v w} R)
    (π : freePresheaf G ⟶ N.val) : (ofMap G π).reconstructed ⟶ N :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).map (ofMapComparison G π) ≫
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app N

/-- The comparison is sheafification of the quotient embedding followed by the counit. -/
theorem ofMapReconstructedComparison_eq (G : GeneratorLabels C κ)
    (N : SheafOfModules.{max u v w} R) (π : freePresheaf G ⟶ N.val) :
    ofMapReconstructedComparison G N π =
      (PresheafOfModules.sheafification (𝟙 R.obj)).map (ofMapComparison G π) ≫
        (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app N := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The original sheafified evaluation factors through the specified comparison. -/
@[reassoc]
theorem quotientMap_ofMapReconstructedComparison (G : GeneratorLabels C κ)
    (N : SheafOfModules.{max u v w} R) (π : freePresheaf G ⟶ N.val) :
    (PresheafOfModules.sheafification (𝟙 R.obj)).map (ofMap G π).quotientMap ≫
      ofMapReconstructedComparison G N π =
        (PresheafOfModules.sheafification (𝟙 R.obj)).map π ≫
          (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app N := by
  rw [ofMapReconstructedComparison_eq, ← Category.assoc, ← Functor.map_comp,
    quotientMap_ofMapComparison]

variable [HasSheafify J AddCommGrpCat.{max u v w}]

set_option backward.isDefEq.respectTransparency false in
/-- The kernel quotient reconstructs a sheaf whenever the sheafified evaluation is epi. -/
theorem ofMapReconstructedComparison_isIso (G : GeneratorLabels C κ)
    (N : SheafOfModules.{max u v w} R) (π : freePresheaf G ⟶ N.val)
    (hπ : Epi ((PresheafOfModules.sheafification (𝟙 R.obj)).map π ≫
      (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app N)) :
    IsIso (ofMapReconstructedComparison G N π) := by
  letI := ofMapComparison_mono G π
  haveI : Mono (ofMapReconstructedComparison G N π) := by
    rw [ofMapReconstructedComparison_eq]
    infer_instance
  letI := hπ
  haveI : Epi (ofMapReconstructedComparison G N π) :=
    epi_of_epi_fac (quotientMap_ofMapReconstructedComparison G N π)
  exact isIso_of_mono_of_epi _

/-- The inverse is the unique inverse of the canonical kernel-quotient comparison. -/
def ofMapReconstructedIso (G : GeneratorLabels C κ)
    (N : SheafOfModules.{max u v w} R) (π : freePresheaf G ⟶ N.val)
    (hπ : Epi ((PresheafOfModules.sheafification (𝟙 R.obj)).map π ≫
      (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app N)) :
    (ofMap G π).reconstructed ≅ N := by
  letI := ofMapReconstructedComparison_isIso G N π hπ
  exact asIso (ofMapReconstructedComparison G N π)

@[simp]
theorem ofMapReconstructedIso_hom (G : GeneratorLabels C κ)
    (N : SheafOfModules.{max u v w} R) (π : freePresheaf G ⟶ N.val)
    (hπ : Epi ((PresheafOfModules.sheafification (𝟙 R.obj)).map π ≫
      (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app N)) :
    (ofMapReconstructedIso G N π hπ).hom = ofMapReconstructedComparison G N π := rfl

section LocalGenerators

variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {M : SheafOfModules.{w} R} (q : M.LocalGeneratorsData.{u})
    (hq : ∀ i, Cardinal.mk (q.generators i).I ≤ κ)

/-- The actual fixed-coefficient lift of the original module sheaf. -/
abbrev liftedSheaf (M : SheafOfModules.{w} R) : SheafOfModules.{max u v w} R :=
  (UniverseLift.FixedCoefficients.functor.{w, w, max u v} R).obj M

/-- The global sheaf evaluation is the transpose of the specified
site-labelled presheaf evaluation. -/
def localGeneratingEvaluation :
    (PresheafOfModules.sheafification (𝟙 R.obj)).obj
      (freePresheaf (LocalGeneratorEncoding.labels q hq)) ⟶ liftedSheaf M :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).map
      (LocalGeneratorEncoding.generatingMap q hq) ≫
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app (liftedSheaf M)

set_option backward.isDefEq.respectTransparency false in
/-- Transposing the sheaf evaluation recovers exactly the original
site-labelled presheaf evaluation. -/
@[reassoc]
theorem unit_localGeneratingEvaluation :
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app
        (freePresheaf (LocalGeneratorEncoding.labels q hq)) ≫
      (localGeneratingEvaluation q hq).val = LocalGeneratorEncoding.generatingMap q hq :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _
    (liftedSheaf M)).apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
/-- CoversTop and each local generator epi imply epi after sheafification.
The presheaf evaluation is only locally surjective. -/
theorem localGeneratingEvaluation_epi : Epi (localGeneratingEvaluation q hq) := by
  let a := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  have hf : a.unit.app (freePresheaf (LocalGeneratorEncoding.labels q hq)) ≫
      (localGeneratingEvaluation q hq).val =
        LocalGeneratorEncoding.generatingMap q hq :=
    unit_localGeneratingEvaluation q hq
  letI := LocalGeneratorEncoding.generatingMap_isLocallySurjective q hq
  letI : PresheafOfModules.IsLocallySurjective J
      (localGeneratingEvaluation q hq).val :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac J
      (congrArg (PresheafOfModules.toPresheaf R.obj).map hf)
  haveI : Sheaf.IsLocallySurjective
      ((SheafOfModules.toSheaf R).map (localGeneratingEvaluation q hq)) :=
    inferInstanceAs (PresheafOfModules.IsLocallySurjective J
      (localGeneratingEvaluation q hq).val)
  exact (SheafOfModules.toSheaf R).epi_of_epi_map inferInstance

/-- The code constructed from the supplied local generators reconstructs
the original module sheaf in the joint section universe. -/
def localGeneratorsReconstructedIso :
    (ofLocalGenerators q hq).reconstructed ≅ liftedSheaf M :=
  ofMapReconstructedIso (LocalGeneratorEncoding.labels q hq) (liftedSheaf M)
    (LocalGeneratorEncoding.generatingMap q hq) (localGeneratingEvaluation_epi q hq)

/-- Reconstruction is anchored to the specified kernel-quotient comparison. -/
@[simp]
theorem localGeneratorsReconstructedIso_hom :
    (localGeneratorsReconstructedIso q hq).hom =
      ofMapReconstructedComparison (LocalGeneratorEncoding.labels q hq)
        (liftedSheaf M) (LocalGeneratorEncoding.generatingMap q hq) := rfl

end LocalGenerators

end Sheafification
end PresentationCode
end SheafOfModules.RingedSite.CardinalGeneration
