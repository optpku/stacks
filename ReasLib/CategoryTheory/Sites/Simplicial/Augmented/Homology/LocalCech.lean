module

public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.CategoryTheory.Sites.Sheafification.FreeAbelian
public import ReasLib.CategoryTheory.Sites.Sheafification.LocalExactness
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Čech augmentations with weak sheafification

The Čech object and its free abelian sheaf augmentation require only weak
sheafification. A specified section gives an explicit contraction. Separately,
a lift of a section of the target gives a contraction of the corresponding
fibre of the Čech object. No global section is selected from local surjectivity.

Finite target supports give common covering sieves. Specified lifts on such
an arrow define prepend operators on the entire free abelian section nerve.
The constructions implement the sectionwise steps of Stacks, Tag 01GC.
Local exactness is transported to the sheaf complex by the named weak
sheafification bridge in `Sheafification.LocalExactness`.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialPresheaf.Homology.LocalCech

open AlgebraicTopology Limits Opposite
open scoped Simplicial

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable {P Q : Cᵒᵖ ⥤ Type w} (p : P ⟶ Q)

local instance : HasZeroObject (Sheaf J AddCommGrpCat.{w}) :=
  hasZeroObject_of_hasTerminal_object

/-- The actual iterated-fibre-product Čech object, with its given augmentation. -/
abbrev cech : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w) :=
  (Arrow.mk p).augmentedCechNerve

/-- Degreewise free abelian sheafification of the Čech augmentation. -/
abbrev augmented : SimplicialObject.Augmented (Sheaf J AddCommGrpCat.{w}) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj J.freeAbelianSheafFunctor).obj
    (cech p)

/-- The alternating-face complex, defined without any exactness hypothesis. -/
abbrev complex : ChainComplex (Sheaf J AddCommGrpCat.{w}) ℕ :=
  (alternatingFaceMapComplex _).obj (augmented J p).left

/-- The canonical augmentation to the free abelian sheaf on the target. -/
def augmentation : complex J p ⟶ (ChainComplex.single₀ _).obj (J.freeAbelianSheaf Q) :=
  AlternatingFaceMapComplex.ε.app (augmented J p)

@[simp]
theorem complex_X (n : ℕ) :
    (complex J p).X n = J.freeAbelianSheaf ((Arrow.mk p).cechNerve.obj (op ⦋n⦌)) := rfl

/-- The differential uses the face maps of the specified iterated fibre products. -/
theorem complex_d (n : ℕ) :
    (complex J p).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        J.freeAbelianSheafFunctor.map ((Arrow.mk p).cechNerve.δ i) := by
  rw [alternatingFaceMapComplex_obj_d]
  rfl

@[simp]
theorem augmentation_f_zero :
    (augmentation J p).f 0 =
      J.freeAbelianSheafFunctor.map ((cech p).hom.app (op ⦋0⦌)) := by
  simp [augmentation, augmented]
  rfl

/-- A specified section, rather than an existence witness, supplies the contraction. -/
def extraDegeneracy (s : SplitEpi p) :
    SimplicialObject.Augmented.ExtraDegeneracy (augmented J p) :=
  (Arrow.AugmentedCechNerve.extraDegeneracy (Arrow.mk p) s).map
    J.freeAbelianSheafFunctor

/-- The extra degeneracy is a right inverse to the zeroth face map. -/
theorem contraction_face_zero (s : SplitEpi p) (n : ℕ) :
    (extraDegeneracy J p s).s n ≫ (augmented J p).left.δ 0 = 𝟙 _ :=
  (extraDegeneracy J p s).s_comp_δ₀ n

/-- The remaining face identities give cancellation in the alternating sum. -/
theorem contraction_face_succ (s : SplitEpi p) (n : ℕ) (i : Fin (n + 2)) :
    (extraDegeneracy J p s).s (n + 1) ≫ (augmented J p).left.δ i.succ =
      (augmented J p).left.δ i ≫ (extraDegeneracy J p s).s n :=
  (extraDegeneracy J p s).s_comp_δ n i

/-- Explicit chain contraction of a split Čech augmentation, valid with weak sheafification. -/
def contraction (s : SplitEpi p) :
    HomotopyEquiv (complex J p) ((ChainComplex.single₀ _).obj (J.freeAbelianSheaf Q)) :=
  (extraDegeneracy J p s).homotopyEquiv

@[simp]
theorem contraction_hom (s : SplitEpi p) :
    (contraction J p s).hom = augmentation J p := rfl

/-- The homotopy is calculated from minus the extra degeneracy in each degree. -/
theorem contraction_homotopy (s : SplitEpi p) (n : ℕ) :
    (contraction J p s).homotopyHomInvId.hom n (n + 1) =
      -(extraDegeneracy J p s).s n := by
  simp [contraction, SimplicialObject.Augmented.ExtraDegeneracy.homotopyEquiv]

end CategoryTheory.SimplicialPresheaf.Homology.LocalCech

namespace CategoryTheory.SimplicialPresheaf.Homology.LocalCech.Fibre

open AlgebraicTopology Limits Opposite
open scoped Simplicial

variable {A B : Type w} (f : A → B) (b : B)

/-- The fibre over a specified target section. -/
abbrev obj := {a : A // f a = b}

/-- The Čech nerve of this arrow consists of tuples in the fibre over `b`. -/
def toPoint : (obj f b : Type w) ⟶ (PUnit.{w + 1} : Type w) :=
  TypeCat.ofHom (fun _ ↦ PUnit.unit)

/-- The inclusion of this fibre into the original arrow. Applying
`Arrow.mapAugmentedCechNerve` embeds its tuple nerve into the original Čech nerve. -/
def inclusion : Arrow.mk (toPoint f b) ⟶ Arrow.mk (TypeCat.ofHom f) :=
  Arrow.homMk (TypeCat.ofHom Subtype.val) (TypeCat.ofHom (fun _ ↦ b)) (by
    ext x
    exact x.property)

/-- An actual lift supplies a section; no choice function is involved. -/
def split (a : A) (ha : f a = b) : SplitEpi (toPoint f b) where
  section_ := TypeCat.ofHom (fun _ ↦ ⟨a, ha⟩)
  id := by ext x

/-- The local lift prepends a vertex to every tuple in the fibre. -/
def extraDegeneracy (a : A) (ha : f a = b) :
    SimplicialObject.Augmented.ExtraDegeneracy (Arrow.mk (toPoint f b)).augmentedCechNerve :=
  Arrow.AugmentedCechNerve.extraDegeneracy _ (split f b a ha)

/-- Free abelianization of this explicit fibre contraction. -/
def contraction (a : A) (ha : f a = b) :=
  ((extraDegeneracy f b a ha).map AddCommGrpCat.free).homotopyEquiv

/-- Every fibre with a given lift has a quasi-isomorphic free abelian augmentation. -/
theorem augmentation_quasiIso (a : A) (ha : f a = b) :
    QuasiIso (contraction f b a ha).hom :=
  (contraction f b a ha).quasiIso_hom

/-- Positive exactness of the free abelian fibre complex, including degree one. -/
theorem exactAt_succ (a : A) (ha : f a = b) (n : ℕ) :
    ((alternatingFaceMapComplex AddCommGrpCat.{w}).obj
      ((Arrow.mk (toPoint f b)).cechNerve ⋙ AddCommGrpCat.free)).ExactAt (n + 1) := by
  letI := augmentation_quasiIso f b a ha
  exact (exactAt_iff_of_quasiIsoAt
    (contraction f b a ha).hom (n + 1)).mpr
      (ChainComplex.exactAt_succ_single_obj _ n)

/-- The specified augmentation induces an isomorphism on zeroth homology. -/
theorem homology_zero_isIso (a : A) (ha : f a = b) :
    IsIso (HomologicalComplex.homologyMap (contraction f b a ha).hom 0) := by
  letI := augmentation_quasiIso f b a ha
  infer_instance

end CategoryTheory.SimplicialPresheaf.Homology.LocalCech.Fibre

namespace CategoryTheory.SimplicialPresheaf.Homology.LocalCech

open Opposite

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {P Q : Cᵒᵖ ⥤ Type w} (p : P ⟶ Q)

/-- The sieve on which a target section admits actual lifts is covering. Together
with `Fibre.contraction`, each such lift gives a free abelian fibre contraction.
The lifts are left as explicit arguments, rather than chosen globally. -/
theorem liftingSieve_mem [Presheaf.IsLocallySurjective J p] {U : C} (b : Q.obj (op U)) :
    Presheaf.imageSieve p b ∈ J U :=
  Presheaf.imageSieve_mem J p b

end CategoryTheory.SimplicialPresheaf.Homology.LocalCech

namespace CategoryTheory.SimplicialPresheaf.Homology.LocalCech

open Opposite

variable {C : Type u} [Category.{v} C]
variable {P Q : Cᵒᵖ ⥤ Type w} (p : P ⟶ Q)

/-- An actual lift on a member of the covering sieve gives the fibre contraction
there. The lift and its equation are arguments of the data, not existential choices. -/
def localFibreContraction {U V : C} (b : Q.obj (op U)) (g : V ⟶ U)
    (a : P.obj (op V)) (ha : p.app (op V) a = Q.map g.op b) :=
  Fibre.contraction (p.app (op V)) (Q.map g.op b) a ha

end CategoryTheory.SimplicialPresheaf.Homology.LocalCech

section FiniteSupportCalculation

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CategoryTheory.SimplicialPresheaf.Homology.LocalCech.Fibre

open Limits Opposite
open scoped Simplicial

variable {A B : Type w} (f : A → B) (b : B)

/-- A simplex of the original nerve whose augmentation is the specified target. -/
abbrev simplexFibre (n : ℕ) :=
  {x : (Arrow.mk (TypeCat.ofHom f)).cechNerve.obj (op ⦋n⦌) //
    (WidePullback.base (fun _ : Fin (n + 1) ↦ TypeCat.ofHom f)) x = b}

/-- The fibre square maps its nerve into the whole target fibre, not merely
into the ambient nerve. -/
def simplexInclusion (n : ℕ) :
    (Arrow.mk (toPoint f b)).cechNerve.obj (op ⦋n⦌) → simplexFibre f b n :=
  fun x ↦ ⟨(Arrow.mapCechNerve (inclusion f b)).app (op ⦋n⦌) x, by
    have h := WidePullback.lift_base (fun _ : Fin (n + 1) ↦ TypeCat.ofHom f)
      (WidePullback.base (fun _ : Fin (n + 1) ↦ toPoint f b) ≫
        (inclusion f b).right)
      (fun i ↦ WidePullback.π (fun _ : Fin (n + 1) ↦ toPoint f b) i ≫
        (inclusion f b).left)
      (fun i ↦ by
        ext x
        exact (WidePullback.π (fun _ : Fin (n + 1) ↦ toPoint f b) i x).property)
    exact ConcreteCategory.congr_hom h x⟩

/-- Recover all vertices of a simplex in the target fibre. The inverse is
constructed by the wide-pullback universal property, with no chosen lift. -/
def simplexRetraction (n : ℕ) :
    (simplexFibre f b n : Type w) ⟶ (Arrow.mk (toPoint f b)).cechNerve.obj (op ⦋n⦌) :=
  WidePullback.lift (arrows := fun _ : Fin (n + 1) ↦ toPoint f b)
    (TypeCat.ofHom (fun _ : simplexFibre f b n ↦ PUnit.unit))
    (fun i ↦ TypeCat.ofHom (fun x : simplexFibre f b n ↦
      ⟨WidePullback.π (fun _ : Fin (n + 1) ↦ TypeCat.ofHom f) i x.val, by
        have h := ConcreteCategory.congr_hom
          (WidePullback.π_arrow (fun _ : Fin (n + 1) ↦ TypeCat.ofHom f) i) x.val
        exact h.trans x.property⟩))
    (fun i ↦ by ext x)

/-- The retraction keeps each vertex of the original simplex. -/
@[simp]
theorem simplexRetraction_vertex (n : ℕ) (i : Fin (n + 1))
    (x : simplexFibre f b n) :
    (WidePullback.π (fun _ : Fin (n + 1) ↦ toPoint f b) i
      (simplexRetraction f b n x)).val =
      WidePullback.π (fun _ : Fin (n + 1) ↦ TypeCat.ofHom f) i x.val := by
  have h := WidePullback.lift_π (fun _ : Fin (n + 1) ↦ toPoint f b)
    (TypeCat.ofHom (fun _ : simplexFibre f b n ↦ PUnit.unit))
    (fun j ↦ TypeCat.ofHom (fun y : simplexFibre f b n ↦
      ⟨WidePullback.π (fun _ : Fin (n + 1) ↦ TypeCat.ofHom f) j y.val, by
        exact (ConcreteCategory.congr_hom
          (WidePullback.π_arrow (fun _ : Fin (n + 1) ↦ TypeCat.ofHom f) j)
          y.val).trans y.property⟩))
    (fun j ↦ by ext y) i
  exact congrArg Subtype.val (ConcreteCategory.congr_hom h x)

/-- The inclusion forgets the fibre condition on each vertex. -/
@[simp]
theorem simplexInclusion_vertex (n : ℕ) (i : Fin (n + 1))
    (x : (Arrow.mk (toPoint f b)).cechNerve.obj (op ⦋n⦌)) :
    WidePullback.π (fun _ : Fin (n + 1) ↦ TypeCat.ofHom f) i
      (simplexInclusion f b n x).val =
      (WidePullback.π (fun _ : Fin (n + 1) ↦ toPoint f b) i x).val := by
  have h := WidePullback.lift_π (fun _ : Fin (n + 1) ↦ TypeCat.ofHom f)
    (WidePullback.base (fun _ : Fin (n + 1) ↦ toPoint f b) ≫
      (inclusion f b).right)
    (fun j ↦ WidePullback.π (fun _ : Fin (n + 1) ↦ toPoint f b) j ≫
      (inclusion f b).left)
    (fun j ↦ by
      ext y
      exact (WidePullback.π (fun _ : Fin (n + 1) ↦ toPoint f b) j y).property) i
  exact ConcreteCategory.congr_hom h x

/-- Recovering the fibre vertices of the inclusion returns the original simplex. -/
theorem simplexRetraction_inclusion (n : ℕ)
    (x : (Arrow.mk (toPoint f b)).cechNerve.obj (op ⦋n⦌)) :
    simplexRetraction f b n (simplexInclusion f b n x) = x := by
  apply Types.limit_ext
  intro j
  cases j with
  | none =>
    change WidePullback.base (fun _ : Fin (n + 1) ↦ toPoint f b) _ =
      WidePullback.base (fun _ : Fin (n + 1) ↦ toPoint f b) _
    exact Subsingleton.elim _ _
  | some i =>
    apply Subtype.ext
    change (WidePullback.π (fun _ : Fin (n + 1) ↦ toPoint f b) i
      (simplexRetraction f b n (simplexInclusion f b n x))).val =
      (WidePullback.π (fun _ : Fin (n + 1) ↦ toPoint f b) i x).val
    rw [simplexRetraction_vertex, simplexInclusion_vertex]

/-- Every simplex over `b` comes from the nerve of the actual fibre. -/
theorem simplexInclusion_retraction (n : ℕ) (x : simplexFibre f b n) :
    simplexInclusion f b n (simplexRetraction f b n x) = x := by
  apply Subtype.ext
  apply Types.limit_ext
  intro j
  cases j with
  | none =>
    change WidePullback.base (fun _ : Fin (n + 1) ↦ TypeCat.ofHom f)
      (simplexInclusion f b n (simplexRetraction f b n x)).val =
      WidePullback.base (fun _ : Fin (n + 1) ↦ TypeCat.ofHom f) x.val
    exact (simplexInclusion f b n (simplexRetraction f b n x)).property.trans
      x.property.symm
  | some i =>
    change WidePullback.π (fun _ : Fin (n + 1) ↦ TypeCat.ofHom f) i
      (simplexInclusion f b n (simplexRetraction f b n x)).val =
      WidePullback.π (fun _ : Fin (n + 1) ↦ TypeCat.ofHom f) i x.val
    rw [simplexInclusion_vertex, simplexRetraction_vertex]

/-- The canonical fibre square identifies its nerve with the whole fibre in
all degrees, including degree zero. Both functions are explicit. -/
def simplexEquiv (n : ℕ) :
    (Arrow.mk (toPoint f b)).cechNerve.obj (op ⦋n⦌) ≃ simplexFibre f b n where
  toFun := simplexInclusion f b n
  invFun := simplexRetraction f b n
  left_inv := simplexRetraction_inclusion f b n
  right_inv := simplexInclusion_retraction f b n

/-- The entire Čech degree is the disjoint union of the degrees of the
actual fibres. Empty fibres contribute no simplices. -/
def degreeEquiv (n : ℕ) :
    (Σ b : B, (Arrow.mk (toPoint f b)).cechNerve.obj (op ⦋n⦌)) ≃
      (Arrow.mk (TypeCat.ofHom f)).cechNerve.obj (op ⦋n⦌) :=
  (Equiv.sigmaCongrRight (fun b ↦ simplexEquiv f b n)).trans
    (Equiv.sigmaFiberEquiv
      (WidePullback.base (fun _ : Fin (n + 1) ↦ TypeCat.ofHom f)))

/-- The decomposition into actual fibres respects every simplicial map,
in particular all faces and degeneracies. -/
theorem degreeEquiv_naturality {m n : ℕ} (θ : op ⦋m⦌ ⟶ op ⦋n⦌)
    (x : (Arrow.mk (toPoint f b)).cechNerve.obj (op ⦋m⦌)) :
    degreeEquiv f n ⟨b, (Arrow.mk (toPoint f b)).cechNerve.map θ x⟩ =
      (Arrow.mk (TypeCat.ofHom f)).cechNerve.map θ (degreeEquiv f m ⟨b, x⟩) := by
  change (Arrow.mapCechNerve (inclusion f b)).app (op ⦋n⦌)
      ((Arrow.mk (toPoint f b)).cechNerve.map θ x) =
    (Arrow.mk (TypeCat.ofHom f)).cechNerve.map θ
      ((Arrow.mapCechNerve (inclusion f b)).app (op ⦋m⦌) x)
  exact ConcreteCategory.congr_hom ((Arrow.mapCechNerve (inclusion f b)).naturality θ) x

/-- Equality of fibre-labelled tuples can be checked on the target and the
underlying vertices, without manipulating dependent transports. -/
theorem tuple_ext {n : ℕ} {x y : Σ b : B, Fin (n + 1) → obj f b}
    (hb : x.1 = y.1) (hv : ∀ i, (x.2 i).1 = (y.2 i).1) : x = y := by
  rcases x with ⟨b, x⟩
  rcases y with ⟨c, y⟩
  dsimp only at hb
  subst c
  congr 1
  funext i
  exact Subtype.ext (hv i)

/-- Reindex vertices of a target-labelled tuple. -/
def tupleMap {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (x : Σ b : B, Fin (n + 1) → obj f b) :
    Σ b : B, Fin (m + 1) → obj f b :=
  ⟨x.1, fun i ↦ x.2 (θ.toOrderHom i)⟩

end CategoryTheory.SimplicialPresheaf.Homology.LocalCech.Fibre

namespace CategoryTheory.SimplicialPresheaf.Homology.LocalCech

open Limits Opposite
open scoped Simplicial

attribute [local instance] Classical.propDecidable

variable {C : Type u} [Category.{v} C]
variable {P Q : Cᵒᵖ ⥤ Type w} (p : P ⟶ Q)

/-- Finite intersection of the actual lifting sieves. This includes the empty
family, whose common lifting sieve is the maximal sieve. -/
def commonLiftingSieve {U : C} (T : Finset (Q.obj (op U))) : Sieve U :=
  T.inf (Presheaf.imageSieve p)

@[simp]
theorem commonLiftingSieve_apply {U V : C} (T : Finset (Q.obj (op U))) (g : V ⟶ U) :
    commonLiftingSieve p T g ↔ ∀ b ∈ T, ∃ a, p.app (op V) a = Q.map g.op b := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [commonLiftingSieve]
  | @insert b T hb ih =>
    simp only [commonLiftingSieve, Finset.inf_insert, Sieve.inter_apply,
      Finset.forall_mem_insert]
    exact and_congr Iff.rfl ih

/-- The membership interface of the original common-refinement construction. -/
theorem mem_commonLiftingSieve {U V : C} (T : Finset (Q.obj (op U))) (g : V ⟶ U) :
    commonLiftingSieve p T g ↔ ∀ b ∈ T, ∃ a, p.app (op V) a = Q.map g.op b :=
  commonLiftingSieve_apply p T g

/-- Only local surjectivity, and no sheafification assumption, is needed for
simultaneous lifting of a finite family of targets. -/
theorem commonLiftingSieve_mem (J : GrothendieckTopology C)
    [Presheaf.IsLocallySurjective J p] {U : C} (T : Finset (Q.obj (op U))) :
    commonLiftingSieve p T ∈ J U := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa [commonLiftingSieve] using J.top_mem U
  | @insert b T hb ih =>
    simpa [commonLiftingSieve, Finset.inf_insert] using
      J.intersection_covering (Presheaf.imageSieve_mem J p b) ih

/-- The actual sections of the nerve of the presheaf morphism. -/
abbrev sectionDegree (U : C) (n : ℕ) :=
  ((Arrow.mk p).cechNerve.obj (op ⦋n⦌)).obj (op U)

/-- The diagram of sections of the specified wide pullback. -/
abbrev sectionDiagram (U : C) (n : ℕ) :=
  (WidePullbackShape.wideCospan Q (fun _ : Fin (n + 1) ↦ P) (fun _ ↦ p)) ⋙
    (evaluation _ _).obj (op U)

/-- Evaluation of the actual limiting cone remains limiting. -/
def sectionLimit (U : C) (n : ℕ) :=
  isLimitOfPreserves ((evaluation Cᵒᵖ (Type w)).obj (op U))
    (limit.isLimit (WidePullbackShape.wideCospan Q
      (fun _ : Fin (n + 1) ↦ P) (fun _ ↦ p)))

/-- A section of the wide-cospan diagram is exactly a target-labelled tuple.
Both directions are explicit, with no selection of representatives. -/
def sectionTupleEquiv (U : C) (n : ℕ) :
    (sectionDiagram p U n).sections ≃
      Σ b : Q.obj (op U), Fin (n + 1) → Fibre.obj (p.app (op U)) b where
  toFun s := ⟨s.1 none, fun i ↦ ⟨s.1 (some i), s.2 (WidePullbackShape.Hom.term i)⟩⟩
  invFun x := ⟨fun j ↦ match j with
    | none => x.1
    | some i => (x.2 i).1, by
      intro j k h
      cases h with
      | id j => cases j <;> rfl
      | term i => exact (x.2 i).2⟩
  left_inv s := by
    apply Subtype.ext
    funext j
    cases j <;> rfl
  right_inv x := by
    apply Fibre.tuple_ext (p.app (op U)) rfl
    intro i
    rfl

/-- The entire section nerve decomposes into its target fibres. The inverse
uses the universal property of the evaluated limiting cone. -/
def sectionDegreeEquiv (U : C) (n : ℕ) :
    sectionDegree p U n ≃ Σ b : Q.obj (op U), Fin (n + 1) → Fibre.obj (p.app (op U)) b :=
  (Types.isLimitEquivSections (sectionLimit p U n)).trans (sectionTupleEquiv p U n)

/-- The target coordinate is the given augmentation. -/
theorem sectionDegreeEquiv_target (U : C) (n : ℕ) (x : sectionDegree p U n) :
    (sectionDegreeEquiv p U n x).1 =
      (((cech p).hom.app (op ⦋n⦌)).app (op U)) x := rfl

/-- Every vertex coordinate is the corresponding projection of the actual limit. -/
theorem sectionDegreeEquiv_vertex (U : C) (n : ℕ) (x : sectionDegree p U n)
    (i : Fin (n + 1)) :
    ((sectionDegreeEquiv p U n x).2 i).1 =
      (WidePullback.π (fun _ : Fin (n + 1) ↦ p) i).app (op U) x := rfl

/-- Computing a coordinate after assembling a tuple avoids dependent casts. -/
@[simp]
theorem sectionDegreeEquiv_symm_vertex (U : C) (n : ℕ)
    (x : Σ b : Q.obj (op U), Fin (n + 1) → Fibre.obj (p.app (op U)) b)
    (i : Fin (n + 1)) :
    ((sectionDegreeEquiv p U n ((sectionDegreeEquiv p U n).symm x)).2 i).1 =
      (x.2 i).1 :=
  congrArg (fun y : Σ b : Q.obj (op U),
    Fin (n + 1) → Fibre.obj (p.app (op U)) b ↦ (y.2 i).1)
      ((sectionDegreeEquiv p U n).apply_symm_apply x)

/-- The sectionwise decomposition respects all simplex operators. -/
theorem sectionDegreeEquiv_naturality (U : C) {m n : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : sectionDegree p U n) :
    sectionDegreeEquiv p U m (((Arrow.mk p).cechNerve.map θ.op).app (op U) x) =
      Fibre.tupleMap (p.app (op U)) θ (sectionDegreeEquiv p U n x) := by
  apply Fibre.tuple_ext (p.app (op U))
  · change (sectionDegreeEquiv p U m _).1 = (sectionDegreeEquiv p U n x).1
    rw [sectionDegreeEquiv_target, sectionDegreeEquiv_target]
    have h := WidePullback.lift_base (fun _ : Fin (m + 1) ↦ p)
      (WidePullback.base (fun _ : Fin (n + 1) ↦ p))
      (fun i ↦ WidePullback.π (fun _ : Fin (n + 1) ↦ p) (θ.toOrderHom i))
      (fun i ↦ by simp)
    exact ConcreteCategory.congr_hom (congr_app h (op U)) x
  · intro i
    change ((sectionDegreeEquiv p U m _).2 i).1 =
      ((sectionDegreeEquiv p U n x).2 (θ.toOrderHom i)).1
    rw [sectionDegreeEquiv_vertex, sectionDegreeEquiv_vertex]
    have h := WidePullback.lift_π (fun _ : Fin (m + 1) ↦ p)
      (WidePullback.base (fun _ : Fin (n + 1) ↦ p))
      (fun i ↦ WidePullback.π (fun _ : Fin (n + 1) ↦ p) (θ.toOrderHom i))
      (fun i ↦ by simp) i
    exact ConcreteCategory.congr_hom (congr_app h (op U)) x

/-- Target coordinates commute with restriction on the site. -/
theorem sectionDegreeEquiv_target_restrict {U V : C} (g : V ⟶ U)
    (n : ℕ) (x : sectionDegree p U n) :
    (sectionDegreeEquiv p V n (((Arrow.mk p).cechNerve.obj (op ⦋n⦌)).map g.op x)).1 =
      Q.map g.op (sectionDegreeEquiv p U n x).1 := by
  rw [sectionDegreeEquiv_target, sectionDegreeEquiv_target]
  convert (ConcreteCategory.congr_hom (((cech p).hom.app (op ⦋n⦌)).naturality g.op) x)
      using 1 <;>
    simp [ConcreteCategory.comp_apply, cech, Arrow.augmentedCechNerve, Arrow.cechNerve]

/-- Vertex coordinates commute with restriction on the site. -/
theorem sectionDegreeEquiv_vertex_restrict {U V : C} (g : V ⟶ U)
    (n : ℕ) (x : sectionDegree p U n) (i : Fin (n + 1)) :
    ((sectionDegreeEquiv p V n
      (((Arrow.mk p).cechNerve.obj (op ⦋n⦌)).map g.op x)).2 i).1 =
      P.map g.op ((sectionDegreeEquiv p U n x).2 i).1 := by
  rw [sectionDegreeEquiv_vertex, sectionDegreeEquiv_vertex]
  convert (ConcreteCategory.congr_hom
    ((WidePullback.π (fun _ : Fin (n + 1) ↦ p) i).naturality g.op) x) using 1 <;>
    simp [ConcreteCategory.comp_apply, Arrow.cechNerve]

/-- The free abelian group on the entire section nerve, with finite support. -/
abbrev sectionChains (U : C) (n : ℕ) := FreeAbelianGroup (sectionDegree p U n)

/-- Actual restriction of chains, before sheafification. -/
def restrictChains {U V : C} (g : V ⟶ U) (n : ℕ) :
    sectionChains p U n →+ sectionChains p V n :=
  FreeAbelianGroup.map (((Arrow.mk p).cechNerve.obj (op ⦋n⦌)).map g.op)

/-- The alternating-face boundary on the entire nerve, before sheafification. -/
def sectionBoundary (U : C) (n : ℕ) : sectionChains p U (n + 1) →+ sectionChains p U n :=
  FreeAbelianGroup.lift (fun x ↦ ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    FreeAbelianGroup.of ((((Arrow.mk p).cechNerve.δ i).app (op U)) x))

/-- The canonical alternating-face complex of free abelian presheaves. -/
abbrev presheafComplex : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj
    ((Arrow.mk p).cechNerve ⋙ FreeAbelianPresheaf.functor)

/-- The explicit boundary is the differential of the actual linearized nerve. -/
theorem sectionBoundary_eq (U : C) (n : ℕ) :
    sectionBoundary p U n = (((presheafComplex p).d (n + 1) n).app (op U)).hom := by
  rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d]
  change sectionBoundary p U n =
    (AddCommGrpCat.homAddEquiv (M := AddCommGrpCat.of (sectionChains p U (n + 1)))
      (N := AddCommGrpCat.of (sectionChains p U n))) _
  simp only [AlgebraicTopology.AlternatingFaceMapComplex.objD,
    NatTrans.app_sum, NatTrans.app_zsmul, map_sum, map_zsmul]
  ext x
  simp [sectionBoundary, AddMonoidHom.finsetSum_apply]
  rfl

/-- The specified zeroth augmentation, before sheafification. -/
def sectionAugmentation (U : C) : sectionChains p U 0 →+ FreeAbelianGroup (Q.obj (op U)) :=
  FreeAbelianGroup.map (((cech p).hom.app (op ⦋0⦌)).app (op U))

/-- Targets of the generators in a chain's support, rather than the support of
its augmentation (where cancellation could hide required targets). -/
def targetSupport {U : C} {n : ℕ} (z : sectionChains p U n) : Finset (Q.obj (op U)) :=
  z.support.image (fun x ↦ (sectionDegreeEquiv p U n x).1)

@[simp]
theorem targetSupport_zero (U : C) (n : ℕ) :
    targetSupport p (0 : sectionChains p U n) = ∅ := by
  simp [targetSupport, FreeAbelianGroup.support_zero]

/-- Prepend the explicitly supplied lift to a restricted tuple in a target
fibre. The target family is finite; no lift outside that family is requested. -/
def localPrepend {U V : C} (g : V ⟶ U) (T : Finset (Q.obj (op U)))
    (a : T → P.obj (op V)) (ha : ∀ b, p.app (op V) (a b) = Q.map g.op b.1)
    (n : ℕ) (x : sectionDegree p U n)
    (hx : (sectionDegreeEquiv p U n x).1 ∈ T) : sectionDegree p V (n + 1) :=
  (sectionDegreeEquiv p V (n + 1)).symm
    ⟨Q.map g.op (sectionDegreeEquiv p U n x).1,
      Fin.cons ⟨a ⟨_, hx⟩, ha ⟨_, hx⟩⟩ (fun i ↦
        ⟨P.map g.op ((sectionDegreeEquiv p U n x).2 i).1, by
          rw [← ConcreteCategory.comp_apply, p.naturality]
          exact congrArg (Q.map g.op) ((sectionDegreeEquiv p U n x).2 i).2⟩)⟩

@[simp]
theorem sectionFace_target (U : C) (n : ℕ) (i : Fin (n + 2))
    (x : sectionDegree p U (n + 1)) :
    (sectionDegreeEquiv p U n (((Arrow.mk p).cechNerve.δ i).app (op U) x)).1 =
      (sectionDegreeEquiv p U (n + 1) x).1 :=
  congrArg Sigma.fst (sectionDegreeEquiv_naturality p U (SimplexCategory.δ i) x)

@[simp]
theorem sectionFace_vertex (U : C) (n : ℕ) (i : Fin (n + 2))
    (x : sectionDegree p U (n + 1)) (j : Fin (n + 1)) :
    ((sectionDegreeEquiv p U n (((Arrow.mk p).cechNerve.δ i).app (op U) x)).2 j).1 =
      ((sectionDegreeEquiv p U (n + 1) x).2 (i.succAbove j)).1 := by
  exact congrArg (fun y : Σ b : Q.obj (op U),
    Fin (n + 1) → Fibre.obj (p.app (op U)) b ↦ (y.2 j).1)
      (sectionDegreeEquiv_naturality p U (SimplexCategory.δ i) x)

/-- Deleting the prepended vertex recovers the restricted original simplex. -/
@[simp]
theorem localPrepend_face_zero {U V : C} (g : V ⟶ U)
    (T : Finset (Q.obj (op U))) (a : T → P.obj (op V))
    (ha : ∀ b, p.app (op V) (a b) = Q.map g.op b.1)
    (n : ℕ) (x : sectionDegree p U n) (hx : (sectionDegreeEquiv p U n x).1 ∈ T) :
    (((Arrow.mk p).cechNerve.δ 0).app (op V)) (localPrepend p g T a ha n x hx) =
      (((Arrow.mk p).cechNerve.obj (op ⦋n⦌)).map g.op) x := by
  apply (sectionDegreeEquiv p V n).injective
  apply Fibre.tuple_ext (p.app (op V))
  · rw [sectionFace_target]
    simp only [localPrepend, sectionDegreeEquiv_symm_vertex, Equiv.apply_symm_apply]
    exact (sectionDegreeEquiv_target_restrict p g n x).symm
  · intro i
    rw [sectionFace_vertex]
    simp only [localPrepend, sectionDegreeEquiv_symm_vertex, Equiv.apply_symm_apply, Fin.zero_succAbove, Fin.cons_succ]
    exact (sectionDegreeEquiv_vertex_restrict p g n x i).symm

/-- Deleting any other vertex commutes with prepending the same specified lift. -/
@[simp]
theorem localPrepend_face_succ {U V : C} (g : V ⟶ U)
    (T : Finset (Q.obj (op U))) (a : T → P.obj (op V))
    (ha : ∀ b, p.app (op V) (a b) = Q.map g.op b.1)
    (n : ℕ) (x : sectionDegree p U (n + 1))
    (hx : (sectionDegreeEquiv p U (n + 1) x).1 ∈ T) (i : Fin (n + 2)) :
    (((Arrow.mk p).cechNerve.δ i.succ).app (op V))
        (localPrepend p g T a ha (n + 1) x hx) =
      localPrepend p g T a ha n (((Arrow.mk p).cechNerve.δ i).app (op U) x)
        (by simpa only [sectionFace_target] using hx) := by
  apply (sectionDegreeEquiv p V (n + 1)).injective
  apply Fibre.tuple_ext (p.app (op V))
  · rw [sectionFace_target]
    simp only [localPrepend, sectionDegreeEquiv_symm_vertex, Equiv.apply_symm_apply, sectionFace_target]
  · intro j
    rw [sectionFace_vertex]
    simp only [localPrepend, sectionDegreeEquiv_symm_vertex, Equiv.apply_symm_apply]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.succ_succAbove_zero, Fin.cons_zero]
      apply congrArg a
      apply Subtype.ext
      exact (sectionFace_target p U n i x).symm
    | succ j => simp only [Fin.succ_succAbove_succ, Fin.cons_succ, sectionFace_vertex]

/-- In degree zero the other face is precisely the supplied augmentation lift. -/
@[simp]
theorem localPrepend_face_one {U V : C} (g : V ⟶ U)
    (T : Finset (Q.obj (op U))) (a : T → P.obj (op V))
    (ha : ∀ b, p.app (op V) (a b) = Q.map g.op b.1)
    (x : sectionDegree p U 0) (hx : (sectionDegreeEquiv p U 0 x).1 ∈ T) :
    (((Arrow.mk p).cechNerve.δ (1 : Fin 2)).app (op V))
        (localPrepend p g T a ha 0 x hx) =
      (sectionDegreeEquiv p V 0).symm
        ⟨Q.map g.op (sectionDegreeEquiv p U 0 x).1,
          fun _ ↦ ⟨a ⟨_, hx⟩, ha ⟨_, hx⟩⟩⟩ := by
  apply (sectionDegreeEquiv p V 0).injective
  apply Fibre.tuple_ext (p.app (op V))
  · rw [sectionFace_target]
    simp only [localPrepend, sectionDegreeEquiv_symm_vertex, Equiv.apply_symm_apply]
  · intro j
    rw [sectionFace_vertex]
    simp only [localPrepend, sectionDegreeEquiv_symm_vertex, Equiv.apply_symm_apply]
    fin_cases j
    simp

/-- A linear operator defined on every generator, zero outside the finite
family. All subsequent boundary identities refer to this explicit formula. -/
def localChainHomotopy {U V : C} (g : V ⟶ U) (T : Finset (Q.obj (op U)))
    (a : T → P.obj (op V)) (ha : ∀ b, p.app (op V) (a b) = Q.map g.op b.1)
    (n : ℕ) : sectionChains p U n →+ sectionChains p V (n + 1) :=
  FreeAbelianGroup.lift (fun x ↦ if hx : (sectionDegreeEquiv p U n x).1 ∈ T then
    FreeAbelianGroup.of (localPrepend p g T a ha n x hx) else 0)

/-- Explicit finite sum lifting a chain on the target; different target
sections are allowed to become equal after restriction. -/
def localAugmentationLift {U V : C} (g : V ⟶ U) (T : Finset (Q.obj (op U)))
    (a : T → P.obj (op V)) (ha : ∀ b, p.app (op V) (a b) = Q.map g.op b.1) :
    FreeAbelianGroup (Q.obj (op U)) →+ sectionChains p V 0 :=
  FreeAbelianGroup.lift (fun b ↦ if hb : b ∈ T then
    FreeAbelianGroup.of ((sectionDegreeEquiv p V 0).symm
      ⟨Q.map g.op b, fun _ ↦ ⟨a ⟨b, hb⟩, ha ⟨b, hb⟩⟩⟩) else 0)

/-- Restriction of the projection onto the specified target fibres. -/
def localChainProjection {U V : C} (g : V ⟶ U) (T : Finset (Q.obj (op U)))
    (n : ℕ) : sectionChains p U n →+ sectionChains p V n :=
  FreeAbelianGroup.lift (fun x ↦ if (sectionDegreeEquiv p U n x).1 ∈ T then
    restrictChains p g n (FreeAbelianGroup.of x) else 0)

/-- Alternating-face cancellation for the explicitly defined prepend operator,
including degree one. The same finite target family is used in both degrees. -/
theorem localChainHomotopy_boundary {U V : C} (g : V ⟶ U)
    (T : Finset (Q.obj (op U))) (a : T → P.obj (op V))
    (ha : ∀ b, p.app (op V) (a b) = Q.map g.op b.1)
    (n : ℕ) (z : sectionChains p U (n + 1)) :
    sectionBoundary p V (n + 1) (localChainHomotopy p g T a ha (n + 1) z) +
      localChainHomotopy p g T a ha n (sectionBoundary p U n z) =
        localChainProjection p g T (n + 1) z := by
  classical
  have h : (sectionBoundary p V (n + 1)).comp
        (localChainHomotopy p g T a ha (n + 1)) +
      (localChainHomotopy p g T a ha n).comp (sectionBoundary p U n) =
        localChainProjection p g T (n + 1) := by
    ext x
    by_cases hx : (sectionDegreeEquiv p U (n + 1) x).1 ∈ T
    · simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
      simp only [localChainHomotopy, localChainProjection, FreeAbelianGroup.lift_apply_of,
        dif_pos hx, if_pos hx, sectionBoundary, FreeAbelianGroup.lift_apply_of,
        map_sum, map_zsmul, Fin.sum_univ_succ (n := n + 2), Fin.val_zero,
        pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one,
        neg_smul, Finset.sum_neg_distrib]
      erw [localPrepend_face_zero]
      have hf (i : Fin (n + 2)) :
          (sectionDegreeEquiv p U n (((Arrow.mk p).cechNerve.δ i).app (op U) x)).1 ∈ T := by
        rw [sectionFace_target]
        exact hx
      simp only [FreeAbelianGroup.lift_apply_of, dif_pos (hf _)]
      simp_rw [localPrepend_face_succ]
      simp [restrictChains, add_assoc]
    · simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
        localChainHomotopy, localChainProjection, FreeAbelianGroup.lift_apply_of,
        dif_neg hx, if_neg hx, map_zero, zero_add, sectionBoundary,
        FreeAbelianGroup.lift_apply_of, map_sum, map_zsmul]
      apply Finset.sum_eq_zero
      intro i hi
      have hf : (sectionDegreeEquiv p U n
          (((Arrow.mk p).cechNerve.δ i).app (op U) x)).1 ∉ T := by
        rw [sectionFace_target]
        exact hx
      simp only [FreeAbelianGroup.lift_apply_of, dif_neg hf, smul_zero]
  exact congrArg (fun F : sectionChains p U (n + 1) →+ sectionChains p V (n + 1) ↦ F z) h

/-- The augmented cancellation identity in degree zero. The correction term
uses the specified augmentation and the explicit finite lifting sum. -/
theorem localChainHomotopy_boundary_zero {U V : C} (g : V ⟶ U)
    (T : Finset (Q.obj (op U))) (a : T → P.obj (op V))
    (ha : ∀ b, p.app (op V) (a b) = Q.map g.op b.1)
    (z : sectionChains p U 0) :
    sectionBoundary p V 0 (localChainHomotopy p g T a ha 0 z) +
      localAugmentationLift p g T a ha (sectionAugmentation p U z) =
        localChainProjection p g T 0 z := by
  classical
  have h : (sectionBoundary p V 0).comp (localChainHomotopy p g T a ha 0) +
      (localAugmentationLift p g T a ha).comp (sectionAugmentation p U) =
        localChainProjection p g T 0 := by
    ext x
    have ht : (((cech p).hom.app (op ⦋0⦌)).app (op U)) x =
        (sectionDegreeEquiv p U 0 x).1 := (sectionDegreeEquiv_target p U 0 x).symm
    have ht' : (WidePullback.base (fun _ : Fin 1 ↦ p)).app (op U) x =
        (sectionDegreeEquiv p U 0 x).1 := ht
    by_cases hx : (sectionDegreeEquiv p U 0 x).1 ∈ T
    · simp [sectionBoundary, localChainHomotopy, localChainProjection,
        localAugmentationLift, sectionAugmentation, ht, ht', hx, Fin.sum_univ_two, restrictChains,
        AddMonoidHom.add_apply, AddMonoidHom.neg_apply]
      erw [localPrepend_face_zero, localPrepend_face_one]
      simp
    · simp [sectionBoundary, localChainHomotopy, localChainProjection,
        localAugmentationLift, sectionAugmentation, ht, ht', hx]
  exact congrArg (fun F : sectionChains p U 0 →+ sectionChains p V 0 ↦ F z) h

/-- Expansion as a genuinely finite linear combination of nerve simplices. -/
theorem chain_sum_support {X : Type w} (z : FreeAbelianGroup X) :
    ∑ x ∈ z.support, FreeAbelianGroup.coeff x z • FreeAbelianGroup.of x = z := by
  simpa [Finsupp.toFreeAbelianGroup, Finsupp.liftAddHom_apply, Finsupp.sum,
    FreeAbelianGroup.support, FreeAbelianGroup.coeff] using
      Finsupp.toFreeAbelianGroup_toFinsupp z

/-- Equality on just the generators in the support suffices. -/
theorem chainHom_eq_of_support {X Y : Type w} [AddCommGroup Y]
    (f h : FreeAbelianGroup X →+ Y) (z : FreeAbelianGroup X)
    (hz : ∀ x ∈ z.support, f (FreeAbelianGroup.of x) = h (FreeAbelianGroup.of x)) :
    f z = h z := by
  rw [← chain_sum_support z]
  simp only [map_sum, map_zsmul]
  exact Finset.sum_congr rfl (fun x hx ↦ congrArg (fun y ↦ FreeAbelianGroup.coeff x z • y)
    (hz x hx))

/-- The projector is the identity on a chain with the stated target support. -/
theorem localChainProjection_eq {U V : C} (g : V ⟶ U)
    (T : Finset (Q.obj (op U))) {n : ℕ} (z : sectionChains p U n)
    (hz : targetSupport p z ⊆ T) :
    localChainProjection p g T n z = restrictChains p g n z := by
  classical
  apply chainHom_eq_of_support
  intro x hx
  have h : (sectionDegreeEquiv p U n x).1 ∈ T :=
    hz (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  simp only [localChainProjection, FreeAbelianGroup.lift_apply_of, if_pos h]

/-- The local primitive is the finite sum of the prepend operations, one for
each supported generator, with the original integer coefficients. -/
theorem localChainHomotopy_eq_sum {U V : C} (g : V ⟶ U)
    (T : Finset (Q.obj (op U))) (a : T → P.obj (op V))
    (ha : ∀ b, p.app (op V) (a b) = Q.map g.op b.1)
    (n : ℕ) (z : sectionChains p U n) :
    localChainHomotopy p g T a ha n z =
      ∑ x ∈ z.support, FreeAbelianGroup.coeff x z •
        (if hx : (sectionDegreeEquiv p U n x).1 ∈ T then
          FreeAbelianGroup.of (localPrepend p g T a ha n x hx) else 0) := by
  conv_lhs => rw [← chain_sum_support z]
  simp [localChainHomotopy]

/-- Positive cycles, including degree one, have the prescribed local primitive. -/
theorem localPositiveBoundary {U V : C} (g : V ⟶ U) (n : ℕ)
    (z : sectionChains p U (n + 1)) (hz : sectionBoundary p U n z = 0)
    (a : targetSupport p z → P.obj (op V))
    (ha : ∀ b, p.app (op V) (a b) = Q.map g.op b.1) :
    sectionBoundary p V (n + 1)
      (localChainHomotopy p g (targetSupport p z) a ha (n + 1) z) =
        restrictChains p g (n + 1) z := by
  simpa [hz, localChainProjection_eq p g (targetSupport p z) z (fun _ h ↦ h)] using
    localChainHomotopy_boundary p g (targetSupport p z) a ha n z

/-- The augmentation kernel has the prescribed degree-one local primitive. -/
theorem localKernelBoundary {U V : C} (g : V ⟶ U)
    (z : sectionChains p U 0) (hz : sectionAugmentation p U z = 0)
    (a : targetSupport p z → P.obj (op V))
    (ha : ∀ b, p.app (op V) (a b) = Q.map g.op b.1) :
    sectionBoundary p V 0 (localChainHomotopy p g (targetSupport p z) a ha 0 z) =
      restrictChains p g 0 z := by
  simpa [hz, localChainProjection_eq p g (targetSupport p z) z (fun _ h ↦ h)] using
    localChainHomotopy_boundary_zero p g (targetSupport p z) a ha z

/-- Membership provides a finite family of actual lifts. This is an existence
lemma in `Prop`; the chain constructors still require that family as an argument. -/
theorem commonLiftingSieve_lifts {U V : C} (T : Finset (Q.obj (op U)))
    (g : V ⟶ U) (hg : commonLiftingSieve p T g) :
    ∃ a : T → P.obj (op V), ∀ b, p.app (op V) (a b) = Q.map g.op b.1 := by
  exact Classical.axiomOfChoice (fun b : T ↦
    (commonLiftingSieve_apply p T g).mp hg b.1 b.2)

/-- Local positive exactness on the entire linearized nerve. The covering
sieve is built from this chain's target support. -/
theorem positiveCycle_locally_boundary (J : GrothendieckTopology C)
    [Presheaf.IsLocallySurjective J p] {U : C} (n : ℕ)
    (z : sectionChains p U (n + 1)) (hz : sectionBoundary p U n z = 0) :
    commonLiftingSieve p (targetSupport p z) ∈ J U ∧
      ∀ (V : C) (g : V ⟶ U), commonLiftingSieve p (targetSupport p z) g →
        ∃ y : sectionChains p V (n + 2),
          sectionBoundary p V (n + 1) y = restrictChains p g (n + 1) z := by
  refine ⟨commonLiftingSieve_mem p J _, ?_⟩
  intro V g hg
  obtain ⟨a, ha⟩ := commonLiftingSieve_lifts p _ g hg
  exact ⟨localChainHomotopy p g _ a ha (n + 1) z, localPositiveBoundary p g n z hz a ha⟩

/-- The analogous local boundary computation for the augmentation kernel. -/
theorem augmentationKernel_locally_boundary (J : GrothendieckTopology C)
    [Presheaf.IsLocallySurjective J p] {U : C}
    (z : sectionChains p U 0) (hz : sectionAugmentation p U z = 0) :
    commonLiftingSieve p (targetSupport p z) ∈ J U ∧
      ∀ (V : C) (g : V ⟶ U), commonLiftingSieve p (targetSupport p z) g →
        ∃ y : sectionChains p V 1,
          sectionBoundary p V 0 y = restrictChains p g 0 z := by
  refine ⟨commonLiftingSieve_mem p J _, ?_⟩
  intro V g hg
  obtain ⟨a, ha⟩ := commonLiftingSieve_lifts p _ g hg
  exact ⟨localChainHomotopy p g _ a ha 0 z, localKernelBoundary p g z hz a ha⟩

/-- On any target chain supported in the finite family, the explicit lifting
sum is a right inverse to restriction along the specified augmentation. -/
theorem localAugmentationLift_spec {U V : C} (g : V ⟶ U)
    (T : Finset (Q.obj (op U))) (a : T → P.obj (op V))
    (ha : ∀ b, p.app (op V) (a b) = Q.map g.op b.1)
    (z : FreeAbelianGroup (Q.obj (op U))) (hz : z.support ⊆ T) :
    sectionAugmentation p V (localAugmentationLift p g T a ha z) =
      FreeAbelianGroup.map (Q.map g.op) z := by
  classical
  apply chainHom_eq_of_support ((sectionAugmentation p V).comp
    (localAugmentationLift p g T a ha)) (FreeAbelianGroup.map (Q.map g.op)) z
  intro b hb
  have h : b ∈ T := hz hb
  simp only [AddMonoidHom.comp_apply, localAugmentationLift, FreeAbelianGroup.lift_apply_of,
    dif_pos h, sectionAugmentation, FreeAbelianGroup.map_of_apply]
  congr 1
  rw [← sectionDegreeEquiv_target]
  exact congrArg Sigma.fst ((sectionDegreeEquiv p V 0).apply_symm_apply _)

/-- The augmentation primitive has exactly the same finite-sum interpretation
as the positive-degree primitive. -/
theorem localAugmentationLift_eq_sum {U V : C} (g : V ⟶ U)
    (T : Finset (Q.obj (op U))) (a : T → P.obj (op V))
    (ha : ∀ b, p.app (op V) (a b) = Q.map g.op b.1)
    (z : FreeAbelianGroup (Q.obj (op U))) :
    localAugmentationLift p g T a ha z =
      ∑ b ∈ z.support, FreeAbelianGroup.coeff b z •
        (if hb : b ∈ T then
          FreeAbelianGroup.of ((sectionDegreeEquiv p V 0).symm
            ⟨Q.map g.op b, fun _ ↦ ⟨a ⟨b, hb⟩, ha ⟨b, hb⟩⟩⟩) else 0) := by
  conv_lhs => rw [← chain_sum_support z]
  simp [localAugmentationLift]

/-- Local surjectivity of the specified augmentation, proved by the finite
lifting sum. The empty chain uses the maximal sieve and the empty sum. -/
theorem augmentation_locally_surjective (J : GrothendieckTopology C)
    [Presheaf.IsLocallySurjective J p] {U : C}
    (z : FreeAbelianGroup (Q.obj (op U))) :
    commonLiftingSieve p z.support ∈ J U ∧
      ∀ (V : C) (g : V ⟶ U), commonLiftingSieve p z.support g →
        ∃ y : sectionChains p V 0,
          sectionAugmentation p V y = FreeAbelianGroup.map (Q.map g.op) z := by
  refine ⟨commonLiftingSieve_mem p J _, ?_⟩
  intro V g hg
  obtain ⟨a, ha⟩ := commonLiftingSieve_lifts p _ g hg
  exact ⟨localAugmentationLift p g _ a ha z,
    localAugmentationLift_spec p g _ a ha z (fun _ h ↦ h)⟩

end CategoryTheory.SimplicialPresheaf.Homology.LocalCech

end FiniteSupportCalculation

namespace CategoryTheory.SimplicialPresheaf.Homology.LocalCech

open AlgebraicTopology Limits Opposite
open scoped Simplicial
open Sheafification.LocalExactness

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable {P Q : Cᵒᵖ ⥤ Type w} (p : P ⟶ Q)

/-- The adjacent three terms of the actual presheaf complex are locally exact. -/
theorem presheafComplex_locallyExact [Presheaf.IsLocallySurjective J p] (n : ℕ) :
    IsLocallyExact J ((presheafComplex p).sc' (n + 2) (n + 1) n) := by
  intro U z hz
  change (((presheafComplex p).d (n + 1) n).app (op U)).hom z = 0 at hz
  have hz' : sectionBoundary p U n z = 0 := by
    rw [sectionBoundary_eq]
    convert hz using 1 <;> rfl
  obtain ⟨hS, h⟩ := positiveCycle_locally_boundary p J n z hz'
  apply J.superset_covering _ hS
  intro V g hg
  obtain ⟨y, hy⟩ := h V g hg
  refine ⟨y, ?_⟩
  change (((presheafComplex p).d (n + 2) (n + 1)).app (op V)).hom y =
    restrictChains p g (n + 1) z
  rw [← sectionBoundary_eq]
  exact hy

/-- The specified augmentation, before sheafification. -/
abbrev presheafAugmentation :=
  (FreeAbelianPresheaf.functor).map ((cech p).hom.app (op ⦋0⦌))

/-- The augmentation and the original degree-one differential have zero composite. -/
theorem presheafAugmentation_zero :
    (presheafComplex p).d 1 0 ≫ presheafAugmentation p = 0 := by
  have h := ((AlternatingFaceMapComplex.ε.app
    (((SimplicialObject.Augmented.whiskering _ _).obj
      FreeAbelianPresheaf.functor).obj (cech p))).comm 1 0).symm
  rw [AlternatingFaceMapComplex.ε_app_f_succ, zero_comp,
    AlternatingFaceMapComplex.ε_app_f_zero] at h
  convert h using 1 <;> rfl

/-- The short complex retaining the given augmentation. -/
abbrev presheafAugmentationComplex :=
  ShortComplex.mk ((presheafComplex p).d 1 0) (presheafAugmentation p)
    (presheafAugmentation_zero p)

/-- Local kernel=image at degree zero uses the same finite-support primitives. -/
theorem presheafAugmentation_locallyExact [Presheaf.IsLocallySurjective J p] :
    IsLocallyExact J (presheafAugmentationComplex p) := by
  intro U z hz
  obtain ⟨hS, h⟩ := augmentationKernel_locally_boundary p J z hz
  apply J.superset_covering _ hS
  intro V g hg
  obtain ⟨y, hy⟩ := h V g hg
  refine ⟨y, ?_⟩
  change (((presheafComplex p).d 1 0).app (op V)).hom y = restrictChains p g 0 z
  rw [← sectionBoundary_eq]
  exact hy

/-- Local surjectivity of the actual free abelian presheaf augmentation. -/
theorem presheafAugmentation_locallySurjective [Presheaf.IsLocallySurjective J p] :
    Presheaf.IsLocallySurjective J (presheafAugmentation p) := by
  constructor
  intro U z
  obtain ⟨hS, h⟩ := augmentation_locally_surjective p J z
  apply J.superset_covering _ hS
  intro V g hg
  exact h V g hg

variable [HasWeakSheafify J AddCommGrpCat.{w}]

local instance : HasZeroObject (Sheaf J AddCommGrpCat.{w}) :=
  hasZeroObject_of_hasTerminal_object

local instance weakSheafification_additive :
    (presheafToSheaf J AddCommGrpCat.{w}).Additive := by
  letI := preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (presheafToSheaf J AddCommGrpCat.{w})
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- Termwise comparison with the chosen weak sheafification is definitional. -/
theorem sheafified_X (n : ℕ) :
    (presheafToSheaf J AddCommGrpCat).obj ((presheafComplex p).X n) =
      (complex J p).X n := rfl

/-- The chosen sheafification sends the original differential to the original
alternating-face differential, with no change of complex. -/
theorem sheafified_d (n : ℕ) :
    (presheafToSheaf J AddCommGrpCat).map ((presheafComplex p).d (n + 1) n) =
      (complex J p).d (n + 1) n := by
  simp only [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD,
    Functor.map_sum, Functor.map_zsmul]
  rfl

/-- Positive exactness of the specified complex, using only weak sheafification. -/
theorem exactAt_succ [Presheaf.IsLocallySurjective J p] (n : ℕ) :
    (complex J p).ExactAt (n + 1) := by
  apply (HomologicalComplex.exactAt_iff' (complex J p) (n + 2) (n + 1) n
    (by simp) (by simp)).2
  have h := exact_sheafified_of_isLocallyExact J _ (presheafComplex_locallyExact J p n)
  apply ShortComplex.exact_of_iso (S₁ := sheafified J
    ((presheafComplex p).sc' (n + 2) (n + 1) n)) _ h
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · change 𝟙 _ ≫ (complex J p).d (n + 2) (n + 1) =
      (presheafToSheaf J AddCommGrpCat).map ((presheafComplex p).d (n + 2) (n + 1)) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact (sheafified_d J p (n + 1)).symm
  · change 𝟙 _ ≫ (complex J p).d (n + 1) n =
      (presheafToSheaf J AddCommGrpCat).map ((presheafComplex p).d (n + 1) n) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact (sheafified_d J p n).symm

/-- The original differential is killed by the specified augmentation. -/
theorem augmentation_zero :
    (complex J p).d 1 0 ≫ (augmentation J p).f 0 = 0 := by
  have h := ((augmentation J p).comm 1 0).symm
  rw [show (augmentation J p).f 1 = 0 from rfl, zero_comp] at h
  exact h

/-- Exactness at the given augmentation, rather than at an unspecified comparison. -/
theorem augmentation_exact [Presheaf.IsLocallySurjective J p] :
    (ShortComplex.mk ((complex J p).d 1 0) ((augmentation J p).f 0)
      (augmentation_zero J p)).Exact := by
  have h := exact_sheafified_of_isLocallyExact J _ (presheafAugmentation_locallyExact J p)
  apply ShortComplex.exact_of_iso (S₁ := sheafified J (presheafAugmentationComplex p)) _ h
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · change 𝟙 _ ≫ (complex J p).d 1 0 =
      (presheafToSheaf J AddCommGrpCat).map ((presheafComplex p).d 1 0) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact (sheafified_d J p 0).symm
  · simp only [Category.id_comp, Category.comp_id]
    rfl

/-- The specified degree-zero augmentation is epi. -/
theorem augmentation_epi [Presheaf.IsLocallySurjective J p] :
    Epi ((augmentation J p).f 0) := by
  letI := presheafAugmentation_locallySurjective J p
  exact epi_map_of_locallySurjective J (presheafAugmentation p)

/-- The augmentation is locally surjective as a morphism of actual sheaves. -/
theorem augmentation_sheaf_locallySurjective [Presheaf.IsLocallySurjective J p] :
    Sheaf.IsLocallySurjective ((augmentation J p).f 0) := by
  letI := presheafAugmentation_locallySurjective J p
  letI := J.abelian_toSheafify_isLocallySurjective (FreeAbelianPresheaf.obj Q)
  apply Presheaf.isLocallySurjective_of_isLocallySurjective_fac J
    (f₃ := presheafAugmentation p ≫ toSheafify J (FreeAbelianPresheaf.obj Q))
  exact (toSheafify_naturality J (presheafAugmentation p)).symm

/-- The map out of the cokernel induced by precisely the specified augmentation. -/
def augmentationCokernelComparison :
    cokernel ((complex J p).d 1 0) ⟶ J.freeAbelianSheaf Q :=
  cokernel.desc _ ((augmentation J p).f 0) (augmentation_zero J p)

@[reassoc (attr := simp)]
theorem augmentationCokernelComparison_π :
    cokernel.π ((complex J p).d 1 0) ≫ augmentationCokernelComparison J p =
      (augmentation J p).f 0 := cokernel.π_desc _ _ _

/-- Local surjectivity and exactness prove that this particular comparison is
invertible, without a balancedness or strong sheafification assumption. -/
theorem augmentationCokernelComparison_isIso [Presheaf.IsLocallySurjective J p] :
    IsIso (augmentationCokernelComparison J p) := by
  have h := augmentation_exact J p
  letI := h.hasHomology
  letI : Mono (augmentationCokernelComparison J p) := h.mono_cokernelDesc
  letI := augmentation_sheaf_locallySurjective J p
  have hs : Sheaf.IsLocallySurjective (augmentationCokernelComparison J p) := by
    apply Presheaf.isLocallySurjective_of_isLocallySurjective_fac J
      (f₃ := ((augmentation J p).f 0).hom)
    exact congrArg (fun f => f.hom) (augmentationCokernelComparison_π J p)
  have hi : Sheaf.IsLocallyInjective (augmentationCokernelComparison J p) := by
    apply (Sheaf.isLocallyInjective_iff_injective _).2
    intro U
    apply (AddCommGrpCat.mono_iff_injective _).1
    infer_instance
  exact (Sheaf.isLocallyBijective_iff_isIso _).1 ⟨hi, hs⟩

/-- The canonical zeroth cokernel identification, with the original augmentation
as its defining map. -/
def augmentationCokernelIso [Presheaf.IsLocallySurjective J p] :
    cokernel ((complex J p).d 1 0) ≅ J.freeAbelianSheaf Q := by
  letI := augmentationCokernelComparison_isIso J p
  exact asIso (augmentationCokernelComparison J p)

@[reassoc (attr := simp)]
theorem augmentationCokernelIso_π [Presheaf.IsLocallySurjective J p] :
    cokernel.π ((complex J p).d 1 0) ≫ (augmentationCokernelIso J p).hom =
      (augmentation J p).f 0 := augmentationCokernelComparison_π J p

/-- The given augmentation itself satisfies the zeroth cokernel universal property. -/
def augmentationIsCokernel [Presheaf.IsLocallySurjective J p] :
    IsColimit (CokernelCofork.ofπ ((augmentation J p).f 0)
      (augmentation_zero J p)) :=
  IsColimit.ofIsoColimit (cokernelIsCokernel ((complex J p).d 1 0))
    (Cofork.ext (augmentationCokernelIso J p) (augmentationCokernelIso_π J p))

/-- Zeroth homology exists already under weak sheafification: its outgoing
map is zero and the incoming map has a cokernel. -/
instance complex_hasHomology_zero : (complex J p).HasHomology 0 :=
  ShortComplex.HasHomology.mk'
    (ShortComplex.HomologyData.ofHasCokernel _ (by simp [HomologicalComplex.sc]))

/-- The adjacent short complex in degree zero has homology for the same reason. -/
instance zeroShortComplex_hasHomology : ((complex J p).sc' 1 0 0).HasHomology :=
  ShortComplex.HasHomology.mk'
    (ShortComplex.HomologyData.ofHasCokernel _ (by
      change (complex J p).d 0 0 = 0
      exact (complex J p).shape _ _ (by simp)))

/-- The zeroth homology identification induced by the given augmentation. -/
def homologyZeroIso [Presheaf.IsLocallySurjective J p] :
    (complex J p).homology 0 ≅ J.freeAbelianSheaf Q :=
  (complex J p).homologyIsoSc' 1 0 0 (by simp) (by simp) ≪≫
    ((complex J p).sc' 1 0 0).asIsoHomologyι (by simp) ≪≫
    ((complex J p).sc' 1 0 0).opcyclesIsoCokernel ≪≫ augmentationCokernelIso J p

/-- The canonical quotient to zeroth homology, expressed using the adjacent
short complex so that its incoming arrow is literally `d 1 0`. -/
def homologyZeroQuotient : (complex J p).X 0 ⟶ (complex J p).homology 0 :=
  ((complex J p).sc' 1 0 0).pOpcycles ≫
    (((complex J p).sc' 1 0 0).asIsoHomologyι (by simp)).inv ≫
    ((complex J p).homologyIsoSc' 1 0 0 (by simp) (by simp)).inv

/-- The quotient followed by the zeroth identification is the original
augmentation; this characterizes the comparison uniquely. -/
@[reassoc (attr := simp)]
theorem homologyZeroIso_π [Presheaf.IsLocallySurjective J p] :
    homologyZeroQuotient J p ≫ (homologyZeroIso J p).hom =
      (augmentation J p).f 0 := by
  simp [homologyZeroQuotient, homologyZeroIso, ShortComplex.opcyclesIsoCokernel]

end CategoryTheory.SimplicialPresheaf.Homology.LocalCech
