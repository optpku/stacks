module

public import ReasLib.CategoryTheory.Fibered.Stack.Over
public import ReasLib.CategoryTheory.Fibered.Stack.Coverwise
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Precomposition
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.PrecompLift
public import ReasLib.CategoryTheory.Fibered.CategoryOver.LocalEquivalence
public import ReasLib.CategoryTheory.Sites.Sheafification.Map
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Endpoint.Actions
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Stackification

A cartesian morphism of fibred categories is a stackification when its target is a stack and the
morphism is a local equivalence: its Hom-presheaf maps are local equivalences and every target
object is locally in its essential image.  This is the formal content of the two conditions in
Stacks Project, Lemma 8.8.1, and it implies the universal property against every stack.

## Main declarations

* `CategoryTheory.CartesianBasedFunctor.IsStackification` — the universe-polymorphic
  stackification predicate.
* `CategoryTheory.CartesianBasedFunctor.IsStackification.homSheafification` — the canonical
  Hom-presheaf sheafification presentation.
* `CategoryTheory.CartesianBasedFunctor.IsStackification.lift` — universal factorization.
* `CategoryTheory.CartesianBasedFunctor.IsStackification.precomp_isEquivalence` — the
  Hom-category universal property.
* `CategoryTheory.FiberedCategoryOver.Hom.IsStackification` — the fixed-universe specialization.
-/

@[expose] public section

-- The selected lifts expose private descent constructions through their explicit data fields.
set_option backward.privateInPublic true

universe u v w vS uS₁ vS₁ uS₂ vS₂ uS₃ vS₃

namespace CategoryTheory

open Functor Limits Opposite

variable {C : Type u} [Category.{v} C]

namespace CartesianBasedFunctor

variable {S₁ : Type uS₁} {S₂ : Type uS₂} [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C} [p₁.IsFibered] [p₂.IsFibered]

/-- A cartesian based functor is a stackification when it is a local equivalence and its target is
a stack.  Thus its Hom-presheaf maps exhibit sheafification after passage to the localizing class,
and its target objects are locally in the essential image. Source and target total categories may
live in independent universes. -/
@[stacks 02ZM "stackification of a fibred category",
  stacks 02ZN "stackification predicate"]
class IsStackification
    (J : GrothendieckTopology C) (F : CartesianBasedFunctor p₁ p₂) : Prop where
  /-- The comparison is a local equivalence of fibred categories. -/
  isLocalEquivalence : IsLocalEquivalence J F
  /-- The target projection is a stack over the site. -/
  isStack : IsStack.OnSite J p₂

attribute [instance] IsStackification.isStack
attribute [stacks 02ZN "stackification local-equivalence field"]
  IsStackification.isLocalEquivalence
attribute [stacks 02ZN "stackification target-stack field"]
  IsStackification.isStack

/-- The identity cartesian functor on a stack is a stackification. -/
instance IsStackification.id (J : GrothendieckTopology C) [IsStack.OnSite J p₁] :
    IsStackification J (CartesianBasedFunctor.id p₁) where
  isLocalEquivalence := IsLocalEquivalence.id J
  isStack := inferInstance

/-- The local-equivalence and target-stack conditions are exactly the defining conditions of a
universe-polymorphic stackification. -/
@[stacks 02ZN "defining conditions of a fibred-category stackification"]
theorem IsStackification.iff_isLocalEquivalence_and_isStack
    (J : GrothendieckTopology C) (F : CartesianBasedFunctor p₁ p₂) :
    IsStackification J F ↔
      IsLocalEquivalence J F ∧ IsStack.OnSite J p₂ := sorry

/-- On every fiber, the canonical Hom-presheaf map of a
stackification presents its target as the sheafification of its source. The target sheaf
condition and membership in the localizing class are exposed separately by
`Presheaf.IsSheafification.isSheaf` and `Presheaf.IsSheafification.mem_W`. -/
@[stacks 02ZP "Hom-presheaf sheafification condition",
  stacks 02ZN "stackification Hom-presheaf sheafification condition"]
theorem IsStackification.homSheafification
    {J : GrothendieckTopology C} {F : CartesianBasedFunctor p₁ p₂}
    (hF : IsStackification J F) {U : C} (x y : p₁.Fiber U) :
    Presheaf.IsSheafification (J.over U)
      (HomPresheaf.Chosen.map F x y) := sorry

/-- Two heterogeneous lifts through a stackification are related by a unique isomorphism
compatible with their comparison isomorphisms. -/
@[stacks 0435 "uniqueness of heterogeneous stackification lifts"]
theorem IsStackification.liftIsoUnique
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (G₁ G₂ : CartesianBasedFunctor p₂ p₃)
    (α₁ : (precomp p₃ i).obj G₁ ≅ F)
    (α₂ : (precomp p₃ i).obj G₂ ≅ F) :
    ∃! β : G₁ ≅ G₂, (precomp p₃ i).mapIso β ≪≫ α₂ = α₁ := sorry

attribute [stacks 0436 "unique comparison of heterogeneous groupoid-stackification lifts"]
  IsStackification.liftIsoUnique

namespace IsStackification

/-! The universal property remains proposition-valued. The following owner packages explicitly
    supplied lift data or the effective-descent construction below. Existence alone gives only
    `Nonempty` lift data. -/

/-- A chosen factorization through a heterogeneous stackification.

The fields are the actual downstream data: a lift and its comparison after precomposition.  The
stackification proof is not stored again, so this is a thin data owner rather than a second
stackification predicate. -/
@[stacks 0435 "explicit heterogeneous stackification lift data"]
structure LiftChoice
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {i : CartesianBasedFunctor p₁ p₂}
    (F : CartesianBasedFunctor p₁ p₃) where
  /-- The cartesian functor factoring `F` through `i`. -/
  lift : CartesianBasedFunctor p₂ p₃
  /-- The comparison between the precomposed lift and `F`. -/
  comparison : (precomp p₃ i).obj lift ≅ F

attribute [stacks 0435 "heterogeneous stackification lift field"]
  LiftChoice.lift
attribute [stacks 0435 "heterogeneous stackification lift comparison field"]
  LiftChoice.comparison

/-- The comparison of a chosen stackification lift on a specified fibre object. -/
@[stacks 0435 "fibre isomorphism of a heterogeneous stackification comparison"]
def LiftChoice.comparisonComponentIso
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {i : CartesianBasedFunctor p₁ p₂}
    {F : CartesianBasedFunctor p₁ p₃}
    (L : LiftChoice (i := i) F) (U : C) (x : p₁.Fiber U) :
    (((precomp p₃ i).obj L.lift).fiberFunctor U).obj x ≅
      (F.fiberFunctor U).obj x :=
  (BasedNatIso.fiber (CartesianBasedFunctor.toBasedIso L.comparison) U).app x

/-- The comparison of a chosen stackification lift on a specified fibre object. -/
@[stacks 0435 "fibre component of a heterogeneous stackification comparison"]
def LiftChoice.comparisonComponent
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {i : CartesianBasedFunctor p₁ p₂}
    {F : CartesianBasedFunctor p₁ p₃}
    (L : LiftChoice (i := i) F) (U : C) (x : p₁.Fiber U) :
    (((precomp p₃ i).obj L.lift).fiberFunctor U).obj x ⟶
      (F.fiberFunctor U).obj x :=
  (L.comparisonComponentIso U x).hom

/-- The fibre components of a chosen stackification comparison are natural in the source
objects.  This is the fixed-endpoint calculation used by consumers of an explicitly specified
stackification target. -/
@[stacks 0435 "naturality of a heterogeneous stackification comparison component"]
theorem LiftChoice.comparisonComponent_naturality
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {i : CartesianBasedFunctor p₁ p₂}
    {F : CartesianBasedFunctor p₁ p₃}
    (L : LiftChoice (i := i) F) (U : C)
    {x y : p₁.Fiber U} (f : x ⟶ y) :
    (((precomp p₃ i).obj L.lift).fiberFunctor U).map f ≫
        L.comparisonComponent U y =
      L.comparisonComponent U x ≫ (F.fiberFunctor U).map f := by
  exact BasedNatTrans.fiber.naturality
    (CartesianBasedFunctor.toBasedIso L.comparison).hom U f

/-- Package explicitly supplied lift and comparison data. -/
@[stacks 0435 "package heterogeneous stackification lift data"]
def LiftChoice.of
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {i : CartesianBasedFunctor p₁ p₂}
    {F : CartesianBasedFunctor p₁ p₃}
    (G : CartesianBasedFunctor p₂ p₃)
    (α : (precomp p₃ i).obj G ≅ F) : LiftChoice (i := i) F :=
  ⟨G, α⟩

/-- An existential factorization gives a nonempty type of lift packages.

For concrete data, use `LiftChoice.of` with an explicit lift and comparison, or `liftChoice`
with the stackification and target-stack hypotheses. -/
@[stacks 0435 "nonempty lift data from an existential stackification lift"]
theorem LiftChoice.ofExists
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {i : CartesianBasedFunctor p₁ p₂}
    {F : CartesianBasedFunctor p₁ p₃}
    (h : ∃ G : CartesianBasedFunctor p₂ p₃,
      Nonempty ((precomp p₃ i).obj G ≅ F)) : Nonempty (LiftChoice (i := i) F) := by
  rcases h with ⟨G, ⟨α⟩⟩
  exact ⟨LiftChoice.of G α⟩

section Matching

universe wP wT

variable {A : Type*} [Category A] (K : GrothendieckTopology A)
variable {P Q : Aᵒᵖ ⥤ Type wP} (η : P ⟶ Q)
variable [Presheaf.IsLocallyInjective K η]
variable {T : Aᵒᵖ ⥤ Type wT} (hT : Presieve.IsSeparated K T)
variable (τ : ∀ W, P.obj W → T.obj W)
variable (hτ : ∀ {W Z} (k : W ⟶ Z) (s : P.obj W),
  τ Z (P.map k s) = T.map k (τ W s))

include K hT hτ

/-- A natural map into a separated presheaf identifies sections with the same
image under a locally injective map. The two value universes may differ. -/
theorem mappedSection_eq {W : Aᵒᵖ} (a b : P.obj W)
    (h : η.app W a = η.app W b) : τ W a = τ W b := by
  apply (hT _ (Presheaf.equalizerSieve_mem K η a b h)).ext
  intro V k hk
  rw [← hτ, ← hτ, hk]

/-- Mapped local preimages commute with restriction, even though the original
preimages need only agree locally. -/
theorem mappedLocalPreimage_restrict {W : Aᵒᵖ} (s : Q.obj W)
    {V Z : A} (f : V ⟶ W.unop) (hf : Presheaf.imageSieve η s f) (k : Z ⟶ V) :
    τ (op Z) (Presheaf.localPreimage η s (k ≫ f)
        ((Presheaf.imageSieve η s).downward_closed hf k)) =
      T.map k.op (τ (op V) (Presheaf.localPreimage η s f hf)) := by
  rw [← hτ]
  apply mappedSection_eq K η hT τ hτ
  rw [Presheaf.app_localPreimage, NatTrans.naturality_apply,
    Presheaf.app_localPreimage]
  simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

/-- The images of local preimages form a matching family in a separated
target; this supplies the compatibility required by sheaf amalgamation. -/
theorem mappedLocalPreimage_compatible {W : Aᵒᵖ} (s : Q.obj W) :
    (show Presieve.FamilyOfElements T (Presheaf.imageSieve η s).arrows from
      fun V f hf ↦ τ (op V) (Presheaf.localPreimage η s f hf)).Compatible := by
  apply (Presieve.compatible_iff_sieveCompatible _).2
  intro V Z f k hf
  exact mappedLocalPreimage_restrict K η hT τ hτ s f hf k

/-- If a section already has a global preimage, its mapped local preimages
amalgamate to the image of that preimage. -/
theorem mappedLocalPreimage_isAmalgamation {W : A} (s : P.obj (op W)) :
    (show Presieve.FamilyOfElements T
        (Presheaf.imageSieve η (η.app (op W) s)).arrows from
      fun V f hf ↦ τ (op V)
        (Presheaf.localPreimage η (η.app (op W) s) f hf)).IsAmalgamation
      (τ (op W) s) := by
  intro V f hf
  rw [← hτ]
  apply mappedSection_eq K η hT τ hτ
  rw [Presheaf.app_localPreimage, NatTrans.naturality_apply]

/-- The canonical amalgamation of mapped local preimages. -/
private noncomputable def mappedLocalPreimage_amalgamate
    [Presheaf.IsLocallySurjective K η]
    (hS : Presheaf.IsSheaf K T)
    {W : A} (s : Q.obj (op W)) : T.obj (op W) := by
  let cover : K.Cover W := ⟨Presheaf.imageSieve η s, Presheaf.imageSieve_mem K η s⟩
  let sheaf := (isSheaf_iff_isSheaf_of_type K T).1 hS
  exact (sheaf cover cover.property).amalgamate
    (fun V f hf ↦ τ (op V) (Presheaf.localPreimage η s f hf))
    (mappedLocalPreimage_compatible K η hT τ hτ s)


private theorem mappedLocalPreimage_amalgamate_restrict
    [Presheaf.IsLocallySurjective K η]
    (hS : Presheaf.IsSheaf K T) {W V : A} (s : Q.obj (op W))
    (k : V ⟶ W) :
    T.map k.op (mappedLocalPreimage_amalgamate K η hT τ hτ hS s) =
      mappedLocalPreimage_amalgamate K η hT τ hτ hS (Q.map k.op s) := by
  let sheaf := (isSheaf_iff_isSheaf_of_type K T).1 hS
  let oldCover : K.Cover W := ⟨Presheaf.imageSieve η s, Presheaf.imageSieve_mem K η s⟩
  let newCover : K.Cover V :=
    ⟨Presheaf.imageSieve η (Q.map k.op s), Presheaf.imageSieve_mem K η (Q.map k.op s)⟩
  apply (hT _ newCover.property).ext
  intro Z f hf
  have hf' : Presheaf.imageSieve η s (f ≫ k) := by
    change Presheaf.imageSieve η (Q.map k.op s) f at hf
    rw [← Presheaf.pullback_imageSieve η s k] at hf
    exact hf
  have hmap :
      T.map f.op (T.map k.op
        (mappedLocalPreimage_amalgamate K η hT τ hτ hS s)) =
      T.map (f ≫ k).op
        (mappedLocalPreimage_amalgamate K η hT τ hτ hS s) := by
    simpa only [ConcreteCategory.comp_apply, op_comp] using
      (congrArg (fun m ↦ m (mappedLocalPreimage_amalgamate K η hT τ hτ hS s))
        (Functor.map_comp T k.op f.op)).symm
  rw [hmap]
  dsimp [mappedLocalPreimage_amalgamate]
  rw [← op_comp]
  rw [(sheaf oldCover oldCover.property).valid_glue
    (mappedLocalPreimage_compatible K η hT τ hτ s) (f ≫ k) hf']
  rw [(sheaf newCover newCover.property).valid_glue
    (mappedLocalPreimage_compatible K η hT τ hτ (Q.map k.op s)) f hf]
  change τ (op Z) (Presheaf.localPreimage η (U := op W) (V := Z) s (f ≫ k) hf') =
    τ (op Z) (Presheaf.localPreimage η (U := op V) (V := Z) (Q.map k.op s) f hf)
  apply mappedSection_eq K η hT τ hτ
  rw [Presheaf.app_localPreimage, Presheaf.app_localPreimage]
  simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

/-- The amalgamation computes to the image of any local preimage, independently
of the preimage selected by `localPreimage`. -/
private theorem mappedLocalPreimage_amalgamate_apply
    [Presheaf.IsLocallySurjective K η]
    (hS : Presheaf.IsSheaf K T) {W V : A} (s : Q.obj (op W))
    (f : V ⟶ W) (p : P.obj (op V)) (hp : η.app (op V) p = Q.map f.op s) :
    T.map f.op (mappedLocalPreimage_amalgamate K η hT τ hτ hS s) =
      τ (op V) p := by
  let hf : Presheaf.imageSieve η s f := ⟨p, hp⟩
  let sheaf := (isSheaf_iff_isSheaf_of_type K T).1 hS
  have hv := (sheaf (Presheaf.imageSieve η s) (Presheaf.imageSieve_mem K η s)).valid_glue
    (mappedLocalPreimage_compatible K η hT τ hτ s) f hf
  change T.map f.op (mappedLocalPreimage_amalgamate K η hT τ hτ hS s) =
    τ (op V) (Presheaf.localPreimage η s f hf) at hv
  rw [hv]
  apply mappedSection_eq K η hT τ hτ
  exact (Presheaf.app_localPreimage η s f hf).trans hp.symm

section Binary

variable {P₁ P₂ P₃ Q₁ Q₂ Q₃ : Aᵒᵖ ⥤ Type wP}
    {T₁ T₂ T₃ : Aᵒᵖ ⥤ Type wT}
    (η₁ : P₁ ⟶ Q₁) (η₂ : P₂ ⟶ Q₂) (η₃ : P₃ ⟶ Q₃)
    [Presheaf.IsLocallyInjective K η₁] [Presheaf.IsLocallyInjective K η₂]
    [Presheaf.IsLocallyInjective K η₃]
    [Presheaf.IsLocallySurjective K η₁] [Presheaf.IsLocallySurjective K η₂]
    [Presheaf.IsLocallySurjective K η₃]
    (hS₁ : Presheaf.IsSheaf K T₁) (hS₂ : Presheaf.IsSheaf K T₂)
    (hS₃ : Presheaf.IsSheaf K T₃)
    (τ₁ : ∀ W, P₁.obj W → T₁.obj W)
    (τ₂ : ∀ W, P₂.obj W → T₂.obj W)
    (τ₃ : ∀ W, P₃.obj W → T₃.obj W)
    (hτ₁ : ∀ {W Z} (k : W ⟶ Z) s, τ₁ Z (P₁.map k s) = T₁.map k (τ₁ W s))
    (hτ₂ : ∀ {W Z} (k : W ⟶ Z) s, τ₂ Z (P₂.map k s) = T₂.map k (τ₂ W s))
    (hτ₃ : ∀ {W Z} (k : W ⟶ Z) s, τ₃ Z (P₃.map k s) = T₃.map k (τ₃ W s))

omit hT hτ in
/-- A binary operation preserved on local preimages is preserved by their
amalgamations. The two image sieves are intersected, so neither input needs a
chosen global preimage. -/
private theorem mappedLocalPreimage_amalgamate_binary
    (mP : ∀ W, P₁.obj W → P₂.obj W → P₃.obj W)
    (mQ : ∀ W, Q₁.obj W → Q₂.obj W → Q₃.obj W)
    (mT : ∀ W, T₁.obj W → T₂.obj W → T₃.obj W)
    (hmQ : ∀ {W Z} (k : W ⟶ Z) s t,
      Q₃.map k (mQ W s t) = mQ Z (Q₁.map k s) (Q₂.map k t))
    (hmT : ∀ {W Z} (k : W ⟶ Z) s t,
      T₃.map k (mT W s t) = mT Z (T₁.map k s) (T₂.map k t))
    (hη : ∀ W s t, η₃.app W (mP W s t) = mQ W (η₁.app W s) (η₂.app W t))
    (hτ : ∀ W s t, τ₃ W (mP W s t) = mT W (τ₁ W s) (τ₂ W t))
    {W : A} (s : Q₁.obj (op W)) (t : Q₂.obj (op W)) :
    mappedLocalPreimage_amalgamate K η₃
        ((isSheaf_iff_isSheaf_of_type K T₃).1 hS₃).isSeparated τ₃ hτ₃ hS₃
        (mQ (op W) s t) =
      mT (op W)
        (mappedLocalPreimage_amalgamate K η₁
          ((isSheaf_iff_isSheaf_of_type K T₁).1 hS₁).isSeparated τ₁ hτ₁ hS₁ s)
        (mappedLocalPreimage_amalgamate K η₂
          ((isSheaf_iff_isSheaf_of_type K T₂).1 hS₂).isSeparated τ₂ hτ₂ hS₂ t) := by
  apply (((isSheaf_iff_isSheaf_of_type K T₃).1 hS₃).isSeparated
    _ (K.intersection_covering (Presheaf.imageSieve_mem K η₁ s)
      (Presheaf.imageSieve_mem K η₂ t))).ext
  intro V f hf
  let p := Presheaf.localPreimage η₁ s f hf.1
  let q := Presheaf.localPreimage η₂ t f hf.2
  have hp := Presheaf.app_localPreimage η₁ s f hf.1
  have hq := Presheaf.app_localPreimage η₂ t f hf.2
  rw [mappedLocalPreimage_amalgamate_apply K η₃ _ τ₃ hτ₃ hS₃
    (mQ (op W) s t) f (mP (op V) p q) (by rw [hη, hmQ, hp, hq])]
  rw [hmT, mappedLocalPreimage_amalgamate_apply K η₁ _ τ₁ hτ₁ hS₁ s f p hp,
    mappedLocalPreimage_amalgamate_apply K η₂ _ τ₂ hτ₂ hS₂ t f q hq, hτ]

end Binary

end Matching

set_option maxHeartbeats 2000000 in
private noncomputable def descentLift_homImage
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) {V : C} (x y : p₁.Fiber V)
    (g : (i.fiberFunctor V).obj x ⟶ (i.fiberFunctor V).obj y) :
    (F.fiberFunctor V).obj x ⟶ (F.fiberFunctor V).obj y := by
  classical
  letI : Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p₃) J :=
    (inferInstance : IsStack.OnSite J p₃).toIsStack.toIsPrestack
  let η := HomPresheaf.Chosen.map i x y
  let target := (Functor.fiberPseudofunctor p₃).presheafHom
    ((F.fiberFunctor V).obj x) ((F.fiberFunctor V).obj y)
  let unitX := Cleavage.Reindex.idIsoApp (Cleavage.ofIsFibered p₂) V ((i.fiberFunctor V).obj x)
  let unitY := Cleavage.Reindex.idIsoApp (Cleavage.ofIsFibered p₂) V ((i.fiberFunctor V).obj y)
  let homSection : (((Functor.fiberPseudofunctor p₂).presheafHom
      ((i.fiberFunctor V).obj x) ((i.fiberFunctor V).obj y)) ⋙
        uliftFunctor.{max vS₁ vS₂, vS₂}).obj (op (Over.mk (𝟙 V))) :=
    ULift.up (unitX.inv ≫ g ≫ unitY.hom)
  let cover := Presheaf.imageSieve η (U := Over.mk (𝟙 V)) homSection
  let family : Presieve.FamilyOfElements target cover.arrows := fun W h hh ↦
    let preimage := Presheaf.localPreimage η (U := op (Over.mk (𝟙 V))) homSection h hh
    (Reindex.mapIso F (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₃) W.hom x).hom ≫
      (F.fiberFunctor W.left).map preimage.down ≫
        (Reindex.mapIso F (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₃) W.hom y).inv
  have covering : cover ∈ (J.over V) (Over.mk (𝟙 V)) :=
    (hi.isLocalEquivalence.1 x y).2.imageSieve_mem homSection
  have compatible : family.Compatible := by
    let source := (Functor.fiberPseudofunctor p₁).presheafHom x y ⋙
      uliftFunctor.{max vS₁ vS₂, vS₁}
    let τ : ∀ W, source.obj W → target.obj W := fun W δ ↦
      ((HomPresheaf.Chosen.map F x y).app W (ULift.up δ.down)).down
    have hτ : ∀ {W Z} (k : W ⟶ Z) (s : source.obj W),
        τ Z (source.map k s) = target.map k (τ W s) := by
      intro W Z k s
      let sF : ((Functor.fiberPseudofunctor p₁).presheafHom x y ⋙
          uliftFunctor.{max vS₁ vS₃, vS₁}).obj W := ULift.up s.down
      have h := NatTrans.naturality_apply (HomPresheaf.Chosen.map F x y) k sF
      exact congrArg ULift.down h
    letI := (hi.isLocalEquivalence.1 x y).1
    exact mappedLocalPreimage_compatible (J.over V) η
      ((isSheaf_iff_isSheaf_of_type (J.over V) target).1
        (Pseudofunctor.IsPrestack.isSheaf
          (F := Functor.fiberPseudofunctor p₃) J _ _)).isSeparated τ hτ homSection
  let sheaf := (isSheaf_iff_isSheaf_of_type (J.over V) target).1
    (Pseudofunctor.IsPrestack.isSheaf (F := Functor.fiberPseudofunctor p₃) J _ _)
  exact (Cleavage.Reindex.idIsoApp (Cleavage.ofIsFibered p₃) V ((F.fiberFunctor V).obj x)).hom ≫
    (sheaf cover covering).amalgamate family compatible ≫
      (Cleavage.Reindex.idIsoApp (Cleavage.ofIsFibered p₃) V ((F.fiberFunctor V).obj y)).inv

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem descentLift_homImage_id
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) {V : C} (x : p₁.Fiber V) :
    descentLift_homImage hi F x x (𝟙 _) = 𝟙 _ := by
  classical
  letI : Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p₃) J :=
    (inferInstance : IsStack.OnSite J p₃).toIsStack.toIsPrestack
  let η := HomPresheaf.Chosen.map i x x
  let target := (Functor.fiberPseudofunctor p₃).presheafHom
    ((F.fiberFunctor V).obj x) ((F.fiberFunctor V).obj x)
  let unitX := Cleavage.Reindex.idIsoApp (Cleavage.ofIsFibered p₂) V ((i.fiberFunctor V).obj x)
  let unitY := Cleavage.Reindex.idIsoApp (Cleavage.ofIsFibered p₂) V ((i.fiberFunctor V).obj x)
  let homSection : (((Functor.fiberPseudofunctor p₂).presheafHom
      ((i.fiberFunctor V).obj x) ((i.fiberFunctor V).obj x)) ⋙
        uliftFunctor.{max vS₁ vS₂, vS₂}).obj (op (Over.mk (𝟙 V))) :=
    ULift.up (unitX.inv ≫ (𝟙 _) ≫ unitY.hom)
  let cover := Presheaf.imageSieve η (U := Over.mk (𝟙 V)) homSection
  let family : Presieve.FamilyOfElements target cover.arrows := fun W h hh ↦
    let preimage := Presheaf.localPreimage η (U := op (Over.mk (𝟙 V))) homSection h hh
    (Reindex.mapIso F (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₃) W.hom x).hom ≫
      (F.fiberFunctor W.left).map preimage.down ≫
        (Reindex.mapIso F (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₃) W.hom x).inv
  have covering : cover ∈ (J.over V) (Over.mk (𝟙 V)) :=
    (hi.isLocalEquivalence.1 x x).2.imageSieve_mem homSection
  have compatible : family.Compatible := by
    let source := (Functor.fiberPseudofunctor p₁).presheafHom x x ⋙
      uliftFunctor.{max vS₁ vS₂, vS₁}
    let τ : ∀ W, source.obj W → target.obj W := fun W δ ↦
      ((HomPresheaf.Chosen.map F x x).app W (ULift.up δ.down)).down
    have hτ : ∀ {W Z} (k : W ⟶ Z) (s : source.obj W),
        τ Z (source.map k s) = target.map k (τ W s) := by
      intro W Z k s
      let sF : ((Functor.fiberPseudofunctor p₁).presheafHom x x ⋙
          uliftFunctor.{max vS₁ vS₃, vS₁}).obj W := ULift.up s.down
      have h := NatTrans.naturality_apply (HomPresheaf.Chosen.map F x x) k sF
      exact congrArg ULift.down h
    letI := (hi.isLocalEquivalence.1 x x).1
    exact mappedLocalPreimage_compatible (J.over V) η
      ((isSheaf_iff_isSheaf_of_type (J.over V) target).1
        (Pseudofunctor.IsPrestack.isSheaf
          (F := Functor.fiberPseudofunctor p₃) J _ _)).isSeparated τ hτ homSection
  let sheaf := (isSheaf_iff_isSheaf_of_type (J.over V) target).1
    (Pseudofunctor.IsPrestack.isSheaf (F := Functor.fiberPseudofunctor p₃) J _ _)
  change (Cleavage.Reindex.idIsoApp (Cleavage.ofIsFibered p₃) V
      ((F.fiberFunctor V).obj x)).hom ≫
    (sheaf cover covering).amalgamate family compatible ≫
      (Cleavage.Reindex.idIsoApp (Cleavage.ofIsFibered p₃) V
        ((F.fiberFunctor V).obj x)).inv = 𝟙 _
  suffices he : (sheaf cover covering).amalgamate family compatible = 𝟙 _ by
    rw [he]
    change (Cleavage.Reindex.idIsoApp (Cleavage.ofIsFibered p₃) V
      ((F.fiberFunctor V).obj x)).hom ≫ 𝟙 _ ≫
        (Cleavage.Reindex.idIsoApp (Cleavage.ofIsFibered p₃) V
          ((F.fiberFunctor V).obj x)).inv = 𝟙 _
    simp only [Category.id_comp, Iso.hom_inv_id]
  let source := (Functor.fiberPseudofunctor p₁).presheafHom x x ⋙
    uliftFunctor.{max vS₁ vS₂, vS₁}
  let τ : ∀ W, source.obj W → target.obj W := fun W δ ↦
    ((HomPresheaf.Chosen.map F x x).app W (ULift.up δ.down)).down
  have hτ : ∀ {W Z} (k : W ⟶ Z) (s : source.obj W),
      τ Z (source.map k s) = target.map k (τ W s) := by
    intro W Z k s
    let sF : ((Functor.fiberPseudofunctor p₁).presheafHom x x ⋙
        uliftFunctor.{max vS₁ vS₃, vS₁}).obj W := ULift.up s.down
    have h := NatTrans.naturality_apply (HomPresheaf.Chosen.map F x x) k sF
    exact congrArg ULift.down h
  letI := (hi.isLocalEquivalence.1 x x).1
  let sId : source.obj (op (Over.mk (𝟙 V))) :=
    ULift.up (𝟙 ((Cleavage.ofIsFibered p₁).reindexObj (𝟙 V) x))
  have image_id : η.app (op (Over.mk (𝟙 V))) sId = homSection := by
    simp [sId, η, HomPresheaf.Chosen.map.app.apply, homSection, unitX, unitY]
    rfl
  have target_id : τ (op (Over.mk (𝟙 V))) sId = 𝟙 _ := by
    simp [sId, τ, HomPresheaf.Chosen.map.app.apply]
    rfl
  have ham := mappedLocalPreimage_isAmalgamation (J.over V) η
    sheaf.isSeparated τ hτ (W := Over.mk (𝟙 V)) sId
  rw [image_id, target_id] at ham
  apply (sheaf cover covering).isSeparatedFor.ext
  intro W h hh
  rw [(sheaf cover covering).valid_glue compatible h hh]
  exact (ham h hh).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Hom-presheaf restriction preserves composition by cancellation of the
pseudofunctor comparison isomorphism at the middle object. -/
private theorem descentLift_homPresheaf_comp
    (H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vS₃, uS₃})
    {U : C} (x y z : H.obj (.mk (op U)))
    {W Z : (Over U)ᵒᵖ} (k : W ⟶ Z)
    (a : (H.presheafHom x y).obj W) (b : (H.presheafHom y z).obj W) :
    (H.presheafHom x z).map k (a ≫ b) =
      (H.presheafHom x y).map k a ≫ (H.presheafHom y z).map k b := by
  change Pseudofunctor.LocallyDiscreteOpToCat.pullHom (a ≫ b)
    k.unop.left Z.unop.hom Z.unop.hom (Over.w k.unop) (Over.w k.unop) =
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom a
      k.unop.left Z.unop.hom Z.unop.hom (Over.w k.unop) (Over.w k.unop) ≫
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom b
      k.unop.left Z.unop.hom Z.unop.hom (Over.w k.unop) (Over.w k.unop)
  simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, Functor.map_comp,
    Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc]

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Composition can be checked on the intersection of the two image sieves. -/
private theorem descentLift_homImage_comp
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) {V : C} (x y z : p₁.Fiber V)
    (g : (i.fiberFunctor V).obj x ⟶ (i.fiberFunctor V).obj y)
    (h : (i.fiberFunctor V).obj y ⟶ (i.fiberFunctor V).obj z) :
    descentLift_homImage hi F x z (g ≫ h) =
      descentLift_homImage hi F x y g ≫ descentLift_homImage hi F y z h := by
  classical
  letI : Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p₃) J :=
    (inferInstance : IsStack.OnSite J p₃).toIsStack.toIsPrestack
  let P (a b : p₁.Fiber V) := (Functor.fiberPseudofunctor p₁).presheafHom a b ⋙
    uliftFunctor.{max vS₁ vS₂, vS₁}
  let Q (a b : p₁.Fiber V) := (Functor.fiberPseudofunctor p₂).presheafHom
    ((i.fiberFunctor V).obj a) ((i.fiberFunctor V).obj b) ⋙
    uliftFunctor.{max vS₁ vS₂, vS₂}
  let T (a b : p₁.Fiber V) := (Functor.fiberPseudofunctor p₃).presheafHom
    ((F.fiberFunctor V).obj a) ((F.fiberFunctor V).obj b)
  let η (a b : p₁.Fiber V) : P a b ⟶ Q a b := HomPresheaf.Chosen.map i a b
  let τ (a b : p₁.Fiber V) : ∀ W, (P a b).obj W → (T a b).obj W := fun W δ ↦
    ((HomPresheaf.Chosen.map F a b).app W (ULift.up δ.down)).down
  have hτ (a b : p₁.Fiber V) : ∀ {W Z} (k : W ⟶ Z) (δ : (P a b).obj W),
      τ a b Z ((P a b).map k δ) = (T a b).map k (τ a b W δ) := by
    intro W Z k δ
    let δF : ((Functor.fiberPseudofunctor p₁).presheafHom a b ⋙
      uliftFunctor.{max vS₁ vS₃, vS₁}).obj W := ULift.up δ.down
    have hn := NatTrans.naturality_apply (HomPresheaf.Chosen.map F a b) k δF
    exact congrArg ULift.down hn
  let hS (a b : p₁.Fiber V) : Presheaf.IsSheaf (J.over V) (T a b) :=
    Pseudofunctor.IsPrestack.isSheaf (F := Functor.fiberPseudofunctor p₃) J _ _
  letI (a b : p₁.Fiber V) : Presheaf.IsLocallyInjective (J.over V) (η a b) :=
    (hi.isLocalEquivalence.1 a b).1
  letI (a b : p₁.Fiber V) : Presheaf.IsLocallySurjective (J.over V) (η a b) :=
    (hi.isLocalEquivalence.1 a b).2
  let E (a b : p₁.Fiber V) {W : Over V} (s : (Q a b).obj (op W)) :=
    mappedLocalPreimage_amalgamate (J.over V) (η a b)
      ((isSheaf_iff_isSheaf_of_type (J.over V) (T a b)).1 (hS a b)).isSeparated
      (τ a b) (hτ a b) (hS a b) s
  let u (a : p₁.Fiber V) :=
    Cleavage.Reindex.idIsoApp (Cleavage.ofIsFibered p₂) V ((i.fiberFunctor V).obj a)
  let v (a : p₁.Fiber V) :=
    Cleavage.Reindex.idIsoApp (Cleavage.ofIsFibered p₃) V ((F.fiberFunctor V).obj a)
  let sg : (Q x y).obj (op (Over.mk (𝟙 V))) := ULift.up ((u x).inv ≫ g ≫ (u y).hom)
  let sh : (Q y z).obj (op (Over.mk (𝟙 V))) := ULift.up ((u y).inv ≫ h ≫ (u z).hom)
  have he : E x z (ULift.up (sg.down ≫ sh.down)) = E x y sg ≫ E y z sh := by
    apply mappedLocalPreimage_amalgamate_binary (J.over V) (η x y) (η y z) (η x z)
      (hS x y) (hS y z) (hS x z) (τ x y) (τ y z) (τ x z)
      (hτ x y) (hτ y z) (hτ x z)
      (fun _ a b ↦ ULift.up (a.down ≫ b.down))
      (fun _ a b ↦ ULift.up (a.down ≫ b.down))
      (fun _ a b ↦ a ≫ b)
    · intro W Z k a b
      apply ULift.ext
      change Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := Functor.fiberPseudofunctor p₂) (a.down ≫ b.down)
        k.unop.left Z.unop.hom Z.unop.hom (Over.w k.unop) (Over.w k.unop) = _
      exact descentLift_homPresheaf_comp (Functor.fiberPseudofunctor p₂) _ _ _ k a.down b.down
    · intro W Z k a b
      change Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := Functor.fiberPseudofunctor p₃) (a ≫ b)
        k.unop.left Z.unop.hom Z.unop.hom (Over.w k.unop) (Over.w k.unop) = _
      exact descentLift_homPresheaf_comp (Functor.fiberPseudofunctor p₃) _ _ _ k a b
    · intro W a b
      apply ULift.ext
      simp [η, HomPresheaf.Chosen.map.app.apply, Functor.map_comp, Category.assoc]
    · intro W a b
      simp [τ, HomPresheaf.Chosen.map.app.apply, Functor.map_comp, Category.assoc]
  have hs : (ULift.up (sg.down ≫ sh.down) : (Q x z).obj (op (Over.mk (𝟙 V)))) =
      ULift.up ((u x).inv ≫ (g ≫ h) ≫ (u z).hom) := by
    simp [sg, sh, Category.assoc]
  rw [hs] at he
  change (v x).hom ≫ E x z (W := Over.mk (𝟙 V)) (ULift.up ((u x).inv ≫ (g ≫ h) ≫ (u z).hom)) ≫ (v z).inv =
    ((v x).hom ≫ E x y sg ≫ (v y).inv) ≫ ((v y).hom ≫ E y z sh ≫ (v z).inv)
  rw [he]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 2000000 in
private noncomputable def descentLift_isoImage
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) {V : C} (x y : p₁.Fiber V)
    (e : (i.fiberFunctor V).obj x ≅ (i.fiberFunctor V).obj y) :
    (F.fiberFunctor V).obj x ≅ (F.fiberFunctor V).obj y :=
  { hom := (descentLift_homImage hi F) x y e.hom
    inv := (descentLift_homImage hi F) y x e.inv
    hom_inv_id := by
      rw [← descentLift_homImage_comp, e.hom_inv_id, descentLift_homImage_id]
    inv_hom_id := by
      rw [← descentLift_homImage_comp, e.inv_hom_id, descentLift_homImage_id] }

set_option maxHeartbeats 2000000 in
private noncomputable def descentLift_cover
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) {V : C} (y : p₂.Fiber V) : J.Cover V := ⟨EssentialImage.sieve i y, hi.isLocalEquivalence.2 y⟩

set_option maxHeartbeats 2000000 in
private noncomputable def descentLift_model
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) {V : C} (y : p₂.Fiber V) (I : ((descentLift_cover hi F) y).Arrow) : p₁.Fiber I.Y := Classical.choose I.hf

set_option maxHeartbeats 2000000 in
private noncomputable def descentLift_modelIso
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) {V : C} (y : p₂.Fiber V) (I : ((descentLift_cover hi F) y).Arrow) :
    (i.fiberFunctor I.Y).obj ((descentLift_model hi F) y I) ≅ (Cleavage.ofIsFibered p₂).reindexObj I.f y := Classical.choice (Classical.choose_spec I.hf)

set_option maxHeartbeats 2000000 in
private noncomputable def descentLift_overlap
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) {V W : C} (y : p₂.Fiber V) (q : W ⟶ V)
    (I K : ((descentLift_cover hi F) y).Arrow) (a : W ⟶ I.Y) (b : W ⟶ K.Y)
    (ha : a ≫ I.f = q) (hb : b ≫ K.f = q) :
    (i.fiberFunctor W).obj ((Cleavage.ofIsFibered p₁).reindexObj a ((descentLift_model hi F) y I)) ≅
      (i.fiberFunctor W).obj ((Cleavage.ofIsFibered p₁).reindexObj b ((descentLift_model hi F) y K)) := (Reindex.mapIso i (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₂) a ((descentLift_model hi F) y I)).symm ≪≫
    ((Cleavage.ofIsFibered p₂).reindex a).mapIso ((descentLift_modelIso hi F) y I) ≪≫
    (Cleavage.Reindex.compIsoApp (Cleavage.ofIsFibered p₂) I.f a y).symm ≪≫
    eqToIso (congrArg (fun h ↦ (Cleavage.ofIsFibered p₂).reindexObj h y) (ha.trans hb.symm)) ≪≫
    Cleavage.Reindex.compIsoApp (Cleavage.ofIsFibered p₂) K.f b y ≪≫
    (((Cleavage.ofIsFibered p₂).reindex b).mapIso ((descentLift_modelIso hi F) y K)).symm ≪≫
    Reindex.mapIso i (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₂) b ((descentLift_model hi F) y K)

set_option backward.isDefEq.respectTransparency false in
/-- A local model compared with itself has identity transition. -/
private theorem descentLift_overlap_self
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) {V W : C} (y : p₂.Fiber V) (q : W ⟶ V)
    (I : ((descentLift_cover hi F) y).Arrow) (a : W ⟶ I.Y)
    (ha : a ≫ I.f = q) :
    ((descentLift_overlap hi F) y q I I a a ha ha).hom = 𝟙 _ := by
  simp only [descentLift_overlap, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.mapIso_inv, eqToIso_refl, Iso.refl_hom,
    Category.id_comp, Category.comp_id, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    Iso.map_hom_inv_id_assoc, Iso.map_inv_hom_id_assoc, Iso.inv_hom_id,
    eqToIso.hom, eqToHom_trans, eqToHom_trans_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Local model comparisons satisfy the cocycle law before applying `F`. -/
private theorem descentLift_overlap_comp
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) {V W : C} (y : p₂.Fiber V) (q : W ⟶ V)
    (I K L : ((descentLift_cover hi F) y).Arrow)
    (a : W ⟶ I.Y) (b : W ⟶ K.Y) (c : W ⟶ L.Y)
    (ha : a ≫ I.f = q) (hb : b ≫ K.f = q) (hc : c ≫ L.f = q) :
    ((descentLift_overlap hi F) y q I K a b ha hb).hom ≫
      ((descentLift_overlap hi F) y q K L b c hb hc).hom =
        ((descentLift_overlap hi F) y q I L a c ha hc).hom := by
  simp only [descentLift_overlap, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.mapIso_inv, eqToIso_refl, Iso.refl_hom,
    Category.id_comp, Category.comp_id, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    Iso.map_hom_inv_id_assoc, Iso.map_inv_hom_id_assoc, Iso.inv_hom_id,
    eqToIso.hom, eqToHom_trans, eqToHom_trans_assoc]

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private noncomputable def descentLift_datum
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) {V : C} (y : p₂.Fiber V) :
    (Functor.fiberPseudofunctor p₃).DescentData (fun I : ((descentLift_cover hi F) y).Arrow ↦ I.f) :=
  { obj I := (F.fiberFunctor I.Y).obj ((descentLift_model hi F) y I)
    hom W q I K a b ha hb :=
      (Reindex.mapIso F (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₃) a ((descentLift_model hi F) y I)).hom ≫
        (descentLift_homImage hi F) _ _ ((descentLift_overlap hi F) y q I K a b ha hb).hom ≫
          (Reindex.mapIso F (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₃) b ((descentLift_model hi F) y K)).inv
    pullHom_hom := by sorry
    hom_self := by
      intro W q I a ha
      rw [descentLift_overlap_self, descentLift_homImage_id]
      simp only [Category.id_comp, Iso.hom_inv_id]
    hom_comp := by
      intro W q I K L a b c ha hb hc
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      congr 1
      rw [← Category.assoc, ← descentLift_homImage_comp, descentLift_overlap_comp] }

set_option maxHeartbeats 2000000 in
private noncomputable def descentLift_effective
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) {V : C} (y : p₂.Fiber V) := @Functor.asEquivalence _ _ _ _
    ((Functor.fiberPseudofunctor p₃).toDescentData (fun I : ((descentLift_cover hi F) y).Arrow ↦ I.f))
    (Pseudofunctor.isEquivalence_toDescentData (Functor.fiberPseudofunctor p₃) _
      (by simpa only [GrothendieckTopology.Cover.ofArrows_eq] using ((descentLift_cover hi F) y).property))

set_option maxHeartbeats 2000000 in
private noncomputable def descentLift_glue
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) {V : C} (y : p₂.Fiber V) : p₃.Fiber V := ((descentLift_effective hi F) y).inverse.obj ((descentLift_datum hi F) y)

set_option maxHeartbeats 2000000 in
private noncomputable def descentLift_glueIso
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) {V : C} (y : p₂.Fiber V) (I : ((descentLift_cover hi F) y).Arrow) :
    (Cleavage.ofIsFibered p₃).reindexObj I.f ((descentLift_glue hi F) y) ≅ (F.fiberFunctor I.Y).obj ((descentLift_model hi F) y I) :=
  { hom := (((descentLift_effective hi F) y).counitIso.app ((descentLift_datum hi F) y)).hom.hom I
    inv := (((descentLift_effective hi F) y).counitIso.app ((descentLift_datum hi F) y)).inv.hom I
    hom_inv_id := by
      exact congrArg (fun φ ↦ φ.hom I)
        (((descentLift_effective hi F) y).counitIso.app
          ((descentLift_datum hi F) y)).hom_inv_id
    inv_hom_id := by
      exact congrArg (fun φ ↦ φ.hom I)
        (((descentLift_effective hi F) y).counitIso.app
          ((descentLift_datum hi F) y)).inv_hom_id }

/-- The effective-descent comparison satisfies the overlap square because
it is the component of the counit in the category of descent data. -/
private theorem descentLift_glueIso_comm
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) {V W : C} (y : p₂.Fiber V) (q : W ⟶ V)
    (I K : ((descentLift_cover hi F) y).Arrow) (a : W ⟶ I.Y) (b : W ⟶ K.Y)
    (ha : a ≫ I.f = q) (hb : b ≫ K.f = q) :
    ((Cleavage.ofIsFibered p₃).reindex a).map
        ((descentLift_glueIso hi F) y I).hom ≫
      ((descentLift_datum hi F) y).hom q a b ha hb =
    (((Functor.fiberPseudofunctor p₃).toDescentData
      (fun I : ((descentLift_cover hi F) y).Arrow ↦ I.f)).obj
        ((descentLift_glue hi F) y)).hom q a b ha hb ≫
      ((Cleavage.ofIsFibered p₃).reindex b).map
        ((descentLift_glueIso hi F) y K).hom := by
  exact ((((descentLift_effective hi F) y).counitIso.app
    ((descentLift_datum hi F) y)).hom).comm q a b ha hb

set_option maxHeartbeats 2000000 in
private noncomputable def descentLift_mapSieve
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃)
    {V W : C} (y : p₂.Fiber V) (z : p₂.Fiber W) (g : V ⟶ W) := (Sieve.overEquiv (Over.mk (𝟙 V))).symm
      (EssentialImage.sieve i y ⊓ (EssentialImage.sieve i z).pullback g)

set_option maxHeartbeats 2000000 in
private noncomputable def descentLift_mapTarget
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃)
    {V W : C} (y : p₂.Fiber V) (z : p₂.Fiber W) (g : V ⟶ W) := (Functor.fiberPseudofunctor p₃).presheafHom ((descentLift_glue hi F) y)
      ((Cleavage.ofIsFibered p₃).reindexObj g ((descentLift_glue hi F) z))

set_option maxHeartbeats 2000000 in
private noncomputable def descentLift_mapFamily
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃)
    {V W : C} (y : p₂.Fiber V) (z : p₂.Fiber W) (g : V ⟶ W)
    (β : y ⟶ (Cleavage.ofIsFibered p₂).reindexObj g z) :
    Presieve.FamilyOfElements (descentLift_mapTarget hi F y z g)
      (descentLift_mapSieve hi F y z g).arrows := fun A h hh ↦
  let Iy : ((descentLift_cover hi F) y).Arrow := ⟨A.left, h.left, hh.1⟩
  let Iz : ((descentLift_cover hi F) z).Arrow := ⟨A.left, h.left ≫ g, hh.2⟩
  let localArrow := ((descentLift_modelIso hi F) y Iy).hom ≫ ((Cleavage.ofIsFibered p₂).reindex h.left).map β ≫
    (Cleavage.Reindex.compIsoApp (Cleavage.ofIsFibered p₂) g h.left z).inv ≫ ((descentLift_modelIso hi F) z Iz).inv
  let value := ((descentLift_glueIso hi F) y Iy).hom ≫ (descentLift_homImage hi F) _ _ localArrow ≫
    ((descentLift_glueIso hi F) z Iz).inv ≫ (Cleavage.Reindex.compIsoApp (Cleavage.ofIsFibered p₃) g h.left ((descentLift_glue hi F) z)).hom
  -- A slice arrow into the identity has the displayed structural map.
  eqToHom (congrArg (fun t ↦ (Cleavage.ofIsFibered p₃).reindexObj t ((descentLift_glue hi F) y))
    ((Over.w h).symm.trans (Category.comp_id _))) ≫
    value ≫ eqToHom (congrArg (fun t ↦ (Cleavage.ofIsFibered p₃).reindexObj t ((Cleavage.ofIsFibered p₃).reindexObj g ((descentLift_glue hi F) z)))
      ((Category.comp_id _).symm.trans (Over.w h)))

set_option maxHeartbeats 2000000 in
/-- Compatibility of the actual arrows between the chosen descent gluings. -/
private theorem descentLift_mapFamily_compatible
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃)
    {V W : C} (y : p₂.Fiber V) (z : p₂.Fiber W) (g : V ⟶ W)
    (β : y ⟶ (Cleavage.ofIsFibered p₂).reindexObj g z) :
    (descentLift_mapFamily hi F y z g β).Compatible := by sorry

set_option maxHeartbeats 2000000 in
private noncomputable def descentLift_mapFiber
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃)
    {V W : C} (y : p₂.Fiber V) (z : p₂.Fiber W) (g : V ⟶ W)
    (β : y ⟶ (Cleavage.ofIsFibered p₂).reindexObj g z) :
    descentLift_glue hi F y ⟶
      (Cleavage.ofIsFibered p₃).reindexObj g (descentLift_glue hi F z) := by
  classical
  letI : Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p₃) J :=
    (inferInstance : IsStack.OnSite J p₃).toIsStack.toIsPrestack
  let R := EssentialImage.sieve i y ⊓ (EssentialImage.sieve i z).pullback g
  have hR : R ∈ J V := J.intersection_covering
    (hi.isLocalEquivalence.2 y) (J.pullback_stable g (hi.isLocalEquivalence.2 z))
  let sieve := descentLift_mapSieve hi F y z g
  let target := descentLift_mapTarget hi F y z g
  let sheaf := (isSheaf_iff_isSheaf_of_type (J.over V) target).1
    (Pseudofunctor.IsPrestack.isSheaf (F := Functor.fiberPseudofunctor p₃) J _ _)
  exact (Cleavage.Reindex.idIsoApp (Cleavage.ofIsFibered p₃) V (descentLift_glue hi F y)).hom ≫
    (sheaf sieve (J.overEquiv_symm_mem_over _ _ hR)).amalgamate
      (descentLift_mapFamily hi F y z g β) (descentLift_mapFamily_compatible hi F y z g β) ≫
        (Cleavage.Reindex.idIsoApp (Cleavage.ofIsFibered p₃) V
          ((Cleavage.ofIsFibered p₃).reindexObj g (descentLift_glue hi F z))).inv

set_option maxHeartbeats 2000000 in
/-- The actual based functor, with effective-descent objects and glued mapFiber arrows. -/
private noncomputable def descentLiftBasedFunctor
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) :
    BasedFunctor (BasedCategory.ofFunctor p₂) (BasedCategory.ofFunctor p₃) :=
  { toFunctor :=
      { obj y := (descentLift_glue hi F (⟨y, rfl⟩ : p₂.Fiber (p₂.obj y))).1
        map {y z} φ :=
          (descentLift_mapFiber hi F ⟨y, rfl⟩ ⟨z, rfl⟩ (p₂.map φ)
            ((Cleavage.ofIsFibered p₂).verticalFactor φ)).1 ≫
              (Cleavage.ofIsFibered p₃).cartesianHom (p₂.map φ) (descentLift_glue hi F ⟨z, rfl⟩)
        map_id := by sorry
        map_comp := by sorry }
    w := by sorry }

set_option maxHeartbeats 2000000 in
/-- The effective-descent based functor preserves strongly cartesian arrows. -/
private theorem descentLift_cartesian_law
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) :
    BasedFunctor.PreservesStronglyCartesian (descentLiftBasedFunctor hi F) := by sorry

set_option maxHeartbeats 2000000 in
private noncomputable def descentLiftFunctor
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) : CartesianBasedFunctor p₂ p₃ := ofBasedFunctor (descentLiftBasedFunctor hi F) (descentLift_cartesian_law hi F)

set_option maxHeartbeats 2000000 in
private noncomputable def descentLift_comparison
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) {V : C} (x : p₁.Fiber V) :
    (descentLift_glue hi F) ((i.fiberFunctor V).obj x) ≅ (F.fiberFunctor V).obj x := by
  classical
  letI : Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p₃) J :=
    (inferInstance : IsStack.OnSite J p₃).toIsStack.toIsPrestack
  let y := (i.fiberFunctor V).obj x
  let localIso (I : ((descentLift_cover hi F) y).Arrow) :
      (F.fiberFunctor I.Y).obj ((descentLift_model hi F) y I) ≅
        (Cleavage.ofIsFibered p₃).reindexObj I.f ((F.fiberFunctor V).obj x) :=
    (descentLift_isoImage hi F) _ _ ((descentLift_modelIso hi F) y I ≪≫ Reindex.mapIso i (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₂) I.f x) ≪≫
      (Reindex.mapIso F (Cleavage.ofIsFibered p₁) (Cleavage.ofIsFibered p₃) I.f x).symm
  let d : (descentLift_datum hi F) y ≅ (((descentLift_effective hi F) y).functor.obj ((F.fiberFunctor V).obj x)) :=
    Pseudofunctor.DescentData.isoMk localIso (by sorry)
  exact ((descentLift_effective hi F) y).inverse.mapIso d ≪≫
    (((descentLift_effective hi F) y).unitIso.app ((F.fiberFunctor V).obj x)).symm

set_option maxHeartbeats 2000000 in
private noncomputable def descentLift_comparisonComponent
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃)
    (x : S₁) :
    (i.toBasedFunctor.comp (descentLiftBasedFunctor hi F)).obj x ≅ F.toBasedFunctor.obj x := by
  classical
  exact Functor.Fiber.fiberInclusion.mapIso
    (descentLift_comparison hi F
      (⟨x, (congrFun (congrArg Functor.obj i.toBasedFunctor.w) x).symm⟩ :
        p₁.Fiber (p₂.obj (i.toFunctor.obj x))))

set_option maxHeartbeats 2000000 in
private theorem descentLift_comparison_naturality
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) :
    ∀ {x y : S₁} (f : x ⟶ y),
      (i.toBasedFunctor.comp (descentLiftBasedFunctor hi F)).map f ≫
          (descentLift_comparisonComponent hi F y).hom =
        (descentLift_comparisonComponent hi F x).hom ≫ F.toBasedFunctor.map f := by sorry

set_option maxHeartbeats 2000000 in
private theorem descentLift_comparison_compatibility
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) :
    ∀ x : S₁, p₃.IsHomLift (𝟙 (p₁.obj x))
      (descentLift_comparisonComponent hi F x).hom := by sorry

set_option maxHeartbeats 2000000 in
/-- Effective descent from the original local-equivalence and target-stack inputs. -/
private noncomputable def descentLift
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) : LiftChoice (i := i) F := ⟨descentLiftFunctor hi F, ObjectProperty.isoMk _
    (BasedNatIso.ofComponents (descentLift_comparisonComponent hi F)
      (descentLift_comparison_naturality hi F) (descentLift_comparison_compatibility hi F))⟩

set_option maxHeartbeats 2000000 in
private noncomputable def descentLiftComparison
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) :
    (precomp p₃ i).obj (descentLift hi F).lift ≅ F := (descentLift hi F).comparison

/-- Equality of natural maps into a separated presheaf may be tested on local preimages. -/
private theorem descentComparison_locallySurjective_ext
    {A : Type*} [Category A] (K : GrothendieckTopology A)
    {P Q : Aᵒᵖ ⥤ Type w} (η : P ⟶ Q)
    [Presheaf.IsLocallySurjective K η] {T : Aᵒᵖ ⥤ Type*}
    (hT : Presieve.IsSeparated K T)
    (τ σ : ∀ W, Q.obj W → T.obj W)
    (hτ : ∀ {W Z} (k : W ⟶ Z) s, τ Z (Q.map k s) = T.map k (τ W s))
    (hσ : ∀ {W Z} (k : W ⟶ Z) s, σ Z (Q.map k s) = T.map k (σ W s))
    (h : ∀ W s, τ W (η.app W s) = σ W (η.app W s))
    {W : Aᵒᵖ} (s : Q.obj W) : τ W s = σ W s := by
  apply (hT _ (Presheaf.imageSieve_mem K η s)).ext
  intro V f hf
  rw [← hτ, ← hσ, ← Presheaf.app_localPreimage η s f hf]
  exact h _ _

set_option backward.isDefEq.respectTransparency false in
/-- A vertical natural transformation commutes with the cartesian reindexing comparisons. -/
private theorem descentComparison_reindex
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    (G H : CartesianBasedFunctor p₁ p₃)
    (χ₁ : p₁.Cleavage) (χ₃ : p₃.Cleavage)
    (α : G.toBasedFunctor ⟶ H.toBasedFunctor)
    {U W : C} (f : W ⟶ U) (x : p₁.Fiber U) :
    (χ₃.reindex f).map ((BasedNatTrans.fiber α U).app x) =
      (Reindex.mapIso G χ₁ χ₃ f x).hom ≫
        (BasedNatTrans.fiber α W).app ((χ₁.reindex f).obj x) ≫
        (Reindex.mapIso H χ₁ χ₃ f x).inv := by
  apply Functor.Fiber.hom_ext
  letI := Functor.Cleavage.cartesianHom.isStronglyCartesian χ₃ f ((H.fiberFunctor U).obj x)
  apply Functor.IsStronglyCartesian.ext p₃ f
    (χ₃.cartesianHom f ((H.fiberFunctor U).obj x)) (𝟙 W)
  change ((χ₃.reindex f).map ((BasedNatTrans.fiber α U).app x)).1 ≫
      χ₃.cartesianHom f ((H.fiberFunctor U).obj x) =
    ((Reindex.mapIso G χ₁ χ₃ f x).hom.1 ≫
      α.toNatTrans.app ((χ₁.reindex f).obj x).1 ≫
      (Reindex.mapIso H χ₁ χ₃ f x).inv.1) ≫ _
  rw [Functor.Cleavage.reindex.map_fac]
  simp only [Category.assoc]
  rw [Reindex.mapIso.inv.fac, ← α.toNatTrans.naturality]
  rw [← Category.assoc, Reindex.mapIso.hom.fac]
  rfl


set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Naturality on image objects extends from source arrows to all target arrows by local
surjectivity of the Hom map and separatedness of the target Hom presheaf. -/
private theorem descentComparison_image_naturality
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (G H : CartesianBasedFunctor p₂ p₃)
    (α : (i.comp G).toBasedFunctor ≅ (i.comp H).toBasedFunctor)
    {U : C} (x y : p₁.Fiber U)
    (g : (i.fiberFunctor U).obj x ⟶ (i.fiberFunctor U).obj y) :
    (G.fiberFunctor U).map g ≫ (BasedNatIso.fiber α U).hom.app y =
      (BasedNatIso.fiber α U).hom.app x ≫ (H.fiberFunctor U).map g := by
  classical
  let χ₁ := Cleavage.ofIsFibered p₁
  let χ₂ := Cleavage.ofIsFibered p₂
  let χ₃ := Cleavage.ofIsFibered p₃
  let R := Functor.fiberPseudofunctor p₃
  letI : R.IsPrestack J :=
    (inferInstance : IsStack.OnSite J p₃).toIsStack.toIsPrestack
  let ix := (i.fiberFunctor U).obj x
  let iy := (i.fiberFunctor U).obj y
  let a (V : C) (z : p₁.Fiber V) := (BasedNatIso.fiber α V).hom.app z
  let Q := (Functor.fiberPseudofunctor p₂).presheafHom ix iy ⋙
    uliftFunctor.{max vS₁ vS₂, vS₂}
  let T := R.presheafHom ((G.fiberFunctor U).obj ix) ((H.fiberFunctor U).obj iy)
  let post := Pseudofunctor.PresheafHom.Postcomp.map R
    (x := (G.fiberFunctor U).obj ix) (a U y)
  let pre := Pseudofunctor.PresheafHom.Precomp.map R
    (z := (H.fiberFunctor U).obj iy) (a U x)
  let τ : ∀ W, Q.obj W → T.obj W := fun W s ↦
    post.app W (((HomPresheaf.Chosen.map G ix iy).app W (ULift.up s.down)).down)
  let σ : ∀ W, Q.obj W → T.obj W := fun W s ↦
    pre.app W (((HomPresheaf.Chosen.map H ix iy).app W (ULift.up s.down)).down)
  have hτ : ∀ {W Z} (k : W ⟶ Z) s, τ Z (Q.map k s) = T.map k (τ W s) := by
    intro W Z k s
    let sG : ((Functor.fiberPseudofunctor p₂).presheafHom ix iy ⋙
      uliftFunctor.{max vS₂ vS₃, vS₂}).obj W := ULift.up s.down
    have hm := congrArg ULift.down (NatTrans.naturality_apply
      (HomPresheaf.Chosen.map G ix iy) k sG)
    exact (congrArg (fun t ↦ post.app Z t) hm).trans
      (NatTrans.naturality_apply post k _)
  have hσ : ∀ {W Z} (k : W ⟶ Z) s, σ Z (Q.map k s) = T.map k (σ W s) := by
    intro W Z k s
    let sH : ((Functor.fiberPseudofunctor p₂).presheafHom ix iy ⋙
      uliftFunctor.{max vS₂ vS₃, vS₂}).obj W := ULift.up s.down
    have hm := congrArg ULift.down (NatTrans.naturality_apply
      (HomPresheaf.Chosen.map H ix iy) k sH)
    exact (congrArg (fun t ↦ pre.app Z t) hm).trans
      (NatTrans.naturality_apply pre k _)
  have ha (W : (Over U)ᵒᵖ) (z : p₁.Fiber U) :
      (χ₃.reindex W.unop.hom).map (a U z) =
        (Reindex.mapIso G χ₂ χ₃ W.unop.hom ((i.fiberFunctor U).obj z)).hom ≫
          (G.fiberFunctor W.unop.left).map (Reindex.mapIso i χ₁ χ₂ W.unop.hom z).hom ≫
          a W.unop.left ((χ₁.reindex W.unop.hom).obj z) ≫
          (H.fiberFunctor W.unop.left).map (Reindex.mapIso i χ₁ χ₂ W.unop.hom z).inv ≫
          (Reindex.mapIso H χ₂ χ₃ W.unop.hom ((i.fiberFunctor U).obj z)).inv := by
    have hh := descentComparison_reindex (i.comp G) (i.comp H) χ₁ χ₃
      α.hom W.unop.hom z
    rw [Reindex.mapIso.comp.hom, Reindex.mapIso.comp.inv] at hh
    simpa only [a, BasedNatIso.fiber.hom, Category.assoc] using hh
  have hon : ∀ W s,
      τ W ((HomPresheaf.Chosen.map i x y).app W s) =
        σ W ((HomPresheaf.Chosen.map i x y).app W s) := by
    intro W s
    dsimp only [τ, σ, post, pre]
    simp only [HomPresheaf.Chosen.map.app.apply,
      Pseudofunctor.PresheafHom.Postcomp.appApply,
      Pseudofunctor.PresheafHom.Precomp.appApply, Category.assoc]
    change (Reindex.mapIso G χ₂ χ₃ W.unop.hom ix).hom ≫
        (G.fiberFunctor W.unop.left).map
          ((Reindex.mapIso i χ₁ χ₂ W.unop.hom x).hom ≫
            (i.fiberFunctor W.unop.left).map s.down ≫
            (Reindex.mapIso i χ₁ χ₂ W.unop.hom y).inv) ≫
        (Reindex.mapIso G χ₂ χ₃ W.unop.hom iy).inv ≫
        (χ₃.reindex W.unop.hom).map (a U y) =
      (χ₃.reindex W.unop.hom).map (a U x) ≫
        (Reindex.mapIso H χ₂ χ₃ W.unop.hom ix).hom ≫
        (H.fiberFunctor W.unop.left).map
          ((Reindex.mapIso i χ₁ χ₂ W.unop.hom x).hom ≫
            (i.fiberFunctor W.unop.left).map s.down ≫
            (Reindex.mapIso i χ₁ χ₂ W.unop.hom y).inv) ≫
        (Reindex.mapIso H χ₂ χ₃ W.unop.hom iy).inv
    rw [ha W x, ha W y]
    simp only [ix, iy, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.map_inv_hom_id_assoc]
    have hn := (BasedNatIso.fiber α W.unop.left).hom.naturality s.down
    change (G.fiberFunctor W.unop.left).map ((i.fiberFunctor W.unop.left).map s.down) ≫
        a W.unop.left ((χ₁.reindex W.unop.hom).obj y) =
      a W.unop.left ((χ₁.reindex W.unop.hom).obj x) ≫
        (H.fiberFunctor W.unop.left).map ((i.fiberFunctor W.unop.left).map s.down) at hn
    simpa only [Category.assoc] using congrArg (fun t ↦
      (Reindex.mapIso G χ₂ χ₃ W.unop.hom ix).hom ≫
        (G.fiberFunctor W.unop.left).map (Reindex.mapIso i χ₁ χ₂ W.unop.hom x).hom ≫
        t ≫ (H.fiberFunctor W.unop.left).map (Reindex.mapIso i χ₁ χ₂ W.unop.hom y).inv ≫
        (Reindex.mapIso H χ₂ χ₃ W.unop.hom iy).inv) hn
  letI := (hi.isLocalEquivalence.1 x y).2
  have he := descentComparison_locallySurjective_ext (J.over U)
    (HomPresheaf.Chosen.map i x y)
    ((isSheaf_iff_isSheaf_of_type (J.over U) T).1
      (Pseudofunctor.IsPrestack.isSheaf (F := R) J _ _)).isSeparated
    τ σ hτ hσ hon (W := op (Over.mk (𝟙 U)))
    (ULift.up ((χ₂.reindex (𝟙 U)).map g))
  dsimp only [τ, σ, post, pre] at he
  simp only [HomPresheaf.Chosen.map.app.apply,
    Pseudofunctor.PresheafHom.Postcomp.appApply,
    Pseudofunctor.PresheafHom.Precomp.appApply, Category.assoc] at he
  change (Reindex.mapIso G χ₂ χ₃ (𝟙 U) ix).hom ≫
      (G.fiberFunctor U).map ((χ₂.reindex (𝟙 U)).map g) ≫
      (Reindex.mapIso G χ₂ χ₃ (𝟙 U) iy).inv ≫
      (χ₃.reindex (𝟙 U)).map (a U y) =
    (χ₃.reindex (𝟙 U)).map (a U x) ≫
      (Reindex.mapIso H χ₂ χ₃ (𝟙 U) ix).hom ≫
      (H.fiberFunctor U).map ((χ₂.reindex (𝟙 U)).map g) ≫
      (Reindex.mapIso H χ₂ χ₃ (𝟙 U) iy).inv at he
  dsimp only [ix, iy] at he
  rw [← reassoc_of% (Reindex.mapIso.conjugation.reindex G χ₂ χ₃ (𝟙 U) g),
    ← Reindex.mapIso.conjugation.reindex H χ₂ χ₃ (𝟙 U) g,
    ← Functor.map_comp, ← Functor.map_comp] at he
  have ht := congrArg (fun t ↦
    (Cleavage.Reindex.idIsoApp χ₃ U _).hom ≫ t ≫
      (Cleavage.Reindex.idIsoApp χ₃ U _).inv) he
  simpa only [Cleavage.Reindex.idIsoApp.conjugation.toIdentity] using ht


set_option maxHeartbeats 2000000 in
/-- The local comparison evaluated at a specified essential-image representative. -/
private noncomputable def descentComparison_representativeIso
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {i : CartesianBasedFunctor p₁ p₂} [p₃.IsFibered]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F) {V W : C} (y : p₂.Fiber V) (f : W ⟶ V)
    (x : p₁.Fiber W) (e : (i.fiberFunctor W).obj x ≅
      (Cleavage.ofIsFibered p₂).reindexObj f y) :
    (Cleavage.ofIsFibered p₃).reindexObj f ((L₁.lift.fiberFunctor V).obj y) ≅
      (Cleavage.ofIsFibered p₃).reindexObj f ((L₂.lift.fiberFunctor V).obj y) :=
  Reindex.mapIso L₁.lift (Cleavage.ofIsFibered p₂) (Cleavage.ofIsFibered p₃) f y ≪≫
    (L₁.lift.fiberFunctor W).mapIso e.symm ≪≫
    (BasedNatIso.fiber (toBasedIso L₁.comparison) W).app x ≪≫
    ((BasedNatIso.fiber (toBasedIso L₂.comparison) W).app x).symm ≪≫
    (L₂.lift.fiberFunctor W).mapIso e ≪≫
    (Reindex.mapIso L₂.lift (Cleavage.ofIsFibered p₂) (Cleavage.ofIsFibered p₃) f y).symm

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The specified local comparison is independent of the essential-image representative. -/
private theorem descentComparison_representativeIso_independent
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃} (L₁ L₂ : LiftChoice (i := i) F)
    {V W : C} (y : p₂.Fiber V) (f : W ⟶ V)
    (x x' : p₁.Fiber W)
    (e : (i.fiberFunctor W).obj x ≅ (Cleavage.ofIsFibered p₂).reindexObj f y)
    (e' : (i.fiberFunctor W).obj x' ≅ (Cleavage.ofIsFibered p₂).reindexObj f y) :
    descentComparison_representativeIso L₁ L₂ y f x e =
      descentComparison_representativeIso L₁ L₂ y f x' e' := by
  let α := toBasedIso L₁.comparison ≪≫ (toBasedIso L₂.comparison).symm
  have hn := descentComparison_image_naturality hi L₁.lift L₂.lift α x x'
    (e.hom ≫ e'.inv)
  apply Iso.ext
  simp only [descentComparison_representativeIso, Iso.trans_hom, Iso.symm_hom,
    Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv]
  have hb : ∀ z : p₁.Fiber W, (BasedNatIso.fiber α W).hom.app z =
      (BasedNatIso.fiber (toBasedIso L₁.comparison) W).hom.app z ≫
      (BasedNatIso.fiber (toBasedIso L₂.comparison) W).inv.app z := fun _ ↦ rfl
  simp only [hb, Functor.map_comp] at hn
  have h := congrArg (fun t ↦
    (Reindex.mapIso L₁.lift (Cleavage.ofIsFibered p₂) (Cleavage.ofIsFibered p₃) f y).hom ≫
      (L₁.lift.fiberFunctor W).map e.inv ≫ t ≫
      (L₂.lift.fiberFunctor W).map e'.hom ≫
      (Reindex.mapIso L₂.lift (Cleavage.ofIsFibered p₂) (Cleavage.ofIsFibered p₃) f y).inv) hn
  simpa only [Category.assoc, Iso.app_hom, Iso.app_inv,
    Iso.map_inv_hom_id_assoc, Iso.map_inv_hom_id, Category.comp_id] using h.symm

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Restriction of the representative formula is the same formula for the pulled-back
representative; all composition comparisons are the specified cleavage comparisons. -/
private theorem descentComparison_representativeIso_restrict
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {i : CartesianBasedFunctor p₁ p₂} [p₃.IsFibered]
    {F : CartesianBasedFunctor p₁ p₃} (L₁ L₂ : LiftChoice (i := i) F)
    {V W Z : C} (y : p₂.Fiber V) (f : W ⟶ V) (k : Z ⟶ W)
    (x : p₁.Fiber W)
    (e : (i.fiberFunctor W).obj x ≅ (Cleavage.ofIsFibered p₂).reindexObj f y) :
    let χ₁ := Cleavage.ofIsFibered p₁
    let χ₂ := Cleavage.ofIsFibered p₂
    let χ₃ := Cleavage.ofIsFibered p₃
    let e' := (Reindex.mapIso i χ₁ χ₂ k x).symm ≪≫
      (χ₂.reindex k).mapIso e ≪≫ (Cleavage.Reindex.compIsoApp χ₂ f k y).symm
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom
      (F := Functor.fiberPseudofunctor p₃)
      (descentComparison_representativeIso L₁ L₂ y f x e).hom
      k (k ≫ f) (k ≫ f) =
      (descentComparison_representativeIso L₁ L₂ y (k ≫ f)
        ((χ₁.reindex k).obj x) e').hom := by
  dsimp only
  let χ₁ := Cleavage.ofIsFibered p₁
  let χ₂ := Cleavage.ofIsFibered p₂
  let χ₃ := Cleavage.ofIsFibered p₃
  let G := L₁.lift
  let H := L₂.lift
  let α := toBasedIso L₁.comparison ≪≫ (toBasedIso L₂.comparison).symm
  let a (U : C) (z : p₁.Fiber U) := (BasedNatIso.fiber α U).hom.app z
  have ha : (χ₃.reindex k).map (a W x) =
      (Reindex.mapIso G χ₂ χ₃ k ((i.fiberFunctor W).obj x)).hom ≫
        (G.fiberFunctor Z).map (Reindex.mapIso i χ₁ χ₂ k x).hom ≫
        a Z ((χ₁.reindex k).obj x) ≫
        (H.fiberFunctor Z).map (Reindex.mapIso i χ₁ χ₂ k x).inv ≫
        (Reindex.mapIso H χ₂ χ₃ k ((i.fiberFunctor W).obj x)).inv := by
    have hh := descentComparison_reindex (i.comp G) (i.comp H) χ₁ χ₃ α.hom k x
    rw [Reindex.mapIso.comp.hom, Reindex.mapIso.comp.inv] at hh
    simpa only [a, BasedNatIso.fiber.hom, Category.assoc] using hh
  have hb (U : C) (z : p₁.Fiber U) :
      ((BasedNatIso.fiber (toBasedIso L₁.comparison) U).app z).hom ≫
        ((BasedNatIso.fiber (toBasedIso L₂.comparison) U).app z).inv = a U z := rfl
  change Pseudofunctor.LocallyDiscreteOpToCat.pullHom
    (F := χ₃.toPseudofunctor) _ k (k ≫ f) (k ≫ f) = _
  simp only [descentComparison_representativeIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom,
    op_comp, Quiver.Hom.comp_toLoc, Pseudofunctor.mapComp'_eq_mapComp,
    Cleavage.toPseudofunctor.mapComp.hom.app,
    Cleavage.toPseudofunctor.mapComp.inv.app, Category.assoc]
  simp only [reassoc_of% hb]
  change (Cleavage.Reindex.compIsoApp χ₃ f k ((G.fiberFunctor V).obj y)).hom ≫
      (χ₃.reindex k).map
        ((Reindex.mapIso G χ₂ χ₃ f y).hom ≫ (G.fiberFunctor W).map e.inv ≫
          a W x ≫ (H.fiberFunctor W).map e.hom ≫ (Reindex.mapIso H χ₂ χ₃ f y).inv) ≫
      (Cleavage.Reindex.compIsoApp χ₃ f k ((H.fiberFunctor V).obj y)).inv =
    (Reindex.mapIso G χ₂ χ₃ (k ≫ f) y).hom ≫
      (G.fiberFunctor Z).map
        ((Cleavage.Reindex.compIsoApp χ₂ f k y).hom ≫
          (χ₂.reindex k).map e.inv ≫ (Reindex.mapIso i χ₁ χ₂ k x).hom) ≫
      a Z ((χ₁.reindex k).obj x) ≫
      (H.fiberFunctor Z).map
        ((Reindex.mapIso i χ₁ χ₂ k x).inv ≫ (χ₂.reindex k).map e.hom ≫
          (Cleavage.Reindex.compIsoApp χ₂ f k y).inv) ≫
      (Reindex.mapIso H χ₂ χ₃ (k ≫ f) y).inv
  simp only [Functor.map_comp, Category.assoc]
  rw [ha]
  simp only [Category.assoc]
  rw [reassoc_of% (Reindex.mapIso.hom.naturality G χ₂ χ₃ k e.inv)]
  rw [← reassoc_of% (Reindex.mapIso.inv.naturality H χ₂ χ₃ k e.hom)]
  have hG := Reindex.mapIso.specifiedComp.hom G χ₂ χ₃ f k (k ≫ f) rfl y
  have hH := Reindex.mapIso.specifiedComp.inv H χ₂ χ₃ f k (k ≫ f) rfl y
  simp only [Cleavage.Reindex.specifiedCompIsoApp, Cleavage.Reindex.congrIsoApp,
    Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, eqToHom_refl,
    Category.id_comp, Category.comp_id] at hG hH
  change (Cleavage.Reindex.compIsoApp χ₃ f k ((G.fiberFunctor V).obj y)).hom ≫
      (χ₃.reindex k).map (Reindex.mapIso G χ₂ χ₃ f y).hom ≫
      (Reindex.mapIso G χ₂ χ₃ k ((χ₂.reindex f).obj y)).hom =
    (Reindex.mapIso G χ₂ χ₃ (k ≫ f) y).hom ≫
      (G.fiberFunctor Z).map (Cleavage.Reindex.compIsoApp χ₂ f k y).hom at hG
  change (Reindex.mapIso H χ₂ χ₃ k ((χ₂.reindex f).obj y)).inv ≫
      (χ₃.reindex k).map (Reindex.mapIso H χ₂ χ₃ f y).inv ≫
      (Cleavage.Reindex.compIsoApp χ₃ f k ((H.fiberFunctor V).obj y)).inv =
    (H.fiberFunctor Z).map (Cleavage.Reindex.compIsoApp χ₂ f k y).inv ≫
      (Reindex.mapIso H χ₂ χ₃ (k ≫ f) y).inv at hH
  simp only [χ₂, Cleavage.reindex.obj] at hG hH ⊢
  rw [reassoc_of% hG, hH]

set_option maxHeartbeats 2000000 in
private noncomputable def descentComparison_cover
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F) {V : C} (y : p₂.Fiber V) : J.Cover V := ⟨EssentialImage.sieve i y, hi.isLocalEquivalence.2 y⟩

set_option maxHeartbeats 2000000 in
private noncomputable def descentComparison_localIso
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F) {V : C} (y : p₂.Fiber V) (I : ((descentComparison_cover hi L₁ L₂) y).Arrow) :
    (Cleavage.ofIsFibered p₃).reindexObj I.f ((L₁.lift.fiberFunctor V).obj y) ≅
      (Cleavage.ofIsFibered p₃).reindexObj I.f ((L₂.lift.fiberFunctor V).obj y) := let x := Classical.choose I.hf
  let e := Classical.choice (Classical.choose_spec I.hf)
  Reindex.mapIso L₁.lift (Cleavage.ofIsFibered p₂) (Cleavage.ofIsFibered p₃) I.f y ≪≫
    (L₁.lift.fiberFunctor I.Y).mapIso e.symm ≪≫
    (BasedNatIso.fiber (toBasedIso L₁.comparison) I.Y).app x ≪≫
    ((BasedNatIso.fiber (toBasedIso L₂.comparison) I.Y).app x).symm ≪≫
    (L₂.lift.fiberFunctor I.Y).mapIso e ≪≫
    (Reindex.mapIso L₂.lift (Cleavage.ofIsFibered p₂) (Cleavage.ofIsFibered p₃) I.f y).symm

set_option maxHeartbeats 2000000 in
/-- Any specified representative computes the selected local comparison. -/
private theorem descentComparison_localIso_eq
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃} (L₁ L₂ : LiftChoice (i := i) F)
    {V : C} (y : p₂.Fiber V) (I : ((descentComparison_cover hi L₁ L₂) y).Arrow)
    (x : p₁.Fiber I.Y)
    (e : (i.fiberFunctor I.Y).obj x ≅ (Cleavage.ofIsFibered p₂).reindexObj I.f y) :
    descentComparison_localIso hi L₁ L₂ y I =
      descentComparison_representativeIso L₁ L₂ y I.f x e := by
  classical
  exact descentComparison_representativeIso_independent hi L₁ L₂ y I.f
    (Classical.choose I.hf) x (Classical.choice (Classical.choose_spec I.hf)) e

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected local comparison commutes with restriction, independently of the
representative selected on the smaller arrow. -/
private theorem descentComparison_localIso_restrict
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃} (L₁ L₂ : LiftChoice (i := i) F)
    {V : C} (y : p₂.Fiber V) (I : ((descentComparison_cover hi L₁ L₂) y).Arrow)
    {Z : C} (k : Z ⟶ I.Y) (hk : EssentialImage.sieve i y (k ≫ I.f)) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom
      (F := Functor.fiberPseudofunctor p₃)
      (descentComparison_localIso hi L₁ L₂ y I).hom k (k ≫ I.f) (k ≫ I.f) =
      (descentComparison_localIso hi L₁ L₂ y ⟨Z, k ≫ I.f, hk⟩).hom := by
  classical
  let χ₁ := Cleavage.ofIsFibered p₁
  let χ₂ := Cleavage.ofIsFibered p₂
  let x := Classical.choose I.hf
  let e := Classical.choice (Classical.choose_spec I.hf)
  let e' := (Reindex.mapIso i χ₁ χ₂ k x).symm ≪≫
    (χ₂.reindex k).mapIso e ≪≫ (Cleavage.Reindex.compIsoApp χ₂ I.f k y).symm
  rw [descentComparison_localIso_eq hi L₁ L₂ y I x e,
    descentComparison_representativeIso_restrict]
  exact congrArg Iso.hom
    (descentComparison_localIso_eq hi L₁ L₂ y ⟨Z, k ≫ I.f, hk⟩
      ((χ₁.reindex k).obj x) e').symm

set_option maxHeartbeats 2000000 in
private theorem descentComparison_localIso_restrict_specified
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃} (L₁ L₂ : LiftChoice (i := i) F)
    {V : C} (y : p₂.Fiber V) (I : ((descentComparison_cover hi L₁ L₂) y).Arrow)
    {Z : C} (k : Z ⟶ I.Y) (f : Z ⟶ V) (hf : k ≫ I.f = f)
    (hk : EssentialImage.sieve i y f) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom
      (F := Functor.fiberPseudofunctor p₃)
      (descentComparison_localIso hi L₁ L₂ y I).hom k f f hf hf =
      (descentComparison_localIso hi L₁ L₂ y ⟨Z, f, hk⟩).hom := by
  subst f
  exact descentComparison_localIso_restrict hi L₁ L₂ y I k hk

set_option maxHeartbeats 2000000 in
private noncomputable def descentComparison_sieve
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F)
    {V : C} (y : p₂.Fiber V) := (Sieve.overEquiv (Over.mk (𝟙 V))).symm ((descentComparison_cover hi L₁ L₂) y).val

set_option maxHeartbeats 2000000 in
private noncomputable def descentComparison_target
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F)
    {V : C} (y : p₂.Fiber V) := (Functor.fiberPseudofunctor p₃).presheafHom
      ((L₁.lift.fiberFunctor V).obj y) ((L₂.lift.fiberFunctor V).obj y)

set_option maxHeartbeats 2000000 in
private noncomputable def descentComparison_reverse
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F)
    {V : C} (y : p₂.Fiber V) := (Functor.fiberPseudofunctor p₃).presheafHom
      ((L₂.lift.fiberFunctor V).obj y) ((L₁.lift.fiberFunctor V).obj y)

set_option maxHeartbeats 2000000 in
private noncomputable def descentComparison_family
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F)
    {V : C} (y : p₂.Fiber V) :
    Presieve.FamilyOfElements (descentComparison_target hi L₁ L₂ y)
      (descentComparison_sieve hi L₁ L₂ y).arrows := fun A h hh ↦
  let I : ((descentComparison_cover hi L₁ L₂) y).Arrow := ⟨A.left, h.left, hh⟩
  eqToHom (congrArg (fun t ↦ (Cleavage.ofIsFibered p₃).reindexObj t ((L₁.lift.fiberFunctor V).obj y))
    ((Over.w h).symm.trans (Category.comp_id _))) ≫
    ((descentComparison_localIso hi L₁ L₂) y I).hom ≫
      eqToHom (congrArg (fun t ↦ (Cleavage.ofIsFibered p₃).reindexObj t ((L₂.lift.fiberFunctor V).obj y))
      ((Category.comp_id _).symm.trans (Over.w h)))

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem descentComparison_family_apply
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃} (L₁ L₂ : LiftChoice (i := i) F)
    {V : C} (y : p₂.Fiber V) (A : Over V) (h : A ⟶ Over.mk (𝟙 V))
    (hh : descentComparison_sieve hi L₁ L₂ y h) :
    descentComparison_family hi L₁ L₂ y h hh =
      (descentComparison_localIso hi L₁ L₂ y
        ⟨A.left, A.hom, by
          have hw : h.left = A.hom := by
            exact (Category.comp_id h.left).symm.trans (Over.w h)
          change EssentialImage.sieve i y A.hom
          rw [← hw]
          exact hh⟩).hom := by
  have he : h = Over.homMk A.hom (Category.comp_id _) := by
    ext
    exact (Category.comp_id h.left).symm.trans (Over.w h)
  subst h
  simp only [descentComparison_family, Over.homMk_left, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rfl

set_option maxHeartbeats 2000000 in
private theorem descentComparison_family_compatible
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F)
    {V : C} (y : p₂.Fiber V) :
    (descentComparison_family hi L₁ L₂ y).Compatible := by
  apply (Presieve.compatible_iff_sieveCompatible _).2
  intro A B h k hh
  rw [descentComparison_family_apply, descentComparison_family_apply]
  have hf : EssentialImage.sieve i y A.hom := by
    have hw : h.left = A.hom := (Category.comp_id h.left).symm.trans (Over.w h)
    change EssentialImage.sieve i y A.hom
    rw [← hw]
    exact hh
  have hw : k.left ≫ A.hom = B.hom := Over.w k
  have hk : EssentialImage.sieve i y B.hom := by
    rw [← hw]
    exact (EssentialImage.sieve i y).downward_closed hf k.left
  change (descentComparison_localIso hi L₁ L₂ y ⟨B.left, B.hom, hk⟩).hom =
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom
      (F := Functor.fiberPseudofunctor p₃)
      (descentComparison_localIso hi L₁ L₂ y ⟨A.left, A.hom, hf⟩).hom
      k.left B.hom B.hom hw hw
  exact (descentComparison_localIso_restrict_specified hi L₁ L₂ y
    ⟨A.left, A.hom, hf⟩ k.left B.hom hw hk).symm

set_option maxHeartbeats 2000000 in
private noncomputable def descentComparison_inverseFamily
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F)
    {V : C} (y : p₂.Fiber V) :
    Presieve.FamilyOfElements (descentComparison_reverse hi L₁ L₂ y)
      (descentComparison_sieve hi L₁ L₂ y).arrows := fun A h hh ↦
  let I : ((descentComparison_cover hi L₁ L₂) y).Arrow := ⟨A.left, h.left, hh⟩
  eqToHom (congrArg (fun t ↦ (Cleavage.ofIsFibered p₃).reindexObj t ((L₂.lift.fiberFunctor V).obj y))
    ((Over.w h).symm.trans (Category.comp_id _))) ≫
    ((descentComparison_localIso hi L₁ L₂) y I).inv ≫
      eqToHom (congrArg (fun t ↦ (Cleavage.ofIsFibered p₃).reindexObj t ((L₁.lift.fiberFunctor V).obj y))
      ((Category.comp_id _).symm.trans (Over.w h)))

set_option maxHeartbeats 2000000 in
private theorem descentComparison_inverseFamily_compatible
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F)
    {V : C} (y : p₂.Fiber V) :
    (descentComparison_inverseFamily hi L₁ L₂ y).Compatible := by
  have family_eq : descentComparison_inverseFamily hi L₁ L₂ y =
      descentComparison_family hi L₂ L₁ y := by
    funext A h hh
    simp only [descentComparison_inverseFamily, descentComparison_family,
      descentComparison_localIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc]
    rfl
  rw [family_eq]
  exact descentComparison_family_compatible hi L₂ L₁ y

set_option maxHeartbeats 2000000 in
private noncomputable def descentComparison_component
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F)
    {V : C} (y : p₂.Fiber V) :
    (L₁.lift.fiberFunctor V).obj y ≅ (L₂.lift.fiberFunctor V).obj y := by
  classical
  letI : Pseudofunctor.IsPrestack (Functor.fiberPseudofunctor p₃) J :=
    (inferInstance : IsStack.OnSite J p₃).toIsStack.toIsPrestack
  let sheaf := (isSheaf_iff_isSheaf_of_type (J.over V) (descentComparison_target hi L₁ L₂ y)).1
    (Pseudofunctor.IsPrestack.isSheaf (F := Functor.fiberPseudofunctor p₃) J _ _)
  let reverseSheaf := (isSheaf_iff_isSheaf_of_type (J.over V) (descentComparison_reverse hi L₁ L₂ y)).1
    (Pseudofunctor.IsPrestack.isSheaf (F := Functor.fiberPseudofunctor p₃) J _ _)
  let covering := J.overEquiv_symm_mem_over (Over.mk (𝟙 V)) _ ((descentComparison_cover hi L₁ L₂) y).property
  exact
    { hom := (Cleavage.Reindex.idIsoApp (Cleavage.ofIsFibered p₃) V _).hom ≫
        (sheaf (descentComparison_sieve hi L₁ L₂ y) covering).amalgamate (descentComparison_family hi L₁ L₂ y)
        (descentComparison_family_compatible hi L₁ L₂ y) ≫
          (Cleavage.Reindex.idIsoApp (Cleavage.ofIsFibered p₃) V _).inv
      inv := (Cleavage.Reindex.idIsoApp (Cleavage.ofIsFibered p₃) V _).hom ≫
        (reverseSheaf (descentComparison_sieve hi L₁ L₂ y) covering).amalgamate (descentComparison_inverseFamily hi L₁ L₂ y)
        (descentComparison_inverseFamily_compatible hi L₁ L₂ y) ≫
          (Cleavage.Reindex.idIsoApp (Cleavage.ofIsFibered p₃) V _).inv
      hom_inv_id := by sorry
      inv_hom_id := by sorry }

set_option maxHeartbeats 2000000 in
private noncomputable def descentComparison_componentTotal
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F)
    (y : S₂) : L₁.lift.toBasedFunctor.obj y ≅ L₂.lift.toBasedFunctor.obj y := Functor.Fiber.fiberInclusion.mapIso (descentComparison_component hi L₁ L₂ ⟨y, rfl⟩)

set_option maxHeartbeats 2000000 in
private theorem descentComparison_naturality
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F) :
    ∀ {x y : S₂} (f : x ⟶ y),
      L₁.lift.toBasedFunctor.map f ≫ (descentComparison_componentTotal hi L₁ L₂ y).hom =
        (descentComparison_componentTotal hi L₁ L₂ x).hom ≫ L₂.lift.toBasedFunctor.map f := by sorry

set_option maxHeartbeats 2000000 in
private theorem descentComparison_compatibility
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F) :
    ∀ y : S₂, p₃.IsHomLift (𝟙 (p₂.obj y))
      (descentComparison_componentTotal hi L₁ L₂ y).hom := by sorry

set_option maxHeartbeats 2000000 in
private noncomputable def descentComparison
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F) : L₁.lift ≅ L₂.lift := ObjectProperty.isoMk _ (BasedNatIso.ofComponents
    (descentComparison_componentTotal hi L₁ L₂)
    (descentComparison_naturality hi L₁ L₂) (descentComparison_compatibility hi L₁ L₂))

/-- The stackification universal property supplies a nonempty type of lift packages. -/
@[stacks 0435 "existence of heterogeneous stackification lift data"]
theorem LiftChoice.nonempty
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) :
    Nonempty (LiftChoice (i := i) F) := ⟨descentLift hi F⟩

/-- A cartesian lift formed by effective descent of the local essential-image models. -/
@[irreducible, stacks 0435 "selected heterogeneous stackification lift"]
noncomputable def liftChoice
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) : LiftChoice (i := i) F :=
  descentLift hi F

/-- The comparison carried by the selected heterogeneous lift.

This is a named data readout, not a second existential theorem: the comparison remains the field
owner of `LiftChoice`, while this definition gives callers a stable name when they use the
noncanonical convenience value. -/
@[stacks 0435 "selected heterogeneous stackification lift comparison"]
noncomputable def liftChoiceComparison
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) :
    (precomp p₃ i).obj (liftChoice hi F).lift ≅ F :=
  (liftChoice hi F).comparison

/-- Any two explicit lift choices have a unique compatible comparison. -/
@[stacks 0435 "existence and uniqueness of heterogeneous stackification lift comparisons"]
theorem LiftChoice.existsUniqueComparisonIso
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F) :
    ∃! β : L₁.lift ≅ L₂.lift,
      (precomp p₃ i).mapIso β ≪≫ L₂.comparison = L₁.comparison := sorry

/-- The canonical comparison between two explicit lift choices. -/
@[stacks 0435 "comparison of heterogeneous stackification lift choices"]
noncomputable def LiftChoice.comparisonIso
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F) : L₁.lift ≅ L₂.lift :=
  descentComparison hi L₁ L₂

/-- The comparison of two lift choices has the expected precomposition compatibility. -/
@[stacks 0435 "comparison specification for heterogeneous stackification lift choices"]
theorem LiftChoice.comparisonIso_spec
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F) :
    (precomp p₃ i).mapIso (L₁.comparisonIso hi L₂) ≪≫ L₂.comparison = L₁.comparison := sorry

/-- Any compatible comparison between two lift choices equals the selected one. -/
@[stacks 0435 "uniqueness of selected heterogeneous stackification lift comparison"]
theorem LiftChoice.comparisonIso_unique
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    {F : CartesianBasedFunctor p₁ p₃}
    (L₁ L₂ : LiftChoice (i := i) F)
    (β : L₁.lift ≅ L₂.lift)
    (hβ : (precomp p₃ i).mapIso β ≪≫ L₂.comparison = L₁.comparison) :
    β = L₁.comparisonIso hi L₂ := sorry

end IsStackification

/-- Any cartesian morphism from the source of a stackification to another stack factors through
the stackification, without requiring the three total categories to share universes. -/
@[stacks 0435 "heterogeneous stackification lift"]
theorem IsStackification.lift
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃]
    (F : CartesianBasedFunctor p₁ p₃) :
    ∃ G : CartesianBasedFunctor p₂ p₃,
      Nonempty ((precomp p₃ i).obj G ≅ F) := ⟨(liftChoice hi F).lift, ⟨(liftChoice hi F).comparison⟩⟩

attribute [stacks 0436 "factorization through a groupoid stackification"]
  IsStackification.lift


/-- Heterogeneous precomposition by a stackification is an equivalence on cartesian
Hom-categories into every stack. -/
@[stacks 04W9 "heterogeneous universal property of stackification"]
theorem IsStackification.precomp_isEquivalence
    {S₃ : Type uS₃} [Category.{vS₃} S₃] {p₃ : S₃ ⥤ C}
    {J : GrothendieckTopology C} {i : CartesianBasedFunctor p₁ p₂}
    (hi : IsStackification J i) [IsStack.OnSite J p₃] :
    (precomp p₃ i).IsEquivalence := sorry

attribute [stacks 0436 "heterogeneous Hom equivalence induced by groupoid stackification"]
  IsStackification.precomp_isEquivalence


end CartesianBasedFunctor

namespace FiberedCategoryOver.Hom

variable {X Y : FiberedCategoryOver.{u, v, w, vS} C}

/-- A morphism `i : X ⟶ Y` of fibred categories is a stackification of `X` when its cartesian
functor is a local equivalence and `Y` is a stack. This is the fixed-owner view of
`CartesianBasedFunctor.IsStackification`. -/
@[stacks 02ZM "fixed-universe stackification predicate"]
abbrev IsStackification (J : GrothendieckTopology C) (i : X ⟶ Y) : Prop :=
  CartesianBasedFunctor.IsStackification J
    (FiberedCategoryOver.toCartesianBasedFunctor i)

/-- The fixed-owner stackification predicate is exactly local equivalence together with the target
stack condition. -/
@[stacks 02ZN "fixed-universe defining conditions of stackification"]
theorem IsStackification.iff_isLocalEquivalence_and_isStack
    (J : GrothendieckTopology C) (i : X ⟶ Y) :
    IsStackification J i ↔
      IsLocalEquivalence J i ∧ IsStack.OnSite J Y.p := sorry

/-- A fixed-universe stackification has a stack as its target projection.

This is the explicit readout counterpart of the instance carried by the heterogeneous owner.  It
is useful for downstream statements that want the target-stack hypothesis as an ordinary term
without relying on typeclass search or unfolding the fixed-universe abbreviation. -/
@[stacks 02ZN "fixed-universe target-stack readout"]
theorem IsStackification.isStack
    {J : GrothendieckTopology C} {i : X ⟶ Y}
    (h : IsStackification J i) :
    IsStack.OnSite J Y.p := sorry

/-- Two factorizations through a stackification are related by a unique `2`-isomorphism
compatible with their comparison isomorphisms.

It remembers the chosen factorization cells and characterizes the comparison between the lifts,
rather than merely asserting that the two lifts are isomorphic. -/
@[stacks 0435 "uniqueness of fixed-universe stackification lifts"]
theorem IsStackification.liftIsoUnique
    {Z : FiberedCategoryOver.{u, v, w, vS} C}
    {J : GrothendieckTopology C} {i : X ⟶ Y} (h : IsStackification J i)
    [IsStack.OnSite J Z.p] {F : X ⟶ Z}
    (G₁ G₂ : Y ⟶ Z) (α₁ : i ≫ G₁ ≅ F) (α₂ : i ≫ G₂ ≅ F) :
    ∃! β : G₁ ≅ G₂,
      (Bicategory.precomp Z i).mapIso β ≪≫ α₂ = α₁ := sorry

namespace IsStackification

/-! The fixed-universe choice owner mirrors the heterogeneous `CartesianBasedFunctor` API.  It is
    a thin bundled readout: the defining predicate remains the abbreviation above, and all
    noncanonical data is confined to this explicit choice boundary. -/

/-- A chosen factorization through a fixed-universe stackification. -/
@[stacks 0435 "explicit fixed-universe stackification lift data"]
structure LiftChoice
    {Z : FiberedCategoryOver.{u, v, w, vS} C}
    {i : X ⟶ Y} (F : X ⟶ Z) where
  /-- The bundled lift through the stackification target. -/
  lift : Y ⟶ Z
  /-- The comparison after precomposition with the stackification map. -/
  comparison : i ≫ lift ≅ F

attribute [stacks 0435 "fixed-universe stackification lift field"] LiftChoice.lift
attribute [stacks 0435 "fixed-universe stackification lift comparison field"] LiftChoice.comparison

/-- Package explicitly supplied fixed-universe lift data. -/
@[stacks 0435 "package fixed-universe stackification lift data"]
def LiftChoice.of
    {Z : FiberedCategoryOver.{u, v, w, vS} C}
    {i : X ⟶ Y} {F : X ⟶ Z}
    (G : Y ⟶ Z) (α : i ≫ G ≅ F) : LiftChoice (i := i) F :=
  ⟨G, α⟩

/-- An existential fixed-universe factorization gives a nonempty type of lift packages.
Concrete data is supplied by `LiftChoice.of` or the effective-descent construction `liftChoice`. -/
@[stacks 0435 "nonempty lift data from an existential fixed-universe stackification lift"]
theorem LiftChoice.ofExists
    {Z : FiberedCategoryOver.{u, v, w, vS} C}
    {i : X ⟶ Y} {F : X ⟶ Z}
    (h : ∃ G : Y ⟶ Z, Nonempty (i ≫ G ≅ F)) : Nonempty (LiftChoice (i := i) F) := by
  rcases h with ⟨G, ⟨α⟩⟩
  exact ⟨LiftChoice.of G α⟩

/-- A convenient selected fixed-universe lift. -/
@[stacks 0435 "selected fixed-universe stackification lift"]
noncomputable def liftChoice
    {Z : FiberedCategoryOver.{u, v, w, vS} C}
    {J : GrothendieckTopology C} {i : X ⟶ Y}
    (hi : IsStackification J i) [IsStack.OnSite J Z.p]
    (F : X ⟶ Z) : LiftChoice (i := i) F :=
  let L := CartesianBasedFunctor.IsStackification.liftChoice hi
    (FiberedCategoryOver.toCartesianBasedFunctor F)
  ⟨FiberedCategoryOver.ofBasedFunctor L.lift.toBasedFunctor L.lift.preservesStronglyCartesian,
    FiberedCategoryOver.BasedFunctorIso.lift (CartesianBasedFunctor.toBasedIso L.comparison)⟩

/-- A fixed-universe stackification supplies a nonempty type of lift packages. -/
@[stacks 0435 "existence of fixed-universe stackification lift data"]
theorem LiftChoice.nonempty
    {Z : FiberedCategoryOver.{u, v, w, vS} C}
    {J : GrothendieckTopology C} {i : X ⟶ Y}
    (hi : IsStackification J i) [IsStack.OnSite J Z.p]
    (F : X ⟶ Z) : Nonempty (LiftChoice (i := i) F) := ⟨liftChoice hi F⟩

/-- The comparison carried by the selected fixed-universe lift. -/
@[stacks 0435 "selected fixed-universe stackification lift comparison"]
noncomputable def liftChoiceComparison
    {Z : FiberedCategoryOver.{u, v, w, vS} C}
    {J : GrothendieckTopology C} {i : X ⟶ Y}
    (hi : IsStackification J i) [IsStack.OnSite J Z.p]
    (F : X ⟶ Z) : i ≫ (liftChoice hi F).lift ≅ F :=
  (liftChoice hi F).comparison

/-- Any two fixed-universe lift choices admit a unique compatible comparison. -/
@[stacks 0435 "existence and uniqueness of fixed-universe stackification lifts"]
theorem LiftChoice.existsUniqueComparisonIso
    {Z : FiberedCategoryOver.{u, v, w, vS} C}
    {J : GrothendieckTopology C} {i : X ⟶ Y}
    (hi : IsStackification J i) [IsStack.OnSite J Z.p]
    {F : X ⟶ Z} (L₁ L₂ : LiftChoice (i := i) F) :
    ∃! β : L₁.lift ≅ L₂.lift,
      (Bicategory.precomp Z i).mapIso β ≪≫ L₂.comparison = L₁.comparison := sorry

/-- The selected comparison between two fixed-universe lift choices. -/
@[stacks 0435 "comparison of fixed-universe stackification lifts"]
noncomputable def LiftChoice.comparisonIso
    {Z : FiberedCategoryOver.{u, v, w, vS} C}
    {J : GrothendieckTopology C} {i : X ⟶ Y}
    (hi : IsStackification J i) [IsStack.OnSite J Z.p]
    {F : X ⟶ Z} (L₁ L₂ : LiftChoice (i := i) F) : L₁.lift ≅ L₂.lift :=
  let toChoice (L : LiftChoice (i := i) F) :
      CartesianBasedFunctor.IsStackification.LiftChoice
        (i := FiberedCategoryOver.toCartesianBasedFunctor i)
        (FiberedCategoryOver.toCartesianBasedFunctor F) :=
    ⟨FiberedCategoryOver.toCartesianBasedFunctor L.lift,
      ObjectProperty.isoMk _ (FiberedCategoryOver.toBasedFunctorIso L.comparison)⟩
  FiberedCategoryOver.BasedFunctorIso.lift (CartesianBasedFunctor.toBasedIso
    (CartesianBasedFunctor.IsStackification.descentComparison hi (toChoice L₁) (toChoice L₂)))

/-- The selected fixed-universe lift comparison has the expected compatibility equation. -/
@[stacks 0435 "specification of fixed-universe stackification lift comparison"]
theorem LiftChoice.comparisonIso_spec
    {Z : FiberedCategoryOver.{u, v, w, vS} C}
    {J : GrothendieckTopology C} {i : X ⟶ Y}
    (hi : IsStackification J i) [IsStack.OnSite J Z.p]
    {F : X ⟶ Z} (L₁ L₂ : LiftChoice (i := i) F) :
    (Bicategory.precomp Z i).mapIso (LiftChoice.comparisonIso hi L₁ L₂) ≪≫
        L₂.comparison = L₁.comparison := sorry

/-- Any compatible fixed-universe lift comparison equals the selected one. -/
@[stacks 0435 "uniqueness of fixed-universe stackification lift comparison"]
theorem LiftChoice.comparisonIso_unique
    {Z : FiberedCategoryOver.{u, v, w, vS} C}
    {J : GrothendieckTopology C} {i : X ⟶ Y}
    (hi : IsStackification J i) [IsStack.OnSite J Z.p]
    {F : X ⟶ Z} (L₁ L₂ : LiftChoice (i := i) F)
    (β : L₁.lift ≅ L₂.lift)
    (hβ : (Bicategory.precomp Z i).mapIso β ≪≫ L₂.comparison = L₁.comparison) :
    β = LiftChoice.comparisonIso hi L₁ L₂ := sorry

end IsStackification

/-- The universal property of stackification: any morphism to a stack factors through the
stackification. The stackification witness is an explicit method argument so a caller holding a
one-off witness need not install a local instance. -/
@[stacks 0435]
theorem IsStackification.lift
    {Z : FiberedCategoryOver.{u, v, w, vS} C}
    {J : GrothendieckTopology C} {i : X ⟶ Y} (h : IsStackification J i)
    [IsStack.OnSite J Z.p] (F : X ⟶ Z) :
    ∃ G : Y ⟶ Z, Nonempty (i ≫ G ≅ F) := ⟨(IsStackification.liftChoice h F).lift, ⟨(IsStackification.liftChoice h F).comparison⟩⟩


/-- The fixed-owner specialization of the universal Hom-category property of stackification. -/
@[stacks 04W9 "fixed-universe Hom property of stackification"]
theorem IsStackification.precomp_isEquivalence
    {Z : FiberedCategoryOver.{u, v, w, vS} C}
    {J : GrothendieckTopology C} {i : X ⟶ Y} (h : IsStackification J i)
    [IsStack.OnSite J Z.p] :
    (Bicategory.precomp Z i).IsEquivalence := sorry


end FiberedCategoryOver.Hom

end CategoryTheory
