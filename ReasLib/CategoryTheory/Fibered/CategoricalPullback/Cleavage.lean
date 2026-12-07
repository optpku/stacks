module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cleavages on categorical-pullback projections

A cleavage on `p : S ⥤ D` induces a cleavage on the first projection
`CategoricalPullback.π₁ u p : u ⊡ p ⥤ C`.  The construction is explicit: a lift of
`f : V ⟶ x.fst` uses the selected lift under `p` of
`u.map f ≫ x.iso.hom`.

Keeping the induced cleavage as data is stronger than merely proving that the pullback projection
is fibred.  In particular, later comparison maps between the fibers of `π₁ u p` and the fibers of
`p` can refer to the same selected cartesian arrows instead of comparing two unrelated global
choices.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

universe uC uD uS vC vD vS

namespace CategoryTheory

open Functor

namespace Limits.CategoricalPullback

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

/-- The base arrow in `D` whose selected lift supplies a lift for the first projection of a
categorical pullback. -/
@[stacks 04WB "induced categorical-pullback lift base map"]
def Cleavage.liftBaseMap (u : C ⥤ D) (p : S ⥤ D)
    {x : u ⊡ p} {V : C} (f : V ⟶ x.fst) :
    u.obj V ⟶ p.obj x.snd :=
  u.map f ≫ x.iso.hom

/-- The source object in the categorical pullback of the lift induced from a cleavage on the
right leg. -/
@[stacks 04WB "induced categorical-pullback lift source"]
def Cleavage.liftSource {p : S ⥤ D} (χ : p.Cleavage) (u : C ⥤ D)
    {x : u ⊡ p} {V : C} (f : V ⟶ x.fst) :
    u ⊡ p :=
  let l := χ.lift (Cleavage.liftBaseMap u p f)
  { fst := V
    snd := l.source
    iso := eqToIso l.sourceObj.symm }

/-- Compatibility of the two components of the categorical-pullback lift induced from a
cleavage. -/
@[stacks 04WB "induced categorical-pullback lift compatibility"]
theorem Cleavage.liftCompatibility {p : S ⥤ D} (χ : p.Cleavage) (u : C ⥤ D)
    {x : u ⊡ p} {V : C} (f : V ⟶ x.fst) :
    u.map f ≫ x.iso.hom =
      (Cleavage.liftSource χ u f).iso.hom ≫
        p.map (χ.lift (Cleavage.liftBaseMap u p f)).hom := by
  letI := (χ.lift (Cleavage.liftBaseMap u p f)).isStronglyCartesian
  simpa [Cleavage.liftSource, Cleavage.liftBaseMap] using
    IsHomLift.fac p (Cleavage.liftBaseMap u p f)
      (χ.lift (Cleavage.liftBaseMap u p f)).hom

/-- The categorical-pullback arrow underlying the lift induced from a cleavage on the right
leg. -/
@[stacks 04WB "induced categorical-pullback lift arrow"]
def Cleavage.liftHom {p : S ⥤ D} (χ : p.Cleavage) (u : C ⥤ D)
    {x : u ⊡ p} {V : C} (f : V ⟶ x.fst) :
    Cleavage.liftSource χ u f ⟶ x where
  fst := f
  snd := (χ.lift (Cleavage.liftBaseMap u p f)).hom
  w := Cleavage.liftCompatibility χ u f

/-- A strongly cartesian arrow is strongly cartesian over its actual image in the base. -/
theorem stronglyCartesian_over_map {p : S ⥤ D} {R T : D} {x y : S}
    (f : R ⟶ T) (φ : x ⟶ y) (h : p.IsStronglyCartesian f φ) :
    p.IsStronglyCartesian (p.map φ) φ := by
  letI := h
  subst_hom_lift p f φ
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- A pullback morphism whose right component is strongly cartesian is strongly cartesian
for the first projection. -/
theorem stronglyCartesian_of_snd (u : C ⥤ D) (p : S ⥤ D)
    {x y : u ⊡ p} (φ : x ⟶ y)
    (hφ : p.IsStronglyCartesian (p.map φ.snd) φ.snd) :
    (π₁ u p).IsStronglyCartesian φ.fst φ := by
  letI := hφ
  refine { toIsHomLift := IsHomLift.map (π₁ u p) φ, universal_property' := ?_ }
  intro z g τ hτ
  change z.fst ⟶ x.fst at g
  letI : (π₁ u p).IsHomLift (g ≫ φ.fst) τ := hτ
  have hτfst : g ≫ φ.fst = τ.fst :=
    IsHomLift.eq_of_isHomLift (π₁ u p) (g ≫ φ.fst) τ
  let k := z.iso.inv ≫ u.map g ≫ x.iso.hom
  have hk : p.map τ.snd = k ≫ p.map φ.snd := by
    dsimp [k]
    simp only [Category.assoc]
    rw [← φ.w, ← Functor.map_comp_assoc, hτfst, τ.w]
    simp
  let ψ := IsStronglyCartesian.map p (p.map φ.snd) φ.snd hk τ.snd
  have hψ : u.map g ≫ x.iso.hom = z.iso.hom ≫ p.map ψ := by
    have hp : k = p.map ψ := IsHomLift.eq_of_isHomLift p k ψ
    rw [← hp]
    simp [k]
  let ψ' : z ⟶ x := ⟨g, ψ, hψ⟩
  have hfac : ψ' ≫ φ = τ := by
    apply CategoricalPullback.hom_ext
    · exact hτfst
    · exact IsStronglyCartesian.fac p (p.map φ.snd) φ.snd hk τ.snd
  refine ⟨ψ', ⟨IsHomLift.map (π₁ u p) ψ', hfac⟩, ?_⟩
  intro γ hγ
  have hγfst : g = γ.fst := by
    letI := hγ.1
    exact IsHomLift.eq_of_isHomLift (π₁ u p) g γ
  apply CategoricalPullback.hom_ext
  · exact hγfst.symm
  · haveI : p.IsHomLift k γ.snd := by
      have heq : k = p.map γ.snd := by
        dsimp [k]
        rw [hγfst, γ.w, Iso.inv_hom_id_assoc]
      rw [heq]
      infer_instance
    exact IsStronglyCartesian.map_uniq p (p.map φ.snd) φ.snd hk τ.snd γ.snd
      (congrArg CategoricalPullback.Hom.snd hγ.2)

/-- The induced lift is strongly cartesian for the first projection of the categorical
pullback. -/
@[stacks 04WB "cartesianness of the induced categorical-pullback lift"]
theorem Cleavage.liftHom.isStronglyCartesian
    {p : S ⥤ D} (χ : p.Cleavage) (u : C ⥤ D)
    {x : u ⊡ p} {V : C} (f : V ⟶ x.fst) :
    (π₁ u p).IsStronglyCartesian f (Cleavage.liftHom χ u f) := by
  apply stronglyCartesian_of_snd u p (Cleavage.liftHom χ u f)
  let l := χ.lift (Cleavage.liftBaseMap u p f)
  exact stronglyCartesian_over_map (Cleavage.liftBaseMap u p f) l.hom l.isStronglyCartesian

/-- The strongly cartesian lift for the first projection induced by a cleavage on the right
leg. -/
@[stacks 04WB "induced categorical-pullback cartesian lift"]
def Cleavage.lift {p : S ⥤ D} (χ : p.Cleavage) (u : C ⥤ D)
    {x : u ⊡ p} {V : C} (f : V ⟶ x.fst) :
    StronglyCartesianLift (π₁ u p) f where
  source := Cleavage.liftSource χ u f
  hom := Cleavage.liftHom χ u f
  isStronglyCartesian := Cleavage.liftHom.isStronglyCartesian χ u f

/-- The first component of the source of an induced lift is the requested base object. -/
@[simp, stacks 04WB "induced lift source first-component readout"]
theorem Cleavage.liftSource.fst
    {p : S ⥤ D} (χ : p.Cleavage) (u : C ⥤ D)
    {x : u ⊡ p} {V : C} (f : V ⟶ x.fst) :
    (Cleavage.liftSource χ u f).fst = V := rfl

/-- The second component of the source of an induced lift is the source selected by the original
cleavage. -/
@[simp, stacks 04WB "induced lift source second-component readout"]
theorem Cleavage.liftSource.snd
    {p : S ⥤ D} (χ : p.Cleavage) (u : C ⥤ D)
    {x : u ⊡ p} {V : C} (f : V ⟶ x.fst) :
    (Cleavage.liftSource χ u f).snd =
      (χ.lift (Cleavage.liftBaseMap u p f)).source := rfl

/-- The first component of an induced cartesian arrow is the original base arrow. -/
@[simp, stacks 04WB "induced lift arrow first-component readout"]
theorem Cleavage.liftHom.fst
    {p : S ⥤ D} (χ : p.Cleavage) (u : C ⥤ D)
    {x : u ⊡ p} {V : C} (f : V ⟶ x.fst) :
    (Cleavage.liftHom χ u f).fst = f := rfl

/-- The second component of an induced cartesian arrow is the selected cartesian arrow for the
right leg. -/
@[simp, stacks 04WB "induced lift arrow second-component readout"]
theorem Cleavage.liftHom.snd
    {p : S ⥤ D} (χ : p.Cleavage) (u : C ⥤ D)
    {x : u ⊡ p} {V : C} (f : V ⟶ x.fst) :
    (Cleavage.liftHom χ u f).snd =
      (χ.lift (Cleavage.liftBaseMap u p f)).hom := rfl

end Limits.CategoricalPullback

namespace Functor.Cleavage

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

/-- A cleavage on the right leg of a categorical pullback induces a cleavage on its first
projection. -/
@[stacks 04WB "induced cleavage on a categorical-pullback projection"]
def ofRight {p : S ⥤ D} (χ : p.Cleavage) (u : C ⥤ D) :
    (π₁ u p).Cleavage where
  lift f := Limits.CategoricalPullback.Cleavage.lift χ u f

/-- Lemma 8.12.1 (tag 04WB): the induced cleavage exhibits the first projection of a
categorical pullback as fibred. -/
@[stacks 04WB "fibredness from an explicit right-leg cleavage"]
theorem ofRight.isFibered
    {p : S ⥤ D} (χ : p.Cleavage) (u : C ⥤ D) :
    (π₁ u p).IsFibered := by
  exact (χ.ofRight u).isFibered

end Functor.Cleavage

namespace Limits.CategoricalPullback

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

/-- The cleavage on a categorical-pullback projection induced from mathlib's selected cleavage on
the right leg. -/
@[stacks 04WB "canonical cleavage on a categorical-pullback projection"]
noncomputable def Cleavage.chosen
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered] :
    (π₁ u p).Cleavage :=
  (Functor.Cleavage.ofIsFibered p).ofRight u

/-- The object selected by the induced pullback cleavage when the right leg carries mathlib's
chosen cleavage. -/
@[stacks 04WB "chosen categorical-pullback reindexing object"]
noncomputable def Cleavage.chosen.reindexObj
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V : C} (f : V ⟶ U) (X : (π₁ u p).Fiber U) :
    (π₁ u p).Fiber V :=
  (Cleavage.chosen u p).reindexObj f X

/-- The cartesian arrow selected by the induced pullback cleavage when the right leg carries
mathlib's chosen cleavage. -/
@[stacks 04WB "chosen categorical-pullback cartesian arrow"]
noncomputable def Cleavage.chosen.cartesianHom
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V : C} (f : V ⟶ U) (X : (π₁ u p).Fiber U) :
    (Cleavage.chosen.reindexObj u p f X).1 ⟶ X.1 :=
  (Cleavage.chosen u p).cartesianHom f X

/-- The morphism selected by induced pullback reindexing. -/
@[stacks 04WB "chosen categorical-pullback reindexing map"]
noncomputable def Cleavage.chosen.reindexMap
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V : C} (f : V ⟶ U) {X Y : (π₁ u p).Fiber U}
    (φ : X ⟶ Y) :
    Cleavage.chosen.reindexObj u p f X ⟶
      Cleavage.chosen.reindexObj u p f Y :=
  (Cleavage.chosen u p).reindexMap f φ

/-- Reindexing for the first pullback projection induced from mathlib's chosen cleavage on the
right leg.  Unlike `Cleavage.ofIsFibered (π₁ u p)`, this remembers its construction from the
right-leg cleavage and therefore supports canonical base-change comparisons. -/
@[stacks 04WB "chosen categorical-pullback reindexing functor"]
noncomputable def Cleavage.chosen.reindex
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V : C} (f : V ⟶ U) :
    (π₁ u p).Fiber U ⥤ (π₁ u p).Fiber V :=
  (Cleavage.chosen u p).reindex f

/-- Objectwise computation for reindexing by the induced selected pullback cleavage. -/
@[simp, stacks 04WB "chosen pullback reindexing object readout"]
theorem Cleavage.chosen.reindex.obj
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V : C} (f : V ⟶ U) (X : (π₁ u p).Fiber U) :
    (Cleavage.chosen.reindex u p f).obj X =
      Cleavage.chosen.reindexObj u p f X := rfl

/-- Morphismwise computation for reindexing by the induced selected pullback cleavage. -/
@[simp, stacks 04WB "chosen pullback reindexing map readout"]
theorem Cleavage.chosen.reindex.map
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V : C} (f : V ⟶ U) {X Y : (π₁ u p).Fiber U}
    (φ : X ⟶ Y) :
    (Cleavage.chosen.reindex u p f).map φ =
      Cleavage.chosen.reindexMap u p f φ := rfl

/-- The selected induced reindexing map is characterized by cartesian factorization. -/
@[reassoc, stacks 04WB "chosen pullback reindexing factorization"]
theorem Cleavage.chosen.reindexMap.fac
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V : C} (f : V ⟶ U) {X Y : (π₁ u p).Fiber U}
    (φ : X ⟶ Y) :
    (Cleavage.chosen.reindexMap u p f φ).1 ≫
        Cleavage.chosen.cartesianHom u p f Y =
      Cleavage.chosen.cartesianHom u p f X ≫ φ.1 := by
  exact Functor.Cleavage.reindexMap.fac (Cleavage.chosen u p) f φ

/-- The selected cartesian arrow is strongly cartesian for the first pullback projection. -/
@[stacks 04WB "chosen pullback reindexing cartesianness"]
instance Cleavage.chosen.cartesianHom.isStronglyCartesian
    (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered]
    {U V : C} (f : V ⟶ U) (X : (π₁ u p).Fiber U) :
    (π₁ u p).IsStronglyCartesian f
      (Cleavage.chosen.cartesianHom u p f X) := by
  exact ((Cleavage.chosen u p).reindexLift f X).isStronglyCartesian

namespace Left

/-- Lemma 8.12.1 (tag 04WB): base change of a fibred projection along an arbitrary functor is
again fibred.  This is the canonical, cleavage-independent owner used by downstream code. -/
@[stacks 04WB]
instance isFibered (u : C ⥤ D) (p : S ⥤ D) [p.IsFibered] :
    (π₁ u p).IsFibered := by
  exact (Cleavage.chosen u p).isFibered

end Left

end Limits.CategoricalPullback

end CategoryTheory

/- Data audit (mathlib 4.32): the explicit and chosen cleavages retain the selected source and
cartesian arrow as concrete data.  The reindexing object, arrow, map, and functor are projections
of that same cleavage, rather than fresh choices.  Any `sorryAx` reported here is confined to the
cartesianness and factorization laws stored with the canonical data owners. -/
