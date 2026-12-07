module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Reindex

/-!
# Graded module sheaves

This leaf owns right modules over an algebra sheaf graded by a small additive monoid on an arbitrary
ringed site,
together with their category and the forgetful functor to graded module sheaves.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable {ι : Type} [AddMonoid ι]

/-- Definition 24.4.1 (1): a graded module sheaf over `𝒜` is a degreewise family of
`𝒪`-module sheaves with a restriction-compatible right graded `𝒜`-action satisfying associativity
and the unit law. -/
@[stacks 0FQZ]
structure GradedModuleSheaf (𝒜 : GradedAlgebraSheaf 𝒪 ι) where
  /-- The degreewise family of `𝒪`-module sheaves. -/
  obj : ι → SheafOfModules.{max u v, v, u, max u v} (ringSheaf J 𝒪)
  /-- The degreewise right action on local sections. -/
  smul (n m : ι) (U : Cᵒᵖ) :
      (obj n).val.obj U →ₗ[𝒪.obj.obj U]
        (𝒜 m).val.obj U →ₗ[𝒪.obj.obj U] (obj (n + m)).val.obj U
  /-- The action maps commute with restriction. -/
  map_smul {n m : ι} {U V : Cᵒᵖ} (f : U ⟶ V)
      (x : (obj n).val.obj U) (a : (𝒜 m).val.obj U) :
      (((obj (n + m)).val.map f).hom) (smul n m U x a) =
        smul n m V (((obj n).val.map f).hom x) (((𝒜 m).val.map f).hom a)
  /-- The action is associative with the graded multiplication on `𝒜`. -/
  smul_assoc (n m l : ι) (U : Cᵒᵖ)
      (x : (obj n).val.obj U) (a : (𝒜 m).val.obj U) (b : (𝒜 l).val.obj U) :
      HEq (smul (n + m) l U (smul n m U x a) b)
        (smul n (m + l) U x (𝒜.mul U m l a b))
  /-- The degree-zero unit section acts trivially. -/
  smul_one (n : ι) (U : Cᵒᵖ) (x : (obj n).val.obj U) :
      HEq (smul n 0 U x (𝒜.one U)) x

namespace GradedModuleSheaf

/-- Scoped notation for the category of graded right modules over a graded algebra sheaf. -/
scoped[SheafOfModules.RingedSite.GradedModuleSheaf] notation:max "Mod(" 𝒜:arg ")" =>
  _root_.SheafOfModules.RingedSite.GradedModuleSheaf 𝒜

end GradedModuleSheaf

open scoped SheafOfModules.RingedSite.GradedModuleSheaf

/-- A graded module sheaf evaluates to its degreewise module-sheaf family. -/
instance instCoeFun (𝒜 : GradedAlgebraSheaf 𝒪 ι) :
    CoeFun (Mod(𝒜))
      (fun _ ↦ ι → SheafOfModules.{max u v, v, u, max u v} (ringSheaf J 𝒪)) where
  coe ℳ := ℳ.obj

namespace GradedModuleSheaf

/-- The underlying graded object of a graded module sheaf. -/
def toGradedObject {𝒜 : GradedAlgebraSheaf 𝒪 ι} (ℳ : GradedModuleSheaf 𝒜) :
    GradedObject ι (SheafOfModules.{max u v, v, u, max u v} (ringSheaf J 𝒪)) :=
  ℳ.obj

/-- A graded module sheaf coerces to its underlying graded object. -/
instance instCoeOut {𝒜 : GradedAlgebraSheaf 𝒪 ι} :
    CoeOut (Mod(𝒜))
      (GradedObject ι (SheafOfModules.{max u v, v, u, max u v} (ringSheaf J 𝒪))) where
  coe ℳ := ℳ.toGradedObject

/-- The degree-`n` term of the underlying graded object is the degree-`n` module sheaf. -/
@[simp]
theorem toGradedObject_apply {𝒜 : GradedAlgebraSheaf 𝒪 ι} (ℳ : Mod(𝒜)) (n : ι) :
    ℳ.toGradedObject n = ℳ n := sorry

/-- Coercion of a graded module sheaf recovers its degree-`n` component. -/
@[simp]
theorem coe_apply {𝒜 : GradedAlgebraSheaf 𝒪 ι} (ℳ : Mod(𝒜)) (n : ι) :
    ℳ n = ℳ.obj n := sorry

/-- The degree-`n` local sections of a graded module sheaf. -/
abbrev sections {𝒜 : GradedAlgebraSheaf 𝒪 ι} (ℳ : Mod(𝒜)) (U : Cᵒᵖ) (n : ι) :
    Type (max u v) :=
  (ℳ n).val.obj U

/-- Definition 24.4.1 (2): a homomorphism of graded module sheaves is a degreewise family of
`𝒪`-module sheaf morphisms compatible with the graded action. -/
@[stacks 0FQZ, ext]
structure Hom {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    (ℳ 𝒩 : Mod(𝒜)) where
  /-- The degreewise module-sheaf maps. -/
  hom (n : ι) : ℳ n ⟶ 𝒩 n
  /-- Compatibility with the right action. -/
  comm (n m : ι) (U : Cᵒᵖ) (x : ℳ.sections U n) (a : 𝒜.sections U m) :
      ((hom (n + m)).val.app U).hom (ℳ.smul n m U x a) =
        𝒩.smul n m U (((hom n).val.app U).hom x) a

/-- A graded module sheaf homomorphism evaluates degreewise. -/
instance instCoeFunHom {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    (ℳ 𝒩 : Mod(𝒜)) : CoeFun (Hom ℳ 𝒩) (fun _ ↦ ∀ n : ι, ℳ n ⟶ 𝒩 n) where
  coe f := f.hom

/-- Associativity of the graded action as an equality after the degree-index transport. -/
theorem smul_assoc_cast {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    (ℳ : Mod(𝒜)) (n m l : ι) (U : Cᵒᵖ)
    (x : ℳ.sections U n) (a : 𝒜.sections U m) (b : 𝒜.sections U l) :
    cast (congrArg (ℳ.sections U) (add_assoc n m l))
        (ℳ.smul (n + m) l U (ℳ.smul n m U x a) b) =
      ℳ.smul n (m + l) U x (𝒜.mul U m l a b) := sorry

/-- The degree-zero unit action as an equality after the degree-index transport. -/
theorem smul_one_cast {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    (ℳ : Mod(𝒜)) (n : ι) (U : Cᵒᵖ) (x : ℳ.sections U n) :
    cast (congrArg (ℳ.sections U) (add_zero n))
      (ℳ.smul n 0 U x (𝒜.one U)) = x := sorry

namespace Hom

/-- The identity homomorphism of a graded module sheaf. -/
def id {𝒜 : GradedAlgebraSheaf 𝒪 ι} (ℳ : Mod(𝒜)) : Hom ℳ ℳ where
  hom := fun n ↦ 𝟙 (ℳ n)
  comm := sorry

/-- The composite of graded module sheaf homomorphisms. -/
def comp {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    {ℳ : Mod(𝒜)} {𝒩 : Mod(𝒜)} {P : Mod(𝒜)}
    (f : Hom ℳ 𝒩) (g : Hom 𝒩 P) : Hom ℳ P where
  hom := fun n ↦ f.hom n ≫ g.hom n
  comm := sorry

/-- The degree-`n` component of the identity is the identity. -/
@[simp]
theorem id_hom {𝒜 : GradedAlgebraSheaf 𝒪 ι} (ℳ : Mod(𝒜)) (n : ι) :
    (id ℳ).hom n = 𝟙 (ℳ n) := sorry

/-- The degree-`n` component of a composite is the composite of degree-`n` components. -/
@[simp]
theorem comp_hom {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    {ℳ : Mod(𝒜)} {𝒩 : Mod(𝒜)} {P : Mod(𝒜)}
    (f : Hom ℳ 𝒩) (g : Hom 𝒩 P) (n : ι) :
    (comp f g).hom n = f.hom n ≫ g.hom n := sorry

end Hom

/-- Coercion of a graded module sheaf homomorphism recovers its degree-`n` component. -/
@[simp]
theorem hom_coe_apply {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    {ℳ 𝒩 : Mod(𝒜)} (f : Hom ℳ 𝒩) (n : ι) :
    f n = f.hom n := sorry

/-- Two graded module sheaf homomorphisms are equal when their degreewise components agree. -/
@[ext]
theorem hom_ext {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    {ℳ 𝒩 : Mod(𝒜)} (f g : Hom ℳ 𝒩)
    (h : ∀ n : ι, f n = g n) : f = g := sorry

/-- The underlying graded-object map determines a graded module sheaf homomorphism. -/
theorem hom_injective {𝒜 : GradedAlgebraSheaf 𝒪 ι} {ℳ 𝒩 : Mod(𝒜)} :
    Function.Injective (fun f : Hom ℳ 𝒩 ↦ f.hom) := sorry

/-- Degreewise identities and compositions give graded module sheaves their category structure. -/
instance instCategory (𝒜 : GradedAlgebraSheaf 𝒪 ι) :
    Category (Mod(𝒜)) where
  Hom ℳ 𝒩 := Hom ℳ 𝒩
  id := Hom.id
  comp := Hom.comp
  id_comp := sorry
  comp_id := sorry
  assoc := sorry

/-- The category of graded module sheaves, retained as a named API for source-facing uses. -/
@[stacks 0FQZ]
abbrev moduleCategory (𝒜 : GradedAlgebraSheaf 𝒪 ι) := Mod(𝒜)

/-- The named graded-module category is definitionally the bundled graded-module type. -/
@[simp]
theorem moduleCategory_def (𝒜 : GradedAlgebraSheaf 𝒪 ι) :
    moduleCategory 𝒜 = Mod(𝒜) := sorry

/-- The forgetful functor from graded module sheaves to their underlying graded module sheaves. -/
def forgetToGraded (𝒜 : GradedAlgebraSheaf 𝒪 ι) :
    Mod(𝒜) ⥤ GradedObject ι (SheafOfModules.{max u v, v, u, max u v} (ringSheaf J 𝒪)) where
  obj ℳ := ℳ.toGradedObject
  map f := f.hom
  map_id := sorry
  map_comp := sorry

/-- Lemma 24.4.2 (0FR0): evaluation of a graded module sheaf in degree `n`. -/
@[stacks 0FR0 "degree evaluation"]
def eval (𝒜 : GradedAlgebraSheaf 𝒪 ι) (n : ι) :
    Mod(𝒜) ⥤ SheafOfModules.{max u v, v, u, max u v} (ringSheaf J 𝒪) :=
  forgetToGraded 𝒜 ⋙ GradedObject.eval n

/-- Evaluating a graded module sheaf in degree `n` returns its `n`th component. -/
@[simp]
theorem eval_obj (𝒜 : GradedAlgebraSheaf 𝒪 ι) (n : ι) (ℳ : Mod(𝒜)) :
    (eval 𝒜 n).obj ℳ = ℳ n := sorry

/-- Evaluation in degree `n` sends a graded-module morphism to its `n`th component. -/
@[simp]
theorem eval_map (𝒜 : GradedAlgebraSheaf 𝒪 ι) (n : ι)
    {ℳ 𝒩 : Mod(𝒜)} (f : ℳ ⟶ 𝒩) :
    (eval 𝒜 n).map f = f.hom n := sorry

/-- Forgetting to the underlying graded object is faithful. -/
instance forgetToGraded_faithful (𝒜 : GradedAlgebraSheaf 𝒪 ι) :
    Functor.Faithful (forgetToGraded 𝒜) where
  map_injective := sorry

/-- The forgetful functor preserves identity maps. -/
@[simp]
theorem forgetToGraded_map_id {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    (ℳ : Mod(𝒜)) :
    (forgetToGraded 𝒜).map (𝟙 ℳ) = 𝟙 ℳ.toGradedObject := sorry

/-- The forgetful functor preserves composition. -/
@[simp]
theorem forgetToGraded_map_comp {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    {ℳ 𝒩 P : Mod(𝒜)} (f : ℳ ⟶ 𝒩) (g : 𝒩 ⟶ P) :
    (forgetToGraded 𝒜).map (f ≫ g) =
      (forgetToGraded 𝒜).map f ≫ (forgetToGraded 𝒜).map g := sorry

/-- Forgetting a graded module sheaf recovers its underlying graded object. -/
@[simp]
theorem forgetToGraded_obj {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    (ℳ : Mod(𝒜)) :
    (forgetToGraded 𝒜).obj ℳ = ℳ.toGradedObject := sorry

/-- Forgetting a graded module sheaf homomorphism recovers its graded-object map. -/
@[simp]
theorem forgetToGraded_map {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    {ℳ 𝒩 : Mod(𝒜)} (f : ℳ ⟶ 𝒩) :
    (forgetToGraded 𝒜).map f = f.hom := sorry

/-- The forgotten graded object evaluates to the original degree-`n` module sheaf. -/
@[simp]
theorem forgetToGraded_obj_apply {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    (ℳ : Mod(𝒜)) (n : ι) :
    ((forgetToGraded 𝒜).obj ℳ) n = ℳ n := sorry

/-- The forgotten graded-object map evaluates to the original degree-`n` component. -/
@[simp]
theorem forgetToGraded_map_apply {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    {ℳ 𝒩 : Mod(𝒜)} (f : ℳ ⟶ 𝒩) (n : ι) :
    ((forgetToGraded 𝒜).map f) n = f.hom n := sorry

end GradedModuleSheaf

/-! ## Change of grading and modules with a different degree monoid -/

namespace GradedAlgebraSheaf

/-- The nonnegative Veronese algebra; positivity is needed only by Proj consumers. -/
def veroneseNat (𝒜 : GradedAlgebraSheaf 𝒪 ℕ) (d : ℕ) : GradedAlgebraSheaf 𝒪 ℕ :=
  𝒜.reindex (AddMonoidHom.mulRight d)

@[simp] theorem veroneseNat_obj (𝒜 : GradedAlgebraSheaf 𝒪 ℕ) (d n : ℕ) :
    (𝒜.veroneseNat d).obj n = 𝒜 (n * d) := rfl

/-- The nonnegative part of an integer-graded algebra. -/
def nonneg (𝒜 : GradedAlgebraSheaf 𝒪 ℤ) : GradedAlgebraSheaf 𝒪 ℕ :=
  𝒜.reindex Int.ofNatHom.toAddMonoidHom

end GradedAlgebraSheaf

/-- A graded right module whose degrees lie in `κ`, over an algebra graded by `ι`.
The additive homomorphism specifies how algebra degrees shift module degrees.
In particular `ι = ℕ`, `κ = ℤ` does not discard the negative module components. -/
structure GradedModuleSheafAlong {κ : Type} [AddMonoid κ]
    (𝒜 : GradedAlgebraSheaf 𝒪 ι) (σ : ι →+ κ) where
  obj : κ → SheafOfModules.{max u v, v, u, max u v} (ringSheaf J 𝒪)
  smul (n : κ) (m : ι) (U : Cᵒᵖ) :
    (obj n).val.obj U →ₗ[𝒪.obj.obj U]
      (𝒜 m).val.obj U →ₗ[𝒪.obj.obj U] (obj (n + σ m)).val.obj U
  map_smul {n : κ} {m : ι} {U V : Cᵒᵖ} (f : U ⟶ V)
      (x : (obj n).val.obj U) (a : (𝒜 m).val.obj U) :
    ((obj (n + σ m)).val.map f).hom (smul n m U x a) =
      smul n m V (((obj n).val.map f).hom x) (((𝒜 m).val.map f).hom a)
  smul_assoc (n : κ) (m l : ι) (U : Cᵒᵖ)
      (x : (obj n).val.obj U) (a : (𝒜 m).val.obj U) (b : (𝒜 l).val.obj U) :
    HEq (smul (n + σ m) l U (smul n m U x a) b)
      (smul n (m + l) U x (𝒜.mul U m l a b))
  smul_one (n : κ) (U : Cᵒᵖ) (x : (obj n).val.obj U) :
    HEq (smul n 0 U x (𝒜.one U)) x

/-- Integer-graded modules over nonnegative-graded algebras, as used in tag `01O6`. -/
abbrev NatGradedModuleSheaf (𝒜 : GradedAlgebraSheaf 𝒪 ℕ) :=
  GradedModuleSheafAlong 𝒜 Int.ofNatHom.toAddMonoidHom

namespace GradedModuleSheaf

/-- View the established same-degree module interface in the more general degree interface. -/
def toAlong {𝒜 : GradedAlgebraSheaf 𝒪 ι} (ℳ : GradedModuleSheaf 𝒜) :
    GradedModuleSheafAlong 𝒜 (AddMonoidHom.id ι) where
  obj := ℳ.obj
  smul := ℳ.smul
  map_smul := ℳ.map_smul
  smul_assoc := ℳ.smul_assoc
  smul_one := ℳ.smul_one

end GradedModuleSheaf

namespace GradedModuleSheafAlong

/-- Local sections of a module with a possibly different algebra grading. -/
abbrev sections {κ : Type} [AddMonoid κ] {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    {σ : ι →+ κ} (ℳ : GradedModuleSheafAlong 𝒜 σ) (U : Cᵒᵖ) (n : κ) :=
  (ℳ.obj n).val.obj U

/-- Degree-preserving maps compatible with the specified change of grading. -/
structure Hom {κ : Type} [AddMonoid κ] {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    {σ : ι →+ κ} (ℳ 𝒩 : GradedModuleSheafAlong 𝒜 σ) where
  hom : ∀ n, ℳ.obj n ⟶ 𝒩.obj n
  comm : ∀ n m (U : Cᵒᵖ) (x : ℳ.sections U n) (a : (𝒜 m).val.obj U),
    ((hom (n + σ m)).val.app U).hom (ℳ.smul n m U x a) =
      𝒩.smul n m U (((hom n).val.app U).hom x) a

namespace Hom

variable {κ : Type} [AddMonoid κ] {𝒜 : GradedAlgebraSheaf 𝒪 ι} {σ : ι →+ κ}

/-- The identity acts componentwise as the identity. -/
def id (ℳ : GradedModuleSheafAlong 𝒜 σ) : Hom ℳ ℳ where
  hom _ := 𝟙 _
  comm _ _ _ _ _ := rfl

/-- Composition acts componentwise as composition. -/
def comp {ℳ 𝒩 ℳ₃ : GradedModuleSheafAlong 𝒜 σ} (f : Hom ℳ 𝒩) (g : Hom 𝒩 ℳ₃) :
    Hom ℳ ℳ₃ where
  hom n := f.hom n ≫ g.hom n
  comm n m U x a := by
    change ((g.hom (n + σ m)).val.app U).hom
      (((f.hom (n + σ m)).val.app U).hom (ℳ.smul n m U x a)) = _
    rw [f.comm, g.comm]
    rfl

end Hom

variable {κ κ' ι' : Type} [AddMonoid κ] [AddMonoid κ'] [AddMonoid ι']
variable {𝒜 : GradedAlgebraSheaf 𝒪 ι} {σ : ι →+ κ}
variable (ℳ : GradedModuleSheafAlong 𝒜 σ)
variable (ρ : ι' →+ ι) (τ : κ' →+ κ) (σ' : ι' →+ κ')
variable (h : ∀ m, τ (σ' m) = σ (ρ m))

/-- Transport between equal module sheaves commutes with restriction. -/
theorem eqToHom_map
    {F G : SheafOfModules.{max u v, v, u, max u v} (ringSheaf J 𝒪)}
    (e : F = G) {U V : Cᵒᵖ} (f : U ⟶ V) (x : F.val.obj U) :
    (G.val.map f).hom (((eqToHom e).val.app U).hom x) =
      ((eqToHom e).val.app V).hom ((F.val.map f).hom x) := by
  subst G
  rfl

/-- The original action, transported only across the degree compatibility equation. -/
def reindexSmul (n : κ') (m : ι') (U : Cᵒᵖ) :
    (ℳ.obj (τ n)).val.obj U →ₗ[𝒪.obj.obj U]
      (𝒜 (ρ m)).val.obj U →ₗ[𝒪.obj.obj U]
        (ℳ.obj (τ (n + σ' m))).val.obj U :=
  (ℳ.smul (τ n) (ρ m) U).compr₂
    (((eqToHom (congrArg ℳ.obj
      ((τ.map_add n (σ' m)).trans (congrArg (τ n + ·) (h m))).symm)).val.app U).hom)

/-- Restriction compatibility after changing both degree monoids. -/
theorem reindexSmul_map {n : κ'} {m : ι'} {U V : Cᵒᵖ} (f : U ⟶ V)
    (x : (ℳ.obj (τ n)).val.obj U) (a : (𝒜 (ρ m)).val.obj U) :
    ((ℳ.obj (τ (n + σ' m))).val.map f).hom (reindexSmul ℳ ρ τ σ' h n m U x a) =
      reindexSmul ℳ ρ τ σ' h n m V
        (((ℳ.obj (τ n)).val.map f).hom x) (((𝒜 (ρ m)).val.map f).hom a) := by
  let e := congrArg ℳ.obj
    ((τ.map_add n (σ' m)).trans (congrArg (τ n + ·) (h m))).symm
  exact (eqToHom_map e f (ℳ.smul (τ n) (ρ m) U x a)).trans
    (congrArg (((eqToHom e).val.app V).hom) (ℳ.map_smul f x a))

/-- Transport of a section along an equality of degree indices preserves its value. -/
theorem degreeCast_heq {i j : κ} (e : i = j) (U : Cᵒᵖ)
    (x : (ℳ.obj i).val.obj U) :
    HEq ((eqToHom (congrArg ℳ.obj e)).val.app U x) x := by
  cases e
  rfl

/-- The reindexed action agrees heterogeneously with the original action. -/
theorem reindexSmul_heq (n : κ') (m : ι') (U : Cᵒᵖ)
    (x : (ℳ.obj (τ n)).val.obj U) (a : (𝒜 (ρ m)).val.obj U) :
    HEq (reindexSmul ℳ ρ τ σ' h n m U x a) (ℳ.smul (τ n) (ρ m) U x a) :=
  degreeCast_heq ℳ
    ((τ.map_add n (σ' m)).trans (congrArg (τ n + ·) (h m))).symm U _

/-- The stored action respects equality of indices and heterogeneous equality of sections. -/
theorem smul_heq {n n' : κ} {m m' : ι} (hn : n = n') (hm : m = m')
    (U : Cᵒᵖ) {x : (ℳ.obj n).val.obj U} {x' : (ℳ.obj n').val.obj U}
    {a : (𝒜 m).val.obj U} {a' : (𝒜 m').val.obj U}
    (hx : HEq x x') (ha : HEq a a') :
    HEq (ℳ.smul n m U x a) (ℳ.smul n' m' U x' a') := by
  cases hn
  cases hm
  cases hx
  cases ha
  rfl

/-- Transporting the output degree of a bilinear map preserves its evaluated value. -/
theorem castBilinear_heq (A : GradedAlgebraSheaf 𝒪 ι) (U : Cᵒᵖ)
    {k k' : ι} (e : k = k') (i j : ι)
    (μ : (A i).val.obj U →ₗ[𝒪.obj.obj U]
      (A j).val.obj U →ₗ[𝒪.obj.obj U] (A k).val.obj U)
    (a : (A i).val.obj U) (b : (A j).val.obj U) :
    HEq ((Eq.mp (congrArg (fun q ↦ (A i).val.obj U →ₗ[𝒪.obj.obj U]
      (A j).val.obj U →ₗ[𝒪.obj.obj U] (A q).val.obj U) e) μ) a b) (μ a b) := by
  cases e
  rfl

/-- Associativity after changing both degree monoids. -/
theorem reindexSmul_assoc (n : κ') (m l : ι') (U : Cᵒᵖ)
    (x : (ℳ.obj (τ n)).val.obj U) (a : (𝒜 (ρ m)).val.obj U)
    (b : (𝒜 (ρ l)).val.obj U) :
    HEq (reindexSmul ℳ ρ τ σ' h (n + σ' m) l U
        (reindexSmul ℳ ρ τ σ' h n m U x a) b)
      (reindexSmul ℳ ρ τ σ' h n (m + l) U x ((𝒜.reindex ρ).mul U m l a b)) := by
  have hm : HEq ((𝒜.reindex ρ).mul U m l a b) (𝒜.mul U (ρ m) (ρ l) a b) := by
    exact castBilinear_heq 𝒜 U (ρ.map_add m l).symm (ρ m) (ρ l) _ a b
  exact (reindexSmul_heq ℳ ρ τ σ' h _ _ U _ b).trans
    ((smul_heq ℳ ((τ.map_add n (σ' m)).trans (congrArg (τ n + ·) (h m))) rfl U
      (reindexSmul_heq ℳ ρ τ σ' h n m U x a) (HEq.rfl)).trans
      ((ℳ.smul_assoc (τ n) (ρ m) (ρ l) U x a b).trans
        ((smul_heq ℳ rfl (ρ.map_add m l) U (HEq.rfl) hm).symm.trans
          (reindexSmul_heq ℳ ρ τ σ' h n (m + l) U x _).symm)))

/-- The unit law after changing both degree monoids. -/
theorem reindexSmul_one (n : κ') (U : Cᵒᵖ) (x : (ℳ.obj (τ n)).val.obj U) :
    HEq (reindexSmul ℳ ρ τ σ' h n 0 U x ((𝒜.reindex ρ).one U)) x := by
  have hu : HEq ((𝒜.reindex ρ).one U) (𝒜.one U) := by
    change HEq (Eq.mp (congrArg (fun i ↦ ((𝒜 i).val.obj U : Type (max u v))) ρ.map_zero.symm)
      (𝒜.one U)) (𝒜.one U)
    exact cast_heq _ _
  exact (reindexSmul_heq ℳ ρ τ σ' h n 0 U x _).trans
    ((smul_heq ℳ rfl ρ.map_zero U (HEq.rfl) hu).trans (ℳ.smul_one (τ n) U x))

/-- Reindex a module along a commuting square of degree homomorphisms. -/
def reindex : GradedModuleSheafAlong (𝒜.reindex ρ) σ' where
  obj n := ℳ.obj (τ n)
  smul := reindexSmul ℳ ρ τ σ' h
  map_smul := reindexSmul_map ℳ ρ τ σ' h
  smul_assoc := reindexSmul_assoc ℳ ρ τ σ' h
  smul_one := reindexSmul_one ℳ ρ τ σ' h

@[simp] theorem reindex_obj (n : κ') :
    (reindex ℳ ρ τ σ' h).obj n = ℳ.obj (τ n) := rfl

/-- The bundled reindexing uses exactly the transported original action. -/
theorem reindex_smul (n : κ') (m : ι') (U : Cᵒᵖ) :
    (reindex ℳ ρ τ σ' h).smul n m U = reindexSmul ℳ ρ τ σ' h n m U := rfl

end GradedModuleSheafAlong

namespace GradedModuleSheaf

/-- Return to the established interface when the algebra and module degrees coincide. -/
def ofAlong {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    (ℳ : GradedModuleSheafAlong 𝒜 (AddMonoidHom.id ι)) : GradedModuleSheaf 𝒜 where
  obj := ℳ.obj
  smul := ℳ.smul
  map_smul := ℳ.map_smul
  smul_assoc := ℳ.smul_assoc
  smul_one := ℳ.smul_one

/-- Change a same-degree module's grading, retaining the original action. -/
def reindex {κ : Type} [AddMonoid κ] {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    (ℳ : GradedModuleSheaf 𝒜) (ρ : κ →+ ι) : GradedModuleSheaf (𝒜.reindex ρ) :=
  ofAlong (ℳ.toAlong.reindex ρ ρ (AddMonoidHom.id κ) (fun _ ↦ rfl))

@[simp] theorem reindex_obj {κ : Type} [AddMonoid κ] {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    (ℳ : GradedModuleSheaf 𝒜) (ρ : κ →+ ι) (n : κ) :
    (ℳ.reindex ρ).obj n = ℳ.obj (ρ n) := rfl

/-- Integral Veronese regrading, for the existing integer-graded algebra/module interface. -/
def veronese {𝒜 : GradedAlgebraSheaf 𝒪 ℤ} (ℳ : GradedModuleSheaf 𝒜) (d : ℕ) :
    GradedModuleSheaf (𝒜.reindex (AddMonoidHom.mulRight (d : ℤ))) :=
  ℳ.reindex (AddMonoidHom.mulRight (d : ℤ))

@[simp] theorem veronese_obj {𝒜 : GradedAlgebraSheaf 𝒪 ℤ}
    (ℳ : GradedModuleSheaf 𝒜) (d : ℕ) (n : ℤ) :
    (ℳ.veronese d).obj n = ℳ.obj (n * (d : ℤ)) := rfl

/-- Restrict the acting algebra to nonnegative degrees, retaining every module component. -/
def restrictNonneg {𝒜 : GradedAlgebraSheaf 𝒪 ℤ} (ℳ : GradedModuleSheaf 𝒜) :
    NatGradedModuleSheaf 𝒜.nonneg :=
  ℳ.toAlong.reindex Int.ofNatHom.toAddMonoidHom (AddMonoidHom.id ℤ)
    Int.ofNatHom.toAddMonoidHom (fun _ ↦ rfl)

@[simp] theorem restrictNonneg_obj {𝒜 : GradedAlgebraSheaf 𝒪 ℤ}
    (ℳ : GradedModuleSheaf 𝒜) (n : ℤ) : (ℳ.restrictNonneg).obj n = ℳ.obj n := rfl

end GradedModuleSheaf

namespace GradedAlgebraSheaf

/-- The right regular graded module of an algebra, using its stored multiplication. -/
def toModule (𝒜 : GradedAlgebraSheaf 𝒪 ι) : GradedModuleSheaf 𝒜 where
  obj := 𝒜.obj
  smul n m U := 𝒜.mul U n m
  map_smul f x a := 𝒜.map_mul f _ _ x a
  smul_assoc n m l U x a b := 𝒜.mul_assoc U n m l x a b
  smul_one n U x := 𝒜.mul_one U n x

end GradedAlgebraSheaf

namespace NatGradedModuleSheaf

/-- Veronese regrading of the entire integer-graded module: its degree `n` is `M (n*d)`.
The nonnegative algebra acts through its original degree-`m*d` action. -/
def veronese {𝒜 : GradedAlgebraSheaf 𝒪 ℕ} (ℳ : NatGradedModuleSheaf 𝒜) (d : ℕ) :
    NatGradedModuleSheaf (𝒜.veroneseNat d) :=
  ℳ.reindex (AddMonoidHom.mulRight d) (AddMonoidHom.mulRight (d : ℤ))
    Int.ofNatHom.toAddMonoidHom (by intro m; simp)

@[simp] theorem veronese_obj {𝒜 : GradedAlgebraSheaf 𝒪 ℕ}
    (ℳ : NatGradedModuleSheaf 𝒜) (d : ℕ) (n : ℤ) :
    (veronese ℳ d).obj n = ℳ.obj (n * (d : ℤ)) := rfl

end NatGradedModuleSheaf

end

end SheafOfModules.RingedSite
