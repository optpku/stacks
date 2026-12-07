module

public import ReasLib.CategoryTheory.Fibered.Presheaf
public import ReasLib.CategoryTheory.Sites.CategoryHomology.Bar
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Chain-level fiber bar complexes

A split replacement gives a genuine chain complex of presheaves on the base. Its fibers
are equivalent to the original fibers; their raw Bar chain groups need not be isomorphic.
This leaf owns the chain-level construction; sheafification and delta-functor packaging
are layered on top of it.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v wX vX w

namespace CategoryTheory.FiberedCategoryOver.FiberHomology.Bar

variable {C : Type u} [Category.{v} C]
variable (X : FiberedCategoryOver.{u, v, wX, vX} C)
variable [UnivLE.{max wX vX, w}]
variable [UnivLE.{max (max v wX) vX, w}]

/-- Objects of an explicit split replacement over `U`.  Keeping the arrow to the
original projection, rather than only its chosen pullback, makes restriction strict. -/
structure ReplacementFiber (U : C) where
  original : X.total
  arrow : U ⟶ X.p.obj original

/-- Evaluation of a replacement object in the original fiber. -/
noncomputable def replacementEvalObj {U : C} (a : ReplacementFiber X U) : X.p.Fiber U :=
  (Functor.Cleavage.ofIsFibered X.p).reindexObj a.arrow ⟨a.original, rfl⟩

instance replacementFiberCategory (U : C) : Category.{vX} (ReplacementFiber X U) where
  Hom a b := replacementEvalObj X a ⟶ replacementEvalObj X b
  id a := 𝟙 (replacementEvalObj X a)
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

/-- Evaluation is a functor to the original fiber. -/
noncomputable abbrev replacementEval (U : C) : ReplacementFiber X U ⥤ X.p.Fiber U where
  obj := replacementEvalObj X
  map f := f

/-- Restriction of a replacement object is composition of its stored arrow. -/
abbrev replacementReindexObj {U V : C} (f : V ⟶ U) (a : ReplacementFiber X U) :
    ReplacementFiber X V := ⟨a.original, f ≫ a.arrow⟩

/-- Restriction on morphisms, transported by the canonical cartesian comparisons. -/
noncomputable def replacementReindexMap {U V : C} (f : V ⟶ U)
    {a b : ReplacementFiber X U} (φ : a ⟶ b) :
    replacementReindexObj X f a ⟶ replacementReindexObj X f b := by
  change replacementEvalObj X (replacementReindexObj X f a) ⟶
    replacementEvalObj X (replacementReindexObj X f b)
  exact (Functor.Cleavage.Reindex.compIsoApp
    (Functor.Cleavage.ofIsFibered X.p) a.arrow f ⟨a.original, rfl⟩).hom ≫
  ((Functor.Cleavage.ofIsFibered X.p).reindex f).map φ ≫
  (Functor.Cleavage.Reindex.compIsoApp
    (Functor.Cleavage.ofIsFibered X.p) b.arrow f ⟨b.original, rfl⟩).inv

/-- Restriction keeps the original object and composes its stored base arrow. -/
noncomputable def replacementReindex {U V : C} (f : V ⟶ U) :
    ReplacementFiber X U ⥤ ReplacementFiber X V where
  obj := replacementReindexObj X f
  map := replacementReindexMap X f
  map_id := by
    intro a
    let χ := Functor.Cleavage.ofIsFibered X.p
    let x : X.p.Fiber (X.p.obj a.original) := ⟨a.original, rfl⟩
    change (Functor.Cleavage.Reindex.compIsoApp χ a.arrow f x).hom ≫
      (χ.reindex f).map (𝟙 (χ.reindexObj a.arrow x)) ≫
      (Functor.Cleavage.Reindex.compIsoApp χ a.arrow f x).inv = 𝟙 _
    let e := Functor.Cleavage.Reindex.compIsoApp χ a.arrow f x
    exact (congrArg (fun k ↦ e.hom ≫ k ≫ e.inv)
      ((χ.reindex f).map_id (χ.reindexObj a.arrow x))).trans
      ((congrArg (fun k ↦ e.hom ≫ k) (Category.id_comp e.inv)).trans e.hom_inv_id)
  map_comp := by
    intro a b c φ ψ
    let χ := Functor.Cleavage.ofIsFibered X.p
    let xa : X.p.Fiber (X.p.obj a.original) := ⟨a.original, rfl⟩
    let xb : X.p.Fiber (X.p.obj b.original) := ⟨b.original, rfl⟩
    let xc : X.p.Fiber (X.p.obj c.original) := ⟨c.original, rfl⟩
    change (Functor.Cleavage.Reindex.compIsoApp χ a.arrow f xa).hom ≫
      (χ.reindex f).map (φ ≫ ψ) ≫
      (Functor.Cleavage.Reindex.compIsoApp χ c.arrow f xc).inv =
      ((Functor.Cleavage.Reindex.compIsoApp χ a.arrow f xa).hom ≫
        (χ.reindex f).map φ ≫
        (Functor.Cleavage.Reindex.compIsoApp χ b.arrow f xb).inv) ≫
      ((Functor.Cleavage.Reindex.compIsoApp χ b.arrow f xb).hom ≫
        (χ.reindex f).map ψ ≫
        (Functor.Cleavage.Reindex.compIsoApp χ c.arrow f xc).inv)
    rw [Functor.map_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Coefficients on the replacement are evaluated at the chosen pullback. -/
noncomputable abbrev replacementCoefficients
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (U : C) :=
  (replacementEval X U).op ⋙ Presheaf.restrict X AddCommGrpCat.{w} F U

/-- The explicit coefficient map at a replacement object. -/
noncomputable abbrev replacementRestrictionApp
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) {U V : C} (f : V ⟶ U)
    (a : (ReplacementFiber X U)ᵒᵖ) :
    (replacementCoefficients X F U).obj a ⟶
      (replacementCoefficients X F V).obj ((replacementReindex X f).op.obj a) :=
  F.map
    (((Functor.Cleavage.Reindex.compIsoApp (Functor.Cleavage.ofIsFibered X.p)
      a.unop.arrow f ⟨a.unop.original, rfl⟩).hom.1 ≫
      (Functor.Cleavage.ofIsFibered X.p).cartesianHom f
        (replacementEvalObj X a.unop)).op)

/-- The cartesian comparison makes coefficient restriction natural on replacement fibers. -/
theorem replacementRestrictionApp_naturality
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) {U V : C} (f : V ⟶ U)
    {a b : (ReplacementFiber X U)ᵒᵖ} (φ : a ⟶ b) :
    (replacementCoefficients X F U).map φ ≫ replacementRestrictionApp X F f b =
      replacementRestrictionApp X F f a ≫
        (replacementCoefficients X F V).map ((replacementReindex X f).op.map φ) := by
  let χ := Functor.Cleavage.ofIsFibered X.p
  let ea := Functor.Cleavage.Reindex.compIsoApp χ a.unop.arrow f
    ⟨a.unop.original, rfl⟩
  let eb := Functor.Cleavage.Reindex.compIsoApp χ b.unop.arrow f
    ⟨b.unop.original, rfl⟩
  have h :
      (eb.hom.1 ≫ χ.cartesianHom f (replacementEvalObj X b.unop)) ≫ φ.unop.1 =
        (replacementReindexMap X f φ.unop).1 ≫
          (ea.hom.1 ≫ χ.cartesianHom f (replacementEvalObj X a.unop)) := by
    change (eb.hom.1 ≫ χ.cartesianHom f (replacementEvalObj X b.unop)) ≫ φ.unop.1 =
      (eb.hom.1 ≫ ((χ.reindex f).map φ.unop).1 ≫ ea.inv.1) ≫
        (ea.hom.1 ≫ χ.cartesianHom f (replacementEvalObj X a.unop))
    have hea : ea.inv.1 ≫ ea.hom.1 = 𝟙 _ :=
      congrArg (fun k ↦ k.1) ea.inv_hom_id
    simp only [Category.assoc, ← Category.assoc ea.inv.1 ea.hom.1, hea,
      Category.id_comp, Functor.Cleavage.reindex.map_fac]
  change F.map φ.unop.1.op ≫
      F.map (eb.hom.1 ≫ χ.cartesianHom f (replacementEvalObj X b.unop)).op =
    F.map (ea.hom.1 ≫ χ.cartesianHom f (replacementEvalObj X a.unop)).op ≫
      F.map (replacementReindexMap X f φ.unop).1.op
  rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp]
  exact congrArg (fun k ↦ F.map k.op) h

/-- The coefficient restriction uses the comparison to the iterated pullback followed
by its cartesian arrow. -/
noncomputable def replacementRestriction
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) {U V : C} (f : V ⟶ U) :
    replacementCoefficients X F U ⟶
      (replacementReindex X f).op ⋙ replacementCoefficients X F V where
  app := replacementRestrictionApp X F f
  naturality := fun {_ _} φ ↦ replacementRestrictionApp_naturality X F f φ

/-- The chain map on fiber Bar complexes induced by a cartesian lift over a base arrow. -/
@[stacks 08PI "fiber bar complex restriction map"]
noncomputable abbrev complexRestriction
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w})
    {U V : C} (f : V ⟶ U) :
    CategoryHomology.complex
        (replacementCoefficients X F U) ⟶
      CategoryHomology.complex
        (replacementCoefficients X F V) :=
  CategoryHomology.complexMap
    (replacementReindex X f)
    (replacementRestriction X F f)

omit [UnivLE.{max wX vX, w}] [UnivLE.{max (max v wX) vX, w}] in
private theorem replacementFiber_comp_val {U : C} {a b c : X.p.Fiber U}
    (φ : a ⟶ b) (ψ : b ⟶ c) : (φ ≫ ψ).1 = φ.1 ≫ ψ.1 := rfl

omit [UnivLE.{max wX vX, w}] [UnivLE.{max (max v wX) vX, w}] in
/-- Stored-arrow restriction is strictly unital on objects. -/
theorem replacementReindexObj_id {U : C} (a : ReplacementFiber X U) :
    replacementReindexObj X (𝟙 U) a = a := by
  cases a
  simp only [replacementReindexObj, Category.id_comp]

omit [UnivLE.{max wX vX, w}] [UnivLE.{max (max v wX) vX, w}] in
/-- The unit cartesian comparison is transport along the strict object equality. -/
theorem replacementIdComparison {U : C} (a : ReplacementFiber X U) :
    (Functor.Cleavage.Reindex.compIsoApp (Functor.Cleavage.ofIsFibered X.p)
      a.arrow (𝟙 U) ⟨a.original, rfl⟩).hom ≫
        (Functor.Cleavage.Reindex.idIsoApp (Functor.Cleavage.ofIsFibered X.p)
          U (replacementEvalObj X a)).inv =
      eqToHom (congrArg (replacementEvalObj X) (replacementReindexObj_id X a)) := by
  let χ := Functor.Cleavage.ofIsFibered X.p
  apply Functor.Cleavage.cartesianHom.ext χ a.arrow
  change ((Functor.Cleavage.Reindex.compIsoApp χ a.arrow (𝟙 U) ⟨a.original, rfl⟩).hom.1 ≫
    (Functor.Cleavage.Reindex.idIsoApp χ U (replacementEvalObj X a)).inv.1) ≫
      χ.cartesianHom a.arrow ⟨a.original, rfl⟩ = _
  rw [Functor.Cleavage.Reindex.idIsoApp.inv.eq_cartesianHom]
  simp only [replacementEvalObj, χ, Category.assoc,
    Functor.Cleavage.Reindex.compIsoApp.hom.fac]
  exact (Functor.Cleavage.Reindex.congrIsoApp.cartesian.eqToHom χ
    (Category.id_comp a.arrow) ⟨a.original, rfl⟩).symm

omit [UnivLE.{max wX vX, w}] [UnivLE.{max (max v wX) vX, w}] in
/-- Restriction on replacement fibers preserves the identity strictly. -/
theorem replacementReindex_id (U : C) :
    replacementReindex X (𝟙 U) = 𝟭 (ReplacementFiber X U) := by
  have heq (a : ReplacementFiber X U) :
      (eqToHom (replacementReindexObj_id X a) : replacementReindexObj X (𝟙 U) a ⟶ a) =
        (Functor.Cleavage.Reindex.compIsoApp (Functor.Cleavage.ofIsFibered X.p)
          a.arrow (𝟙 U) ⟨a.original, rfl⟩).hom ≫
            (Functor.Cleavage.Reindex.idIsoApp (Functor.Cleavage.ofIsFibered X.p)
              U (replacementEvalObj X a)).inv := by
    change (replacementEval X U).map (eqToHom (replacementReindexObj_id X a)) = _
    rw [eqToHom_map]
    exact (replacementIdComparison X a).symm
  let χ := Functor.Cleavage.ofIsFibered X.p
  let e (a : ReplacementFiber X U) :=
    Functor.Cleavage.Reindex.compIsoApp χ a.arrow (𝟙 U) ⟨a.original, rfl⟩
  let unit (a : ReplacementFiber X U) :=
    Functor.Cleavage.Reindex.idIsoApp χ U (replacementEvalObj X a)
  refine Functor.ext (replacementReindexObj_id X) ?_
  intro a b φ
  rw [← cancel_mono (eqToHom (replacementReindexObj_id X b))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [heq a, heq b]
  change ((e a).hom ≫ (χ.reindex (𝟙 U)).map φ ≫ (e b).inv) ≫
      ((e b).hom ≫ (unit b).inv) = ((e a).hom ≫ (unit a).inv) ≫ φ
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (fun k ↦ (e a).hom ≫ k)
    (Functor.Cleavage.Reindex.idIsoApp.inv.naturality χ U φ)

/-- Coefficient restriction along an identity is the corresponding functor transport. -/
theorem replacementRestriction_id
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (U : C) :
    replacementRestriction X F (𝟙 U) =
      eqToHom (congrArg (fun r : ReplacementFiber X U ⥤ ReplacementFiber X U ↦
        r.op ⋙ replacementCoefficients X F U) (replacementReindex_id X U).symm) := by
  apply NatTrans.ext
  funext a
  rw [eqToHom_app]
  have h := congrArg
    (fun k ↦ F.map ((Functor.Fiber.fiberInclusion (p := X.p)).map k).op)
    (replacementIdComparison X a.unop)
  change F.map (((Functor.Cleavage.Reindex.compIsoApp
      (Functor.Cleavage.ofIsFibered X.p) a.unop.arrow (𝟙 U)
        ⟨a.unop.original, rfl⟩).hom.1 ≫
      (Functor.Cleavage.Reindex.idIsoApp (Functor.Cleavage.ofIsFibered X.p)
        U (replacementEvalObj X a.unop)).inv.1).op) =
    F.map ((Functor.Fiber.fiberInclusion (p := X.p)).map
      (eqToHom (congrArg (replacementEvalObj X)
        (replacementReindexObj_id X a.unop)))).op at h
  rw [Functor.Cleavage.Reindex.idIsoApp.inv.eq_cartesianHom] at h
  change F.map (((Functor.Cleavage.Reindex.compIsoApp
      (Functor.Cleavage.ofIsFibered X.p) a.unop.arrow (𝟙 U)
        ⟨a.unop.original, rfl⟩).hom.1 ≫
      (Functor.Cleavage.ofIsFibered X.p).cartesianHom (𝟙 U)
        (replacementEvalObj X a.unop)).op) = eqToHom _
  simpa only [eqToHom_map, eqToHom_op] using h

/-- The Bar chain map along an identity base arrow is the identity. -/
theorem complexRestriction_id
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (U : C) :
    complexRestriction X F (𝟙 U) =
      𝟙 (CategoryHomology.complex (replacementCoefficients X F U)) := by
  have hid (r : ReplacementFiber X U ⥤ ReplacementFiber X U) (h : r = 𝟭 _) :
      CategoryHomology.complexMap
        (ℱ := replacementCoefficients X F U) (ℱ' := replacementCoefficients X F U) r
        (eqToHom (congrArg (fun r : ReplacementFiber X U ⥤ ReplacementFiber X U ↦
          r.op ⋙ replacementCoefficients X F U) h.symm)) =
        𝟙 (CategoryHomology.complex (replacementCoefficients X F U)) := by
    subst r
    simp only [eqToHom_refl]
    exact (congrArg (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{w}).map
      (CategoryHomology.simplicialMap_id (replacementCoefficients X F U))).trans
        ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{w}).map_id _)
  change CategoryHomology.complexMap _ _ = _
  rw [replacementRestriction_id]
  exact hid _ (replacementReindex_id X U)

omit [UnivLE.{max wX vX, w}] [UnivLE.{max (max v wX) vX, w}] in
/-- Stored-arrow restriction composes on objects by associativity in the base. -/
theorem replacementReindexObj_comp {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (a : ReplacementFiber X U) :
    replacementReindexObj X (g ≫ f) a =
      replacementReindexObj X g (replacementReindexObj X f a) := by
  cases a
  simp only [replacementReindexObj, Category.assoc]

omit [UnivLE.{max wX vX, w}] [UnivLE.{max (max v wX) vX, w}] in
/-- The two iterated cartesian comparisons agree after associativity transport. -/
theorem replacementCompComparison {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (a : ReplacementFiber X U) :
    eqToIso (congrArg (replacementEvalObj X) (replacementReindexObj_comp X f g a)) ≪≫
      Functor.Cleavage.Reindex.compIsoApp (Functor.Cleavage.ofIsFibered X.p)
        (f ≫ a.arrow) g ⟨a.original, rfl⟩ ≪≫
      ((Functor.Cleavage.ofIsFibered X.p).reindex g).mapIso
        (Functor.Cleavage.Reindex.compIsoApp (Functor.Cleavage.ofIsFibered X.p)
          a.arrow f ⟨a.original, rfl⟩) =
    Functor.Cleavage.Reindex.compIsoApp (Functor.Cleavage.ofIsFibered X.p)
        a.arrow (g ≫ f) ⟨a.original, rfl⟩ ≪≫
      Functor.Cleavage.Reindex.compIsoApp (Functor.Cleavage.ofIsFibered X.p)
        f g (replacementEvalObj X a) := by
  let χ := Functor.Cleavage.ofIsFibered X.p
  let x : X.p.Fiber (X.p.obj a.original) := ⟨a.original, rfl⟩
  let e := eqToIso (congrArg (replacementEvalObj X) (replacementReindexObj_comp X f g a)) ≪≫
    Functor.Cleavage.Reindex.compIsoApp χ (f ≫ a.arrow) g x ≪≫
    (χ.reindex g).mapIso (Functor.Cleavage.Reindex.compIsoApp χ a.arrow f x)
  let d := Functor.Cleavage.Reindex.compIsoApp χ a.arrow (g ≫ f) x ≪≫
    Functor.Cleavage.Reindex.compIsoApp χ f g (replacementEvalObj X a)
  letI : X.p.IsStronglyCartesian a.arrow (χ.cartesianHom a.arrow x) :=
    (χ.reindexLift a.arrow x).isStronglyCartesian
  letI : X.p.IsStronglyCartesian f (χ.cartesianHom f (χ.reindexObj a.arrow x)) :=
    (χ.reindexLift f (χ.reindexObj a.arrow x)).isStronglyCartesian
  letI : X.p.IsStronglyCartesian g
      (χ.cartesianHom g (χ.reindexObj f (χ.reindexObj a.arrow x))) :=
    (χ.reindexLift g (χ.reindexObj f (χ.reindexObj a.arrow x))).isStronglyCartesian
  letI : X.p.IsStronglyCartesian (g ≫ f ≫ a.arrow)
      (χ.cartesianHom g (χ.reindexObj f (χ.reindexObj a.arrow x)) ≫
        χ.cartesianHom f (χ.reindexObj a.arrow x) ≫ χ.cartesianHom a.arrow x) :=
    inferInstance
  apply Iso.ext
  change e.hom = d.hom
  letI : X.p.IsHomLift (𝟙 W) e.hom.1 := e.hom.2
  letI : X.p.IsHomLift (𝟙 W) d.hom.1 := d.hom.2
  apply Functor.Fiber.hom_ext
  apply Functor.IsStronglyCartesian.ext X.p (g ≫ f ≫ a.arrow)
    (χ.cartesianHom g (χ.reindexObj f (χ.reindexObj a.arrow x)) ≫
      χ.cartesianHom f (χ.reindexObj a.arrow x) ≫ χ.cartesianHom a.arrow x) (𝟙 W)
  simp only [e, d, χ, x, replacementEvalObj, replacementReindexObj,
    Functor.Fiber.fiberInclusion, replacementFiber_comp_val, Functor.Cleavage.reindex.obj,
    Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Category.assoc,
    Functor.Cleavage.reindex.map_fac_assoc,
    Functor.Cleavage.Reindex.compIsoApp.hom.fac,
    Functor.Cleavage.Reindex.compIsoApp.hom.fac_assoc]
  exact Functor.Cleavage.Reindex.congrIsoApp.cartesian.eqToHom χ
    (Category.assoc g f a.arrow) x

omit [UnivLE.{max wX vX, w}] [UnivLE.{max (max v wX) vX, w}] in
/-- Restriction on replacement fibers composes strictly. -/
theorem replacementReindex_comp {U V W : C} (f : V ⟶ U) (g : W ⟶ V) :
    replacementReindex X (g ≫ f) = replacementReindex X f ⋙ replacementReindex X g := by
  let χ := Functor.Cleavage.ofIsFibered X.p
  let inner (a : ReplacementFiber X U) :=
    Functor.Cleavage.Reindex.compIsoApp χ a.arrow f ⟨a.original, rfl⟩
  let outer (a : ReplacementFiber X U) :=
    Functor.Cleavage.Reindex.compIsoApp χ (f ≫ a.arrow) g ⟨a.original, rfl⟩
  let direct (a : ReplacementFiber X U) :=
    Functor.Cleavage.Reindex.compIsoApp χ a.arrow (g ≫ f) ⟨a.original, rfl⟩
  let comp (a : ReplacementFiber X U) :=
    Functor.Cleavage.Reindex.compIsoApp χ f g (replacementEvalObj X a)
  let transport (a : ReplacementFiber X U) :=
    eqToIso (congrArg (replacementEvalObj X) (replacementReindexObj_comp X f g a))
  have hc (a : ReplacementFiber X U) :
      (transport a).hom ≫ (outer a).hom ≫ (χ.reindex g).map (inner a).hom =
        (direct a).hom ≫ (comp a).hom := by
    simpa only [transport, outer, inner, direct, comp, χ,
      Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Category.assoc] using
      congrArg Iso.hom (replacementCompComparison X f g a)
  have hci (a : ReplacementFiber X U) :
      (χ.reindex g).map (inner a).inv ≫ (outer a).inv ≫ (transport a).inv =
        (comp a).inv ≫ (direct a).inv := by
    simpa only [transport, outer, inner, direct, comp, χ,
      Iso.trans_inv, eqToIso.inv, Functor.mapIso_inv, Category.assoc] using
      congrArg Iso.inv (replacementCompComparison X f g a)
  refine Functor.ext (replacementReindexObj_comp X f g) ?_
  intro a b φ
  change (replacementEval X W).map ((replacementReindex X (g ≫ f)).map φ) =
    (replacementEval X W).map
      (eqToHom (replacementReindexObj_comp X f g a) ≫
        (replacementReindex X f ⋙ replacementReindex X g).map φ ≫
        eqToHom (replacementReindexObj_comp X f g b).symm)
  change (direct a).hom ≫ (χ.reindex (g ≫ f)).map φ ≫ (direct b).inv =
    (transport a).hom ≫
      ((outer a).hom ≫
        (χ.reindex g).map ((inner a).hom ≫ (χ.reindex f).map φ ≫ (inner b).inv) ≫
        (outer b).inv) ≫ (transport b).inv
  calc
    _ = ((direct a).hom ≫ (comp a).hom) ≫
        (χ.reindex g).map ((χ.reindex f).map φ) ≫
        ((comp b).inv ≫ (direct b).inv) := by
      simpa only [direct, comp, χ, Category.assoc, Functor.Cleavage.Reindex.compIso.hom.app,
        Functor.Cleavage.Reindex.compIso.inv.app, Functor.comp_map] using
        congrArg (fun k ↦ (direct a).hom ≫ k ≫ (direct b).inv)
          (NatIso.naturality_2 (Functor.Cleavage.Reindex.compIso χ f g) φ).symm
    _ = ((transport a).hom ≫ (outer a).hom ≫ (χ.reindex g).map (inner a).hom) ≫
        (χ.reindex g).map ((χ.reindex f).map φ) ≫
        ((χ.reindex g).map (inner b).inv ≫ (outer b).inv ≫ (transport b).inv) := by
      rw [hc a, hci b]
    _ = _ := by simp only [Functor.map_comp, Category.assoc]

omit [UnivLE.{max wX vX, w}] [UnivLE.{max (max v wX) vX, w}] in
/-- The underlying total restriction arrows compose after the object transport. -/
theorem replacementLift_comp {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (a : ReplacementFiber X U) :
    (Functor.Cleavage.Reindex.compIsoApp (Functor.Cleavage.ofIsFibered X.p)
      a.arrow (g ≫ f) ⟨a.original, rfl⟩).hom.1 ≫
        (Functor.Cleavage.ofIsFibered X.p).cartesianHom (g ≫ f) (replacementEvalObj X a) =
    (eqToHom (congrArg (replacementEvalObj X) (replacementReindexObj_comp X f g a))).1 ≫
      (Functor.Cleavage.Reindex.compIsoApp (Functor.Cleavage.ofIsFibered X.p)
        (f ≫ a.arrow) g ⟨a.original, rfl⟩).hom.1 ≫
      (Functor.Cleavage.ofIsFibered X.p).cartesianHom g
        (replacementEvalObj X (replacementReindexObj X f a)) ≫
      (Functor.Cleavage.Reindex.compIsoApp (Functor.Cleavage.ofIsFibered X.p)
        a.arrow f ⟨a.original, rfl⟩).hom.1 ≫
      (Functor.Cleavage.ofIsFibered X.p).cartesianHom f (replacementEvalObj X a) := by
  let χ := Functor.Cleavage.ofIsFibered X.p
  have h := congrArg
    (fun k ↦ k.1 ≫ χ.cartesianHom g ((χ.reindex f).obj (replacementEvalObj X a)) ≫
      χ.cartesianHom f (replacementEvalObj X a))
    (congrArg Iso.hom (replacementCompComparison X f g a))
  simpa only [χ, replacementEvalObj, replacementReindexObj, replacementFiber_comp_val,
    Functor.Cleavage.reindex.obj,
    Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Category.assoc,
    Functor.Cleavage.reindex.map_fac_assoc,
    Functor.Cleavage.Reindex.compIsoApp.hom.fac] using h.symm

/-- Coefficient restriction composes after transporting the strict restriction functors. -/
theorem replacementRestriction_comp
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) {U V W : C} (f : V ⟶ U) (g : W ⟶ V) :
    replacementRestriction X F (g ≫ f) =
      (replacementRestriction X F f ≫
        Functor.whiskerLeft (replacementReindex X f).op (replacementRestriction X F g)) ≫
      eqToHom (congrArg (fun r : ReplacementFiber X U ⥤ ReplacementFiber X W ↦
        r.op ⋙ replacementCoefficients X F W) (replacementReindex_comp X f g).symm) := by
  apply NatTrans.ext
  funext a
  have ht :
      (eqToHom (congrArg (fun r : ReplacementFiber X U ⥤ ReplacementFiber X W ↦
        r.op ⋙ replacementCoefficients X F W) (replacementReindex_comp X f g).symm)).app a =
      F.map ((Functor.Fiber.fiberInclusion (p := X.p)).map
        (eqToHom (congrArg (replacementEvalObj X)
          (replacementReindexObj_comp X f g a.unop)))).op := by
    simp only [eqToHom_app, eqToHom_map, eqToHom_op]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  rw [ht]
  change F.map (((Functor.Cleavage.Reindex.compIsoApp (Functor.Cleavage.ofIsFibered X.p)
      a.unop.arrow (g ≫ f) ⟨a.unop.original, rfl⟩).hom.1 ≫
      (Functor.Cleavage.ofIsFibered X.p).cartesianHom (g ≫ f)
        (replacementEvalObj X a.unop)).op) =
    F.map (((Functor.Cleavage.Reindex.compIsoApp (Functor.Cleavage.ofIsFibered X.p)
      a.unop.arrow f ⟨a.unop.original, rfl⟩).hom.1 ≫
      (Functor.Cleavage.ofIsFibered X.p).cartesianHom f (replacementEvalObj X a.unop)).op) ≫
    F.map (((Functor.Cleavage.Reindex.compIsoApp (Functor.Cleavage.ofIsFibered X.p)
      (f ≫ a.unop.arrow) g ⟨a.unop.original, rfl⟩).hom.1 ≫
      (Functor.Cleavage.ofIsFibered X.p).cartesianHom g
        (replacementEvalObj X (replacementReindexObj X f a.unop))).op) ≫
    F.map (eqToHom (congrArg (replacementEvalObj X)
      (replacementReindexObj_comp X f g a.unop))).1.op
  rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp]
  simpa only [Category.assoc] using
    congrArg (fun k ↦ F.map k.op) (replacementLift_comp X f g a.unop)

/-- The Bar restriction chain maps compose along base arrows. -/
theorem complexRestriction_comp
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) {U V W : C} (f : V ⟶ U) (g : W ⟶ V) :
    complexRestriction X F (g ≫ f) = complexRestriction X F f ≫ complexRestriction X F g := by
  have heq (r r' : ReplacementFiber X U ⥤ ReplacementFiber X W) (h : r = r')
      (t : replacementCoefficients X F U ⟶ r'.op ⋙ replacementCoefficients X F W) :
      CategoryHomology.complexMap
        (ℱ := replacementCoefficients X F W) (ℱ' := replacementCoefficients X F U) r
        (t ≫ eqToHom (congrArg (fun r : ReplacementFiber X U ⥤ ReplacementFiber X W ↦
          r.op ⋙ replacementCoefficients X F W) h.symm)) =
      CategoryHomology.complexMap r' t := by
    cases h
    simp only [eqToHom_refl, Category.comp_id]
  change CategoryHomology.complexMap _ _ = _
  rw [replacementRestriction_comp]
  exact (heq _ _ (replacementReindex_comp X f g) _).trans
    ((congrArg (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{w}).map
      (CategoryHomology.simplicialMap_comp
        (ℱ := replacementCoefficients X F W)
        (ℱ' := replacementCoefficients X F V)
        (ℱ'' := replacementCoefficients X F U)
        (replacementReindex X g) (replacementReindex X f)
        (replacementRestriction X F g) (replacementRestriction X F f))).trans
      ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{w}).map_comp _ _))

/-- The degree-`n` presheaf of chains in the fiber Bar construction. -/
@[stacks 08PI "fiber bar complex degree presheaf"]
noncomputable def complexDegree
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Cᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj V :=
    (CategoryHomology.complex
      (replacementCoefficients X F V.unop)).X n
  map f :=
    (complexRestriction X F f.unop).f n
  map_id := by
    intro V
    exact congrArg (fun k ↦ k.f n) (complexRestriction_id X F V.unop)
  map_comp := by
    intro U V W f g
    exact congrArg (fun k ↦ k.f n) (complexRestriction_comp X F f.unop g.unop)

/-- The chain complex of base presheaves whose homology is fiberwise Bar homology. -/
@[stacks 08PI "fiber bar complex presheaf"]
noncomputable def complexPresheaf
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) :
    ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ℕ where
  X n := complexDegree X F n
  d n m :=
    { app V :=
        (CategoryHomology.complex
          (replacementCoefficients X F V.unop)).d n m
      naturality := fun {_ _} f ↦ (complexRestriction X F f.unop).comm n m }
  shape := by
    intro i j h
    apply NatTrans.ext
    funext V
    exact (CategoryHomology.complex
      (replacementCoefficients X F V.unop)).shape i j (by simpa [ComplexShape.down] using h)
  d_comp_d' := by
    intro i j k hij hjk
    apply NatTrans.ext
    funext V
    exact (CategoryHomology.complex
      (replacementCoefficients X F V.unop)).d_comp_d' i j k hij hjk

/-- The chain-level map induced by a morphism of total coefficient presheaves. -/
@[stacks 08PI "fiber bar complex coefficient map"]
noncomputable def complexMap
    {F G : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}} (τ : F ⟶ G) :
    complexPresheaf X F ⟶ complexPresheaf X G where
  f n :=
    { app V := by
        change (CategoryHomology.complex
            (replacementCoefficients X F V.unop)).X n ⟶
          (CategoryHomology.complex
            (replacementCoefficients X G V.unop)).X n
        exact (CategoryHomology.complexMap
          (ℱ := replacementCoefficients X G V.unop)
          (ℱ' := replacementCoefficients X F V.unop)
          (𝟭 (ReplacementFiber X V.unop))
          (Functor.whiskerLeft (replacementEval X V.unop).op
            (Presheaf.restrictMap X AddCommGrpCat.{w} τ V.unop))).f n
      naturality := fun {U V} f ↦ by
        apply Sigma.hom_ext (f := fun x : ComposableArrows (ReplacementFiber X U.unop) n ↦
          (replacementCoefficients X F U.unop).obj (op x.right))
        intro x
        dsimp [complexPresheaf, complexDegree, complexRestriction,
          replacementRestriction, replacementRestrictionApp, CategoryHomology.complexMap,
          AlgebraicTopology.alternatingFaceMapComplex,
          AlgebraicTopology.AlternatingFaceMapComplex.map,
          CategoryHomology.simplicialMap, CategoryHomology.simplicialMapApp]
        simp only [Sigma.ι_comp_map', Sigma.ι_comp_map'_assoc]
        exact τ.naturality_assoc _ _ }
  comm' := by
    intro n m h
    apply NatTrans.ext
    funext V
    exact (CategoryHomology.complexMap
      (ℱ := replacementCoefficients X G V.unop)
      (ℱ' := replacementCoefficients X F V.unop)
      (𝟭 (ReplacementFiber X V.unop))
      (Functor.whiskerLeft (replacementEval X V.unop).op
        (Presheaf.restrictMap X AddCommGrpCat.{w} τ V.unop))).comm' n m h

/-- The fiber Bar chain complex as a functor of total coefficient presheaves. -/
@[stacks 08PI "fiber bar complex coefficient functor"]
noncomputable def complexFunctor :
    (X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤
      ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ℕ where
  obj F := complexPresheaf X F
  map τ := complexMap X τ
  map_id := by
    intro F
    apply HomologicalComplex.hom_ext
    intro n
    apply NatTrans.ext
    funext V
    exact congrArg (fun k ↦ NatTrans.app k (op (SimplexCategory.mk n)))
      (CategoryHomology.simplicialMap_id (replacementCoefficients X F V.unop))
  map_comp := by
    intro F G H τ σ
    apply HomologicalComplex.hom_ext
    intro n
    apply NatTrans.ext
    funext V
    let t := Functor.whiskerLeft (replacementEval X V.unop).op
      (Presheaf.restrictMap X AddCommGrpCat.{w} τ V.unop)
    let s := Functor.whiskerLeft (replacementEval X V.unop).op
      (Presheaf.restrictMap X AddCommGrpCat.{w} σ V.unop)
    exact congrArg (fun k ↦ NatTrans.app k (op (SimplexCategory.mk n)))
      (CategoryHomology.simplicialMap_comp
        (ℱ := replacementCoefficients X H V.unop)
        (ℱ' := replacementCoefficients X G V.unop)
        (ℱ'' := replacementCoefficients X F V.unop)
        (𝟭 (ReplacementFiber X V.unop)) (𝟭 (ReplacementFiber X V.unop)) s t)

/-- The fiber Bar chain-complex coefficient functor is additive. -/
@[stacks 08PI "additivity of fiber bar complex coefficient functor"]
instance complexFunctor.additive : (complexFunctor X).Additive where
  map_add := by
    intro F G τ σ
    apply HomologicalComplex.hom_ext
    intro n
    apply NatTrans.ext
    funext V
    let t := Functor.whiskerLeft (replacementEval X V.unop).op
      (Presheaf.restrictMap X AddCommGrpCat.{w} τ V.unop)
    let s := Functor.whiskerLeft (replacementEval X V.unop).op
      (Presheaf.restrictMap X AddCommGrpCat.{w} σ V.unop)
    exact congrArg (fun k ↦ NatTrans.app k (op (SimplexCategory.mk n)))
      (CategoryHomology.simplicialMap_add
        (ℱ := replacementCoefficients X F V.unop)
        (ℱ' := replacementCoefficients X G V.unop) t s)

/-- Evaluation of the fiber Bar chain-complex functor on a coefficient presheaf. -/
@[simp, stacks 08PI "fiber bar chain-complex functor object formula"]
theorem complexFunctor_obj
    (F : CategoryTheory.Functor X.totalᵒᵖ AddCommGrpCat.{w}) :
    (complexFunctor X).obj F = complexPresheaf X F := rfl

/-- Evaluation of the fiber Bar chain-complex functor on a coefficient morphism. -/
@[simp, stacks 08PI "fiber bar chain-complex functor map formula"]
theorem complexFunctor_map
    {F G : CategoryTheory.Functor X.totalᵒᵖ AddCommGrpCat.{w}}
    (t : NatTrans F G) :
    (complexFunctor X).map t = complexMap X t := rfl

/-- Evaluating the complex gives the Bar complex of the explicit split replacement. -/
@[simp, stacks 08PI "fiber bar complex evaluation"]
theorem complexDegree_obj
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) (V : Cᵒᵖ) :
    (complexDegree X F n).obj V =
      (CategoryHomology.complex
        (replacementCoefficients X F V.unop)).X n := rfl

end CategoryTheory.FiberedCategoryOver.FiberHomology.Bar
