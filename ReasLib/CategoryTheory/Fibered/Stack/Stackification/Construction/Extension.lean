module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.Canonical
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.IndexedFunctor.Basic
public import ReasLib.CategoryTheory.Sites.Descent.IndexedFunctor.DescentData.Basic
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Extending through concrete cover descent objects

The provider supplies actual glue objects and their chart maps. Only the fixed
restriction map on morphisms is inverted; no inverse of a descent equivalence
is applied to objects. The original universal stackification API is unchanged.
-/

@[expose] public section

open CategoryTheory Opposite GrothendieckTopology
open scoped CategoryTheory.Bicategory

noncomputable section

universe u v uF vF uY vY

namespace CategoryTheory.Functor.StackificationConstruction.DescentCompletion

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF}}
variable {Y : Type uY} [Category.{vY} Y] {q : Y ⥤ C} (ξ : q.Cleavage)
variable (H : Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor
  (𝟭 C) F ξ.toPseudofunctor)

/-- Explicit effectivity data for the image of each stored cover datum.
The chart maps must identify precisely the supplied transition maps.
This interface asks for neither a global functor nor an inverse equivalence. -/
structure GlueProvider where
  obj {U : C} (a : Object J F U) : q.Fiber U
  chart {U : C} (a : Object J F U) (I : a.cover.Arrow) :
    ξ.reindexObj I.f (obj a) ≅ (H.app I.Y).obj (a.datum.obj I)
  comm {U : C} (a : Object J F U) {T : C} (r : T ⟶ U)
      {I L : a.cover.Arrow} (k : T ⟶ I.Y) (l : T ⟶ L.Y)
      (hk : k ≫ I.f = r) (hl : l ≫ L.f = r) :
    (ξ.reindex k).map (chart a I).hom ≫
        ((H.mapDescentData (fun I : a.cover.Arrow ↦ I.f)).obj a.datum).hom r k l hk hl =
      ((ξ.toPseudofunctor.toDescentData (fun I : a.cover.Arrow ↦ I.f)).obj (obj a)).hom
        r k l hk hl ≫ (ξ.reindex l).map (chart a L).hom

/-- The canonical restriction map on morphisms, with a common value universe. -/
def homRestriction {U : C} (R : J.Cover U) (x y : q.Fiber U) :
    ULift.{max u v vY} (x ⟶ y) ⟶
      ((ξ.toPseudofunctor.toDescentData (fun I : R.Arrow ↦ I.f)).obj x ⟶
        (ξ.toPseudofunctor.toDescentData (fun I : R.Arrow ↦ I.f)).obj y) :=
  TypeCat.ofHom (fun f ↦
    (ξ.toPseudofunctor.toDescentData (fun I : R.Arrow ↦ I.f)).map f.down)

/-- Morphism descent in a prestack makes the specified restriction map invertible.
Its inverse is unique; this theorem never selects a glue object. -/
theorem homRestriction_isIso (hξ : ξ.toPseudofunctor.IsPrestack J)
    {U : C} (R : J.Cover U) (x y : q.Fiber U) :
    IsIso (homRestriction J ξ R x y) := by
  letI := hξ
  let e := ξ.toPseudofunctor.fullyFaithfulToDescentData
    (fun I : R.Arrow ↦ I.f) (coverArrows_mem J R)
  apply (isIso_iff_bijective _).2
  constructor
  · intro f g h
    exact ULift.ext _ _ (e.map_injective h)
  · intro f
    exact ⟨ULift.up (e.preimage f), e.map_preimage f⟩

/-- The unique descended arrow of the fixed restriction map (D1). -/
def descendHom (hξ : ξ.toPseudofunctor.IsPrestack J)
    {U : C} (R : J.Cover U) {x y : q.Fiber U}
    (f : (ξ.toPseudofunctor.toDescentData (fun I : R.Arrow ↦ I.f)).obj x ⟶
      (ξ.toPseudofunctor.toDescentData (fun I : R.Arrow ↦ I.f)).obj y) : x ⟶ y :=
  letI := homRestriction_isIso J ξ hξ R x y
  ((CategoryTheory.inv (homRestriction J ξ R x y)) f).down

namespace GlueProvider

variable {J ξ H}
variable (P : GlueProvider J ξ H)

/-- The local formula for a represented total arrow, including the actual
composition comparison of the specified target cleavage. -/
def rawComponent {U V : C} {a : Object J F U} {b : Object J F V}
    (f : U ⟶ V) (φ : RawHom J F a (pullbackObject J F f b)) (I : φ.cover.Arrow) :
    ξ.reindexObj I.f (P.obj a) ⟶ ξ.reindexObj I.f (ξ.reindexObj f (P.obj b)) :=
  let Ia : a.cover.Arrow := ⟨I.Y, I.f, φ.left _ I.hf⟩
  let Ib : b.cover.Arrow := ⟨I.Y, I.f ≫ f, φ.right _ I.hf⟩
  (P.chart a Ia).hom ≫ (H.app I.Y).map (φ.arrow.hom I) ≫
    (P.chart b Ib).inv ≫ (Functor.Cleavage.Reindex.compIsoApp ξ f I.f (P.obj b)).hom

/-- The local formula commutes on every common cone. -/
theorem rawComponent_comm {U V : C} {a : Object J F U} {b : Object J F V}
    (f : U ⟶ V) (φ : RawHom J F a (pullbackObject J F f b))
    {T : C} (r : T ⟶ U) {I L : φ.cover.Arrow}
    (k : T ⟶ I.Y) (l : T ⟶ L.Y) (hk : k ≫ I.f = r) (hl : l ≫ L.f = r) :
    (ξ.reindex k).map (P.rawComponent f φ I) ≫
        ((ξ.toPseudofunctor.toDescentData (fun I : φ.cover.Arrow ↦ I.f)).obj
          (ξ.reindexObj f (P.obj b))).hom r k l hk hl =
      ((ξ.toPseudofunctor.toDescentData (fun I : φ.cover.Arrow ↦ I.f)).obj
        (P.obj a)).hom r k l hk hl ≫ (ξ.reindex l).map (P.rawComponent f φ L) := by
  sorry

/-- Descent data for the supplied representative's local maps. -/
def rawDescentHom {U V : C} {a : Object J F U} {b : Object J F V}
    (f : U ⟶ V) (φ : RawHom J F a (pullbackObject J F f b)) :
    (ξ.toPseudofunctor.toDescentData (fun I : φ.cover.Arrow ↦ I.f)).obj (P.obj a) ⟶
      (ξ.toPseudofunctor.toDescentData (fun I : φ.cover.Arrow ↦ I.f)).obj
        (ξ.reindexObj f (P.obj b)) where
  hom := P.rawComponent f φ
  comm := fun {_} r {_ _} k l hk hl ↦ P.rawComponent_comm f φ r k l hk hl

variable (hξ : ξ.toPseudofunctor.IsPrestack J)

/-- A represented arrow is sent to its unique descended fibre arrow. -/
def rawMap {U V : C} {a : Object J F U} {b : Object J F V}
    (f : U ⟶ V) (φ : RawHom J F a (pullbackObject J F f b)) :
    P.obj a ⟶ ξ.reindexObj f (P.obj b) :=
  descendHom J ξ hξ φ.cover (P.rawDescentHom f φ)

/-- Restricting the descended arrow recovers exactly the local chart formula. -/
theorem rawMap_restrict {U V : C} {a : Object J F U} {b : Object J F V}
    (f : U ⟶ V) (φ : RawHom J F a (pullbackObject J F f b)) (I : φ.cover.Arrow) :
    (ξ.reindex I.f).map (P.rawMap hξ f φ) = P.rawComponent f φ I := by
  letI := homRestriction_isIso J ξ hξ φ.cover (P.obj a) (ξ.reindexObj f (P.obj b))
  have h := ConcreteCategory.congr_hom
    (IsIso.inv_hom_id (homRestriction J ξ φ.cover (P.obj a) (ξ.reindexObj f (P.obj b))))
      (P.rawDescentHom f φ)
  exact congrArg (fun d ↦ d.hom I) h

/-- Refinement of a representative does not change the descended arrow. -/
theorem rawMap_respects {U V : C} {a : Object J F U} {b : Object J F V}
    (f : U ⟶ V) (φ ψ : RawHom J F a (pullbackObject J F f b))
    (h : RawHom.Equivalent J F φ ψ) : P.rawMap hξ f φ = P.rawMap hξ f ψ := by
  sorry

/-- Map a completion arrow by quotient elimination, rather than choosing a representative. -/
def mapFiber {U V : C} {a : Object J F U} {b : Object J F V}
    (f : U ⟶ V) (φ : a ⟶ pullbackObject J F f b) :
    P.obj a ⟶ ξ.reindexObj f (P.obj b) :=
  _root_.Quotient.lift (P.rawMap hξ f) (P.rawMap_respects hξ f) φ

@[simp]
theorem mapFiber_mk {U V : C} {a : Object J F U} {b : Object J F V}
    (f : U ⟶ V) (φ : RawHom J F a (pullbackObject J F f b)) :
    P.mapFiber hξ f (_root_.Quotient.mk'' φ) = P.rawMap hξ f φ := rfl

/-- Underlying map of total categories. -/
def map {a b : Pseudofunctor.CoGrothendieck (presheaf J F).toPseudofunctor'}
    (φ : a ⟶ b) : (P.obj a.fiber).1 ⟶ (P.obj b.fiber).1 :=
  (P.mapFiber hξ φ.base φ.fiber).1 ≫ ξ.cartesianHom φ.base (P.obj b.fiber)

/-- The descended maps preserve identities. -/
theorem map_id (a : Pseudofunctor.CoGrothendieck (presheaf J F).toPseudofunctor') :
    P.map hξ (𝟙 a) = 𝟙 (P.obj a.fiber).1 := by sorry

/-- The descended maps preserve composition. -/
theorem map_comp {a b c : Pseudofunctor.CoGrothendieck (presheaf J F).toPseudofunctor'}
    (f : a ⟶ b) (g : b ⟶ c) : P.map hξ (f ≫ g) = P.map hξ f ≫ P.map hξ g := by sorry

/-- The actual global functor supplied by the explicit glue provider. -/
def functor : Pseudofunctor.CoGrothendieck (presheaf J F).toPseudofunctor' ⥤ Y where
  obj a := (P.obj a.fiber).1
  map := P.map hξ
  map_id := P.map_id hξ
  map_comp := P.map_comp hξ

/-- Projection compatibility of the global functor. -/
theorem functor_over : P.functor hξ ⋙ q =
    Pseudofunctor.CoGrothendieck.forget (presheaf J F).toPseudofunctor' := by
  refine Functor.ext (h_obj := fun a ↦ (P.obj a.fiber).2) ?_
  intro a b f
  dsimp [functor, map]
  rw [q.map_comp]
  haveI := (P.mapFiber hξ f.base f.fiber).2
  haveI := Functor.Cleavage.cartesianHom.isHomLift ξ f.base (P.obj b.fiber)
  rw [IsHomLift.fac' q (𝟙 a.base) (P.mapFiber hξ f.base f.fiber).1]
  simp
  rfl

/-- The extension over the original base. -/
def basedFunctor : BasedCategory.ofFunctor
    (Pseudofunctor.CoGrothendieck.forget (presheaf J F).toPseudofunctor') ⥤ᵇ
      BasedCategory.ofFunctor q :=
  BasedFunctor.ofFunctor (P.functor hξ) (P.functor_over hξ)

/-- With groupoid target fibres the explicit extension is cartesian. -/
def cartesianFunctor [Functor.IsFibered.InGroupoids q] :
    CartesianBasedFunctor
      (Pseudofunctor.CoGrothendieck.forget (presheaf J F).toPseudofunctor') q :=
  CartesianBasedFunctor.ofTargetInGroupoids (P.basedFunctor hξ)

@[simp]
theorem functor_obj (a : Pseudofunctor.CoGrothendieck (presheaf J F).toPseudofunctor') :
    (P.functor hξ).obj a = (P.obj a.fiber).1 := rfl

@[simp]
theorem functor_map {a b : Pseudofunctor.CoGrothendieck (presheaf J F).toPseudofunctor'}
    (φ : a ⟶ b) : (P.functor hξ).map φ =
      (P.mapFiber hξ φ.base φ.fiber).1 ≫ ξ.cartesianHom φ.base (P.obj b.fiber) := rfl

/-- On a maximal-cover object the comparison is the identity-chart map,
with the explicit source and target unit comparisons. -/
def unitComparison {U : C} (x : F.obj (.mk (op U))) :
    P.obj (ofObject J F x) ≅ (H.app U).obj x :=
  Functor.Cleavage.Reindex.idIsoApp ξ U (P.obj (ofObject J F x)) ≪≫
    P.chart (ofObject J F x) ⟨U, 𝟙 U, trivial⟩ ≪≫
    (H.naturality (𝟙 U)).app x ≪≫
    (Functor.Cleavage.Reindex.idIsoApp ξ U ((H.app U).obj x)).symm


end GlueProvider

end CategoryTheory.Functor.StackificationConstruction.DescentCompletion

namespace CategoryTheory.Functor.StackificationConstruction

variable {C : Type u} [Category.{v} C] {X : Type uF} [Category.{vF} X]
variable (J : GrothendieckTopology C) (p : X ⥤ C) (χ : p.Cleavage)

/-- The fixed original-to-localized Hom map, with the same objects at both ends. -/
def localizedHomEncoding (a b : X) :
    ULift.{max u v vF} (a ⟶ b) ⟶
      ((Localized.fromOriginal J p χ).obj a ⟶ (Localized.fromOriginal J p χ).obj b) :=
  TypeCat.ofHom (fun f ↦ (Localized.fromOriginal J p χ).map f.down)

/-- A prestack already has descent for arrows, so the canonical Hom map is invertible.
Only this fixed morphism is inverted below; the object map is the identity. -/
theorem localizedHomEncoding_isIso (hχ : χ.toPseudofunctor.IsPrestack J) (a b : X) :
    IsIso (localizedHomEncoding J p χ a b) := by sorry

/-- Recover the unique original arrow represented by a localized arrow (D1). -/
def recoverLocalizedMap (hχ : χ.toPseudofunctor.IsPrestack J)
    {a b : Localized J p χ} (f : a ⟶ b) : a.obj.obj ⟶ b.obj.obj :=
  letI := localizedHomEncoding_isIso J p χ hχ a.obj.obj b.obj.obj
  ((CategoryTheory.inv (localizedHomEncoding J p χ a.obj.obj b.obj.obj)) f).down

/-- Encoding the recovered arrow gives back the input local arrow. -/
@[simp]
theorem recoverLocalizedMap_encode (hχ : χ.toPseudofunctor.IsPrestack J)
    {a b : Localized J p χ} (f : a ⟶ b) :
    (Localized.fromOriginal J p χ).map (recoverLocalizedMap J p χ hχ f) = f := by
  letI := localizedHomEncoding_isIso J p χ hχ a.obj.obj b.obj.obj
  exact ConcreteCategory.congr_hom
    (IsIso.inv_hom_id (localizedHomEncoding J p χ a.obj.obj b.obj.obj)) f

set_option backward.isDefEq.respectTransparency false in
/-- Recovery cancels the fixed encoding on original arrows. -/
@[simp]
theorem recoverLocalizedMap_fromOriginal (hχ : χ.toPseudofunctor.IsPrestack J)
    {a b : X} (f : a ⟶ b) :
    recoverLocalizedMap J p χ hχ ((Localized.fromOriginal J p χ).map f) = f := by
  letI := localizedHomEncoding_isIso J p χ hχ a b
  let e := localizedHomEncoding J p χ a b
  have h : (CategoryTheory.inv e) (e (ULift.up f)) = ULift.up f := by
    simpa only [CategoryTheory.comp_apply, CategoryTheory.id_apply] using
      congrArg (fun k : ULift.{max u v vF} (a ⟶ b) ⟶ ULift.{max u v vF} (a ⟶ b) ↦
        k (ULift.up f)) (IsIso.hom_inv_id e)
  exact congrArg (fun z : ULift.{max u v vF} (a ⟶ b) ↦ z.down) h

set_option backward.isDefEq.respectTransparency false in
/-- Recovery preserves identities. -/
theorem recoverLocalizedMap_id (hχ : χ.toPseudofunctor.IsPrestack J)
    (a : Localized J p χ) : recoverLocalizedMap J p χ hχ (𝟙 a) = 𝟙 a.obj.obj := by
  rcases a with ⟨⟨a⟩⟩
  convert recoverLocalizedMap_fromOriginal J p χ hχ (𝟙 a) using 1 <;>
    simp only [Functor.map_id] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Recovery preserves composition. -/
theorem recoverLocalizedMap_comp (hχ : χ.toPseudofunctor.IsPrestack J)
    {a b c : Localized J p χ} (f : a ⟶ b) (g : b ⟶ c) :
    recoverLocalizedMap J p χ hχ (f ≫ g) =
      recoverLocalizedMap J p χ hχ f ≫ recoverLocalizedMap J p χ hχ g := by
  have h := recoverLocalizedMap_fromOriginal J p χ hχ
    (recoverLocalizedMap J p χ hχ f ≫ recoverLocalizedMap J p χ hχ g)
  simpa only [Functor.map_comp, recoverLocalizedMap_encode] using h

/-- The arrow completion of a prestack recovers original objects literally. -/
def recoverLocalizedFunctor (hχ : χ.toPseudofunctor.IsPrestack J) : Localized J p χ ⥤ X where
  obj a := a.obj.obj
  map := recoverLocalizedMap J p χ hχ
  map_id := recoverLocalizedMap_id J p χ hχ
  map_comp := recoverLocalizedMap_comp J p χ hχ

set_option backward.isDefEq.respectTransparency false in
/-- Recovery retains the original projection. -/
theorem recoverLocalizedFunctor_over (hχ : χ.toPseudofunctor.IsPrestack J) :
    recoverLocalizedFunctor J p χ hχ ⋙ p = Localized.projection J p χ := by
  refine Functor.ext (h_obj := fun a ↦ rfl) ?_
  intro a b f
  have h := congrArg (fun k ↦ (Localized.projection J p χ).map k)
    (recoverLocalizedMap_encode J p χ hχ f)
  have hw : Localized.fromOriginal J p χ ⋙ Localized.projection J p χ = p :=
    (Localized.comparison J p χ).toBasedFunctor.w
  rw [← Functor.comp_map, Functor.congr_hom hw] at h
  change p.map (recoverLocalizedMap J p χ hχ f) =
    𝟙 _ ≫ (Localized.projection J p χ).map f ≫ 𝟙 _
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

/-- Cartesian recovery with original object data and uniquely recovered arrows. -/
def recoverLocalizedCartesian [Functor.IsFibered.InGroupoids p]
    (hχ : χ.toPseudofunctor.IsPrestack J) : CartesianBasedFunctor (Localized.projection J p χ) p :=
  CartesianBasedFunctor.ofTargetInGroupoids
    (BasedFunctor.ofFunctor (recoverLocalizedFunctor J p χ hχ)
      (recoverLocalizedFunctor_over J p χ hχ))

end CategoryTheory.Functor.StackificationConstruction
