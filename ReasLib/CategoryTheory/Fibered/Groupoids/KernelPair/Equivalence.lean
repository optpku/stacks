module

public import ReasLib.CategoryTheory.Fibered.Groupoids.KernelPair.Points
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Iso
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Equivalence
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.Groupoids.Base

/-!
# Representation of a presheaf kernel pair

Both functors between the literal point presheaf and the explicit pseudo-pullback
are defined on objects and morphisms. The comparison cells use the displayed
base identifications and the two actual presheaf-component maps.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Bicategory

noncomputable section

universe u v

namespace CategoryTheory.FiberedCategoryOver.Groupoids

/-- A displayed groupoid-fibred morphism preserves the actual projected base arrow. -/
theorem pairOverBase_map_lift {C : Type u} [Category.{v} C]
    {A X : FiberedCategoryOver.Groupoids.{u, v, max u v, v} C}
    (f : A ⟶ X) {a b : A.total} (φ : a ⟶ b) :
    X.p.IsHomLift (A.p.map φ) ((toFunctor f).map φ) := by
  letI : A.toBasedCategory.p.IsHomLift (A.p.map φ) φ :=
    Functor.IsHomLift.map (p := A.p) φ
  exact BasedFunctor.preserves_isHomLift (toBasedFunctor f) (A.p.map φ) φ

/-- The equality comparison of two displayed images is vertical over their common base. -/
theorem pairOverBase_comparison_lift {C : Type u} [Category.{v} C]
    {A X : FiberedCategoryOver.Groupoids.{u, v, max u v, v} C}
    (f g : A ⟶ X) (a : A.total) :
    (base.{u, v, max u v} C).p.IsHomLift (𝟙 (A.p.obj a))
      ((baseSection.{u, v, max u v} C).mapIso
        (eqToIso ((f.hom.w_obj a).trans (g.hom.w_obj a).symm))).hom := by
  apply IsHomLift.of_fac' (base.{u, v, max u v} C).p _ _ (f.hom.w_obj a) (g.hom.w_obj a)
  change eqToHom ((f.hom.w_obj a).trans (g.hom.w_obj a).symm) =
    eqToHom (f.hom.w_obj a) ≫ 𝟙 (A.p.obj a) ≫ eqToHom (g.hom.w_obj a).symm
  simp

/-- Pair two displayed morphisms into the actual relative product over the
universe-closed identity fibration. -/
def pairOverBase {C : Type u} [Category.{v} C]
    {A X : FiberedCategoryOver.Groupoids.{u, v, max u v, v} C}
    (f g : A ⟶ X) : A ⟶ TwoFibreProduct.apex X.baseProjection X.baseProjection :=
  ofBasedFunctor
    { toFunctor :=
        { obj := fun a ↦
            BasedCategory.PseudoPullback.mk X.baseProjection.hom X.baseProjection.hom
              (A.p.obj a)
              { fst := ⟨(toFunctor f).obj a, f.hom.w_obj a⟩
                snd := ⟨(toFunctor g).obj a, g.hom.w_obj a⟩
                iso := Functor.Fiber.isoMk
                  ((baseSection.{u, v, max u v} C).mapIso
                    (eqToIso ((f.hom.w_obj a).trans (g.hom.w_obj a).symm)))
                  (hhom := pairOverBase_comparison_lift f g a) }
          map := fun {a b} φ ↦
            BasedCategory.PseudoPullback.Hom.mk (A.p.map φ)
              ((toFunctor f).map φ) (pairOverBase_map_lift f φ)
              ((toFunctor g).map φ) (pairOverBase_map_lift g φ) (by
                refine ⟨?_⟩
                change (baseSection.{u, v, max u v} C).map (X.p.map ((toFunctor f).map φ)) ≫
                    (baseSection.{u, v, max u v} C).map
                      (eqToHom ((f.hom.w_obj b).trans (g.hom.w_obj b).symm)) =
                  (baseSection.{u, v, max u v} C).map
                      (eqToHom ((f.hom.w_obj a).trans (g.hom.w_obj a).symm)) ≫
                    (baseSection.{u, v, max u v} C).map (X.p.map ((toFunctor g).map φ))
                rw [← Functor.map_comp, ← Functor.map_comp]
                congr 1
                letI := pairOverBase_map_lift f φ
                letI := pairOverBase_map_lift g φ
                rw [IsHomLift.fac' X.p (A.p.map φ) ((toFunctor f).map φ),
                  IsHomLift.fac' X.p (A.p.map φ) ((toFunctor g).map φ)]
                simp)
          map_id := by
            intro a
            apply BasedCategory.PseudoPullback.hom_ext
            · exact (toFunctor f).map_id a
            · exact (toFunctor g).map_id a
          map_comp := by
            intro a b c φ ψ
            apply BasedCategory.PseudoPullback.hom_ext
            · exact (toFunctor f).map_comp φ ψ
            · exact (toFunctor g).map_comp φ ψ }
      w := rfl }

end CategoryTheory.FiberedCategoryOver.Groupoids

namespace CategoryTheory.FiberedCategoryOver.Groupoids.PresheafKernelPair

variable {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ Type v)
variable {X : FiberedCategoryOver.Groupoids.{u, v, max u v, v} C}
variable (f : ofPresheaf P ⟶ X)

/-- A literal opposite element-category arrow lifts its displayed base arrow. -/
theorem elements_homMk_isHomLift (a b : P.Elements) (k : a.1 ⟶ b.1)
    (h : P.map k a.2 = b.2) :
    (ofPresheaf P).p.IsHomLift k.unop (CategoryOfElements.homMk a b k h).op :=
  Functor.IsHomLift.map (p := (ofPresheaf P).p) (CategoryOfElements.homMk a b k h).op

/-- Arrows of the presheaf total category are determined by the base arrow they lift. -/
theorem hom_eq_of_lift {U V : C} {a b : (ofPresheaf P).total}
    (k : U ⟶ V) (φ ψ : a ⟶ b)
    (hφ : (ofPresheaf P).p.IsHomLift k φ)
    (hψ : (ofPresheaf P).p.IsHomLift k ψ) : φ = ψ := by
  letI := hφ
  letI := hψ
  apply ((CategoryOfElements.π P).leftOp).map_injective
  exact (IsHomLift.fac' (ofPresheaf P).p k φ).trans
    (IsHomLift.fac' (ofPresheaf P).p k ψ).symm

/-- Vertical comparison components into a presheaf category are automatically natural. -/
theorem iso_components_naturality
    {D : BasedCategory.{v, max u v} C}
    (F G : D ⥤ᵇ (ofPresheaf P).toBasedCategory)
    (e : ∀ a, F.obj a ≅ G.obj a)
    (he : ∀ a, (ofPresheaf P).p.IsHomLift (𝟙 (D.p.obj a)) (e a).hom)
    {a b : D.obj} (φ : a ⟶ b) :
    F.map φ ≫ (e b).hom = (e a).hom ≫ G.map φ := by
  letI := he a
  letI := he b
  letI : D.p.IsHomLift (D.p.map φ) φ := Functor.IsHomLift.map (p := D.p) φ
  letI := BasedFunctor.preserves_isHomLift F (D.p.map φ) φ
  letI := BasedFunctor.preserves_isHomLift G (D.p.map φ) φ
  exact hom_eq_of_lift P (D.p.map φ) _ _ inferInstance inferInstance

/-- Read the element stored by a fibre object, transporting only its supplied base equality. -/
def value (T : C) (a : (ofPresheaf P).p.Fiber T) : P.obj (op T) :=
  FiberedCategoryOver.Sets.ofPresheaf.fiberToValue P T a

/-- Normalize a presheaf fibre object using explicit opposite category-of-elements arrows.
Both base maps are the isomorphism supplied by the fibre object's base equality. -/
def pointValueIso (T : C) (a : (ofPresheaf P).p.Fiber T) :
    point P T (value P T a) ≅ a where
  hom := Functor.Fiber.Hom.mk
    (CategoryOfElements.homMk a.1.unop
      (⟨op T, value P T a⟩ : P.Elements)
      (eqToHom (congrArg op a.2)) rfl).op (by
      rcases a with ⟨⟨⟨⟨U⟩, x⟩⟩, h⟩
      change U = T at h
      subst T
      apply elements_homMk_isHomLift)
  inv := Functor.Fiber.Hom.mk
    (CategoryOfElements.homMk
      (⟨op T, value P T a⟩ : P.Elements) a.1.unop
      (eqToHom (congrArg op a.2.symm)) (by
        rcases a with ⟨⟨⟨⟨U⟩, x⟩⟩, h⟩
        change U = T at h
        subst T
        change P.map (𝟙 _) (P.map (𝟙 _) x) = x
        simp)).op (by
      rcases a with ⟨⟨⟨⟨U⟩, x⟩⟩, h⟩
      change U = T at h
      subst T
      apply elements_homMk_isHomLift)
  hom_inv_id := by
    apply Functor.Fiber.hom_ext
    apply ((CategoryOfElements.π P).leftOp).map_injective
    rcases a with ⟨⟨⟨⟨U⟩, x⟩⟩, h⟩
    change U = T at h
    subst T
    change (𝟙 U) ≫ (𝟙 U) = 𝟙 U
    simp
  inv_hom_id := by
    apply Functor.Fiber.hom_ext
    apply ((CategoryOfElements.π P).leftOp).map_injective
    rcases a with ⟨⟨⟨⟨U⟩, x⟩⟩, h⟩
    change U = T at h
    subst T
    change (𝟙 U) ≫ (𝟙 U) = 𝟙 U
    simp

/-- Transport equality of represented values back through the supplied equivalence.
The only choices are the inverse and unit already stored in `e`; the middle
comparison uses the two explicit presheaf normalizations and equality transport. -/
def isoOfPresentedValueEq (e : X ≌ ofPresheaf P) (T : C)
    (x y : X.p.Fiber T)
    (h : value P T ((fiberFunctor e.hom T).obj x) =
      value P T ((fiberFunctor e.hom T).obj y)) : x ≅ y :=
  let unit := BasedNatIso.fiber (toBasedFunctorIso e.unit) T
  unit.app x ≪≫ (fiberFunctor e.inv T).mapIso
    ((pointValueIso P T ((fiberFunctor e.hom T).obj x)).symm ≪≫
      eqToIso (congrArg (point P T) h) ≪≫
      pointValueIso P T ((fiberFunctor e.hom T).obj y)) ≪≫
    (unit.app y).symm

/-- The forward map is the unit, the inverse functor applied to the normalized
value equality, and the inverse unit at the target. -/
theorem isoOfPresentedValueEq_hom (e : X ≌ ofPresheaf P) (T : C)
    (x y : X.p.Fiber T)
    (h : value P T ((fiberFunctor e.hom T).obj x) =
      value P T ((fiberFunctor e.hom T).obj y)) :
    (isoOfPresentedValueEq P e T x y h).hom =
      (BasedNatIso.fiber (toBasedFunctorIso e.unit) T).hom.app x ≫
        (fiberFunctor e.inv T).map
          ((pointValueIso P T ((fiberFunctor e.hom T).obj x)).inv ≫
            eqToHom (congrArg (point P T) h) ≫
            (pointValueIso P T ((fiberFunctor e.hom T).obj y)).hom) ≫
        (BasedNatIso.fiber (toBasedFunctorIso e.unit) T).inv.app y := rfl

/-- The inverse map uses the same supplied data in reverse order. -/
theorem isoOfPresentedValueEq_inv (e : X ≌ ofPresheaf P) (T : C)
    (x y : X.p.Fiber T)
    (h : value P T ((fiberFunctor e.hom T).obj x) =
      value P T ((fiberFunctor e.hom T).obj y)) :
    (isoOfPresentedValueEq P e T x y h).inv =
      (BasedNatIso.fiber (toBasedFunctorIso e.unit) T).hom.app y ≫
        (fiberFunctor e.inv T).map
          ((pointValueIso P T ((fiberFunctor e.hom T).obj y)).inv ≫
            eqToHom (congrArg (point P T) h).symm ≫
            (pointValueIso P T ((fiberFunctor e.hom T).obj x)).hom) ≫
        (BasedNatIso.fiber (toBasedFunctorIso e.unit) T).inv.app x := by
  simp only [isoOfPresentedValueEq, Iso.trans_inv, Iso.symm_inv, Iso.app_hom,
    Iso.app_inv, Functor.mapIso_inv, eqToIso.inv, Category.assoc]
  rfl

/-- Reflexive value equality gives the identity, for the specified presentation. -/
@[simp]
theorem isoOfPresentedValueEq_refl (e : X ≌ ofPresheaf P) (T : C)
    (x : X.p.Fiber T) :
    isoOfPresentedValueEq P e T x x rfl = Iso.refl x := by
  let a := (fiberFunctor e.hom T).obj x
  let F := fiberFunctor e.inv T
  let unit : x ≅ F.obj a := (BasedNatIso.fiber (toBasedFunctorIso e.unit) T).app x
  change unit ≪≫ F.mapIso
    ((pointValueIso P T a).symm ≪≫ eqToIso _ ≪≫ pointValueIso P T a) ≪≫
      unit.symm = Iso.refl x
  simp

/-- Transport respects composition of value equalities, with the intermediate
normalization and unit cancelling. -/
theorem isoOfPresentedValueEq_trans (e : X ≌ ofPresheaf P) (T : C)
    (x y z : X.p.Fiber T)
    (h : value P T ((fiberFunctor e.hom T).obj x) =
      value P T ((fiberFunctor e.hom T).obj y))
    (k : value P T ((fiberFunctor e.hom T).obj y) =
      value P T ((fiberFunctor e.hom T).obj z)) :
    isoOfPresentedValueEq P e T x y h ≪≫ isoOfPresentedValueEq P e T y z k =
      isoOfPresentedValueEq P e T x z (h.trans k) := by
  let a := (fiberFunctor e.hom T).obj x
  let b := (fiberFunctor e.hom T).obj y
  let c := (fiberFunctor e.hom T).obj z
  let F := fiberFunctor e.inv T
  let ux : x ≅ F.obj a := (BasedNatIso.fiber (toBasedFunctorIso e.unit) T).app x
  let uy : y ≅ F.obj b := (BasedNatIso.fiber (toBasedFunctorIso e.unit) T).app y
  let uz : z ≅ F.obj c := (BasedNatIso.fiber (toBasedFunctorIso e.unit) T).app z
  change (ux ≪≫ F.mapIso
      ((pointValueIso P T a).symm ≪≫ eqToIso _ ≪≫ pointValueIso P T b) ≪≫ uy.symm) ≪≫
    (uy ≪≫ F.mapIso
      ((pointValueIso P T b).symm ≪≫ eqToIso _ ≪≫ pointValueIso P T c) ≪≫ uz.symm) =
    ux ≪≫ F.mapIso
      ((pointValueIso P T a).symm ≪≫ eqToIso _ ≪≫ pointValueIso P T c) ≪≫ uz.symm
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_assoc,
    Iso.symm_self_id_assoc, Iso.self_symm_id_assoc]
  rw [← Iso.trans_assoc (F.mapIso (eqToIso (congrArg (point P T) h)))
    (F.mapIso (eqToIso (congrArg (point P T) k))),
    ← Functor.mapIso_trans, eqToIso_trans]

/-- Read the two actual fibre objects and conjugate their supplied comparison by normalization. -/
def pointOfPullback (a : (BasedCategory.PseudoPullback f.hom f.hom).obj) :
    Point P f (BasedCategory.PseudoPullback.baseObj a) where
  fst := value P _ (BasedCategory.PseudoPullback.fiberObj a).fst
  snd := value P _ (BasedCategory.PseudoPullback.fiberObj a).snd
  iso :=
    (fiberFunctor f _).mapIso
        (pointValueIso P _ (BasedCategory.PseudoPullback.fiberObj a).fst) ≪≫
      (BasedCategory.PseudoPullback.fiberObj a).iso ≪≫
        ((fiberFunctor f _).mapIso
          (pointValueIso P _ (BasedCategory.PseudoPullback.fiberObj a).snd)).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Evaluating fibre objects commutes with every arrow over the displayed base map. -/
theorem value_naturality {T U : C} (a : (ofPresheaf P).p.Fiber T)
    (b : (ofPresheaf P).p.Fiber U) (k : T ⟶ U) (φ : a.1 ⟶ b.1)
    (hφ : (ofPresheaf P).p.IsHomLift k φ) :
    P.map k.op (value P U b) = value P T a := by
  rcases a with ⟨⟨⟨⟨A⟩, x⟩⟩, ha⟩
  rcases b with ⟨⟨⟨⟨B⟩, y⟩⟩, hb⟩
  change A = T at ha
  change B = U at hb
  subst T
  subst U
  letI := hφ
  rw [IsHomLift.eq_of_isHomLift (ofPresheaf P).p
    (a := op ⟨op A, x⟩) (b := op ⟨op B, y⟩) k φ]
  change P.map φ.unop.1 (P.map (𝟙 _) y) = P.map (𝟙 _) x
  simpa using φ.unop.2

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Normalization intertwines each displayed source arrow with the presheaf restriction arrow. -/
theorem image_normalization_square {T U : C} (a : (ofPresheaf P).p.Fiber T)
    (b : (ofPresheaf P).p.Fiber U) (k : T ⟶ U) (φ : a.1 ⟶ b.1)
    (hφ : (ofPresheaf P).p.IsHomLift k φ)
    (h : P.map k.op (value P U b) = value P T a) :
    (eqToHom (congrArg (image P f T) h)).1 ≫
        ((fiberFunctor f T).map (pointValueIso P T a).hom).1 ≫ (toFunctor f).map φ =
      imageArrow P f k (value P U b) ≫
        ((fiberFunctor f U).map (pointValueIso P U b).hom).1 := by
  letI := hφ
  letI := (pointValueIso P T a).hom.2
  letI := (pointValueIso P U b).hom.2
  letI := (eqToHom (congrArg (point P T) h)).2
  letI : (ofPresheaf P).p.IsHomLift k (pointArrow P k (value P U b)) :=
    Functor.IsHomLift.map (p := (ofPresheaf P).p) (pointArrow P k (value P U b))
  have hv : (eqToHom (congrArg (point P T) h)).1 ≫ (pointValueIso P T a).hom.1 ≫ φ =
      pointArrow P k (value P U b) ≫ (pointValueIso P U b).hom.1 :=
    hom_eq_of_lift P k _ _ inferInstance inferInstance
  have ht : (fiberFunctor f T).map (eqToHom (congrArg (point P T) h)) =
      eqToHom (congrArg (image P f T) h) := by
    rw [eqToHom_map]
  rw [← congrArg Subtype.val ht]
  change (toFunctor f).map (eqToHom (congrArg (point P T) h)).1 ≫
      (toFunctor f).map (pointValueIso P T a).hom.1 ≫ (toFunctor f).map φ =
    (toFunctor f).map (pointArrow P k (value P U b)) ≫
      (toFunctor f).map (pointValueIso P U b).hom.1
  simpa only [Functor.map_comp] using congrArg ((toFunctor f).map) hv

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- A pseudo-pullback arrow induces the presheaf equality over its displayed base map. -/
theorem pointOfPullback_naturality
    {a b : (BasedCategory.PseudoPullback f.hom f.hom).obj} (φ : a ⟶ b) :
    (presheaf P f).map (BasedCategory.PseudoPullback.baseMap φ).op
        (pointOfPullback P f b) = pointOfPullback P f a := by
  let k := BasedCategory.PseudoPullback.baseMap φ
  let af := (BasedCategory.PseudoPullback.fiberObj a).fst
  let ag := (BasedCategory.PseudoPullback.fiberObj a).snd
  let bf := (BasedCategory.PseudoPullback.fiberObj b).fst
  let bg := (BasedCategory.PseudoPullback.fiberObj b).snd
  have ha := value_naturality P af bf k (BasedCategory.PseudoPullback.fstMap φ)
    (BasedCategory.PseudoPullback.fstMap.isHomLift φ)
  have hb := value_naturality P ag bg k (BasedCategory.PseudoPullback.sndMap φ)
    (BasedCategory.PseudoPullback.sndMap.isHomLift φ)
  apply Point.ext P f _ _ ha hb
  let la := (fiberFunctor f _).mapIso (pointValueIso P _ af)
  let ra := (fiberFunctor f _).mapIso (pointValueIso P _ ag)
  let lb := (fiberFunctor f _).mapIso (pointValueIso P _ bf)
  let rb := (fiberFunctor f _).mapIso (pointValueIso P _ bg)
  let ia := (BasedCategory.PseudoPullback.fiberObj a).iso
  let ib := (BasedCategory.PseudoPullback.fiberObj b).iso
  let el := eqToIso (congrArg (image P f (BasedCategory.PseudoPullback.baseObj a)) ha)
  let er := eqToIso (congrArg (image P f (BasedCategory.PseudoPullback.baseObj a)) hb)
  let r := restrictionHom P f k (value P _ bf) (value P _ bg) (pointOfPullback P f b).iso.hom
  have hl := image_normalization_square P f af bf k (BasedCategory.PseudoPullback.fstMap φ)
    (BasedCategory.PseudoPullback.fstMap.isHomLift φ) ha
  have hr := image_normalization_square P f ag bg k (BasedCategory.PseudoPullback.sndMap φ)
    (BasedCategory.PseudoPullback.sndMap.isHomLift φ) hb
  change el.hom.1 ≫ la.hom.1 ≫ (toFunctor f).map (BasedCategory.PseudoPullback.fstMap φ) =
    imageArrow P f k (value P _ bf) ≫ lb.hom.1 at hl
  change er.hom.1 ≫ ra.hom.1 ≫ (toFunctor f).map (BasedCategory.PseudoPullback.sndMap φ) =
    imageArrow P f k (value P _ bg) ≫ rb.hom.1 at hr
  have hc := (BasedCategory.PseudoPullback.comm φ).w
  change (toFunctor f).map (BasedCategory.PseudoPullback.fstMap φ) ≫ ib.hom.1 =
    ia.hom.1 ≫ (toFunctor f).map (BasedCategory.PseudoPullback.sndMap φ) at hc
  have hra : ra.inv.1 ≫ ra.hom.1 = 𝟙 _ := congrArg Subtype.val ra.inv_hom_id
  have hrb : rb.inv.1 ≫ rb.hom.1 = 𝟙 _ := congrArg Subtype.val rb.inv_hom_id
  apply fiberHom_ext (φ := ra.hom.1 ≫ (toFunctor f).map (BasedCategory.PseudoPullback.sndMap φ))
  change (el.hom.1 ≫ (la.hom.1 ≫ ia.hom.1 ≫ ra.inv.1)) ≫
      (ra.hom.1 ≫ (toFunctor f).map (BasedCategory.PseudoPullback.sndMap φ)) =
    (r.1 ≫ er.hom.1) ≫
      (ra.hom.1 ≫ (toFunctor f).map (BasedCategory.PseudoPullback.sndMap φ))
  have hright : (r.1 ≫ er.hom.1) ≫
        (ra.hom.1 ≫ (toFunctor f).map (BasedCategory.PseudoPullback.sndMap φ)) =
      imageArrow P f k (value P _ bf) ≫ lb.hom.1 ≫ ib.hom.1 := by
    calc
      _ = r.1 ≫ (er.hom.1 ≫ ra.hom.1 ≫
          (toFunctor f).map (BasedCategory.PseudoPullback.sndMap φ)) := by simp only [Category.assoc]
      _ = r.1 ≫ (imageArrow P f k (value P _ bg) ≫ rb.hom.1) := by rw [hr]
      _ = (r.1 ≫ imageArrow P f k (value P _ bg)) ≫ rb.hom.1 := by simp only [Category.assoc]
      _ = (imageArrow P f k (value P _ bf) ≫ (pointOfPullback P f b).iso.hom.1) ≫ rb.hom.1 := by
        rw [restrictionHom_fac]
      _ = _ := by
        change (imageArrow P f k (value P _ bf) ≫
          (lb.hom.1 ≫ ib.hom.1 ≫ rb.inv.1)) ≫ rb.hom.1 = _
        simp only [Category.assoc, hrb]
        exact congrArg (fun z ↦ imageArrow P f k (value P _ bf) ≫ lb.hom.1 ≫ z)
          (Category.comp_id ib.hom.1)
  calc
    _ = el.hom.1 ≫ la.hom.1 ≫ ia.hom.1 ≫
        (toFunctor f).map (BasedCategory.PseudoPullback.sndMap φ) := by
      simp only [Category.assoc]
      rw [← Category.assoc ra.inv.1 ra.hom.1, hra, Category.id_comp]
    _ = (el.hom.1 ≫ la.hom.1 ≫ (toFunctor f).map
        (BasedCategory.PseudoPullback.fstMap φ)) ≫ ib.hom.1 := by
      rw [← hc]
      simp only [Category.assoc]
    _ = (imageArrow P f k (value P _ bf) ≫ lb.hom.1) ≫ ib.hom.1 := by rw [hl]
    _ = _ := by simpa only [Category.assoc] using hright.symm

/-- The forward comparison records the literal pair of points and its vertical isomorphism. -/
def forward :
    BasedCategory.PseudoPullback f.hom f.hom ⥤ᵇ
      (ofPresheaf (presheaf P f)).toBasedCategory where
  toFunctor :=
    { obj := fun a ↦ op ⟨op (BasedCategory.PseudoPullback.baseObj a), pointOfPullback P f a⟩
      map := fun {a b} φ ↦
        (CategoryOfElements.homMk
          (⟨op (BasedCategory.PseudoPullback.baseObj b), pointOfPullback P f b⟩ :
            (presheaf P f).Elements)
          (⟨op (BasedCategory.PseudoPullback.baseObj a), pointOfPullback P f a⟩ :
            (presheaf P f).Elements)
          (BasedCategory.PseudoPullback.baseMap φ).op
          (pointOfPullback_naturality P f φ)).op
      map_id := by
        intro a
        apply ((CategoryOfElements.π (presheaf P f)).leftOp).map_injective
        rfl
      map_comp := by
        intro a b c φ ψ
        apply ((CategoryOfElements.π (presheaf P f)).leftOp).map_injective
        rfl }
  w := rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The equality carried by an element-category arrow gives the comparison square. -/
theorem backward_map_comm
    {a b : (ofPresheaf (presheaf P f)).total} (φ : a ⟶ b) :
    CommSq
      ((toFunctor f).map (CategoryOfElements.homMk
        (⟨b.unop.1, b.unop.2.fst⟩ : P.Elements)
        (⟨a.unop.1, a.unop.2.fst⟩ : P.Elements) φ.unop.1
        (congrArg (fun q : Point P f a.unop.1.unop ↦ q.fst) φ.unop.2)).op)
      a.unop.2.iso.hom.1 b.unop.2.iso.hom.1
      ((toFunctor f).map (CategoryOfElements.homMk
        (⟨b.unop.1, b.unop.2.snd⟩ : P.Elements)
        (⟨a.unop.1, a.unop.2.snd⟩ : P.Elements) φ.unop.1
        (congrArg (fun q : Point P f a.unop.1.unop ↦ q.snd) φ.unop.2)).op) := by
  rcases a with ⟨⟨⟨T⟩, qa⟩⟩
  rcases b with ⟨⟨⟨U⟩, qb⟩⟩
  rcases φ with ⟨⟨k, h⟩⟩
  change op U ⟶ op T at k
  change Point P f T at qa
  change Point P f U at qb
  change restrict P f k.unop qb = qa at h
  subst qa
  exact ⟨(restrictionHom_fac P f k.unop qb.fst qb.snd qb.iso.hom).symm⟩

/-- The reverse comparison stores the two specified points and the given comparison directly. -/
def backward :
    (ofPresheaf (presheaf P f)).toBasedCategory ⥤ᵇ
      BasedCategory.PseudoPullback f.hom f.hom where
  toFunctor :=
    { obj := fun a ↦
        BasedCategory.PseudoPullback.mk f.hom f.hom a.unop.1.unop
          { fst := point P _ a.unop.2.fst
            snd := point P _ a.unop.2.snd
            iso := a.unop.2.iso }
      map := fun {a b} φ ↦
        BasedCategory.PseudoPullback.Hom.mk φ.unop.1.unop
          (CategoryOfElements.homMk
            (⟨b.unop.1, b.unop.2.fst⟩ : P.Elements)
            (⟨a.unop.1, a.unop.2.fst⟩ : P.Elements)
            φ.unop.1
            (congrArg (fun q : Point P f a.unop.1.unop ↦ q.fst) φ.unop.2)).op (elements_homMk_isHomLift P
              (⟨b.unop.1, b.unop.2.fst⟩ : P.Elements)
              (⟨a.unop.1, a.unop.2.fst⟩ : P.Elements) φ.unop.1
              (congrArg (fun q : Point P f a.unop.1.unop ↦ q.fst) φ.unop.2))
          (CategoryOfElements.homMk
            (⟨b.unop.1, b.unop.2.snd⟩ : P.Elements)
            (⟨a.unop.1, a.unop.2.snd⟩ : P.Elements)
            φ.unop.1
            (congrArg (fun q : Point P f a.unop.1.unop ↦ q.snd) φ.unop.2)).op (elements_homMk_isHomLift P
              (⟨b.unop.1, b.unop.2.snd⟩ : P.Elements)
              (⟨a.unop.1, a.unop.2.snd⟩ : P.Elements) φ.unop.1
              (congrArg (fun q : Point P f a.unop.1.unop ↦ q.snd) φ.unop.2))
          (backward_map_comm P f φ)
      map_id := by
        intro a
        apply BasedCategory.PseudoPullback.hom_ext
        · apply ((CategoryOfElements.π P).leftOp).map_injective
          rfl
        · apply ((CategoryOfElements.π P).leftOp).map_injective
          rfl
      map_comp := by
        intro a b c φ ψ
        apply BasedCategory.PseudoPullback.hom_ext
        · apply ((CategoryOfElements.π P).leftOp).map_injective
          rfl
        · apply ((CategoryOfElements.π P).leftOp).map_injective
          rfl }
  w := rfl

/-- Conjugating the comparison by normalization gives its commutative square. -/
theorem backwardForwardIso_comm (a : (BasedCategory.PseudoPullback f.hom f.hom).obj) :
    CommSq
      ((toFunctor f).map
        (pointValueIso P _ (BasedCategory.PseudoPullback.fiberObj a).fst).hom.1)
      (BasedCategory.PseudoPullback.comparison ((backward P f).obj ((forward P f).obj a)))
      (BasedCategory.PseudoPullback.comparison a)
      ((toFunctor f).map
        (pointValueIso P _ (BasedCategory.PseudoPullback.fiberObj a).snd).hom.1) := by
  refine ⟨?_⟩
  let l := (fiberFunctor f _).mapIso
    (pointValueIso P _ (BasedCategory.PseudoPullback.fiberObj a).fst)
  let r := (fiberFunctor f _).mapIso
    (pointValueIso P _ (BasedCategory.PseudoPullback.fiberObj a).snd)
  let i := (BasedCategory.PseudoPullback.fiberObj a).iso
  change l.hom.1 ≫ i.hom.1 = (l.hom.1 ≫ i.hom.1 ≫ r.inv.1) ≫ r.hom.1
  have h : r.inv.1 ≫ r.hom.1 = 𝟙 _ := congrArg Subtype.val r.inv_hom_id
  simp only [Category.assoc, h, Category.comp_id]

/-- The reverse-forward comparison retains the two supplied normalization maps. -/
def backwardForwardIso (a : (BasedCategory.PseudoPullback f.hom f.hom).obj) :
    (backward P f).obj ((forward P f).obj a) ≅ a :=
  BasedCategory.PseudoPullback.mkIso
    (Iso.refl (BasedCategory.PseudoPullback.baseObj a))
    (Functor.Fiber.fiberInclusion.mapIso
      (pointValueIso P _ (BasedCategory.PseudoPullback.fiberObj a).fst))
    (Functor.Fiber.fiberInclusion.mapIso
      (pointValueIso P _ (BasedCategory.PseudoPullback.fiberObj a).snd))
    (pointValueIso P _ (BasedCategory.PseudoPullback.fiberObj a).fst).hom.2
    (pointValueIso P _ (BasedCategory.PseudoPullback.fiberObj a).snd).hom.2
    (backwardForwardIso_comm P f a)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Reading a literal presheaf point recovers its element. -/
theorem value_point (T : C) (x : P.obj (op T)) :
    value P T (point P T x) = x := by
  change P.map (𝟙 (op T)) x = x
  simp

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Normalizing a literal point is the equality transport given by the presheaf identity law. -/
theorem pointValueIso_point (T : C) (x : P.obj (op T)) :
    pointValueIso P T (point P T x) =
      eqToIso (congrArg (point P T) (value_point P T x)) := by
  apply Iso.ext
  apply Functor.Fiber.hom_ext
  exact hom_eq_of_lift P (𝟙 T) _ _
    (pointValueIso P T (point P T x)).hom.2
    (eqToHom (congrArg (point P T) (value_point P T x))).2

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Normalization fixes a point already given by literal presheaf elements. -/
theorem pointOfPullback_backward (a : (ofPresheaf (presheaf P f)).total) :
    pointOfPullback P f ((backward P f).obj a) = a.unop.2 := by
  rcases a with ⟨⟨⟨T⟩, q⟩⟩
  apply Point.ext P f _ _ (value_point P T q.fst) (value_point P T q.snd)
  change eqToHom (congrArg (image P f T) (value_point P T q.fst)) ≫ q.iso.hom =
    (((fiberFunctor f T).mapIso (pointValueIso P T (point P T q.fst))) ≪≫
      q.iso ≪≫ ((fiberFunctor f T).mapIso
        (pointValueIso P T (point P T q.snd))).symm).hom ≫
      eqToHom (congrArg (image P f T) (value_point P T q.snd))
  erw [pointValueIso_point, pointValueIso_point]
  simp [Functor.mapIso, Category.assoc, eqToHom_map]

/-- The forward-reverse comparison has identity base arrows in both directions. -/
def forwardBackwardIso (a : (ofPresheaf (presheaf P f)).total) :
    (forward P f).obj ((backward P f).obj a) ≅ a where
  hom := (CategoryOfElements.homMk a.unop
    ((forward P f).obj ((backward P f).obj a)).unop (𝟙 a.unop.1) (by
      change (presheaf P f).map (𝟙 _) a.unop.2 =
        pointOfPullback P f ((backward P f).obj a)
      rw [Functor.map_id]
      exact (pointOfPullback_backward P f a).symm)).op
  inv := (CategoryOfElements.homMk
    ((forward P f).obj ((backward P f).obj a)).unop a.unop (𝟙 a.unop.1) (by
      change (presheaf P f).map (𝟙 _)
        (pointOfPullback P f ((backward P f).obj a)) = a.unop.2
      rw [Functor.map_id]
      exact pointOfPullback_backward P f a)).op
  hom_inv_id := by
    apply ((CategoryOfElements.π (presheaf P f)).leftOp).map_injective
    change (𝟙 _) ≫ (𝟙 _) = 𝟙 _
    simp
  inv_hom_id := by
    apply ((CategoryOfElements.π (presheaf P f)).leftOp).map_injective
    change (𝟙 _) ≫ (𝟙 _) = 𝟙 _
    simp

/-- Arrows of this kernel pair are determined by their common base arrow. -/
theorem pullback_hom_eq_of_lift {U V : C}
    {a b : (BasedCategory.PseudoPullback f.hom f.hom).obj}
    (k : U ⟶ V) (φ ψ : a ⟶ b)
    (hφ : (BasedCategory.PseudoPullback f.hom f.hom).p.IsHomLift k φ)
    (hψ : (BasedCategory.PseudoPullback f.hom f.hom).p.IsHomLift k ψ) : φ = ψ := by
  apply BasedCategory.PseudoPullback.hom_ext
  · apply hom_eq_of_lift P k
    · cases hφ
      exact BasedCategory.PseudoPullback.fstMap.isHomLift φ
    · cases hψ
      exact BasedCategory.PseudoPullback.fstMap.isHomLift ψ
  · apply hom_eq_of_lift P k
    · cases hφ
      exact BasedCategory.PseudoPullback.sndMap.isHomLift φ
    · cases hψ
      exact BasedCategory.PseudoPullback.sndMap.isHomLift ψ

/-- The normalization giving the unit is natural over the base. -/
theorem backwardForwardIso_inv_naturality
    {a b : (BasedCategory.PseudoPullback f.hom f.hom).obj} (φ : a ⟶ b) :
    φ ≫ (backwardForwardIso P f b).inv =
      (backwardForwardIso P f a).inv ≫ (backward P f).map ((forward P f).map φ) := by
  let k := BasedCategory.PseudoPullback.baseMap φ
  letI : (BasedCategory.PseudoPullback f.hom f.hom).p.IsHomLift k φ :=
    Functor.IsHomLift.map (p := (BasedCategory.PseudoPullback f.hom f.hom).p) φ
  letI : (BasedCategory.PseudoPullback f.hom f.hom).p.IsHomLift
      (𝟙 (BasedCategory.PseudoPullback.baseObj a)) (backwardForwardIso P f a).inv :=
    Functor.IsHomLift.map
      (p := (BasedCategory.PseudoPullback f.hom f.hom).p) (backwardForwardIso P f a).inv
  letI : (BasedCategory.PseudoPullback f.hom f.hom).p.IsHomLift
      (𝟙 (BasedCategory.PseudoPullback.baseObj b)) (backwardForwardIso P f b).inv :=
    Functor.IsHomLift.map
      (p := (BasedCategory.PseudoPullback f.hom f.hom).p) (backwardForwardIso P f b).inv
  letI := BasedFunctor.preserves_isHomLift (forward P f) k φ
  letI := BasedFunctor.preserves_isHomLift (backward P f) k ((forward P f).map φ)
  exact pullback_hom_eq_of_lift P f k _ _ inferInstance inferInstance

/-- Explicit based quasi-inverse data for the two actual comparison functors. -/
def quasiInverse : BasedFunctor.QuasiInverse (forward P f) where
  inverse := backward P f
  unitIso := BasedNatIso.ofComponents
    (fun a ↦ (backwardForwardIso P f a).symm) (backwardForwardIso_inv_naturality P f)
    (fun a ↦ Functor.IsHomLift.map
      (p := (BasedCategory.PseudoPullback f.hom f.hom).p)
      (backwardForwardIso P f a).inv)
  counitIso := BasedNatIso.ofComponents
    (forwardBackwardIso P f) (by
      intro a b φ
      apply ((CategoryOfElements.π (presheaf P f)).leftOp).map_injective
      change φ.unop.1.unop ≫ 𝟙 _ = 𝟙 _ ≫ φ.unop.1.unop
      simp) (fun a ↦ Functor.IsHomLift.map
      (p := (ofPresheaf (presheaf P f)).p) (forwardBackwardIso P f a).hom)

/-- The kernel pair is represented by its actual point-and-vertical-isomorphism presheaf.
No map is selected from a chosen bilimit or an admitted equivalence theorem. -/
def equivalence :
    TwoFibreProduct.apex f f ≌ ofPresheaf (presheaf P f) :=
  Bicategory.InducedBicategory.equivalenceMk
    (quasiInverse P f).toEquivalence

/-- The first projection comparison is the given fibre-object normalization. -/
def fstIso :
    (equivalence P f).hom ≫
        (FiberedCategoryOver.Sets.toGroupoids C).map
          ((FiberedCategoryOver.Sets.ofPresheaf C).map (fst P f)) ≅
      TwoFibreProduct.fst f f :=
  Bicategory.InducedBicategory.isoMk
    (BasedNatIso.ofComponents
      (fun a ↦ Functor.Fiber.fiberInclusion.mapIso
        (pointValueIso P _ (BasedCategory.PseudoPullback.fiberObj a).fst))
      (iso_components_naturality P
        (toBasedFunctor ((equivalence P f).hom ≫
          (FiberedCategoryOver.Sets.toGroupoids C).map
            ((FiberedCategoryOver.Sets.ofPresheaf C).map (fst P f))))
        (toBasedFunctor (TwoFibreProduct.fst f f))
        (fun a ↦ Functor.Fiber.fiberInclusion.mapIso
          (pointValueIso P _ (BasedCategory.PseudoPullback.fiberObj a).fst))
        (fun a ↦ (pointValueIso P _ (BasedCategory.PseudoPullback.fiberObj a).fst).hom.2))
      (fun a ↦ (pointValueIso P _ (BasedCategory.PseudoPullback.fiberObj a).fst).hom.2))

/-- The second projection comparison uses the second given fibre-object normalization. -/
def sndIso :
    (equivalence P f).hom ≫
        (FiberedCategoryOver.Sets.toGroupoids C).map
          ((FiberedCategoryOver.Sets.ofPresheaf C).map (snd P f)) ≅
      TwoFibreProduct.snd f f :=
  Bicategory.InducedBicategory.isoMk
    (BasedNatIso.ofComponents
      (fun a ↦ Functor.Fiber.fiberInclusion.mapIso
        (pointValueIso P _ (BasedCategory.PseudoPullback.fiberObj a).snd))
      (iso_components_naturality P
        (toBasedFunctor ((equivalence P f).hom ≫
          (FiberedCategoryOver.Sets.toGroupoids C).map
            ((FiberedCategoryOver.Sets.ofPresheaf C).map (snd P f))))
        (toBasedFunctor (TwoFibreProduct.snd f f))
        (fun a ↦ Functor.Fiber.fiberInclusion.mapIso
          (pointValueIso P _ (BasedCategory.PseudoPullback.fiberObj a).snd))
        (fun a ↦ (pointValueIso P _ (BasedCategory.PseudoPullback.fiberObj a).snd).hom.2))
      (fun a ↦ (pointValueIso P _ (BasedCategory.PseudoPullback.fiberObj a).snd).hom.2))

/-- The comparison isomorphisms of presheaf kernel-pair points are natural. -/
theorem comparisonIso_naturality
    {a b : (ofPresheaf (presheaf P f)).total} (φ : a ⟶ b) :
    (toFunctor ((FiberedCategoryOver.Sets.toGroupoids C).map
        ((FiberedCategoryOver.Sets.ofPresheaf C).map (fst P f)) ≫ f)).map φ ≫
        b.unop.2.iso.hom.1 =
      a.unop.2.iso.hom.1 ≫
        (toFunctor ((FiberedCategoryOver.Sets.toGroupoids C).map
          ((FiberedCategoryOver.Sets.ofPresheaf C).map (snd P f)) ≫ f)).map φ := by
  exact (backward_map_comm P f φ).w

/-- The universal comparison on the represented kernel pair has its supplied iso as component. -/
def comparisonIso :
    (FiberedCategoryOver.Sets.toGroupoids C).map
        ((FiberedCategoryOver.Sets.ofPresheaf C).map (fst P f)) ≫ f ≅
      (FiberedCategoryOver.Sets.toGroupoids C).map
        ((FiberedCategoryOver.Sets.ofPresheaf C).map (snd P f)) ≫ f :=
  Bicategory.InducedBicategory.isoMk
    (BasedNatIso.ofComponents
      (fun a ↦ Functor.Fiber.fiberInclusion.mapIso a.unop.2.iso)
      (comparisonIso_naturality P f) (fun a ↦ a.unop.2.iso.hom.2))

end CategoryTheory.FiberedCategoryOver.Groupoids.PresheafKernelPair
