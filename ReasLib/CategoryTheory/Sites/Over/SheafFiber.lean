module

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Sections over an object as fibers

The total presheaf of a presheaf on `Over U` records the actual arrow to `U`
together with its section. Its projection is to the existing `uliftYoneda`.
No choice of representatives or Kan extensions enters this construction.
-/

@[expose] public section

universe u v w uD vD

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.Over.SheafFiber

open Opposite

variable {C : Type u} [Category.{v} C] {U : C}

/-- The concrete plus unit is locally injective in any universe containing
the site. This uses equality of representatives on an actual refinement. -/
theorem plusUnit_locallyInjective (J : GrothendieckTopology C)
    [UnivLE.{max u v, w}] (P : Cᵒᵖ ⥤ Type w) :
    Presheaf.IsLocallyInjective J (J.toPlus P) := by
  constructor
  intro X x y h
  rw [GrothendieckTopology.Plus.toPlus_eq_mk,
    GrothendieckTopology.Plus.toPlus_eq_mk,
    GrothendieckTopology.Plus.eq_mk_iff_exists] at h
  obtain ⟨W, h₁, h₂, eq⟩ := h
  exact J.superset_covering
    (fun Y f hf => congr_fun (congr_arg Subtype.val eq) ⟨Y, f, hf⟩) W.2

/-- The local representatives of a concrete plus section supply local
surjectivity without choosing any new presheaf data. -/
theorem plusUnit_locallySurjective (J : GrothendieckTopology C)
    [UnivLE.{max u v, w}] (P : Cᵒᵖ ⥤ Type w) :
    Presheaf.IsLocallySurjective J (J.toPlus P) := by
  constructor
  intro X s
  obtain ⟨S, x, rfl⟩ := GrothendieckTopology.Plus.exists_rep s
  refine J.superset_covering ?_ S.2
  intro Y f hf
  exact ⟨x ⟨Y, f, hf⟩, GrothendieckTopology.Plus.toPlus_apply S x ⟨Y, f, hf⟩⟩

/-- Local bijectivity of the existing sheafification unit follows from its
proved comparison with concrete double plus. -/
theorem unit_locallyBijective (J : GrothendieckTopology C)
    [UnivLE.{max u v, w}] [HasWeakSheafify J (Type w)] (P : Cᵒᵖ ⥤ Type w) :
    Presheaf.IsLocallyInjective J (toSheafify J P) ∧
      Presheaf.IsLocallySurjective J (toSheafify J P) := by
  letI := plusUnit_locallyInjective J P
  letI := plusUnit_locallyInjective J (J.plusObj P)
  letI := plusUnit_locallySurjective J P
  letI := plusUnit_locallySurjective J (J.plusObj P)
  haveI : Presheaf.IsLocallyInjective J (J.toSheafify P) := by
    dsimp only [GrothendieckTopology.toSheafify]
    rw [GrothendieckTopology.plusMap_toPlus]
    infer_instance
  haveI : Presheaf.IsLocallySurjective J (J.toSheafify P) := by
    dsimp only [GrothendieckTopology.toSheafify]
    rw [GrothendieckTopology.plusMap_toPlus]
    infer_instance
  rw [← toSheafify_plusPlusIsoSheafify_hom J (Type w) P]
  constructor <;> infer_instance

/-- Changing the displayed structural arrow uses only its specified equality. -/
theorem restriction_heq (P : (Over U)ᵒᵖ ⥤ Type (max v w))
    {X Y : C} (f : X ⟶ Y) (a : Y ⟶ U) (b : X ⟶ U) (h : f ≫ a = b)
    (x : P.obj (op (Over.mk a))) :
    HEq (P.map (Over.homMk (U := Over.mk (f ≫ a)) (V := Over.mk a) f rfl).op x)
      (P.map (Over.homMk (U := Over.mk b) (V := Over.mk a) f h).op x) := by
  subst b
  rfl

/-- The total presheaf of sections, with their structural arrows retained. -/
def total (P : (Over U)ᵒᵖ ⥤ Type (max v w)) : Cᵒᵖ ⥤ Type (max v w) where
  obj X := Σ a : X.unop ⟶ U, P.obj (op (Over.mk a))
  map {X Y} f := ↾fun (x : Σ a : X.unop ⟶ U, P.obj (op (Over.mk a))) =>
    ⟨f.unop ≫ x.1, (P.map (Over.homMk f.unop rfl).op).hom.toFun x.2⟩
  map_id X := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, x⟩
    change (⟨𝟙 X.unop ≫ a, P.map (Over.homMk (𝟙 X.unop) rfl).op x⟩ :
      Σ a : X.unop ⟶ U, P.obj (op (Over.mk a))) = ⟨a, x⟩
    apply Sigma.ext (Category.id_comp a)
    refine (restriction_heq P (𝟙 X.unop) a a (Category.id_comp a) x).trans ?_
    apply heq_of_eq
    have h : (Over.homMk (U := Over.mk a) (V := Over.mk a) (𝟙 X.unop)
        (Category.id_comp a)) = 𝟙 (Over.mk a) := by ext; rfl
    rw [h, op_id, P.map_id, types_id_apply]
  map_comp {X Y Z} f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, x⟩
    change (⟨(g.unop ≫ f.unop) ≫ a,
      P.map (Over.homMk (g.unop ≫ f.unop) rfl).op x⟩ :
      Σ a : Z.unop ⟶ U, P.obj (op (Over.mk a))) =
      ⟨g.unop ≫ (f.unop ≫ a),
        P.map (Over.homMk (U := Over.mk (g.unop ≫ (f.unop ≫ a)))
          (V := Over.mk (f.unop ≫ a)) g.unop rfl).op
          (P.map (Over.homMk (U := Over.mk (f.unop ≫ a)) (V := Over.mk a)
            f.unop rfl).op x)⟩
    apply Sigma.ext (Category.assoc _ _ _)
    refine (restriction_heq P (g.unop ≫ f.unop) a (g.unop ≫ (f.unop ≫ a))
      (Category.assoc _ _ _) x).trans ?_
    apply heq_of_eq
    rw [← Functor.map_comp_apply, ← op_comp]
    rfl

/-- The canonical projection to the existing lifted Yoneda presheaf. -/
def projection (P : (Over U)ᵒᵖ ⥤ Type (max v w)) :
    total P ⟶ uliftYoneda.{w}.obj U where
  app _ := ↾fun x => ULift.up x.1

/-- Restricting a section of the total presheaf along an actual slice arrow. -/
theorem total_map_section (P : (Over U)ᵒᵖ ⥤ Type (max v w))
    {X Y : Over U} (f : X ⟶ Y) (x : P.obj (op Y)) :
    (total P).map f.left.op ⟨Y.hom, x⟩ = ⟨X.hom, P.map f.op x⟩ := by
  apply Sigma.ext (Over.w f)
  exact restriction_heq P f.left Y.hom X.hom (Over.w f) x

/-- A map of slice presheaves over `f` sends the displayed arrow `q` to `q ≫ f`
and applies its component to the displayed section. -/
def mapTotal {V : C} {P : (Over U)ᵒᵖ ⥤ Type (max v w)}
    {Q : (Over V)ᵒᵖ ⥤ Type (max v w)} (f : U ⟶ V)
    (α : P ⟶ (Over.map f).op ⋙ Q) : total P ⟶ total Q where
  app _ := ↾fun x => ⟨x.1 ≫ f, α.app (op (Over.mk x.1)) x.2⟩
  naturality {X Y} g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨q, x⟩
    apply Sigma.ext (Category.assoc _ _ _)
    let k : Over.mk (g.unop ≫ q) ⟶ Over.mk q := Over.homMk g.unop rfl
    refine (heq_of_eq (NatTrans.naturality_apply α k.op x)).trans ?_
    exact (restriction_heq Q g.unop (q ≫ f) ((g.unop ≫ q) ≫ f)
      (Category.assoc _ _ _).symm (α.app (op (Over.mk q)) x)).symm

/-- The point formula for the total-space map, including its base arrow. -/
@[simp]
theorem mapTotal_app {V : C} {P : (Over U)ᵒᵖ ⥤ Type (max v w)}
    {Q : (Over V)ᵒᵖ ⥤ Type (max v w)} (f : U ⟶ V)
    (α : P ⟶ (Over.map f).op ⋙ Q) (X : C) (q : X ⟶ U)
    (x : P.obj (op (Over.mk q))) :
    (mapTotal f α).app (op X) ⟨q, x⟩ = ⟨q ≫ f, α.app (op (Over.mk q)) x⟩ := rfl

/-- Read a total section over a specified, equal structural arrow. -/
def sectionOfTotal (P : (Over U)ᵒᵖ ⥤ Type (max v w)) {X : C}
    (x : (total P).obj (op X)) {q : X ⟶ U} (h : x.1 = q) :
    P.obj (op (Over.mk q)) := h ▸ x.2

/-- Reading a displayed total section preserves the section verbatim. -/
@[simp]
theorem sectionOfTotal_mk (P : (Over U)ᵒᵖ ⥤ Type (max v w)) {X : C}
    (q : X ⟶ U) (x : P.obj (op (Over.mk q))) :
    sectionOfTotal P ⟨q, x⟩ rfl = x := rfl

/-- The arrow and its fiber section recover the original total section. -/
theorem mk_sectionOfTotal (P : (Over U)ᵒᵖ ⥤ Type (max v w)) {X : C}
    (x : (total P).obj (op X)) {q : X ⟶ U} (h : x.1 = q) :
    (⟨q, sectionOfTotal P x h⟩ : (total P).obj (op X)) = x := by
  rcases x with ⟨q', x⟩
  cases h
  rfl

/-- Reading the fiber of a total section commutes with every slice restriction. -/
theorem sectionOfTotal_map (P : (Over U)ᵒᵖ ⥤ Type (max v w))
    {X Y : Over U} (f : X ⟶ Y) (x : (total P).obj (op Y.left))
    (hx : x.1 = Y.hom) (hy : ((total P).map f.left.op x).1 = X.hom) :
    sectionOfTotal P ((total P).map f.left.op x) hy =
      P.map f.op (sectionOfTotal P x hx) := by
  have e : (total P).map f.left.op x =
      ⟨X.hom, P.map f.op (sectionOfTotal P x hx)⟩ := by
    calc
      _ = (total P).map f.left.op ⟨Y.hom, sectionOfTotal P x hx⟩ :=
        congrArg ((total P).map f.left.op) (mk_sectionOfTotal P x hx).symm
      _ = _ := total_map_section P f _
  generalize (total P).map f.left.op x = y at hy e ⊢
  subst y
  rfl

/-- The equation of a cone over the total projection identifies the structural arrow. -/
theorem liftTotal_w {V : C} {Q : (Over V)ᵒᵖ ⥤ Type (max v w)}
    {H : Cᵒᵖ ⥤ Type (max v w)} (f : U ⟶ V) (a : H ⟶ total Q)
    (b : H ⟶ uliftYoneda.{w}.obj U)
    (h : a ≫ projection Q = b ≫ uliftYoneda.{w}.map f)
    (X : Cᵒᵖ) (x : H.obj X) :
    (a.app X x).1 = (b.app X x).down ≫ f := by
  simpa [projection] using
    congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h X) x)

/-- Lift a cone of total sections by reading its actual structural arrow and
applying a specified map of slice presheaves to the fiber section. -/
def liftTotal {V : C} {P : (Over U)ᵒᵖ ⥤ Type (max v w)}
    {Q : (Over V)ᵒᵖ ⥤ Type (max v w)} {H : Cᵒᵖ ⥤ Type (max v w)}
    (f : U ⟶ V) (β : (Over.map f).op ⋙ Q ⟶ P) (a : H ⟶ total Q)
    (b : H ⟶ uliftYoneda.{w}.obj U)
    (h : a ≫ projection Q = b ≫ uliftYoneda.{w}.map f) : H ⟶ total P where
  app X := ↾fun x => ⟨(b.app X x).down, β.app (op (Over.mk (b.app X x).down))
    (sectionOfTotal Q (a.app X x) (liftTotal_w f a b h X x))⟩
  naturality {X Y} g := by
    apply ConcreteCategory.hom_ext
    intro x
    let V₀ : Over U := Over.mk (b.app X x).down
    let V₁ : Over U := Over.mk (b.app Y (H.map g x)).down
    let k : V₁ ⟶ V₀ := Over.homMk g.unop (by
      simpa [V₀, V₁] using
        (congrArg ULift.down (NatTrans.naturality_apply b g x)).symm)
    have ha := NatTrans.naturality_apply a g x
    have h₀ := liftTotal_w f a b h X x
    have h₁ := liftTotal_w f a b h Y (H.map g x)
    have h₂ : ((total Q).map g (a.app X x)).1 = V₁.hom ≫ f := by
      rw [← ha]
      exact h₁
    have hs : sectionOfTotal Q (a.app Y (H.map g x)) h₁ =
        Q.map ((Over.map f).map k).op (sectionOfTotal Q (a.app X x) h₀) := by
      calc
        _ = sectionOfTotal Q ((total Q).map g (a.app X x)) h₂ := by
          congr 1
        _ = _ := sectionOfTotal_map Q ((Over.map f).map k) (a.app X x) h₀ h₂
    change (⟨V₁.hom, β.app (op V₁) (sectionOfTotal Q _ h₁)⟩ :
      (total P).obj Y) = (total P).map k.left.op
        ⟨V₀.hom, β.app (op V₀) (sectionOfTotal Q _ h₀)⟩
    rw [total_map_section]
    apply congrArg (Sigma.mk V₁.hom)
    exact (congrArg (β.app (op V₁)) hs).trans (NatTrans.naturality_apply β k.op _)

/-- The lift retains the structural arrow of the original cone. -/
@[simp]
theorem liftTotal_projection {V : C} {P : (Over U)ᵒᵖ ⥤ Type (max v w)}
    {Q : (Over V)ᵒᵖ ⥤ Type (max v w)} {H : Cᵒᵖ ⥤ Type (max v w)}
    (f : U ⟶ V) (β : (Over.map f).op ⋙ Q ⟶ P) (a : H ⟶ total Q)
    (b : H ⟶ uliftYoneda.{w}.obj U)
    (h : a ≫ projection Q = b ≫ uliftYoneda.{w}.map f) :
    liftTotal f β a b h ≫ projection P = b := rfl

/-- If the slice maps are inverse, the lift recovers the first map of the cone. -/
theorem liftTotal_mapTotal {V : C} {P : (Over U)ᵒᵖ ⥤ Type (max v w)}
    {Q : (Over V)ᵒᵖ ⥤ Type (max v w)} {H : Cᵒᵖ ⥤ Type (max v w)}
    (f : U ⟶ V) (e : P ≅ (Over.map f).op ⋙ Q) (a : H ⟶ total Q)
    (b : H ⟶ uliftYoneda.{w}.obj U)
    (h : a ≫ projection Q = b ≫ uliftYoneda.{w}.map f) :
    liftTotal f e.inv a b h ≫ mapTotal f e.hom = a := by
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro x
  change (⟨(b.app X x).down ≫ f, e.hom.app (op (Over.mk (b.app X x).down))
      (e.inv.app (op (Over.mk (b.app X x).down))
        (sectionOfTotal Q (a.app X x) (liftTotal_w f a b h X x)))⟩ :
    (total Q).obj X) = a.app X x
  have he := ConcreteCategory.congr_hom
    (NatTrans.congr_app e.inv_hom_id (op (Over.mk (b.app X x).down)))
    (sectionOfTotal Q (a.app X x) (liftTotal_w f a b h X x))
  change e.hom.app (op (Over.mk (b.app X x).down))
    (e.inv.app (op (Over.mk (b.app X x).down)) _) = _ at he
  rw [he]
  exact mk_sectionOfTotal Q (a.app X x) (liftTotal_w f a b h X x)

/-- Lifting the total map of an isomorphism returns the original total section. -/
theorem liftTotal_self {V : C} {P : (Over U)ᵒᵖ ⥤ Type (max v w)}
    {Q : (Over V)ᵒᵖ ⥤ Type (max v w)} (f : U ⟶ V)
    (e : P ≅ (Over.map f).op ⋙ Q)
    (h : mapTotal f e.hom ≫ projection Q = projection P ≫ uliftYoneda.{w}.map f) :
    liftTotal f e.inv (mapTotal f e.hom) (projection P) h = 𝟙 (total P) := by
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  rintro ⟨q, x⟩
  change (⟨q, e.inv.app (op (Over.mk q)) (e.hom.app (op (Over.mk q)) x)⟩ :
    (total P).obj X) = ⟨q, x⟩
  apply congrArg (Sigma.mk q)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op (Over.mk q))) x

/-- A fiberwise isomorphism and the structural arrow jointly detect total maps. -/
theorem mapTotal_hom_ext {V : C} {P : (Over U)ᵒᵖ ⥤ Type (max v w)}
    {Q : (Over V)ᵒᵖ ⥤ Type (max v w)} {H : Cᵒᵖ ⥤ Type (max v w)}
    (f : U ⟶ V) (e : P ≅ (Over.map f).op ⋙ Q) {a b : H ⟶ total P}
    (h₁ : a ≫ projection P = b ≫ projection P)
    (h₂ : a ≫ mapTotal f e.hom = b ≫ mapTotal f e.hom) : a = b := by
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro x
  have hq := congrArg ULift.down
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ X) x)
  have hs := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ X) x
  change (a.app X x).1 = (b.app X x).1 at hq
  change (mapTotal f e.hom).app X (a.app X x) =
    (mapTotal f e.hom).app X (b.app X x) at hs
  generalize a.app X x = a₀ at hq hs ⊢
  generalize b.app X x = b₀ at hq hs ⊢
  rcases a₀ with ⟨q, s⟩
  rcases b₀ with ⟨q', t⟩
  dsimp only at hq
  subst q'
  apply congrArg (Sigma.mk q)
  exact (e.app (op (Over.mk q))).toEquiv.injective (eq_of_heq (Sigma.mk.inj hs).2)

/-- Fibers of a map of presheaves along the restrictions of a fixed section. -/
def fiber {F G : Cᵒᵖ ⥤ Type w} (α : F ⟶ G) (s : G.obj (op U)) :
    Subfunctor ((Over.forget U).op ⋙ F) where
  obj X := {t | α.app (op X.unop.left) t = G.map X.unop.hom.op s}
  map {X Y} f t ht := by
    change α.app _ (F.map f.unop.left.op t) = G.map Y.unop.hom.op s
    rw [NatTrans.naturality_apply, ht, ← Functor.map_comp_apply, ← op_comp,
      Over.w f.unop]

/-- The fiber is a sheaf if the two ambient presheaves are sheaves. -/
theorem fiber_isSheaf (J : GrothendieckTopology C)
    {F G : Cᵒᵖ ⥤ Type w} (α : F ⟶ G) (s : G.obj (op U))
    (hF : Presheaf.IsSheaf J F) (hG : Presheaf.IsSheaf J G) :
    Presheaf.IsSheaf (J.over U) (fiber α s).toFunctor := by
  rw [isSheaf_iff_isSheaf_of_type]
  apply (Subfunctor.isSheaf_iff _
    ((isSheaf_iff_isSheaf_of_type _ _).mp
      ((Over.forget U).op_comp_isSheaf_of_isSheaf _ _ F hF))).mpr
  intro X t ht
  apply ((isSheaf_iff_isSheaf_of_type J G).mp hG).isSeparated _
    (show Sieve.overEquiv X.unop ((fiber α s).sieveOfSection t) ∈ J X.unop.left
      from ht) |>.ext
  intro Y f hf
  rw [Sieve.overEquiv_iff] at hf
  change α.app _ (F.map f.op t) = G.map (f ≫ X.unop.hom).op s at hf
  simpa only [NatTrans.naturality_apply, op_comp, Functor.map_comp_apply] using hf

section Sheafification

variable (J : GrothendieckTopology C)
variable [HasWeakSheafify J (Type (max v w))]

/-- The fiber of the sheafified projection over the Yoneda unit. -/
noncomputable def sheafifiedFiber (P : (Over U)ᵒᵖ ⥤ Type (max v w)) :
    Subfunctor ((Over.forget U).op ⋙ sheafify J (total P)) :=
  fiber (sheafifyMap J (projection P))
    ((toSheafify J (uliftYoneda.{w}.obj U)).app (op U) (ULift.up (𝟙 U)))

/-- The canonical comparison sends a section to its total-presheaf unit. -/
noncomputable def toFiber (P : (Over U)ᵒᵖ ⥤ Type (max v w)) :
    P ⟶ (sheafifiedFiber J P).toFunctor where
  app X := ↾fun x => ⟨(toSheafify J (total P)).app (op X.unop.left) (⟨X.unop.hom, x⟩ : (total P).obj (op X.unop.left)), by
    change (sheafifyMap J (projection P)).app _
      ((toSheafify J (total P)).app _ (⟨X.unop.hom, x⟩ : (total P).obj (op X.unop.left))) = _
    calc
      _ = (toSheafify J (uliftYoneda.{w}.obj U)).app (op X.unop.left)
          (ULift.up X.unop.hom) := by
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app
          (toSheafify_naturality J (projection P)) (op X.unop.left))
          (⟨X.unop.hom, x⟩ : (total P).obj (op X.unop.left))).symm
      _ = _ := by
        simpa using NatTrans.naturality_apply
          (toSheafify J (uliftYoneda.{w}.obj U)) X.unop.hom.op
          (⟨𝟙 U⟩ : (uliftYoneda.{w}.obj U).obj (op U))⟩
  naturality {X Y} f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change (toSheafify J (total P)).app _ (⟨Y.unop.hom, P.map f x⟩ : (total P).obj (op Y.unop.left)) =
      (sheafify J (total P)).map f.unop.left.op
        ((toSheafify J (total P)).app _ (⟨X.unop.hom, x⟩ : (total P).obj (op X.unop.left)))
    rw [← NatTrans.naturality_apply, total_map_section]
    simp

/-- Local injectivity is inherited from the total-presheaf sheafification unit. -/
theorem toFiber_locallyInjective
    [UnivLE.{max u v, max v w}]
    (P : (Over U)ᵒᵖ ⥤ Type (max v w)) :
    Presheaf.IsLocallyInjective (J.over U) (toFiber J P) where
  equalizerSieve_mem {X} x y h := by
    letI := (unit_locallyBijective J (total P)).1
    have h' := congrArg Subtype.val h
    change (toSheafify J (total P)).app _ (⟨X.unop.hom, x⟩ : (total P).obj (op X.unop.left)) =
      (toSheafify J (total P)).app _ (⟨X.unop.hom, y⟩ : (total P).obj (op X.unop.left)) at h'
    rw [GrothendieckTopology.mem_over_iff]
    apply J.superset_covering _
      (Presheaf.equalizerSieve_mem J (toSheafify J (total P)) _ _ h')
    intro Y f hf
    rw [Sieve.overEquiv_iff]
    let q : Over.mk (f ≫ X.unop.hom) ⟶ X.unop := Over.homMk f rfl
    change P.map q.op x = P.map q.op y
    change (⟨f ≫ X.unop.hom, P.map q.op x⟩ : (total P).obj (op Y)) =
      ⟨f ≫ X.unop.hom, P.map q.op y⟩ at hf
    exact eq_of_heq (Sigma.mk.inj hf).2

/-- Local surjectivity corrects the arrow of a local total section by the
local injectivity of the Yoneda sheafification unit. -/
theorem toFiber_locallySurjective
    [UnivLE.{max u v, max v w}]
    (P : (Over U)ᵒᵖ ⥤ Type (max v w)) :
    Presheaf.IsLocallySurjective (J.over U) (toFiber J P) where
  imageSieve_mem {X} z := by
    classical
    let η := toSheafify J (total P)
    let ε := toSheafify J (uliftYoneda.{w}.obj U)
    let π := sheafifyMap J (projection P)
    letI := (unit_locallyBijective J (total P)).2
    letI := (unit_locallyBijective J (uliftYoneda.{w}.obj U)).1
    rw [GrothendieckTopology.mem_over_iff]
    apply J.transitive (Presheaf.imageSieve_mem J η z.val)
    intro Y f hf
    change Y ⟶ X.left at f
    obtain ⟨t, ht⟩ := hf
    have hp : ε.app (op Y) (ULift.up t.1) =
        ε.app (op Y) (ULift.up (f ≫ X.hom)) := by
      calc
        _ = π.app (op Y) (η.app (op Y) t) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app
            (toSheafify_naturality J (projection P)) (op Y)) t
        _ = π.app (op Y) ((sheafify J (total P)).map f.op z.val) := congrArg _ ht
        _ = (sheafify J (uliftYoneda.{w}.obj U)).map f.op (π.app _ z.val) :=
          NatTrans.naturality_apply π f.op z.val
        _ = (sheafify J (uliftYoneda.{w}.obj U)).map f.op
            ((sheafify J (uliftYoneda.{w}.obj U)).map X.hom.op
              (ε.app (op U) (ULift.up (𝟙 U)))) := congrArg _ z.property
        _ = _ := by
          have e₁ := NatTrans.naturality_apply ε X.hom.op
            (⟨𝟙 U⟩ : (uliftYoneda.{w}.obj U).obj (op U))
          have e₂ := NatTrans.naturality_apply ε f.op
            (⟨X.hom⟩ : (uliftYoneda.{w}.obj U).obj (op X.left))
          have e₁' : (sheafify J (uliftYoneda.{w}.obj U)).map X.hom.op
              (ε.app (op U) (ULift.up (𝟙 U))) = ε.app (op X.left) (ULift.up X.hom) := by
            simpa using e₁.symm
          exact (congrArg (fun t => (sheafify J (uliftYoneda.{w}.obj U)).map f.op t)
            e₁').trans (by simpa using e₂.symm)
    apply J.superset_covering _ (Presheaf.equalizerSieve_mem J ε _ _ hp)
    intro Z g hg
    change ULift.up (g ≫ t.1) = ULift.up (g ≫ (f ≫ X.hom)) at hg
    have hg' : g ≫ t.1 = (g ≫ f) ≫ X.hom := by
      simpa only [Category.assoc] using congrArg ULift.down hg
    rw [Sieve.pullback_apply, Sieve.overEquiv_iff]
    let q : Over.mk ((g ≫ f) ≫ X.hom) ⟶ Over.mk t.1 := Over.homMk g hg'
    refine ⟨P.map q.op t.2, ?_⟩
    apply Subtype.ext
    change η.app (op Z) ⟨(g ≫ f) ≫ X.hom, P.map q.op t.2⟩ =
      (sheafify J (total P)).map (g ≫ f).op z.val
    calc
      _ = η.app (op Z) ((total P).map g.op t) :=
        congrArg (fun t => η.app (op Z) t) (total_map_section P q t.2).symm
      _ = (sheafify J (total P)).map g.op (η.app (op Y) t) :=
        NatTrans.naturality_apply η g.op t
      _ = (sheafify J (total P)).map g.op
          ((sheafify J (total P)).map f.op z.val) := congrArg _ ht
      _ = _ := (Functor.map_comp_apply _ _ _ _).symm

/-- Sheafification of the total projection has the original slice sheaf as
its fiber. The isomorphism certificate is proved by local bijectivity. -/
theorem toFiber_isIso [UnivLE.{max u v, max v w}]
    (P : (Over U)ᵒᵖ ⥤ Type (max v w)) (hP : Presheaf.IsSheaf (J.over U) P) :
    IsIso (toFiber J P) := by
  let Q : Sheaf (J.over U) (Type (max v w)) :=
    ⟨(sheafifiedFiber J P).toFunctor, fiber_isSheaf J _ _
      ((presheafToSheaf J _).obj (total P)).property
      ((presheafToSheaf J _).obj (uliftYoneda.{w}.obj U)).property⟩
  let f : (⟨P, hP⟩ : Sheaf (J.over U) (Type (max v w))) ⟶ Q := ⟨toFiber J P⟩
  letI := toFiber_locallyInjective J P
  letI := toFiber_locallySurjective J P
  haveI : IsIso f := (Sheaf.isLocallyBijective_iff_isIso f).mp ⟨inferInstance, inferInstance⟩
  exact inferInstanceAs (IsIso ((sheafToPresheaf (J.over U) _).map f))

end Sheafification

/-- Taking a fiber commutes with restriction to the actual slice functor. -/
def fiberPostIso {D : Type*} [Category* D] (u : C ⥤ D)
    {V : C} {F G : Dᵒᵖ ⥤ Type w} (α : F ⟶ G) (s : G.obj (op (u.obj V))) :
    (Over.post u).op ⋙ (fiber α s).toFunctor ≅
      (fiber (Functor.whiskerLeft u.op α) s).toFunctor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intros
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    rfl)

/-- A slice sheaf stays a sheaf on restricting along any continuous functor.
The total presheaf is sheafified in a universe containing both sites, and
only the proved canonical fiber comparison is inverted. -/
theorem post_isSheaf {D : Type uD} [Category.{vD} D]
    (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsContinuous J K] {V : C}
    (P : (Over (u.obj V))ᵒᵖ ⥤ Type (max u v uD vD))
    (hP : Presheaf.IsSheaf (K.over (u.obj V)) P) :
    Presheaf.IsSheaf (J.over V) ((Over.post u).op ⋙ P) := by
  letI := toFiber_isIso.{uD, vD, max u v uD vD} K P hP
  let α := sheafifyMap K (projection.{uD, vD, max u v uD vD} P)
  let s := (toSheafify K (uliftYoneda.{max u v uD vD}.obj (u.obj V))).app
    (op (u.obj V)) (ULift.up (𝟙 (u.obj V)))
  have h := fiber_isSheaf (U := V) J (Functor.whiskerLeft u.op α) s
    (u.op_comp_isSheaf_of_isSheaf J K _
      ((presheafToSheaf K _).obj (total.{uD, vD, max u v uD vD} P)).property)
    (u.op_comp_isSheaf_of_isSheaf J K _
      ((presheafToSheaf K _).obj (uliftYoneda.{max u v uD vD}.obj (u.obj V))).property)
  apply (Presheaf.isSheaf_of_iso_iff
    (Functor.isoWhiskerLeft (Over.post u).op (asIso (toFiber.{uD, vD, max u v uD vD} K P)))).mpr
  exact (Presheaf.isSheaf_of_iso_iff (fiberPostIso u α s)).mpr h

end CategoryTheory.Over.SheafFiber
