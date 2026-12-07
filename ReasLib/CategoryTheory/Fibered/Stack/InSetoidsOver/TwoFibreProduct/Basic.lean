module

public import ReasLib.CategoryTheory.Fibered.Setoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Thin
import Mathlib.CategoryTheory.EssentiallySmall
import ReasLib.CategoryTheory.Fibered.PseudoPullback.Lift
import ReasLib.CategoryTheory.Fibered.Stack.Equivalence
import ReasLib.CategoryTheory.Fibered.Stack.PseudoPullback.Closure
import Mathlib.Tactic.CrossRefAttribute

/-!
# Two-fibre products of stacks in setoids

This leaf owns the explicit setoid-valued carrier and its bilimit cone. The underlying groupoid
two-fibre product remains the canonical data owner; the only additional datum here is the
setoid-fiber proof.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Setoids.TwoFibreProduct

variable {X Y S :
  StackOver.Setoids.{u, v, max w (max u (max v vB)), max v vB} J}

/-- The ambient groupoid-fibred carrier underlying the setoid two-fibre product. -/
@[stacks 0434 "setoid-stack two-fibre-product ambient carrier"]
noncomputable abbrev ambient
    (F : X ⟶ S) (G : Y ⟶ S) :
    StackOver.Groupoids.{u, v, max w (max u (max v vB)), max v vB} J :=
  StackOver.Groupoids.TwoFibreProduct.apex.{u, v, w, vB}
    (StackOver.Setoids.Hom.toGroupoidsMor F)
    (StackOver.Setoids.Hom.toGroupoidsMor G)

/-- The ambient carrier of a setoid two-fibre product has thin fibers. -/
@[stacks 0434 "setoid-stack two-fibre-product closure"]
theorem isFiberedInSetoids
    (F : X ⟶ S) (G : Y ⟶ S) :
    Functor.IsFibered.InSetoids (ambient F G).p := by
  refine { toInGroupoids := inferInstance, toFaithful := ?_ }
  let F' := StackOver.Setoids.Hom.toBasedFunctor F
  let G' := StackOver.Setoids.Hom.toBasedFunctor G
  change (BasedCategory.PseudoPullback F' G').p.Faithful
  constructor
  intro P Q a b h
  change BasedCategory.PseudoPullback.baseMap a =
    BasedCategory.PseudoPullback.baseMap b at h
  apply BasedCategory.PseudoPullback.hom_ext
  · apply X.p.map_injective
    apply (cancel_mono (BasedCategory.PseudoPullback.fstBaseIso Q).hom).1
    rw [BasedCategory.PseudoPullback.fstBaseIso.naturality,
      BasedCategory.PseudoPullback.fstBaseIso.naturality, h]
  · apply Y.p.map_injective
    apply (cancel_mono (BasedCategory.PseudoPullback.sndBaseIso Q).hom).1
    rw [BasedCategory.PseudoPullback.sndBaseIso.naturality,
      BasedCategory.PseudoPullback.sndBaseIso.naturality, h]

/-- The canonical stack in setoids carried by the ambient two-fibre product. -/
@[stacks 0434 "setoid-stack two-fibre-product apex"]
noncomputable abbrev apex
    (F : X ⟶ S) (G : Y ⟶ S) : StackOver.Setoids J :=
  ObjectProperty.FullSubbicategory.mk _ (ambient F G) (isFiberedInSetoids F G)

/-- Forgetting thinness from the setoid-stack apex recovers its groupoid-stack owner. -/
@[simp, stacks 0434 "setoid-stack two-fibre-product apex groupoid readout"]
theorem apex.toGroupoids (F : X ⟶ S) (G : Y ⟶ S) :
    (apex F G).toGroupoids = ambient F G := by
  rfl

/-- Forgetting directly to categories fibred in setoids recovers the neutral selected
two-fibre-product apex. -/
@[simp, stacks 0434 "setoid-stack two-fibre-product apex setoid readout"]
theorem apex.toSetoids (F : X ⟶ S) (G : Y ⟶ S) :
    (apex F G).toSetoids =
      _root_.CategoryTheory.TwoFibreProduct.apex
        (StackOver.Setoids.Hom.toSetoidsMor F)
        (StackOver.Setoids.Hom.toSetoidsMor G) := by
  rfl

/-- The left projection of the setoid two-fibre product. -/
@[stacks 0434 "setoid-stack two-fibre-product first projection"]
noncomputable abbrev fst
    (F : X ⟶ S) (G : Y ⟶ S) : apex F G ⟶ X :=
  StackOver.Setoids.Hom.lift
    (StackOver.Groupoids.TwoFibreProduct.fst
      (StackOver.Setoids.Hom.toGroupoidsMor F)
      (StackOver.Setoids.Hom.toGroupoidsMor G))

/-- Forgetting thinness from the left projection recovers the groupoid-stack projection. -/
@[simp, stacks 0434 "setoid-stack two-fibre-product first projection groupoid readout"]
theorem fst.hom (F : X ⟶ S) (G : Y ⟶ S) :
    (fst F G).hom =
      StackOver.Groupoids.TwoFibreProduct.fst
        (StackOver.Setoids.Hom.toGroupoidsMor F)
        (StackOver.Setoids.Hom.toGroupoidsMor G) := by
  rfl

/-- The setoid-fibred morphism underlying the left projection is the neutral projection;
heterogeneous equality accounts only for proof-bearing endpoints. -/
@[stacks 0434 "setoid-stack two-fibre-product first projection setoid readout"]
theorem fst.toSetoidsMor (F : X ⟶ S) (G : Y ⟶ S) :
    StackOver.Setoids.Hom.toSetoidsMor (fst F G) ≍
      _root_.CategoryTheory.TwoFibreProduct.fst
        (StackOver.Setoids.Hom.toSetoidsMor F)
        (StackOver.Setoids.Hom.toSetoidsMor G) := by
  rfl

/-- The right projection of the setoid two-fibre product. -/
@[stacks 0434 "setoid-stack two-fibre-product second projection"]
noncomputable abbrev snd
    (F : X ⟶ S) (G : Y ⟶ S) : apex F G ⟶ Y :=
  StackOver.Setoids.Hom.lift
    (StackOver.Groupoids.TwoFibreProduct.snd
      (StackOver.Setoids.Hom.toGroupoidsMor F)
      (StackOver.Setoids.Hom.toGroupoidsMor G))

/-- Forgetting thinness from the right projection recovers the groupoid-stack projection. -/
@[simp, stacks 0434 "setoid-stack two-fibre-product second projection groupoid readout"]
theorem snd.hom (F : X ⟶ S) (G : Y ⟶ S) :
    (snd F G).hom =
      StackOver.Groupoids.TwoFibreProduct.snd
        (StackOver.Setoids.Hom.toGroupoidsMor F)
        (StackOver.Setoids.Hom.toGroupoidsMor G) := by
  rfl

/-- The setoid-fibred morphism underlying the right projection is the neutral projection;
heterogeneous equality accounts only for proof-bearing endpoints. -/
@[stacks 0434 "setoid-stack two-fibre-product second projection setoid readout"]
theorem snd.toSetoidsMor (F : X ⟶ S) (G : Y ⟶ S) :
    StackOver.Setoids.Hom.toSetoidsMor (snd F G) ≍
      _root_.CategoryTheory.TwoFibreProduct.snd
        (StackOver.Setoids.Hom.toSetoidsMor F)
        (StackOver.Setoids.Hom.toSetoidsMor G) := by
  rfl

/-- The canonical comparison isomorphism between the two projection composites
of the setoid-valued stack two-fibre product. -/
@[stacks 0434 "setoid-stack two-fibre-product comparison"]
noncomputable abbrev comparisonIso
    (F : X ⟶ S) (G : Y ⟶ S) :
    fst F G ≫ F ≅ snd F G ≫ G :=
  Bicategory.InducedBicategory.isoMk
    (StackOver.Groupoids.TwoFibreProduct.comparisonIso
      (StackOver.Setoids.Hom.toGroupoidsMor F)
      (StackOver.Setoids.Hom.toGroupoidsMor G))

/-- Forgetting thinness from the forward comparison cell recovers the groupoid-stack
comparison cell; heterogeneous equality accounts only for proof-bearing endpoints. -/
@[simp, stacks 0434 "setoid-stack two-fibre-product comparison forward readout"]
theorem comparisonIso.hom (F : X ⟶ S) (G : Y ⟶ S) :
    (comparisonIso F G).hom.hom ≍
      (StackOver.Groupoids.TwoFibreProduct.comparisonIso
        (StackOver.Setoids.Hom.toGroupoidsMor F)
        (StackOver.Setoids.Hom.toGroupoidsMor G)).hom := by
  rfl

/-- Forgetting thinness from the inverse comparison cell recovers the inverse groupoid-stack
comparison cell; heterogeneous equality accounts only for proof-bearing endpoints. -/
@[simp, stacks 0434 "setoid-stack two-fibre-product comparison inverse readout"]
theorem comparisonIso.inv (F : X ⟶ S) (G : Y ⟶ S) :
    (comparisonIso F G).inv.hom ≍
      (StackOver.Groupoids.TwoFibreProduct.comparisonIso
        (StackOver.Setoids.Hom.toGroupoidsMor F)
        (StackOver.Setoids.Hom.toGroupoidsMor G)).inv := by
  rfl

/-- The canonical pseudopullback cone of stacks in setoids. -/
@[stacks 0434 "setoid-stack two-fibre-product cone"]
noncomputable abbrev cone
    (F : X ⟶ S) (G : Y ⟶ S) :
    Bicategory.PseudoPullbackCone F G :=
  Bicategory.PseudoPullbackCone.inFull
    (IsStack.InSetoids.objectProperty J)
    (StackOver.Groupoids.TwoFibreProduct.cone
      (StackOver.Setoids.Hom.toGroupoidsMor F)
      (StackOver.Setoids.Hom.toGroupoidsMor G))
    (isFiberedInSetoids F G)

/-- The apex of the canonical setoid-valued stack cone is the explicit
two-fibre product. -/
@[simp, stacks 0434 "setoid-stack two-fibre-product cone apex readout"]
theorem cone.pt (F : X ⟶ S) (G : Y ⟶ S) :
    (cone F G).pt = apex F G := by
  rfl

/-- The first leg of the canonical setoid-valued stack cone is its first
projection. -/
@[simp, stacks 0434 "setoid-stack two-fibre-product cone first leg readout"]
theorem cone.fst (F : X ⟶ S) (G : Y ⟶ S) :
    (cone F G).fst = fst F G := by
  rfl

/-- The second leg of the canonical setoid-valued stack cone is its second
projection. -/
@[simp, stacks 0434 "setoid-stack two-fibre-product cone second leg readout"]
theorem cone.snd (F : X ⟶ S) (G : Y ⟶ S) :
    (cone F G).snd = snd F G := by
  rfl

/-- The structural cell of the canonical setoid-valued stack cone is its
comparison isomorphism. -/
@[simp, stacks 0434 "setoid-stack two-fibre-product cone comparison readout"]
theorem cone.iso (F : X ⟶ S) (G : Y ⟶ S) :
    (cone F G).iso = comparisonIso F G := by
  rfl

/-- The setoid two-fibre-product cone is a bilimit. -/
@[stacks 0434 "standard pseudo-pullback description"]
instance cone.isBilimit
    (F : X ⟶ S) (G : Y ⟶ S) :
    (cone F G).IsBilimit := by
  exact @Bicategory.PseudoPullbackCone.inFull.isBilimit
    (StackOver.Groupoids J) _ (IsStack.InSetoids.objectProperty J)
    X Y S F G
    (StackOver.Groupoids.TwoFibreProduct.cone
      (StackOver.Setoids.Hom.toGroupoidsMor F)
      (StackOver.Setoids.Hom.toGroupoidsMor G))
    (StackOver.Groupoids.TwoFibreProduct.cone.isBilimit
      (StackOver.Setoids.Hom.toGroupoidsMor F)
      (StackOver.Setoids.Hom.toGroupoidsMor G))
    (isFiberedInSetoids F G)

/- The non-`Prop` fields below are inherited from the explicit groupoid two-fibre-product owner;
`sorryAx` in the audit is confined to its membership, stack, and coherence proofs. -/

end StackOver.Setoids.TwoFibreProduct

namespace StackOver.Setoids

namespace TwoFibreProduct

open scoped BasedFunctor Pseudofunctor.StrongTrans

/- The explicit cone above uses universes closed under maxima. For existence in independent
universes, its object type embeds in the product of the two source object types: faithfulness
of the target projection makes the vertical comparison unique. Its hom types similarly embed
in products of source hom types. Resizing these two types gives a strict isomorphism over the
base, through which the explicit lifts and their componentwise uniqueness are transported. -/

section SmallCarrier

variable {X Y S : BasedCategory.{vB, w} C}

private theorem fiber_thin [S.p.Faithful] (U : C) : Quiver.IsThin (S.p.Fiber U) := by
  intro a b
  constructor
  intro f g
  apply Subtype.ext
  apply S.p.map_injective
  letI := f.property
  letI := g.property
  rw [IsHomLift.fac' S.p (𝟙 U) f.val, IsHomLift.fac' S.p (𝟙 U) g.val]

private theorem obj_pair_injective (F : X ⥤ᵇ S) (G : Y ⥤ᵇ S) [S.p.Faithful] :
    Function.Injective (fun P : (BasedCategory.PseudoPullback F G).obj =>
      (BasedCategory.PseudoPullback.fstObj P, BasedCategory.PseudoPullback.sndObj P)) := by
  intro P Q h
  rcases P with ⟨U, ⟨⟨x, hx⟩, ⟨y, hy⟩, i⟩⟩
  rcases Q with ⟨U', ⟨⟨x', hx'⟩, ⟨y', hy'⟩, i'⟩⟩
  change (x, y) = (x', y') at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  have hU : U = U' := hx.symm.trans hx'
  cases hU
  letI := fiber_thin (S := S) U
  have hi : i = i' := Subsingleton.elim _ _
  cases hi
  rfl

private theorem hom_pair_injective (F : X ⥤ᵇ S) (G : Y ⥤ᵇ S)
    (P Q : (BasedCategory.PseudoPullback F G).obj) :
    Function.Injective (fun f : P ⟶ Q =>
      (BasedCategory.PseudoPullback.fstMap f, BasedCategory.PseudoPullback.sndMap f)) := by
  intro a b h
  rcases a with ⟨ab, af, ahf, ag, ahg, ac⟩
  rcases b with ⟨bb, bf, bhf, bg, bhg, bc⟩
  change (af, ag) = (bf, bg) at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  letI := ahf
  letI := bhf
  have hab : ab = bb := by
    rw [IsHomLift.fac X.p ab af, IsHomLift.fac X.p bb af]
  cases hab
  rfl

private theorem object_small (F : X ⥤ᵇ S) (G : Y ⥤ᵇ S) [S.p.Faithful] :
    Small.{w} (BasedCategory.PseudoPullback F G).obj :=
  small_of_injective (obj_pair_injective F G)

private theorem homs_small (F : X ⥤ᵇ S) (G : Y ⥤ᵇ S) :
    LocallySmall.{vB} (BasedCategory.PseudoPullback F G).obj where
  hom_small P Q := small_of_injective (hom_pair_injective F G P Q)

/-- The two proved injections give a model in the original total-category universes.
Its inverse data come from a fully faithful functor with a proved bijection on objects. -/
private theorem small_model (F : X ⥤ᵇ S) (G : Y ⥤ᵇ S) [S.p.Faithful] :
    ∃ K : BasedCategory.{vB, w} C,
      Nonempty (BasedCategory.StrictIso K (BasedCategory.PseudoPullback F G)) := by
  let P := BasedCategory.PseudoPullback F G
  letI : Small.{w} P.obj := object_small F G
  letI : LocallySmall.{vB} P.obj := homs_small F G
  let e := (Shrink.equivalence.{w} P.obj).trans
    (ShrinkHoms.equivalence.{vB} (Shrink.{w} P.obj))
  letI : e.inverse.IsIso :=
    { bijective_obj := by
        change Function.Bijective ((equivShrink P.obj).symm : Shrink.{w} P.obj → P.obj)
        exact (equivShrink P.obj).symm.bijective }
  let K : BasedCategory.{vB, w} C := BasedCategory.ofFunctor (e.inverse ⋙ P.p)
  exact ⟨K, ⟨{ toIsoCat := e.inverse.asIsomorphism, functor_w := rfl }⟩⟩

private theorem lift_eq {D : Type*} [Category D] (p : D ⥤ C) [p.Faithful]
    {U V : C} {a b : D} (t : U ⟶ V) (f g : a ⟶ b)
    [hf : p.IsHomLift t f] [hg : p.IsHomLift t g] : f = g := by
  apply p.map_injective
  rw [IsHomLift.fac' p t f, IsHomLift.fac' p t g]

set_option backward.isDefEq.respectTransparency false in
private theorem hom_of_projections
    (F : X ⥤ᵇ S) (G : Y ⥤ᵇ S) [S.p.Faithful]
    {K A : BasedCategory.{vB, w} C} [K.p.Faithful]
    (I : K ⥤ᵇ BasedCategory.PseudoPullback F G) (hI : I.toFunctor.FullyFaithful)
    (L R : A ⥤ᵇ K)
    (α : (L ⋙ I) ⋙ BasedCategory.PseudoPullback.fst F G ⟶
      (R ⋙ I) ⋙ BasedCategory.PseudoPullback.fst F G)
    (β : (L ⋙ I) ⋙ BasedCategory.PseudoPullback.snd F G ⟶
      (R ⋙ I) ⋙ BasedCategory.PseudoPullback.snd F G) : Nonempty (L ⟶ R) := by
  let P := BasedCategory.PseudoPullback F G
  let c (a : A.obj) : I.obj (L.obj a) ⟶ I.obj (R.obj a) := by
    let Pa := I.obj (L.obj a)
    let Qa := I.obj (R.obj a)
    have hP : BasedCategory.PseudoPullback.baseObj Pa = A.p.obj a := (L ⋙ I).w_obj a
    have hQ : BasedCategory.PseudoPullback.baseObj Qa = A.p.obj a := (R ⋙ I).w_obj a
    let b := eqToHom hP ≫ eqToHom hQ.symm
    letI hαId : X.p.IsHomLift (𝟙 (A.p.obj a)) (α.toNatTrans.app a) := α.isHomLift' a
    letI hβId : Y.p.IsHomLift (𝟙 (A.p.obj a)) (β.toNatTrans.app a) := β.isHomLift' a
    have hα : X.p.IsHomLift b (α.toNatTrans.app a) := by
      simpa only [Category.id_comp] using (inferInstance : X.p.IsHomLift
        (eqToHom hP ≫ 𝟙 (A.p.obj a) ≫ eqToHom hQ.symm) (α.toNatTrans.app a))
    have hβ : Y.p.IsHomLift b (β.toNatTrans.app a) := by
      simpa only [Category.id_comp] using (inferInstance : Y.p.IsHomLift
        (eqToHom hP ≫ 𝟙 (A.p.obj a) ≫ eqToHom hQ.symm) (β.toNatTrans.app a))
    letI hαLift := hα
    letI hβLift := hβ
    letI hFα : S.p.IsHomLift b (F.map (α.toNatTrans.app a)) :=
      (BasedFunctor.isHomLift_iff F b (α.toNatTrans.app a)).mpr hα
    letI hGβ : S.p.IsHomLift b (G.map (β.toNatTrans.app a)) :=
      (BasedFunctor.isHomLift_iff G b (β.toNatTrans.app a)).mpr hβ
    letI hPa := BasedCategory.PseudoPullback.comparison.isHomLift (F := F) (G := G) Pa
    letI hQa := BasedCategory.PseudoPullback.comparison.isHomLift (F := F) (G := G) Qa
    have hleft : S.p.IsHomLift b
        (F.map (α.toNatTrans.app a) ≫ BasedCategory.PseudoPullback.comparison Qa) := by
      simpa only [Category.comp_id] using
        (@IsHomLift.comp _ _ _ _ S.p _ _ _ _ _ _ b
          (𝟙 (BasedCategory.PseudoPullback.baseObj Qa)) (F.map (α.toNatTrans.app a))
          (BasedCategory.PseudoPullback.comparison Qa) hFα hQa)
    have hright : S.p.IsHomLift b
        (BasedCategory.PseudoPullback.comparison Pa ≫ G.map (β.toNatTrans.app a)) := by
      simpa only [Category.id_comp] using
        (@IsHomLift.comp _ _ _ _ S.p _ _ _ _ _ _
          (𝟙 (BasedCategory.PseudoPullback.baseObj Pa)) b
          (BasedCategory.PseudoPullback.comparison Pa) (G.map (β.toNatTrans.app a)) hPa hGβ)
    exact BasedCategory.PseudoPullback.Hom.mk (F := F) (G := G) (P := Pa) (Q := Qa)
      b (α.toNatTrans.app a) hα (β.toNatTrans.app a) hβ
      ⟨lift_eq S.p b _ _ (hf := hleft) (hg := hright)⟩
  have hc (a : A.obj) : P.p.IsHomLift (𝟙 (A.p.obj a)) (c a) := by
    apply IsHomLift.of_fac' P.p _ _ ((L ⋙ I).w_obj a) ((R ⋙ I).w_obj a)
    change eqToHom ((L ⋙ I).w_obj a) ≫ eqToHom ((R ⋙ I).w_obj a).symm = _
    simp
  let δ (a : A.obj) := hI.preimage (c a)
  have hδ (a : A.obj) : K.p.IsHomLift (𝟙 (A.p.obj a)) (δ a) := by
    have hm : P.p.IsHomLift (𝟙 (A.p.obj a)) (I.map (δ a)) := by
      change P.p.IsHomLift (𝟙 (A.p.obj a)) (I.toFunctor.map (hI.preimage (c a)))
      rw [hI.map_preimage]
      exact hc a
    exact (BasedFunctor.isHomLift_iff I (𝟙 (A.p.obj a)) (δ a)).mp hm
  refine ⟨{ toNatTrans := { app := δ, naturality := ?_ }, isHomLift' := hδ }⟩
  intro a b f
  letI ha := hδ a
  letI hb := hδ b
  exact lift_eq K.p (A.p.map f) _ _

end SmallCarrier

universe u' v' w'

/-- In a locally thin bicategory, object lifts and componentwise cell lifts give a bilimit. -/
private theorem bilimit_of_thin
    {B : Type u'} [Bicategory.{w', v'} B]
    [∀ x y : B, Quiver.IsThin (x ⟶ y)]
    {x y z : B} {f : x ⟶ z} {g : y ⟶ z}
    (P : PseudoPullbackCone f g)
    (hlift : ∀ (T : B) (a : T ⟶ x) (b : T ⟶ y),
      (a ≫ f ≅ b ≫ g) →
        ∃ l : T ⟶ P.pt, Nonempty (l ≫ P.fst ≅ a) ∧ Nonempty (l ≫ P.snd ≅ b))
    (hhom : ∀ (T : B) (a b : T ⟶ P.pt),
      (a ≫ P.fst ⟶ b ≫ P.fst) → (a ≫ P.snd ⟶ b ≫ P.snd) → Nonempty (a ⟶ b)) :
    P.IsBilimit := by
  constructor
  intro T
  let H := P.toPseudoCone.comparison T
  letI : H.Faithful := by
    constructor
    intro a b η θ h
    exact Subsingleton.elim η θ
  letI : H.Full := by
    constructor
    intro a b η
    obtain ⟨δ⟩ := hhom T a b
      (η.as.app (LocallyDiscrete.mk Limits.WalkingCospan.left))
      (η.as.app (LocallyDiscrete.mk Limits.WalkingCospan.right))
    exact ⟨δ, Pseudofunctor.StrongTrans.homCategory.ext (fun j => Subsingleton.elim _ _)⟩
  letI : H.EssSurj := by
    constructor
    intro τ
    let left := τ.app (LocallyDiscrete.mk Limits.WalkingCospan.left)
    let right := τ.app (LocallyDiscrete.mk Limits.WalkingCospan.right)
    let sq : left ≫ f ≅ right ≫ g :=
      (τ.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inl)).symm ≪≫
        τ.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inr)
    obtain ⟨l, ⟨el⟩, ⟨er⟩⟩ := hlift T left right sq
    refine ⟨l, ⟨Pseudofunctor.StrongTrans.isoMk (fun j => ?_) (fun _ => Subsingleton.elim _ _)⟩⟩
    rcases j with ⟨(_ | (_ | _))⟩
    · exact (α_ l P.fst f).symm ≪≫ whiskerRightIso el f ≪≫
        (τ.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inl)).symm ≪≫ λ_ _
    · exact el
    · exact er
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Resize the explicit carrier and verify its universal property in the original universes. -/
private theorem small_stack_pullback
    {X Y S : StackOver.Setoids.{u, v, w, vB} J} (F : X ⟶ S) (G : Y ⟶ S) :
    HasPseudoPullback F G := by
  let f := StackOver.Setoids.Hom.toBasedFunctor F
  let g := StackOver.Setoids.Hom.toBasedFunctor G
  let P := BasedCategory.PseudoPullback f g
  obtain ⟨K, ⟨E⟩⟩ := small_model f g
  letI : Functor.IsFibered.InSetoids P.p :=
    BasedCategory.PseudoPullback.Projection.InSetoids.ofGroupoidTarget f g
  letI : IsStack.OnSite J P.p :=
    BasedCategory.PseudoPullback.isStackOnSite
      (CartesianBasedFunctor.ofTargetInGroupoids f)
      (CartesianBasedFunctor.ofTargetInGroupoids g)
  have hP : IsStack.InSetoids J P.p := inferInstance
  have hK : IsStack.InSetoids J K.p :=
    (@IsStack.InSetoids.iff_of_isEquivalence C K.obj P.obj _ K.category P.category
      J K.p P.p E.hom E.homIsEquivalence).mpr hP
  letI : Functor.IsFibered.InSetoids K.p := hK.toInSetoids
  let k : StackOver.Setoids.{u, v, w, vB} J :=
    StackOver.Setoids.ofProjectionWith J K.p hK
  let toMor {U V : StackOver.Setoids.{u, v, w, vB} J}
      (a : U.toBasedCategory ⥤ᵇ V.toBasedCategory) : U ⟶ V :=
    StackOver.Setoids.Hom.ofSetoidsMor (FiberedCategoryOver.Setoids.ofBasedFunctor a)
  let cone : PseudoPullbackCone F G :=
    { pt := k
      fst := toMor (E.hom ⋙ BasedCategory.PseudoPullback.fst f g)
      snd := toMor (E.hom ⋙ BasedCategory.PseudoPullback.snd f g)
      iso := InducedBicategory.isoMk (InducedBicategory.isoMk (InducedBicategory.isoMk
        (BasedNatIso.whiskerLeft E.hom (BasedCategory.PseudoPullback.comparisonIso f g)))) }
  letI : ∀ U V : StackOver.Setoids.{u, v, w, vB} J, Quiver.IsThin (U ⟶ V) :=
    fun U V => StackOver.Setoids.homIsThin U V
  haveI : cone.IsBilimit := by
    apply bilimit_of_thin cone
    · intro T a b e
      let lRaw := BasedCategory.PseudoPullback.lift f g
        (StackOver.Setoids.Hom.toBasedFunctor a)
        (StackOver.Setoids.Hom.toBasedFunctor b)
        (StackOver.Setoids.Hom.toBasedFunctorIso e)
      refine ⟨toMor (lRaw ⋙ E.inv), ?_, ?_⟩
      · refine ⟨InducedBicategory.isoMk (InducedBicategory.isoMk (InducedBicategory.isoMk ?_))⟩
        exact BasedNatIso.whiskerLeft lRaw
          (BasedNatIso.whiskerRight E.toQuasiInverse.counitIso
            (BasedCategory.PseudoPullback.fst f g)) ≪≫
          BasedCategory.PseudoPullback.lift.fstIso f g _ _ _
      · refine ⟨InducedBicategory.isoMk (InducedBicategory.isoMk (InducedBicategory.isoMk ?_))⟩
        exact BasedNatIso.whiskerLeft lRaw
          (BasedNatIso.whiskerRight E.toQuasiInverse.counitIso
            (BasedCategory.PseudoPullback.snd f g)) ≪≫
          BasedCategory.PseudoPullback.lift.sndIso f g _ _ _
    · intro T a b α β
      obtain ⟨η⟩ := hom_of_projections f g E.hom
        E.toIsoCat.toEquivalence.fullyFaithfulFunctor
        (StackOver.Setoids.Hom.toBasedFunctor a)
        (StackOver.Setoids.Hom.toBasedFunctor b)
        (StackOver.Setoids.Hom₂.toBasedNatTrans α)
        (StackOver.Setoids.Hom₂.toBasedNatTrans β)
      exact ⟨InducedBicategory.mkHom₂ (InducedBicategory.mkHom₂ (InducedBicategory.mkHom₂ η))⟩
  exact ⟨⟨{ cone := cone.toPseudoCone, isBilimit := inferInstance }⟩⟩

end TwoFibreProduct

/-- The bicategory of stacks in setoids over a site has pseudopullbacks. -/
@[stacks 0434 "two-fibre products of stacks in setoids"]
instance hasPseudoPullbacks : Bicategory.HasPseudoPullbacks (StackOver.Setoids J) := by
  apply Bicategory.HasPseudoPullbacks.mk
  intro X Y S F G
  exact TwoFibreProduct.small_stack_pullback F G

end StackOver.Setoids

end CategoryTheory
