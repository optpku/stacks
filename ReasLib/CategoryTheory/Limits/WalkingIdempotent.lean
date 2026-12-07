module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.SingleObj
public import Mathlib.CategoryTheory.Limits.Types.Images

/-!
# The walking idempotent

The one-object category of the multiplicative monoid `Bool` is the walking idempotent: `true` is
the identity and `false` is a freely distinguished idempotent.  Colimits of this shape detect
idempotent completeness.

For `Type`, this file gives an explicit colimit cocone whose vertex is the image of the
distinguished endomorphism.  Its carrier and structural maps are concrete; only functorial and
universal-property laws are deferred.
-/

@[expose] public section

universe u v

namespace CategoryTheory.Limits

/-- The walking-idempotent category, implemented as the one-object category of the two-element
idempotent monoid `Bool`. -/
@[stacks 09P8 "walking-idempotent category"]
abbrev WalkingIdempotent := SingleObj Bool

namespace WalkingIdempotent

/-- The unique object of `WalkingIdempotent`. -/
abbrev star : WalkingIdempotent := SingleObj.star Bool

/-- The distinguished nonidentity idempotent endomorphism of `WalkingIdempotent`. -/
abbrev idem : End star := false

/-- The walking-idempotent category is filtered. -/
@[stacks 09P8 "finite filtered walking-idempotent category"]
instance isFiltered : IsFiltered WalkingIdempotent where
  toIsFilteredOrEmpty := {
    cocone_objs := fun X Y => ⟨star, (true : X ⟶ star), (true : Y ⟶ star), trivial⟩
    cocone_maps := by
      intro X Y f g
      exact ⟨Y, (false : Y ⟶ Y), by cases f <;> cases g <;> rfl⟩ }
  nonempty := ⟨star⟩
/- Proof strategy: define `IsFiltered.cocone_objs` using `star` and identity maps, and define
`IsFiltered.cocone_maps` using `idem`; after `SingleObj.comp_as_mul`, the four Boolean cases are
equal because `false` is absorbing. The object `star` supplies nonemptiness. -/

/-- A category is idempotent complete exactly when it admits colimits of walking-idempotent
diagrams. -/
@[stacks 09P8 "idempotent completeness via walking-idempotent colimits"]
theorem isIdempotentComplete_iff_hasColimitsOfShape
    (C : Type u) [Category.{v} C] :
    IsIdempotentComplete C ↔ HasColimitsOfShape WalkingIdempotent C := by
  constructor
  · intro h
    letI := h
    refine ⟨fun M => ?_⟩
    have hp : M.map idem ≫ M.map idem = M.map idem := by
      rw [← M.map_comp, SingleObj.comp_as_mul]
      rfl
    obtain ⟨Y, i, e, hi, he⟩ :=
      IsIdempotentComplete.idempotents_split (M.obj star) (M.map idem) hp
    let s : Cocone M := {
      pt := Y
      ι := SingleObj.natTrans e (by
        intro a
        cases a
        · change M.map idem ≫ e = e ≫ 𝟙 Y
          rw [← he, Category.assoc, hi]
        · change M.map (𝟙 star) ≫ e = e ≫ 𝟙 Y
          rw [M.map_id, Category.id_comp, Category.comp_id]) }
    apply HasColimit.mk
    refine ⟨s, ?_⟩
    refine {
      desc := fun t => i ≫ t.ι.app star
      fac := ?_
      uniq := ?_ }
    · intro t j
      cases j
      change e ≫ (i ≫ t.ι.app star) = t.ι.app star
      rw [← Category.assoc, he]
      exact t.w idem
    · intro t m hm
      have hm' : e ≫ m = t.ι.app star := hm star
      rw [← hm', ← Category.assoc, hi, Category.id_comp]
  · intro h
    letI := h
    refine ⟨fun X p hp => ?_⟩
    let M : WalkingIdempotent ⥤ C := {
      obj := fun _ => X
      map := fun a => match a with
        | false => p
        | true => 𝟙 X
      map_id := fun _ => rfl
      map_comp := by
        intro _ _ _ a b
        cases a <;> cases b
        · exact hp.symm
        · exact (Category.comp_id p).symm
        · exact (Category.id_comp p).symm
        · exact (Category.id_comp (𝟙 X)).symm }
    let s : Cocone M := {
      pt := X
      ι := SingleObj.natTrans p (by
        intro a
        cases a
        · change p ≫ p = p ≫ 𝟙 X
          rw [hp, Category.comp_id]
        · change (𝟙 X) ≫ p = p ≫ 𝟙 X
          rw [Category.id_comp, Category.comp_id]) }
    refine ⟨colimit M, colimit.desc M s, colimit.ι M star, ?_, ?_⟩
    · apply colimit.hom_ext
      intro j
      cases j
      rw [← Category.assoc, colimit.ι_desc]
      change p ≫ colimit.ι M star = colimit.ι M star ≫ 𝟙 (colimit M)
      rw [Category.comp_id]
      exact colimit.w M idem
    · exact colimit.ι_desc s star
/- Proof strategy: forward, split `M.map idem`; the retraction from `M.obj star` is the cocone leg,
and the section followed by an arbitrary cocone leg is its universal descent. Conversely, encode
an arbitrary idempotent `p : End X` as a walking-idempotent diagram. Its colimit leg `q : X ⟶ L`
and the descent `d : L ⟶ X` induced by the cocone with leg `p` satisfy `q ≫ d = p`; colimit
uniqueness and `p ≫ q = q` give `d ≫ q = 𝟙 L`. -/

variable (M : WalkingIdempotent ⥤ Type u)

/-- The image of the distinguished arrow under a walking-idempotent diagram is idempotent. -/
@[stacks 09P8 "diagram endomorphism attached to the idempotent arrow"]
theorem map_idem : M.map idem ≫ M.map idem = M.map idem := by
  rw [← M.map_comp, SingleObj.comp_as_mul]
  rfl
/- Proof strategy: rewrite the left side with `Functor.map_comp`, then use
`SingleObj.comp_as_mul` and `BooleanRing.mul_self false` to identify `idem ≫ idem` with `idem`. -/

/-- Naturality of the range factorization used in the image cocone. -/
theorem imageCocone_naturality (a : Bool) :
    M.map (a : End star) ≫ (Types.monoFactorisation (M.map idem)).e =
      (Types.monoFactorisation (M.map idem)).e ≫
        ((Functor.const WalkingIdempotent).obj (Types.Image (M.map idem))).map
          (X := star) (Y := star) (a : End star) := by
  cases a
  · apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change M.map false (M.map false x) = M.map false x
    simpa using congrArg (fun f => f x) (map_idem M)
  · apply ConcreteCategory.hom_ext
    intro x
    change (Types.monoFactorisation (M.map idem)).e (M.map true x) =
      (Types.monoFactorisation (M.map idem)).e x
    have hmap : M.map true = 𝟙 (M.obj star) := by
      change M.map (𝟙 star) = 𝟙 (M.obj star)
      exact M.map_id star
    rw [hmap]
    rfl
/- Proof strategy: split `a : Bool`; for `true`, use `M.map_id`, and for `false`, use
`map_idem M`. In both cases reduce the range-factorization map and the constant functor map. -/

/-- The cocone from a walking-idempotent diagram to the image of its distinguished
endomorphism. -/
def imageCocone : Cocone M where
  pt := Types.Image (M.map idem)
  ι := SingleObj.natTrans
    (Types.monoFactorisation (M.map idem)).e
    (imageCocone_naturality M)

/-- The vertex of the image cocone is the range of the distinguished idempotent. -/
@[simp]
theorem imageCocone_pt :
    (imageCocone M).pt = Types.Image (M.map idem) := rfl
/- Proof strategy: unfold `imageCocone`. -/

/-- The unique leg of the image cocone is the canonical range-factorization map. -/
@[simp]
theorem imageCocone_ι_app_star :
    (imageCocone M).ι.app star = (Types.monoFactorisation (M.map idem)).e := rfl
/- Proof strategy: unfold `imageCocone` and use the component formula for
`SingleObj.natTrans`. -/

/-- The explicit descent map from the image cocone to any other cocone. -/
def imageDesc (s : Cocone M) : Types.Image (M.map idem) ⟶ s.pt :=
  ↾fun x ↦ s.ι.app star x.1

/-- Evaluation of the explicit image descent map. -/
@[simp]
theorem imageDesc_apply (s : Cocone M) (x : Types.Image (M.map idem)) :
    imageDesc M s x = s.ι.app star x.1 := rfl
/- Proof strategy: unfold `imageDesc`. -/

/-- The image descent map factors the image cocone legs. -/
theorem imageDesc_fac (s : Cocone M) (j : WalkingIdempotent) :
    (imageCocone M).ι.app j ≫ imageDesc M s = s.ι.app j := by
  cases j
  apply ConcreteCategory.hom_ext
  intro x
  change s.ι.app star (M.map idem x) = s.ι.app star x
  have h := congrArg (fun f : M.obj star ⟶ s.pt => f x) (s.w idem)
  change s.ι.app star (M.map idem x) = s.ι.app star x at h
  exact h
/- Proof strategy: eliminate the unique object `j`, use the cocone relation `s.w idem`, and
evaluate the range-factorization map. The remaining pointwise equality says that a cocone leg is
constant along `M.map idem`. -/

/-- The image descent map is the unique map compatible with all cocone legs. -/
theorem imageDesc_uniq (s : Cocone M) (m : Types.Image (M.map idem) ⟶ s.pt)
    (hm : ∀ j, (imageCocone M).ι.app j ≫ m = s.ι.app j) :
    m = imageDesc M s := by
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨y, hy⟩ := x.property
  have h := congrArg (fun f : M.obj star ⟶ s.pt => f y) (hm star)
  change m ⟨M.map idem y, ⟨y, rfl⟩⟩ = s.ι.app star y at h
  have hco := congrArg (fun f : M.obj star ⟶ s.pt => f y) (s.w idem)
  change s.ι.app star (M.map idem y) = s.ι.app star y at hco
  have hx : x = ⟨M.map idem y, ⟨y, rfl⟩⟩ := Subtype.ext hy.symm
  rw [hx]
  exact h.trans hco.symm
/- Proof strategy: use extensionality on the image subtype. Represent each image element as
`M.map idem x`, apply `hm` at `star`, and use `map_idem M`. -/

/-- The explicit image cocone is universal. Its descent morphism is concrete; only its laws are
supplied by the preceding proposition-valued helpers. -/
def imageIsColimit : IsColimit (imageCocone M) where
  desc := imageDesc M
  fac := imageDesc_fac M
  uniq := imageDesc_uniq M

/-- The colimit cocone of a `Type`-valued walking-idempotent diagram whose vertex is the image of
the distinguished idempotent. -/
@[stacks 09P8 "walking-idempotent colimit as the idempotent image"]
def imageColimitCocone : ColimitCocone M where
  cocone := imageCocone M
  isColimit := imageIsColimit M

/-- The canonical isomorphism from the abstract colimit to the image of `M.map idem`. -/
noncomputable def colimitIsoImage :
    colimit M ≅ Types.Image (M.map idem) :=
  colimit.isoColimitCocone (imageColimitCocone M)

/-- The canonical colimit comparison sends the unique colimit injection to the range
factorization of the distinguished idempotent. -/
@[simp]
theorem colimit_ι_comp_colimitIsoImage_hom :
    colimit.ι M star ≫ (colimitIsoImage M).hom =
      (Types.monoFactorisation (M.map idem)).e := by
  exact colimit.isoColimitCocone_ι_hom (imageColimitCocone M) star
/- Proof strategy: apply `colimit.isoColimitCocone_ι_hom` and unfold `imageColimitCocone`. -/

/-- The regular Bool action, whose distinguished endomorphism is the constant-false map. -/
def regularDiagram : WalkingIdempotent ⥤ Type :=
  SingleObj.functor
    ((TypeCat.endEquiv Bool).toMonoidHom.comp
      (MulAction.toEndHom : Bool →* Function.End Bool))

/-- The regular Bool-action diagram is a finite filtered colimit whose canonical map from its only
stage is not an isomorphism. -/
@[stacks 09P8 "finite filtered colimit not equal to its only stage"]
theorem regularDiagram_colimitι_not_isIso :
    ¬ IsIso (colimit.ι regularDiagram star) := by
  intro h
  letI := h
  have hi : IsIso (colimit.ι regularDiagram star ≫
      (colimitIsoImage regularDiagram).hom) := inferInstance
  haveI : IsIso ((Types.monoFactorisation (regularDiagram.map idem)).e) := by
    rw [← colimit_ι_comp_colimitIsoImage_hom regularDiagram]
    exact hi
  have hinj : Function.Injective (Types.monoFactorisation (regularDiagram.map idem)).e :=
    (isIso_iff_bijective _).mp inferInstance |>.1
  have heq : (Types.monoFactorisation (regularDiagram.map idem)).e true =
      (Types.monoFactorisation (regularDiagram.map idem)).e false := by
    rfl
  exact Bool.noConfusion (hinj heq)
/- Proof strategy: compose the colimit injection with `colimitIsoImage` and use
`colimit_ι_comp_colimitIsoImage_hom` to identify it with the range factorization of left
multiplication by `false`. That function sends both Boolean values to `false`, contradicting
bijectivity. -/

end WalkingIdempotent

end CategoryTheory.Limits
