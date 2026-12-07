module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids.Size
public import ReasLib.CategoryTheory.Fibered.Groupoids.SliceBaseChange

/-!
# Categories fibred in groupoids representable by algebraic spaces

Representability identifies a groupoid fibration with an algebraic space.
Relative representability includes the projection triangle of every slice base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry

open AlgebraicSpace

namespace GroupoidsOver.Representability

universe w v

/-- Object representability through an explicitly supplied realization of algebraic spaces.
The realization is a parameter, so the ordinary and universe-resized facades share this owner
without selecting a model from an existence proof. -/
def IsRepresentableByAlgebraicSpace {S : Scheme.{u}}
    (space : AlgebraicSpace S →
      Groupoids.{u + 1, u, max w (max (u + 1) v), max u v} (Over S)) :
    ObjectProperty (Groupoids.{u + 1, u, max w (max (u + 1) v), max u v} (Over S)) :=
  fun X ↦ ∃ F : AlgebraicSpace S, Nonempty (X ≌ space F)

/-- The common representability test, with explicit canonical realizations of
scheme slices and algebraic spaces. The total object and Hom universes may both
be enlarged. Passing these realizations explicitly lets the ordinary and
`ULiftHom` presentations share the predicate without choosing a small model. -/
def RepresentsBaseChange {S : Scheme.{u}}
    (slice : Over S → Groupoids.{u + 1, u, max w (max (u + 1) v), max u v} (Over S))
    (space : AlgebraicSpace S →
      Groupoids.{u + 1, u, max w (max (u + 1) v), max u v} (Over S))
    (map : ∀ {F G : AlgebraicSpace S}, (F ⟶ G) → (space F ⟶ space G))
    (comparison : ∀ U : Over S, space (ofOver U) ≌ slice U)
    {X Y : Groupoids.{u + 1, u, max w (max (u + 1) v), max u v} (Over S)}
    (f : X ⟶ Y) {U : Over S} (y : slice U ⟶ Y) (Fy : AlgebraicSpace S)
    (fy : Fy ⟶ ofOver U) : Prop :=
  ∃ e : TwoFibreProduct.apex.{u + 1, u, w, v} y f ≌ space Fy,
    Nonempty (e.hom ≫ map fy ≫ (comparison U).hom ≅
      TwoFibreProduct.fst.{u + 1, u, w, v} y f)

variable {S : Scheme.{u}}
    (slice : Over S → Groupoids.{u + 1, u, max w (max (u + 1) v), max u v} (Over S))
    (space : AlgebraicSpace S →
      Groupoids.{u + 1, u, max w (max (u + 1) v), max u v} (Over S))
    (map : ∀ {F G : AlgebraicSpace S}, (F ⟶ G) → (space F ⟶ space G))
    (comparison : ∀ U : Over S, space (ofOver U) ≌ slice U)

/-- Existence of a representation, including its projection triangle, for every
scheme-slice test. This is shared by all total-universe presentations. -/
def relativelyRepresentableByAlgebraicSpaces :
    MorphismProperty
      (Groupoids.{u + 1, u, max w (max (u + 1) v), max u v} (Over S)) :=
  fun _ Y f ↦ ∀ ⦃U : Over S⦄ (y : slice U ⟶ Y),
    ∃ (Fy : AlgebraicSpace S) (fy : Fy ⟶ ofOver U),
      RepresentsBaseChange.{u, w, v} slice space map comparison f y Fy fy

/-- Test a property on every supplied representing projection. No representing object is chosen. -/
def has (P : MorphismProperty (AlgebraicSpace S))
    {X Y : Groupoids.{u + 1, u, max w (max (u + 1) v), max u v} (Over S)}
    (f : X ⟶ Y) : Prop :=
  ∀ ⦃U : Over S⦄ (y : slice U ⟶ Y) (Fy : AlgebraicSpace S)
    (fy : Fy ⟶ ofOver U),
    RepresentsBaseChange.{u, w, v} slice space map comparison f y Fy fy → P fy

/-- A representable morphism with a property on every representing projection.
Representability is a separate field, so this class cannot hold vacuously when
a scheme-slice test has no model. No representative is selected. -/
class HasProperty (P : MorphismProperty (AlgebraicSpace S))
    {X Y : Groupoids.{u + 1, u, max w (max (u + 1) v), max u v} (Over S)}
    (f : X ⟶ Y) : Prop where
  representable : relativelyRepresentableByAlgebraicSpaces.{u, w, v} slice space map comparison f
  of_represents : ∀ ⦃U : Over S⦄ (y : slice U ⟶ Y)
    (Fy : AlgebraicSpace S) (fy : Fy ⟶ ofOver U),
    RepresentsBaseChange.{u, w, v} slice space map comparison f y Fy fy → P fy

end GroupoidsOver.Representability

/-- A category fibred in groupoids over `(Sch/S)_fppf` is representable by an
algebraic space over `S` when it is equivalent to the Grothendieck construction
of some algebraic space over `S`. -/
def IsRepresentableByAlgebraicSpace {S : Scheme.{u}} :
    ObjectProperty (GroupoidsOver S) :=
  GroupoidsOver.Representability.IsRepresentableByAlgebraicSpace.{u, u + 1, u}
    AlgebraicSpace.toGroupoids

/-- A representing algebraic space selected from a supplied representability witness. -/
noncomputable def IsRepresentableByAlgebraicSpace.representingSpace
    {S : Scheme.{u}} {Y : GroupoidsOver S} (hY : IsRepresentableByAlgebraicSpace Y) :
    AlgebraicSpace S := Classical.choose hY

/-- The equivalence supplied by the selected representation of a groupoid fibration. -/
noncomputable def IsRepresentableByAlgebraicSpace.representingEquiv
    {S : Scheme.{u}} {Y : GroupoidsOver S} (hY : IsRepresentableByAlgebraicSpace Y) :
    Y ≌ hY.representingSpace.toGroupoids := Classical.choice (Classical.choose_spec hY)

/-- The selected representing space presents the original groupoid fibration. -/
theorem IsRepresentableByAlgebraicSpace.representingSpace_spec
    {S : Scheme.{u}} {Y : GroupoidsOver S} (hY : IsRepresentableByAlgebraicSpace Y) :
    Nonempty (Y ≌ hY.representingSpace.toGroupoids) := ⟨hY.representingEquiv⟩

/-- Representability by an algebraic space is equivalent to the existence of an
algebraic space and a bicategorical equivalence to its groupoid fibration. -/
theorem IsRepresentableByAlgebraicSpace.iff_exists_equivalence
    {S : Scheme.{u}} (X : GroupoidsOver S) :
    IsRepresentableByAlgebraicSpace X ↔
      ∃ F : AlgebraicSpace S, Nonempty (X ≌ F.toGroupoids) := Iff.rfl

/-- The groupoid fibration of an algebraic space is representable by that
algebraic space. -/
theorem IsRepresentableByAlgebraicSpace.of_toGroupoids
    {S : Scheme.{u}} (F : AlgebraicSpace S) :
    IsRepresentableByAlgebraicSpace F.toGroupoids := ⟨F, ⟨Bicategory.Equivalence.id _⟩⟩

/-- A slice 2-fibre product of `f` along `y : GroupoidsOver.slice U ⟶ Y` is
represented by an algebraic space `Fy` over `S` with structure morphism
`fy : Fy ⟶ ofOver U` when the apex is equivalent to `Fy.toGroupoids` and the
projection triangle identifies `toGroupoids.map fy` with `TwoFibreProduct.fst`
along `ofOverSliceEquiv`. -/
def RepresentsBaseChange {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y)
    {U : Over S} (y : GroupoidsOver.slice U ⟶ Y) (Fy : AlgebraicSpace S)
    (fy : Fy ⟶ ofOver U) : Prop :=
  GroupoidsOver.Representability.RepresentsBaseChange.{u, u + 1, u}
    GroupoidsOver.slice AlgebraicSpace.toGroupoids
    (fun f ↦ AlgebraicSpace.toGroupoids.map f) AlgebraicSpace.ofOverSliceEquiv f y Fy fy

/-- A representing algebraic space is equivalent to the slice 2-fibre product. -/
theorem RepresentsBaseChange.apex_equivalence {S : Scheme.{u}}
    {X Y : GroupoidsOver S} {f : X ⟶ Y} {U : Over S}
    {y : GroupoidsOver.slice U ⟶ Y} {Fy : AlgebraicSpace S} {fy : Fy ⟶ ofOver U}
    (h : RepresentsBaseChange f y Fy fy) :
    Nonempty (TwoFibreProduct.apex.{u + 1, u, u + 1, u} y f ≌ Fy.toGroupoids) :=
  let ⟨e, _⟩ := h
  ⟨e⟩

/-- The structure morphism of a representing algebraic space recovers the
projection of the slice 2-fibre product along `ofOverSliceEquiv`. -/
theorem RepresentsBaseChange.projection_triangle {S : Scheme.{u}}
    {X Y : GroupoidsOver S} {f : X ⟶ Y} {U : Over S}
    {y : GroupoidsOver.slice U ⟶ Y} {Fy : AlgebraicSpace S} {fy : Fy ⟶ ofOver U}
    (h : RepresentsBaseChange f y Fy fy) :
    ∃ e : TwoFibreProduct.apex.{u + 1, u, u + 1, u} y f ≌ Fy.toGroupoids,
      Nonempty
        (e.hom ≫ toGroupoids.map fy ≫ (ofOverSliceEquiv U).hom ≅
          TwoFibreProduct.fst.{u + 1, u, u + 1, u} y f) := h

/-- A 1-morphism of categories fibred in groupoids over `(Sch/S)_fppf` is
representable by algebraic spaces when every base change along a morphism from a
canonical slice is representable by an algebraic space over `S`. -/
def relativelyRepresentableByAlgebraicSpaces {S : Scheme.{u}} :
    MorphismProperty (GroupoidsOver S) :=
  GroupoidsOver.Representability.relativelyRepresentableByAlgebraicSpaces.{u, u + 1, u}
    GroupoidsOver.slice AlgebraicSpace.toGroupoids
    (fun f ↦ AlgebraicSpace.toGroupoids.map f) AlgebraicSpace.ofOverSliceEquiv

/-- Relative representability by algebraic spaces means every slice base change
is represented by an algebraic space over `S`. -/
theorem relativelyRepresentableByAlgebraicSpaces.iff {S : Scheme.{u}}
    {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    relativelyRepresentableByAlgebraicSpaces f ↔
      ∀ ⦃U : Over S⦄ (y : GroupoidsOver.slice U ⟶ Y),
        ∃ (Fy : AlgebraicSpace S) (fy : Fy ⟶ ofOver U),
          RepresentsBaseChange f y Fy fy := Iff.rfl

/-- A relatively representable 1-morphism has a representing algebraic space for
every slice test. -/
theorem relativelyRepresentableByAlgebraicSpaces.exists_represents {S : Scheme.{u}}
    {X Y : GroupoidsOver S} {f : X ⟶ Y}
    (hf : relativelyRepresentableByAlgebraicSpaces f) {U : Over S}
    (y : GroupoidsOver.slice U ⟶ Y) :
    ∃ (Fy : AlgebraicSpace S) (fy : Fy ⟶ ofOver U),
      RepresentsBaseChange f y Fy fy := hf y

/-- Relative representability by algebraic spaces follows from a representing
algebraic space for every slice test. -/
theorem relativelyRepresentableByAlgebraicSpaces.of_represents {S : Scheme.{u}}
    {X Y : GroupoidsOver S} {f : X ⟶ Y}
    (h : ∀ ⦃U : Over S⦄ (y : GroupoidsOver.slice U ⟶ Y),
      ∃ (Fy : AlgebraicSpace S) (fy : Fy ⟶ ofOver U),
        RepresentsBaseChange f y Fy fy) :
    relativelyRepresentableByAlgebraicSpaces f := h

namespace GroupoidsOverOfSize

universe w v

namespace RepBC

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped BasedFunctor
open BasedCategory

/-- Resize an ordinary groupoid fibration into the chosen capacities. -/
abbrev lift {S : Scheme.{u}} (X : GroupoidsOver S) : GroupoidsOverOfSize.{u, w, v} S :=
  UniverseLift.lift.{u + 1, u, u + 1, u, max (u + 1) (max w v), max u v} X

/-- The capacity lift of an ordinary morphism uses down/map/up. -/
abbrev map {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    lift.{u, w, v} X ⟶ lift.{u, w, v} Y :=
  UniverseLift.liftMap f

/-- Decode a morphism between the canonical lifts, retaining its given object and arrow maps. -/
def downMap {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : lift.{u, w, v} X ⟶ lift.{u, w, v} Y) : X ⟶ Y :=
  FiberedCategoryOver.Groupoids.ofBasedFunctor
    (UniverseLift.up X.toBasedCategory ⋙ f.hom ⋙ UniverseLift.down Y.toBasedCategory)

@[simp] theorem map_downMap {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : lift.{u, w, v} X ⟶ lift.{u, w, v} Y) : map (downMap f) = f := rfl

@[simp] theorem downMap_map {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    downMap (map.{u, w, v} f) = f := rfl

variable {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y)
    {U : Over S} (y : GroupoidsOver.slice U ⟶ Y)

private def apexUpObj (P : (TwoFibreProduct.apex.{u + 1, u, u + 1, u} y f).1.obj) :
    (TwoFibreProduct.apex.{u + 1, u, w, v} (map.{u, w, v} y) (map.{u, w, v} f)).1.obj :=
  PseudoPullback.mk (map y).hom (map f).hom (PseudoPullback.baseObj P)
    { fst := ⟨(UniverseLift.up (GroupoidsOver.slice U).toBasedCategory).obj
        (PseudoPullback.fstObj P),
        (PseudoPullback.fiberObj P).fst.2⟩
      snd := ⟨(UniverseLift.up X.toBasedCategory).obj (PseudoPullback.sndObj P),
        (PseudoPullback.fiberObj P).snd.2⟩
      iso := ((UniverseLift.up Y.toBasedCategory).fiberFunctor
        (PseudoPullback.baseObj P)).mapIso (PseudoPullback.fiberObj P).iso }

/-- The forward apex comparison wraps both component objects and arrows, and
wraps the stored comparison isomorphism. Its common base is unchanged. -/
def apexUp :
    (TwoFibreProduct.apex.{u + 1, u, u + 1, u} y f).1 ⥤ᵇ
      (TwoFibreProduct.apex.{u + 1, u, w, v} (map.{u, w, v} y) (map.{u, w, v} f)).1 where
  obj := apexUpObj f y
  map := fun {P Q} φ => PseudoPullback.Hom.mk
    (PseudoPullback.baseMap (F := y.hom) (G := f.hom) (P := P) (Q := Q) φ)
    (ULift.up (PseudoPullback.fstMap (F := y.hom) (G := f.hom) φ))
    (@BasedFunctor.preserves_isHomLift _ _ _ _
      (UniverseLift.up (GroupoidsOver.slice U).toBasedCategory) _ _ _ _ _ _
      (PseudoPullback.fstMap.isHomLift (F := y.hom) (G := f.hom) φ))
    (ULift.up (PseudoPullback.sndMap (F := y.hom) (G := f.hom) φ))
    (@BasedFunctor.preserves_isHomLift _ _ _ _
      (UniverseLift.up X.toBasedCategory) _ _ _ _ _ _
      (PseudoPullback.sndMap.isHomLift (F := y.hom) (G := f.hom) φ))
    ⟨ULift.ext _ _ (PseudoPullback.comm (F := y.hom) (G := f.hom) (P := P) (Q := Q) φ).w⟩
  map_id := by
    intro P
    apply PseudoPullback.hom_ext <;> rfl
  map_comp := by
    intro P Q R φ ψ
    apply PseudoPullback.hom_ext <;> rfl
  w := rfl

private def apexDownObj
    (P : (TwoFibreProduct.apex.{u + 1, u, w, v} (map.{u, w, v} y) (map.{u, w, v} f)).1.obj) :
    (TwoFibreProduct.apex.{u + 1, u, u + 1, u} y f).1.obj :=
  PseudoPullback.mk y.hom f.hom (PseudoPullback.baseObj P)
    { fst := ⟨(UniverseLift.down (GroupoidsOver.slice U).toBasedCategory).obj
        (PseudoPullback.fstObj P),
        (PseudoPullback.fiberObj P).fst.2⟩
      snd := ⟨(UniverseLift.down X.toBasedCategory).obj (PseudoPullback.sndObj P),
        (PseudoPullback.fiberObj P).snd.2⟩
      iso := ((UniverseLift.down Y.toBasedCategory).fiberFunctor
        (PseudoPullback.baseObj P)).mapIso (PseudoPullback.fiberObj P).iso }

/-- The inverse apex comparison removes the two wrappers componentwise. -/
def apexDown :
    (TwoFibreProduct.apex.{u + 1, u, w, v} (map.{u, w, v} y) (map.{u, w, v} f)).1 ⥤ᵇ
      (TwoFibreProduct.apex.{u + 1, u, u + 1, u} y f).1 where
  obj := apexDownObj f y
  map := fun {P Q} φ => PseudoPullback.Hom.mk
    (PseudoPullback.baseMap (F := (map.{u, w, v} y).hom)
      (G := (map.{u, w, v} f).hom) (P := P) (Q := Q) φ)
    (PseudoPullback.fstMap (F := (map.{u, w, v} y).hom)
      (G := (map.{u, w, v} f).hom) φ).down
    (@BasedFunctor.preserves_isHomLift _ _ _ _
      (UniverseLift.down (GroupoidsOver.slice U).toBasedCategory) _ _ _ _ _ _
      (PseudoPullback.fstMap.isHomLift (F := (map.{u, w, v} y).hom)
        (G := (map.{u, w, v} f).hom) φ))
    (PseudoPullback.sndMap (F := (map.{u, w, v} y).hom)
      (G := (map.{u, w, v} f).hom) φ).down
    (@BasedFunctor.preserves_isHomLift _ _ _ _
      (UniverseLift.down X.toBasedCategory) _ _ _ _ _ _
      (PseudoPullback.sndMap.isHomLift (F := (map.{u, w, v} y).hom)
        (G := (map.{u, w, v} f).hom) φ))
    ⟨congrArg ULift.down (PseudoPullback.comm (F := (map.{u, w, v} y).hom)
      (G := (map.{u, w, v} f).hom) (P := P) (Q := Q) φ).w⟩
  map_id := by
    intro P
    apply PseudoPullback.hom_ext <;> rfl
  map_comp := by
    intro P Q R φ ψ
    apply PseudoPullback.hom_ext <;> rfl
  w := rfl

/-- Explicit inverse data for capacity change of the actual slice base-change apex.
The unit and counit are identities: neither inverse is extracted from an equivalence proof. -/
def apexComparison : BasedFunctor.QuasiInverse (apexUp.{u, w, v} f y) where
  inverse := apexDown f y
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The forward apex comparison commutes strictly with the first projection. -/
theorem apexUp_fst :
    apexUp.{u, w, v} f y ⋙ (TwoFibreProduct.fst.{u + 1, u, w, v} (map y) (map f)).hom =
      (TwoFibreProduct.fst.{u + 1, u, u + 1, u} y f).hom ⋙ sliceFromOld.{u, w, v} U := rfl

/-- The inverse apex comparison commutes strictly with the first projection. -/
theorem apexDown_fst :
    apexDown.{u, w, v} f y ⋙ (TwoFibreProduct.fst.{u + 1, u, u + 1, u} y f).hom =
      (TwoFibreProduct.fst.{u + 1, u, w, v} (map y) (map f)).hom ⋙ sliceToOld.{u, w, v} U := rfl

end RepBC

/-- Representability at independent object and Hom capacities, using the canonical
category-of-elements realization of algebraic spaces. -/
abbrev IsRepresentableByAlgebraicSpace {S : Scheme.{u}} :
    ObjectProperty (GroupoidsOverOfSize.{u, w, v} S) :=
  GroupoidsOver.Representability.IsRepresentableByAlgebraicSpace.{u, w, v}
    toGroupoids

/-- A representation of a slice base change at the chosen capacities includes its
projection to the test scheme. Both realizations and the scheme comparison are canonical. -/
abbrev RepresentsBaseChange {S : Scheme.{u}}
    {X Y : GroupoidsOverOfSize.{u, w, v} S} (f : X ⟶ Y)
    {U : Over S} (y : slice.{u, w, v} U ⟶ Y) (Fy : AlgebraicSpace S)
    (fy : Fy ⟶ ofOver U) : Prop :=
  GroupoidsOver.Representability.RepresentsBaseChange.{u, w, v}
    slice toGroupoids (fun f ↦ toGroupoids.map f) ofOverSliceEquiv f y Fy fy

/-- The projection triangle is part of the witness, with no choice of an equivalence. -/
theorem RepresentsBaseChange.projection_triangle {S : Scheme.{u}}
    {X Y : GroupoidsOverOfSize.{u, w, v} S} {f : X ⟶ Y} {U : Over S}
    {y : slice.{u, w, v} U ⟶ Y} {Fy : AlgebraicSpace S} {fy : Fy ⟶ ofOver U}
    (h : RepresentsBaseChange f y Fy fy) :
    ∃ e : TwoFibreProduct.apex.{u + 1, u, w, v} y f ≌ toGroupoids.{u, w, v} Fy,
      Nonempty (e.hom ≫ toGroupoids.map fy ≫ (ofOverSliceEquiv U).hom ≅
        TwoFibreProduct.fst.{u + 1, u, w, v} y f) := h

/-- Raising the capacities retains the supplied representing space and its projection.
The representing equivalence is the explicit down/equivalence/up composite. -/
theorem RepresentsBaseChange.up {S : Scheme.{u}}
    {X Y : GroupoidsOver S} {f : X ⟶ Y} {U : Over S}
    {y : GroupoidsOver.slice U ⟶ Y} {Fy : AlgebraicSpace S} {fy : Fy ⟶ ofOver U}
    (h : AlgebraicGeometry.RepresentsBaseChange f y Fy fy) :
    RepresentsBaseChange (RepBC.map.{u, w, v} f) (RepBC.map.{u, w, v} y) Fy fy := by
  obtain ⟨e, ⟨t⟩⟩ := h
  let q : BasedFunctor.QuasiInverse e.hom.hom :=
    { inverse := e.inv.hom
      unitIso := Bicategory.InducedBicategory.Iso.toAmbient e.unit
      counitIso := Bicategory.InducedBicategory.Iso.toAmbient e.counit }
  let e' : TwoFibreProduct.apex (RepBC.map.{u, w, v} y) (RepBC.map.{u, w, v} f) ≌
      toGroupoids.{u, w, v} Fy := UniverseLift.equivalence
    (((RepBC.apexComparison.{u, w, v} f y).symm.trans q).trans
      (spaceComparison.{u, w, v} Fy))
  refine ⟨e', ⟨?_⟩⟩
  exact Bicategory.InducedBicategory.isoMk
    (BasedNatIso.whiskerRight
      (BasedNatIso.whiskerLeft (RepBC.apexDown.{u, w, v} f y)
        (Bicategory.InducedBicategory.Iso.toAmbient t))
      (sliceFromOld.{u, w, v} U))

/-- Lowering the canonical capacity lift retains the representing space and projection.
The equivalence uses the given inverse data and the explicit up/down comparisons. -/
theorem RepresentsBaseChange.down {S : Scheme.{u}}
    {X Y : GroupoidsOver S} {f : X ⟶ Y} {U : Over S}
    {y : GroupoidsOver.slice U ⟶ Y} {Fy : AlgebraicSpace S} {fy : Fy ⟶ ofOver U}
    (h : RepresentsBaseChange
      (RepBC.map.{u, w, v} f) (RepBC.map.{u, w, v} y) Fy fy) :
    AlgebraicGeometry.RepresentsBaseChange f y Fy fy := by
  obtain ⟨e, ⟨t⟩⟩ := h
  let q : BasedFunctor.QuasiInverse e.hom.hom :=
    { inverse := e.inv.hom
      unitIso := Bicategory.InducedBicategory.Iso.toAmbient e.unit
      counitIso := Bicategory.InducedBicategory.Iso.toAmbient e.counit }
  let e' : TwoFibreProduct.apex y f ≌ Fy.toGroupoids := UniverseLift.equivalence
    (((RepBC.apexComparison.{u, w, v} f y).trans q).trans
      (spaceComparison.{u, w, v} Fy).symm)
  refine ⟨e', ⟨?_⟩⟩
  exact Bicategory.InducedBicategory.isoMk
    (BasedNatIso.whiskerRight
      (BasedNatIso.whiskerLeft (RepBC.apexUp.{u, w, v} f y)
        (Bicategory.InducedBicategory.Iso.toAmbient t))
      (sliceToOld.{u, w, v} U))

/-- Capacity transport preserves the full base-change witness, including its triangle. -/
theorem RepresentsBaseChange.up_iff {S : Scheme.{u}}
    {X Y : GroupoidsOver S} {f : X ⟶ Y} {U : Over S}
    {y : GroupoidsOver.slice U ⟶ Y} {Fy : AlgebraicSpace S} {fy : Fy ⟶ ofOver U} :
    RepresentsBaseChange (RepBC.map.{u, w, v} f) (RepBC.map.{u, w, v} y) Fy fy ↔
      AlgebraicGeometry.RepresentsBaseChange f y Fy fy :=
  ⟨RepresentsBaseChange.down, RepresentsBaseChange.up⟩

/-- Every scheme-slice test has a representing space and its structure projection. -/
abbrev relativelyRepresentableByAlgebraicSpaces {S : Scheme.{u}} :
    MorphismProperty (GroupoidsOverOfSize.{u, w, v} S) :=
  GroupoidsOver.Representability.relativelyRepresentableByAlgebraicSpaces.{u, w, v}
    slice toGroupoids (fun f ↦ toGroupoids.map f) ofOverSliceEquiv

/-- Relative representability is invariant under the canonical capacity lift.
Arbitrary lifted slice tests are decoded by their actual up/map/down functor. -/
theorem relativelyRepresentableByAlgebraicSpaces.up_iff {S : Scheme.{u}}
    {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    relativelyRepresentableByAlgebraicSpaces (RepBC.map.{u, w, v} f) ↔
      AlgebraicGeometry.relativelyRepresentableByAlgebraicSpaces f := by
  constructor
  · intro h U y
    obtain ⟨Fy, fy, hFy⟩ := h (RepBC.map.{u, w, v} y)
    exact ⟨Fy, fy, RepresentsBaseChange.down hFy⟩
  · intro h U y
    obtain ⟨Fy, fy, hFy⟩ := h (RepBC.downMap y)
    exact ⟨Fy, fy, RepresentsBaseChange.up hFy⟩

end GroupoidsOverOfSize

end AlgebraicGeometry

