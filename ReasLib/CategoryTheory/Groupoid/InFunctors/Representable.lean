module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
public import ReasLib.CategoryTheory.Groupoid.InFunctors.Representability

/-!
# Representable groupoids in functors

A representable groupoid in functors on `C` is given by objects `U`, `R` of `C`, morphisms
`s, t : U ⟶ R`, a pushout of `s` and `t`, and a morphism `c : R ⟶ pushout s t` such that
the coyoneda quintuple satisfies the canonical `CoyonedaGroupoidLaws`.
The thin bundle `Representable` maps to `GroupoidInFunctors` via `ofCoyoneda`.
-/

@[expose] public section

open CategoryTheory Opposite Limits

universe u v

noncomputable section

namespace CategoryTheory.GroupoidInFunctors

variable {C : Type u} [Category.{v} C]

namespace Representable

/-- Composition of `T`-points of `R` induced by `c : R ⟶ pushout s t`. -/
def compApp {U R : C} (s t : U ⟶ R) [HasPushout s t] (c : R ⟶ pushout s t)
    {T : C} (a b : R ⟶ T) (h : s ≫ a = t ≫ b) : R ⟶ T :=
  c ≫ pushout.desc a b h

/-- The coyoneda interpretation of object-level source is precomposition with `s`. -/
theorem coyoneda_map_src_app {U R : C} (s : U ⟶ R) {T : C} (a : R ⟶ T) :
    (coyoneda.map s.op).app T a = s ≫ a :=
  rfl

/-- The source of a composite `T`-point is the source of the earlier arrow. -/
theorem compApp_src {U R : C} (s t : U ⟶ R) [HasPushout s t] (c : R ⟶ pushout s t)
    {e : coyoneda.obj (op U) ⟶ coyoneda.obj (op R)}
    {i : coyoneda.obj (op R) ⟶ coyoneda.obj (op R)}
    (laws : CoyonedaGroupoidLaws s t c e i) {T : C} (a b : R ⟶ T)
    (h : s ≫ a = t ≫ b) :
    s ≫ compApp s t c a b h = s ≫ b := by
  have hx := (ofCoyoneda s t c e i laws).composePoints_source T a b h
  change s ≫ (ofCoyoneda s t c e i laws).composePoints T a b h = s ≫ b at hx
  rw [ofCoyoneda_composePoints] at hx
  exact hx

/-- The target of a composite `T`-point is the target of the later arrow. -/
theorem compApp_tgt {U R : C} (s t : U ⟶ R) [HasPushout s t] (c : R ⟶ pushout s t)
    {e : coyoneda.obj (op U) ⟶ coyoneda.obj (op R)}
    {i : coyoneda.obj (op R) ⟶ coyoneda.obj (op R)}
    (laws : CoyonedaGroupoidLaws s t c e i) {T : C} (a b : R ⟶ T)
    (h : s ≫ a = t ≫ b) :
    t ≫ compApp s t c a b h = t ≫ a := by
  have hx := (ofCoyoneda s t c e i laws).composePoints_target T a b h
  change t ≫ (ofCoyoneda s t c e i laws).composePoints T a b h = t ≫ a at hx
  rw [ofCoyoneda_composePoints] at hx
  exact hx

/-- Object-level source law of composition: postcomposing `c` with `s` recovers the
earlier-arrow inclusion of the pushout. -/
theorem source_comp {U R : C} (s t : U ⟶ R) [HasPushout s t] (c : R ⟶ pushout s t)
    {e : coyoneda.obj (op U) ⟶ coyoneda.obj (op R)}
    {i : coyoneda.obj (op R) ⟶ coyoneda.obj (op R)}
    (laws : CoyonedaGroupoidLaws s t c e i) :
    s ≫ c = s ≫ pushout.inr s t := by
  have h := compApp_src s t c laws (pushout.inl s t) (pushout.inr s t) (pushout.condition :
    s ≫ pushout.inl s t = t ≫ pushout.inr s t)
  rw [compApp, pushout.desc_inl_inr, Category.comp_id] at h
  exact h

/-- Object-level target law of composition: postcomposing `c` with `t` recovers the
later-arrow inclusion of the pushout. -/
theorem target_comp {U R : C} (s t : U ⟶ R) [HasPushout s t] (c : R ⟶ pushout s t)
    {e : coyoneda.obj (op U) ⟶ coyoneda.obj (op R)}
    {i : coyoneda.obj (op R) ⟶ coyoneda.obj (op R)}
    (laws : CoyonedaGroupoidLaws s t c e i) :
    t ≫ c = t ≫ pushout.inl s t := by
  have h := compApp_tgt s t c laws (pushout.inl s t) (pushout.inr s t) (pushout.condition :
    s ≫ pushout.inl s t = t ≫ pushout.inr s t)
  rw [compApp, pushout.desc_inl_inr, Category.comp_id] at h
  exact h

end Representable

/-- A representable groupoid in functors on `C`, given by objects `U`, `R`, morphisms
`s, t : U ⟶ R`, a chosen pushout of `s` and `t`, and composition `c`. -/
structure Representable (C : Type u) [Category.{v} C] where
  /-- The object representing the functor of objects. -/
  U : C
  /-- The object representing the functor of arrows. -/
  R : C
  /-- The object-level source morphism. -/
  s : U ⟶ R
  /-- The object-level target morphism. -/
  t : U ⟶ R
  /-- The pushout `R ⨿_{s, U, t} R` exists. -/
  [hasPushout : HasPushout s t]
  /-- Object-level composition, as a morphism into the pushout. -/
  c : R ⟶ pushout s t
  /-- The identity transformation of the coyoneda presentation. -/
  e : coyoneda.obj (op U) ⟶ coyoneda.obj (op R)
  /-- The inverse transformation of the coyoneda presentation. -/
  i : coyoneda.obj (op R) ⟶ coyoneda.obj (op R)
  /-- The canonical coyoneda groupoid laws. -/
  isGroupoid : CoyonedaGroupoidLaws s t c e i

attribute [instance] Representable.hasPushout

namespace Representable

variable {C : Type u} [Category.{v} C]

/-- The coyoneda functor of objects `coyoneda.obj (op G.U)`. -/
abbrev functorU (G : Representable C) : C ⥤ Type v :=
  coyoneda.obj (op G.U)

/-- The coyoneda functor of arrows `coyoneda.obj (op G.R)`. -/
abbrev functorR (G : Representable C) : C ⥤ Type v :=
  coyoneda.obj (op G.R)

/-- The functor-level source `coyoneda.map G.s.op : functorR G ⟶ functorU G`. -/
abbrev functorSrc (G : Representable C) : G.functorR ⟶ G.functorU :=
  coyoneda.map G.s.op

/-- The functor-level target `coyoneda.map G.t.op : functorR G ⟶ functorU G`. -/
abbrev functorTgt (G : Representable C) : G.functorR ⟶ G.functorU :=
  coyoneda.map G.t.op

/-- Package objects, source, target, composition, and the groupoid laws. -/
def of (U R : C) (s t : U ⟶ R) [HasPushout s t] (c : R ⟶ pushout s t)
    (e : coyoneda.obj (op U) ⟶ coyoneda.obj (op R))
    (i : coyoneda.obj (op R) ⟶ coyoneda.obj (op R))
    (h : CoyonedaGroupoidLaws s t c e i) : Representable C where
  U := U
  R := R
  s := s
  t := t
  c := c
  e := e
  i := i
  isGroupoid := h

/-- The object representing objects in a packaged representable groupoid is the supplied `U`. -/
theorem of_U (U R : C) (s t : U ⟶ R) [HasPushout s t] (c : R ⟶ pushout s t)
    (e : coyoneda.obj (op U) ⟶ coyoneda.obj (op R))
    (i : coyoneda.obj (op R) ⟶ coyoneda.obj (op R))
    (h : CoyonedaGroupoidLaws s t c e i) : (of U R s t c e i h).U = U :=
  rfl

/-- The object representing arrows in a packaged representable groupoid is the supplied `R`. -/
theorem of_R (U R : C) (s t : U ⟶ R) [HasPushout s t] (c : R ⟶ pushout s t)
    (e : coyoneda.obj (op U) ⟶ coyoneda.obj (op R))
    (i : coyoneda.obj (op R) ⟶ coyoneda.obj (op R))
    (h : CoyonedaGroupoidLaws s t c e i) : (of U R s t c e i h).R = R :=
  rfl

/-- The source morphism of a packaged representable groupoid is the supplied `s`. -/
theorem of_s (U R : C) (s t : U ⟶ R) [HasPushout s t] (c : R ⟶ pushout s t)
    (e : coyoneda.obj (op U) ⟶ coyoneda.obj (op R))
    (i : coyoneda.obj (op R) ⟶ coyoneda.obj (op R))
    (h : CoyonedaGroupoidLaws s t c e i) : (of U R s t c e i h).s = s :=
  rfl

/-- The target morphism of a packaged representable groupoid is the supplied `t`. -/
theorem of_t (U R : C) (s t : U ⟶ R) [HasPushout s t] (c : R ⟶ pushout s t)
    (e : coyoneda.obj (op U) ⟶ coyoneda.obj (op R))
    (i : coyoneda.obj (op R) ⟶ coyoneda.obj (op R))
    (h : CoyonedaGroupoidLaws s t c e i) : (of U R s t c e i h).t = t :=
  rfl

/-- The composition morphism of a packaged representable groupoid is the supplied `c`. -/
theorem of_c (U R : C) (s t : U ⟶ R) [HasPushout s t] (c : R ⟶ pushout s t)
    (e : coyoneda.obj (op U) ⟶ coyoneda.obj (op R))
    (i : coyoneda.obj (op R) ⟶ coyoneda.obj (op R))
    (h : CoyonedaGroupoidLaws s t c e i) : (of U R s t c e i h).c = c :=
  rfl

/-- The canonical groupoid in functors associated to an explicit presentation. -/
def toGroupoidInFunctors (G : Representable C) : GroupoidInFunctors.{u, v, v} C :=
  ofCoyoneda G.s G.t G.c G.e G.i G.isGroupoid

/-- Explicit coyoneda presentations satisfy the canonical representability property. -/
theorem isRepresentable (G : Representable C) : IsRepresentable G.toGroupoidInFunctors :=
  isRepresentable_ofCoyoneda G.s G.t G.c G.e G.i G.isGroupoid

/-- The pointwise formula agrees with composition in the canonical groupoid. -/
theorem toGroupoidInFunctors_composePoints (G : Representable C) (T : C)
    (a b : G.R ⟶ T) (h : G.s ≫ a = G.t ≫ b) :
    G.toGroupoidInFunctors.composePoints T a b h = compApp G.s G.t G.c a b h :=
  ofCoyoneda_composePoints G.s G.t G.c G.e G.i G.isGroupoid T a b h

/-- The discrete representable groupoid in functors on an object `U`. -/
def discrete (U : C) : Representable C where
  U := U
  R := U
  s := 𝟙 U
  t := 𝟙 U
  c := pushout.inl (𝟙 U) (𝟙 U)
  e := 𝟙 _
  i := 𝟙 _
  isGroupoid := by
    have hs : coyoneda.map (op (𝟙 U)) = 𝟙 (coyoneda.obj (op U)) := by
      change coyoneda.map ((𝟙 U).op) = _
      rw [op_id, Functor.map_id]
    constructor
    · rw [coyonedaComp_inl, hs]
      exact (GroupoidInFunctors.discrete (coyoneda.obj (op U))).comp_source
    · rw [coyonedaComp_inl, hs]
    · simp only [hs, Category.id_comp]
    · simp only [hs, Category.id_comp]
    · simp only [hs, Category.id_comp]
    · simp only [hs, Category.id_comp]
    · rw [coyonedaComp_inl, hs]
      intro W
      exact (GroupoidInFunctors.discrete (coyoneda.obj (op U))).associativity (W := W)
    · rw [coyonedaComp_inl, hs]
      intro W
      exact (GroupoidInFunctors.discrete (coyoneda.obj (op U))).right_identity (W := W)
    · rw [coyonedaComp_inl, hs]
      intro W
      exact (GroupoidInFunctors.discrete (coyoneda.obj (op U))).left_identity (W := W)
    · rw [coyonedaComp_inl, hs]
      intro W
      exact (GroupoidInFunctors.discrete (coyoneda.obj (op U))).inverse_comp (W := W)
    · rw [coyonedaComp_inl, hs]
      intro W
      exact (GroupoidInFunctors.discrete (coyoneda.obj (op U))).comp_inverse (W := W)

/-- The object of objects of the discrete representable groupoid is `U`. -/
theorem discrete_U (U : C) : (discrete U).U = U :=
  rfl

/-- The object of arrows of the discrete representable groupoid is `U`. -/
theorem discrete_R (U : C) : (discrete U).R = U :=
  rfl

/-- The source of the discrete representable groupoid is the identity. -/
theorem discrete_s (U : C) : (discrete U).s = 𝟙 U :=
  rfl

/-- The target of the discrete representable groupoid is the identity. -/
theorem discrete_t (U : C) : (discrete U).t = 𝟙 U :=
  rfl

/-- The composition of the discrete representable groupoid is the first pushout inclusion. -/
theorem discrete_c (U : C) : (discrete U).c = pushout.inl (𝟙 U) (𝟙 U) :=
  rfl

end Representable

/-- An explicit presentation has the required pushout and gives a representable
canonical groupoid in functors. -/
theorem Representable.spec {C : Type u} [Category.{v} C] (G : Representable C) :
    HasPushout G.s G.t ∧ IsRepresentable G.toGroupoidInFunctors :=
  ⟨inferInstance, G.isRepresentable⟩

end CategoryTheory.GroupoidInFunctors

end
