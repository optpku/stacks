module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Basic
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Cospan
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Intrinsic
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Functoriality.Map.Construction
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Projections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cartesian structure on explicit pseudo-pullbacks

The explicit pseudo-pullback in `Cat/C` preserves fibredness and strongly-cartesian structure
under cartesian based functors.  This layer belongs to the concrete pseudo-pullback owner, rather
than to any particular locally induced bicategory.
-/

@[expose] public section

universe u v w vB uX vX uY vY uS vS uT vT
universe uX₁ vX₁ uY₁ vY₁ uS₁ vS₁ uX₂ vX₂ uY₂ vY₂ uS₂ vS₂

namespace CategoryTheory

open scoped Bicategory BasedFunctor
open Functor

variable {C : Type u} [Category.{v} C]

namespace BasedCategory
namespace PseudoPullback

variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}

/-
The closure results belong to the explicit iso-comma construction itself, independently of the
particular locally induced bicategory in which it is later used. When the common target is also
fibred, this is the computational form of the indexed-category statement that pointwise iso-comma
categories of cartesian functors again assemble into a fibration. The Grothendieck correspondence
supplies the invariant interpretation; the concrete `BasedCategory.PseudoPullback` remains the
data owner so that objects, morphisms, and projections retain useful definitional equalities.
-/

set_option backward.isDefEq.respectTransparency false in
/-- Componentwise strong cartesianness supplies the universal property in the pseudo-pullback. -/
theorem isStronglyCartesian_of_components
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    {P Q : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).obj}
    (φ : P ⟶ Q)
    (hX : X.p.IsStronglyCartesian (baseMap φ) (fstMap φ))
    (hY : Y.p.IsStronglyCartesian (baseMap φ) (sndMap φ)) :
    (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.IsStronglyCartesian
      (baseMap φ) φ := by
  letI := hX
  letI := hY
  refine { toIsHomLift := .map φ, universal_property' := ?_ }
  intro R g τ hτ
  letI := hτ
  haveI : X.p.IsHomLift (baseMap τ) (fstMap τ) := fstMap.isHomLift τ
  haveI : Y.p.IsHomLift (baseMap τ) (sndMap τ) := sndMap.isHomLift τ
  have hbase : baseMap τ = g ≫ baseMap φ :=
    (IsHomLift.eq_of_isHomLift
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p (g ≫ baseMap φ) τ).symm
  obtain ⟨a, ⟨ha, hfa⟩, hqa⟩ := IsStronglyCartesian.universal_property X.p
    (baseMap φ) (fstMap φ) g (baseMap τ) hbase (fstMap τ)
  obtain ⟨b, ⟨hb, hfb⟩, hqb⟩ := IsStronglyCartesian.universal_property Y.p
    (baseMap φ) (sndMap φ) g (baseMap τ) hbase (sndMap τ)
  letI := ha
  letI := hb
  haveI : S.p.IsHomLift g (F.toFunctor.map a) :=
    @BasedFunctor.preserves_isHomLift _ _ _ _ F.toBasedFunctor _ _ _ _ g a ha
  haveI : S.p.IsHomLift g (G.toFunctor.map b) :=
    @BasedFunctor.preserves_isHomLift _ _ _ _ G.toBasedFunctor _ _ _ _ g b hb
  haveI : S.p.IsStronglyCartesian (baseMap φ) (G.toFunctor.map (sndMap φ)) :=
    CartesianBasedFunctor.Map.stronglyCartesianOfLift G _ _ hY
  haveI : S.p.IsHomLift g (comparison R ≫ G.toFunctor.map b) :=
    IsHomLift.comp_lift_id_left' S.p (baseObj R) (comparison R) g (G.toFunctor.map b)
  haveI : S.p.IsHomLift g (F.toFunctor.map a ≫ comparison P) :=
    IsHomLift.comp_lift_id_right' S.p g (F.toFunctor.map a) (baseObj P) (comparison P)
  have hcomm : CommSq (F.toFunctor.map a) (comparison R) (comparison P)
      (G.toFunctor.map b) := by
    constructor
    apply IsStronglyCartesian.ext S.p (baseMap φ) (G.toFunctor.map (sndMap φ)) g
    calc
      (F.toFunctor.map a ≫ comparison P) ≫ G.toFunctor.map (sndMap φ) =
          F.toFunctor.map (fstMap τ) ≫ comparison Q := by
        rw [Category.assoc, ← (comm φ).w, ← Category.assoc, ← F.toFunctor.map_comp, hfa]
      _ = comparison R ≫ G.toFunctor.map (sndMap τ) := (comm τ).w
      _ = (comparison R ≫ G.toFunctor.map b) ≫ G.toFunctor.map (sndMap φ) := by
        rw [Category.assoc, ← G.toFunctor.map_comp, hfb]
  let χ : R ⟶ P := Hom.mk g a ha b hb hcomm
  refine ⟨χ, ⟨?_, ?_⟩, ?_⟩
  · exact .map χ
  · apply hom_ext
    · simpa only [fstMap.comp, χ, Hom.mk.fstMap] using hfa
    · simpa only [sndMap.comp, χ, Hom.mk.sndMap] using hfb
  · rintro ψ ⟨hψ, hfac⟩
    have hψbase : baseMap ψ = g := (IsHomLift.eq_of_isHomLift
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p g ψ).symm
    apply hom_ext
    · change fstMap ψ = a
      apply hqa
      refine ⟨?_, ?_⟩
      · rw [← hψbase]
        exact fstMap.isHomLift ψ
      · exact congrArg (fun k => fstMap k) hfac
    · change sndMap ψ = b
      apply hqb
      refine ⟨?_, ?_⟩
      · rw [← hψbase]
        exact sndMap.isHomLift ψ
      · exact congrArg (fun k => sndMap k) hfac

set_option backward.isDefEq.respectTransparency false in
/-- A base arrow admits a pseudo-pullback lift with strongly cartesian components. -/
theorem exists_lift_with_stronglyCartesian_components
    [X.p.IsFibered] [Y.p.IsFibered]
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (Q : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).obj)
    (V : C) (f : V ⟶ baseObj Q) :
    ∃ (P : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).obj) (φ : P ⟶ Q),
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.IsStronglyCartesian f φ ∧
        X.p.IsStronglyCartesian f (fstMap φ) ∧ Y.p.IsStronglyCartesian f (sndMap φ) := by
  obtain ⟨x, a, ha⟩ := IsPreFibered.exists_isCartesian X.p (fiberObj Q).fst.2 f
  obtain ⟨y, b, hb⟩ := IsPreFibered.exists_isCartesian Y.p (fiberObj Q).snd.2 f
  letI := ha
  letI := hb
  haveI hX : X.p.IsStronglyCartesian f a := inferInstance
  haveI hY : Y.p.IsStronglyCartesian f b := inferInstance
  haveI : S.p.IsStronglyCartesian f (F.toFunctor.map a) :=
    CartesianBasedFunctor.Map.stronglyCartesianOfLift F _ _ hX
  haveI : S.p.IsStronglyCartesian f (G.toFunctor.map b) :=
    CartesianBasedFunctor.Map.stronglyCartesianOfLift G _ _ hY
  haveI : S.p.IsHomLift (𝟙 (baseObj Q)) (comparisonIsoApp Q).hom :=
    comparisonIsoApp.hom.isHomLift Q
  haveI : S.p.IsStronglyCartesian (𝟙 (baseObj Q)) (comparisonIsoApp Q).hom :=
    Functor.IsStronglyCartesian.of_iso S.p _ (comparisonIsoApp Q)
  haveI : S.p.IsStronglyCartesian f (F.toFunctor.map a ≫ comparison Q) := by
    simpa only [Category.comp_id, comparisonIsoApp.hom] using
      (inferInstance : S.p.IsStronglyCartesian (f ≫ 𝟙 (baseObj Q))
        (F.toFunctor.map a ≫ (comparisonIsoApp Q).hom))
  let e : F.toFunctor.obj x ≅ G.toFunctor.obj y :=
    IsCartesian.domainUniqueUpToIso S.p f (G.toFunctor.map b)
      (F.toFunctor.map a ≫ comparison Q)
  haveI : S.p.IsHomLift (𝟙 V) e.hom :=
    IsCartesian.domainUniqueUpToIso_inv_isHomLift S.p f (G.toFunctor.map b)
      (F.toFunctor.map a ≫ comparison Q)
  haveI : S.p.IsHomLift (𝟙 V) e.inv :=
    IsCartesian.domainUniqueUpToIso_hom_isHomLift S.p f (G.toFunctor.map b)
      (F.toFunctor.map a ≫ comparison Q)
  let P := mk F.toBasedFunctor G.toBasedFunctor V
    { fst := ⟨x, IsHomLift.domain_eq X.p f a⟩
      snd := ⟨y, IsHomLift.domain_eq Y.p f b⟩
      iso :=
        { hom := ⟨e.hom, show S.p.IsHomLift (𝟙 V) e.hom from inferInstance⟩
          inv := ⟨e.inv, show S.p.IsHomLift (𝟙 V) e.inv from inferInstance⟩
          hom_inv_id := by apply Fiber.hom_ext; exact e.hom_inv_id
          inv_hom_id := by apply Fiber.hom_ext; exact e.inv_hom_id } }
  have hw : CommSq (F.toFunctor.map a) (comparison P) (comparison Q)
      (G.toFunctor.map b) := by
    constructor
    exact (IsCartesian.fac S.p f (G.toFunctor.map b)
      (F.toFunctor.map a ≫ comparison Q)).symm
  let φ : P ⟶ Q := Hom.mk f a hX.toIsHomLift b hY.toIsHomLift hw
  exact ⟨P, φ, isStronglyCartesian_of_components F G φ hX hY, hX, hY⟩


/-- The projection of the pseudo-pullback of two cartesian based functors with fibred domains is
fibred; the common target need not itself be fibred. This is canonical and is therefore available
to typeclass search. -/
@[stacks 0040 "fibredness of an explicit pseudo-pullback projection"]
instance projectionIsFibered
    [X.p.IsFibered] [Y.p.IsFibered]
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p) :
    (BasedCategory.PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.IsFibered := by
  apply IsFibered.of_exists_isStronglyCartesian
  intro Q V f
  obtain ⟨P, φ, hφ, _, _⟩ := exists_lift_with_stronglyCartesian_components F G Q V f
  exact ⟨P, φ, hφ⟩
/- Proof strategy: apply `Functor.IsFibered.of_exists_isStronglyCartesian`. For a base arrow into
a pseudo-pullback object, choose strongly cartesian lifts of its two components in `X` and `Y`.
The fields `F.preservesStronglyCartesian` and `G.preservesStronglyCartesian` map these lifts to
strongly cartesian arrows in `S`; uniqueness of such lifts supplies the comparison isomorphism in
the new fibre. Package the component maps with `PseudoPullback.homMk` and verify the universal
property componentwise. -/

set_option backward.isDefEq.respectTransparency false in
/-- A pseudo-pullback morphism is strongly cartesian exactly when both of its component
morphisms are strongly cartesian over the common base map. -/
theorem isStronglyCartesian_iff
    [X.p.IsFibered] [Y.p.IsFibered]
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    {P Q : (PseudoPullback F.toBasedFunctor G.toBasedFunctor).obj}
    (φ : P ⟶ Q) :
    (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p.IsStronglyCartesian
        (PseudoPullback.baseMap φ) φ ↔
      X.p.IsStronglyCartesian
          (PseudoPullback.baseMap φ)
          (PseudoPullback.fstMap φ) ∧
        Y.p.IsStronglyCartesian
          (PseudoPullback.baseMap φ)
          (PseudoPullback.sndMap φ) := by
  constructor
  · intro hφ
    letI := hφ
    obtain ⟨R, θ, hθ, hX, hY⟩ :=
      exists_lift_with_stronglyCartesian_components F G Q (baseObj P) (baseMap φ)
    letI := hθ
    letI := hX
    letI := hY
    let e := IsCartesian.domainUniqueUpToIso
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p (baseMap φ) θ φ
    have he : e.hom ≫ θ = φ := IsCartesian.fac
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p (baseMap φ) θ φ
    haveI : X.p.IsHomLift (𝟙 (baseObj P)) (fstMap e.hom) :=
      BasedFunctor.preserves_isHomLift (fst F.toBasedFunctor G.toBasedFunctor) _ _
    haveI : Y.p.IsHomLift (𝟙 (baseObj P)) (sndMap e.hom) :=
      BasedFunctor.preserves_isHomLift (snd F.toBasedFunctor G.toBasedFunctor) _ _
    haveI : IsIso (fstMap e.hom) :=
      (fst F.toBasedFunctor G.toBasedFunctor).toFunctor.map_isIso e.hom
    haveI : IsIso (sndMap e.hom) :=
      (snd F.toBasedFunctor G.toBasedFunctor).toFunctor.map_isIso e.hom
    haveI : X.p.IsStronglyCartesian (𝟙 (baseObj P)) (fstMap e.hom) :=
      Functor.IsStronglyCartesian.of_isIso X.p _ (fstMap e.hom)
    haveI : Y.p.IsStronglyCartesian (𝟙 (baseObj P)) (sndMap e.hom) :=
      Functor.IsStronglyCartesian.of_isIso Y.p _ (sndMap e.hom)
    constructor
    · have hc : X.p.IsStronglyCartesian (𝟙 (baseObj P) ≫ baseMap φ)
          (fstMap e.hom ≫ fstMap θ) := inferInstance
      have hf : fstMap e.hom ≫ fstMap θ = fstMap φ :=
        congrArg (fun k => fstMap k) he
      exact hf ▸ (show X.p.IsStronglyCartesian (baseMap φ)
        (fstMap e.hom ≫ fstMap θ) from by simpa only [Category.id_comp] using hc)
    · have hc : Y.p.IsStronglyCartesian (𝟙 (baseObj P) ≫ baseMap φ)
          (sndMap e.hom ≫ sndMap θ) := inferInstance
      have hf : sndMap e.hom ≫ sndMap θ = sndMap φ :=
        congrArg (fun k => sndMap k) he
      exact hf ▸ (show Y.p.IsStronglyCartesian (baseMap φ)
        (sndMap e.hom ≫ sndMap θ) from by simpa only [Category.id_comp] using hc)
  · rintro ⟨hX, hY⟩
    exact isStronglyCartesian_of_components F G φ hX hY
/- Proof strategy: for the forward implication, compare `φ` with the strongly cartesian lift
constructed in `projectionIsFibered`; the unique vertical comparison isomorphism projects to
vertical isomorphisms on both components. For the reverse implication, factor a competing
pseudo-pullback morphism through the two component lifts. The cartesian-preservation hypotheses
make their images in `S` strongly cartesian, so cancellation proves compatibility of the two
factor maps; `PseudoPullback.hom_ext` proves uniqueness. -/

/-- For an arrow with a specified lift, strong cartesianness is independent of whether the
base arrow is displayed explicitly or taken to be its image. -/
theorem isStronglyCartesian_iff_property_of_lift
    {E : Type uT} [Category.{vT} E] (p : E ⥤ C)
    {a b : E} {U V : C} (f : U ⟶ V) (φ : a ⟶ b) [p.IsHomLift f φ] :
    p.IsStronglyCartesian f φ ↔ Functor.IsStronglyCartesian.property p φ := by
  subst_hom_lift p f φ
  rfl

/-- A based functor into a fibred pseudo-pullback preserves strongly cartesian arrows exactly
when both of its composites with the canonical projections do. -/
theorem preservesStronglyCartesian_iff
    [X.p.IsFibered] [Y.p.IsFibered]
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    {T : BasedCategory.{vT, uT} C}
    (K : T ⥤ᵇ PseudoPullback F.toBasedFunctor G.toBasedFunctor) :
    K.PreservesStronglyCartesian ↔
      (K ⋙ PseudoPullback.fst F.toBasedFunctor G.toBasedFunctor).PreservesStronglyCartesian ∧
        (K ⋙ PseudoPullback.snd
          F.toBasedFunctor G.toBasedFunctor).PreservesStronglyCartesian := by
  constructor
  · intro hK
    constructor
    · intro a b φ hφ
      have h := (isStronglyCartesian_iff F G (K.map φ)).mp (hK φ hφ)
      exact (isStronglyCartesian_iff_property_of_lift X.p
        (baseMap (K.map φ)) (fstMap (K.map φ))).mp h.1
    · intro a b φ hφ
      have h := (isStronglyCartesian_iff F G (K.map φ)).mp (hK φ hφ)
      exact (isStronglyCartesian_iff_property_of_lift Y.p
        (baseMap (K.map φ)) (sndMap (K.map φ))).mp h.2
  · rintro ⟨hX, hY⟩ a b φ hφ
    apply (isStronglyCartesian_iff F G (K.map φ)).mpr
    exact ⟨(isStronglyCartesian_iff_property_of_lift X.p
        (baseMap (K.map φ)) (fstMap (K.map φ))).mpr (hX φ hφ),
      (isStronglyCartesian_iff_property_of_lift Y.p
        (baseMap (K.map φ)) (sndMap (K.map φ))).mpr (hY φ hφ)⟩
/- Proof strategy: apply `isStronglyCartesian_iff` to every image under `K`. After expanding
based-functor composition, its two component statements are exactly the two preservation
witnesses on the right-hand side. -/

/-- The first projection from a fibred pseudo-pullback preserves strongly cartesian arrows. -/
theorem cartesianFst.preserves
    [X.p.IsFibered] [Y.p.IsFibered]
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p) :
    (PseudoPullback.fst F.toBasedFunctor G.toBasedFunctor).PreservesStronglyCartesian := by
  intro P Q φ hφ
  have h := (isStronglyCartesian_iff F G φ).mp hφ
  exact (isStronglyCartesian_iff_property_of_lift X.p (baseMap φ) (fstMap φ)).mp h.1
/- Proof strategy: compare a strongly cartesian pseudo-pullback arrow with the lift constructed
for `projectionIsFibered`. Uniqueness gives a vertical comparison isomorphism on the first
component; compose it with the chosen lift and use invariance under vertical isomorphism. -/

/-- The first projection from a fibred pseudo-pullback, bundled as a cartesian based functor. -/
@[stacks 0040 "first cartesian projection from an explicit pseudo-pullback"]
def cartesianFst
    [X.p.IsFibered] [Y.p.IsFibered]
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p) :
    CartesianBasedFunctor
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p X.p :=
  ⟨PseudoPullback.fst F.toBasedFunctor G.toBasedFunctor,
    cartesianFst.preserves F G⟩

/-- The based functor underlying the bundled first cartesian projection is the explicit
pseudo-pullback first projection. -/
@[simp]
theorem cartesianFst.toBasedFunctor
    [X.p.IsFibered] [Y.p.IsFibered]
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p) :
    (cartesianFst F G).toBasedFunctor =
      PseudoPullback.fst F.toBasedFunctor G.toBasedFunctor := rfl

/-- Given explicit cleavages on both source projections, the first pseudo-pullback projection
preserves strongly cartesian arrows. No ambient fibredness instances are required. -/
theorem cartesianFst.ofCleavage.preserves
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) :
    (PseudoPullback.fst F.toBasedFunctor G.toBasedFunctor).PreservesStronglyCartesian := by
  letI := χX.isFibered
  letI := χY.isFibered
  exact cartesianFst.preserves F G

/-- The first pseudo-pullback projection bundled from explicit source cleavages. -/
@[stacks 0040 "first cartesian pseudo-pullback projection from explicit cleavages"]
def cartesianFst.ofCleavage
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) :
    CartesianBasedFunctor
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p X.p :=
  ⟨PseudoPullback.fst F.toBasedFunctor G.toBasedFunctor,
    cartesianFst.ofCleavage.preserves F G χX χY⟩

/-- The based functor underlying the explicit-cleavage first cartesian projection is the first
pseudo-pullback projection. -/
@[simp]
theorem cartesianFst.ofCleavage.toBasedFunctor
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) :
    (cartesianFst.ofCleavage F G χX χY).toBasedFunctor =
      PseudoPullback.fst F.toBasedFunctor G.toBasedFunctor := rfl

/-- Any explicit-cleavage first projection agrees with the instance-driven first projection;
the cleavage affects only the proof that the underlying projection is cartesian. -/
@[simp]
theorem cartesianFst.ofCleavage.eq
    [X.p.IsFibered] [Y.p.IsFibered]
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) :
    cartesianFst.ofCleavage F G χX χY =
      cartesianFst F G := rfl

/-- The second projection from a fibred pseudo-pullback preserves strongly cartesian arrows. -/
theorem cartesianSnd.preserves
    [X.p.IsFibered] [Y.p.IsFibered]
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p) :
    (PseudoPullback.snd F.toBasedFunctor G.toBasedFunctor).PreservesStronglyCartesian := by
  intro P Q φ hφ
  have h := (isStronglyCartesian_iff F G φ).mp hφ
  exact (isStronglyCartesian_iff_property_of_lift Y.p (baseMap φ) (sndMap φ)).mp h.2
/- Proof strategy: use the same comparison with the canonical lift as for
`cartesianFst.preserves`, now on the second component. -/

/-- The second projection from a fibred pseudo-pullback, bundled as a cartesian based functor. -/
@[stacks 0040 "second cartesian projection from an explicit pseudo-pullback"]
def cartesianSnd
    [X.p.IsFibered] [Y.p.IsFibered]
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p) :
    CartesianBasedFunctor
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p Y.p :=
  ⟨PseudoPullback.snd F.toBasedFunctor G.toBasedFunctor,
    cartesianSnd.preserves F G⟩

/-- The based functor underlying the bundled second cartesian projection is the explicit
pseudo-pullback second projection. -/
@[simp]
theorem cartesianSnd.toBasedFunctor
    [X.p.IsFibered] [Y.p.IsFibered]
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p) :
    (cartesianSnd F G).toBasedFunctor =
      PseudoPullback.snd F.toBasedFunctor G.toBasedFunctor := rfl

/-- Given explicit cleavages on both source projections, the second pseudo-pullback projection
preserves strongly cartesian arrows. No ambient fibredness instances are required. -/
theorem cartesianSnd.ofCleavage.preserves
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) :
    (PseudoPullback.snd F.toBasedFunctor G.toBasedFunctor).PreservesStronglyCartesian := by
  letI := χX.isFibered
  letI := χY.isFibered
  exact cartesianSnd.preserves F G

/-- The second pseudo-pullback projection bundled from explicit source cleavages. -/
@[stacks 0040 "second cartesian pseudo-pullback projection from explicit cleavages"]
def cartesianSnd.ofCleavage
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) :
    CartesianBasedFunctor
      (PseudoPullback F.toBasedFunctor G.toBasedFunctor).p Y.p :=
  ⟨PseudoPullback.snd F.toBasedFunctor G.toBasedFunctor,
    cartesianSnd.ofCleavage.preserves F G χX χY⟩

/-- The based functor underlying the explicit-cleavage second cartesian projection is the second
pseudo-pullback projection. -/
@[simp]
theorem cartesianSnd.ofCleavage.toBasedFunctor
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) :
    (cartesianSnd.ofCleavage F G χX χY).toBasedFunctor =
      PseudoPullback.snd F.toBasedFunctor G.toBasedFunctor := rfl

/-- Any explicit-cleavage second projection agrees with the instance-driven second projection;
the cleavage affects only the proof that the underlying projection is cartesian. -/
@[simp]
theorem cartesianSnd.ofCleavage.eq
    [X.p.IsFibered] [Y.p.IsFibered]
    (F : CartesianBasedFunctor X.p S.p) (G : CartesianBasedFunctor Y.p S.p)
    (χX : X.p.Cleavage) (χY : Y.p.Cleavage) :
    cartesianSnd.ofCleavage F G χX χY =
      cartesianSnd F G := rfl

section Functoriality

variable {X₁ : BasedCategory.{vX₁, uX₁} C}
variable {Y₁ : BasedCategory.{vY₁, uY₁} C}
variable {S₁ : BasedCategory.{vS₁, uS₁} C}
variable {X₂ : BasedCategory.{vX₂, uX₂} C}
variable {Y₂ : BasedCategory.{vY₂, uY₂} C}
variable {S₂ : BasedCategory.{vS₂, uS₂} C}
variable {F₁ : CartesianBasedFunctor X₁.p S₁.p}
variable {G₁ : CartesianBasedFunctor Y₁.p S₁.p}
variable {F₂ : CartesianBasedFunctor X₂.p S₂.p}
variable {G₂ : CartesianBasedFunctor Y₂.p S₂.p}
variable [X₁.p.IsFibered] [Y₁.p.IsFibered]
variable [X₂.p.IsFibered] [Y₂.p.IsFibered]

/-- The explicit map of pseudo-pullbacks induced by a cartesian cospan transformation preserves
strongly cartesian arrows. Only the four endpoint projections must be fibred; the two common
targets need not be. -/
theorem cartesianMap.preservesStronglyCartesian
    (ψ : CartesianCospanTransform F₁ G₁ F₂ G₂) :
    (PseudoPullback.map ψ.toBased).PreservesStronglyCartesian := by
  intro P Q φ hφ
  have h := (isStronglyCartesian_iff F₁ G₁ φ).mp hφ
  apply (isStronglyCartesian_iff F₂ G₂ ((PseudoPullback.map ψ.toBased).map φ)).mpr
  constructor
  · exact CartesianBasedFunctor.Map.stronglyCartesianOfLift ψ.left (baseMap φ) (fstMap φ) h.1
  · exact CartesianBasedFunctor.Map.stronglyCartesianOfLift ψ.right (baseMap φ) (sndMap φ) h.2

/-- Bundle the explicit componentwise map of heterogeneous pseudo-pullbacks as a cartesian
based functor. Its non-`Prop` data are exactly `BasedCategory.PseudoPullback.map ψ.toBased`. -/
@[stacks 04Y1 "cartesian map of pseudo-pullbacks"]
def cartesianMap
    (ψ : CartesianCospanTransform F₁ G₁ F₂ G₂) :
    CartesianBasedFunctor
      (PseudoPullback F₁.toBasedFunctor G₁.toBasedFunctor).p
      (PseudoPullback F₂.toBasedFunctor G₂.toBasedFunctor).p :=
  CartesianBasedFunctor.ofBasedFunctor (PseudoPullback.map ψ.toBased)
    (cartesianMap.preservesStronglyCartesian ψ)

/-- Forgetting cartesian preservation from `cartesianMap` recovers the explicit
pseudo-pullback map. -/
@[simp]
theorem cartesianMap.toBasedFunctor
    (ψ : CartesianCospanTransform F₁ G₁ F₂ G₂) :
    (cartesianMap ψ).toBasedFunctor = PseudoPullback.map ψ.toBased := rfl

end Functoriality

/- The bundled projections and induced map retain the explicit underlying functors.
Their cartesian preservation fields are proved above; imported proof debt in the explicit
pseudo-pullback category laws is audited separately from these computational data. -/

end PseudoPullback
end BasedCategory

end CategoryTheory
