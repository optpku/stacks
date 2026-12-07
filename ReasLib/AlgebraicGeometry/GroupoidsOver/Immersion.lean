module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Monomorphism
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property
import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Graph

/-!
# Immersions of groupoid fibrations

A 1-morphism of categories fibred in groupoids over `(Sch/S)_fppf` that is
representable by algebraic spaces is an open immersion, a closed immersion, or
an immersion when every representing morphism of algebraic spaces
`fy : Fy ⟶ ofOver U` has the matching algebraic-space immersion property.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

/-- A 1-morphism of categories fibred in groupoids over `Over S` is an open
immersion when it is representable by algebraic spaces and every representing
morphism `fy : Fy ⟶ ofOver U` is an open immersion of algebraic spaces. -/
class OpenImmersion {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    Prop where
  /-- The 1-morphism is representable by algebraic spaces. -/
  representable : relativelyRepresentableByAlgebraicSpaces f
  /-- Every representing morphism of algebraic spaces is an open immersion. -/
  of_represents : ∀ ⦃U : Over S⦄ (y : GroupoidsOver.slice U ⟶ Y)
    (Fy : AlgebraicSpace S) (fy : Fy ⟶ AlgebraicSpace.ofOver U),
    RepresentsBaseChange f y Fy fy → AlgebraicSpace.IsOpenImmersion fy

/-- A 1-morphism of categories fibred in groupoids over `Over S` is a closed
immersion when it is representable by algebraic spaces and every representing
morphism `fy : Fy ⟶ ofOver U` is a closed immersion of algebraic spaces. -/
class ClosedImmersion {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    Prop where
  /-- The 1-morphism is representable by algebraic spaces. -/
  representable : relativelyRepresentableByAlgebraicSpaces f
  /-- Every representing morphism of algebraic spaces is a closed immersion. -/
  of_represents : ∀ ⦃U : Over S⦄ (y : GroupoidsOver.slice U ⟶ Y)
    (Fy : AlgebraicSpace S) (fy : Fy ⟶ AlgebraicSpace.ofOver U),
    RepresentsBaseChange f y Fy fy → AlgebraicSpace.IsClosedImmersion fy

/-- A 1-morphism of categories fibred in groupoids over `Over S` is an
immersion when it is representable by algebraic spaces and every representing
morphism `fy : Fy ⟶ ofOver U` is an immersion of algebraic spaces. -/
class Immersion {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) : Prop where
  /-- The 1-morphism is representable by algebraic spaces. -/
  representable : relativelyRepresentableByAlgebraicSpaces f
  /-- Every representing morphism of algebraic spaces is an immersion. -/
  of_represents : ∀ ⦃U : Over S⦄ (y : GroupoidsOver.slice U ⟶ Y)
    (Fy : AlgebraicSpace S) (fy : Fy ⟶ AlgebraicSpace.ofOver U),
    RepresentsBaseChange f y Fy fy → AlgebraicSpace.IsImmersion fy

/-- The identity base change is represented by the test scheme itself. The
representing equivalence uses the explicit graph retraction. -/
private theorem identity_representsBaseChange {S : Scheme.{u}} {X : GroupoidsOver S}
    {U : Over S} (y : GroupoidsOver.slice U ⟶ X) :
    RepresentsBaseChange (𝟙 X) y (AlgebraicSpace.ofOver U) (𝟙 _) := by
  let eU := AlgebraicSpace.ofOverSliceEquiv U
  let e := (TwoFibreProduct.graph.equivalence.{u + 1, u, u + 1, u} y).symm.trans eU.symm
  refine ⟨e, ⟨?_⟩⟩
  change (TwoFibreProduct.fst.{u + 1, u, u + 1, u} y (𝟙 X) ≫ eU.inv) ≫
    (𝟙 _) ≫ eU.hom ≅ TwoFibreProduct.fst.{u + 1, u, u + 1, u} y (𝟙 X)
  exact (α_ _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (ρ_ _) _ ≪≫
    α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ eU.counit ≪≫ ρ_ _

/-- Every representing projection of an identity base change is an isomorphism
of functors of points, by comparison with the explicit identity model. -/
private theorem identity_baseChange_isIso {S : Scheme.{u}} {X : GroupoidsOver S}
    {U : Over S} {y : GroupoidsOver.slice U ⟶ X} {Fy : AlgebraicSpace S}
    {fy : Fy ⟶ AlgebraicSpace.ofOver U} (h : RepresentsBaseChange (𝟙 X) y Fy fy) :
    @IsIso ((Over S)ᵒᵖ ⥤ Type u) _ Fy.functorOfPoints
      (AlgebraicSpace.ofOver U).functorOfPoints fy := by
  obtain ⟨i, hi⟩ := representsBaseChange_iso h (identity_representsBaseChange y)
  have hi' : i.hom = fy := by simpa only [Category.comp_id] using hi
  subst fy
  exact ⟨⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩⟩

namespace OpenImmersion

/-- The identity 1-morphism of a category fibred in groupoids is an open
immersion. -/
instance id {S : Scheme.{u}} {X : GroupoidsOver S} : OpenImmersion (𝟙 X) where
  representable {U} y := ⟨AlgebraicSpace.ofOver U, 𝟙 _, identity_representsBaseChange y⟩
  of_represents {U} y Fy fy h := by
    letI := identity_baseChange_isIso h
    refine ⟨⟨Functor.relativelyRepresentable.of_isIso yoneda fy, ?_⟩⟩
    intro a b g fst snd hs
    haveI : IsIso (yoneda.map snd) := hs.isIso_snd_of_isIso
    haveI : IsIso snd := isIso_of_reflects_iso snd yoneda
    haveI : IsIso snd.left := inferInstanceAs (IsIso ((Over.forget S).map snd))
    change AlgebraicGeometry.IsOpenImmersion snd.left
    infer_instance

/-- A representing morphism of algebraic spaces for an open immersion of
groupoid fibrations is an open immersion. -/
theorem spec {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y)
    [OpenImmersion f] {U : Over S} (y : GroupoidsOver.slice U ⟶ Y)
    {Fy : AlgebraicSpace S} {fy : Fy ⟶ AlgebraicSpace.ofOver U}
    (h : RepresentsBaseChange f y Fy fy) :
    AlgebraicSpace.IsOpenImmersion fy := OpenImmersion.of_represents y Fy fy h

/-- An open immersion of groupoid fibrations is representable by algebraic
spaces. -/
theorem relativelyRepresentable {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) [OpenImmersion f] :
    relativelyRepresentableByAlgebraicSpaces f := OpenImmersion.representable

/-- A 1-morphism is an open immersion if and only if it is representable by
algebraic spaces and has the algebraic-space open-immersion property in the
sense of scheme-slice tests. -/
theorem iff {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    OpenImmersion f ↔ relativelyRepresentableByAlgebraicSpaces f ∧
      has (@AlgebraicSpace.IsOpenImmersion S) f :=
  ⟨fun h ↦ ⟨h.representable, h.of_represents⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- An open immersion of groupoid fibrations has the algebraic-space
open-immersion property on scheme-slice representing morphisms. -/
theorem has_isOpenImmersion {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) [OpenImmersion f] :
    has (@AlgebraicSpace.IsOpenImmersion S) f := OpenImmersion.of_represents

end OpenImmersion

namespace ClosedImmersion

/-- The identity 1-morphism of a category fibred in groupoids is a closed
immersion. -/
instance id {S : Scheme.{u}} {X : GroupoidsOver S} : ClosedImmersion (𝟙 X) where
  representable {U} y := ⟨AlgebraicSpace.ofOver U, 𝟙 _, identity_representsBaseChange y⟩
  of_represents {U} y Fy fy h := by
    letI := identity_baseChange_isIso h
    refine ⟨⟨Functor.relativelyRepresentable.of_isIso yoneda fy, ?_⟩⟩
    intro a b g fst snd hs
    haveI : IsIso (yoneda.map snd) := hs.isIso_snd_of_isIso
    haveI : IsIso snd := isIso_of_reflects_iso snd yoneda
    haveI : IsIso snd.left := inferInstanceAs (IsIso ((Over.forget S).map snd))
    change AlgebraicGeometry.IsClosedImmersion snd.left
    infer_instance

/-- A representing morphism of algebraic spaces for a closed immersion of
groupoid fibrations is a closed immersion. -/
theorem spec {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y)
    [ClosedImmersion f] {U : Over S} (y : GroupoidsOver.slice U ⟶ Y)
    {Fy : AlgebraicSpace S} {fy : Fy ⟶ AlgebraicSpace.ofOver U}
    (h : RepresentsBaseChange f y Fy fy) :
    AlgebraicSpace.IsClosedImmersion fy := ClosedImmersion.of_represents y Fy fy h

/-- A closed immersion of groupoid fibrations is representable by algebraic
spaces. -/
theorem relativelyRepresentable {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) [ClosedImmersion f] :
    relativelyRepresentableByAlgebraicSpaces f := ClosedImmersion.representable

/-- A 1-morphism is a closed immersion if and only if it is representable by
algebraic spaces and has the algebraic-space closed-immersion property in the
sense of scheme-slice tests. -/
theorem iff {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    ClosedImmersion f ↔ relativelyRepresentableByAlgebraicSpaces f ∧
      has (@AlgebraicSpace.IsClosedImmersion S) f :=
  ⟨fun h ↦ ⟨h.representable, h.of_represents⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A closed immersion of groupoid fibrations has the algebraic-space
closed-immersion property on scheme-slice representing morphisms. -/
theorem has_isClosedImmersion {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) [ClosedImmersion f] :
    has (@AlgebraicSpace.IsClosedImmersion S) f := ClosedImmersion.of_represents

end ClosedImmersion

namespace Immersion

/-- The identity 1-morphism of a category fibred in groupoids is an
immersion. -/
instance id {S : Scheme.{u}} {X : GroupoidsOver S} : Immersion (𝟙 X) where
  representable {U} y := ⟨AlgebraicSpace.ofOver U, 𝟙 _, identity_representsBaseChange y⟩
  of_represents {U} y Fy fy h := by
    letI := identity_baseChange_isIso h
    refine ⟨⟨Functor.relativelyRepresentable.of_isIso yoneda fy, ?_⟩⟩
    intro a b g fst snd hs
    haveI : IsIso (yoneda.map snd) := hs.isIso_snd_of_isIso
    haveI : IsIso snd := isIso_of_reflects_iso snd yoneda
    haveI : IsIso snd.left := inferInstanceAs (IsIso ((Over.forget S).map snd))
    change AlgebraicGeometry.IsImmersion snd.left
    infer_instance

/-- A representing morphism of algebraic spaces for an immersion of groupoid
fibrations is an immersion. -/
theorem spec {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y)
    [Immersion f] {U : Over S} (y : GroupoidsOver.slice U ⟶ Y)
    {Fy : AlgebraicSpace S} {fy : Fy ⟶ AlgebraicSpace.ofOver U}
    (h : RepresentsBaseChange f y Fy fy) :
    AlgebraicSpace.IsImmersion fy := Immersion.of_represents y Fy fy h

/-- An immersion of groupoid fibrations is representable by algebraic spaces. -/
theorem relativelyRepresentable {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) [Immersion f] :
    relativelyRepresentableByAlgebraicSpaces f := Immersion.representable

/-- A 1-morphism is an immersion if and only if it is representable by
algebraic spaces and has the algebraic-space immersion property in the sense
of scheme-slice tests. -/
theorem iff {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) :
    Immersion f ↔ relativelyRepresentableByAlgebraicSpaces f ∧
      has (@AlgebraicSpace.IsImmersion S) f :=
  ⟨fun h ↦ ⟨h.representable, h.of_represents⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- An immersion of groupoid fibrations has the algebraic-space immersion
property on scheme-slice representing morphisms. -/
theorem has_isImmersion {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y)
    [Immersion f] : has (@AlgebraicSpace.IsImmersion S) f := Immersion.of_represents

/-- An open immersion of groupoid fibrations is an immersion. -/
instance of_openImmersion {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) [OpenImmersion f] : Immersion f where
  representable := OpenImmersion.representable
  of_represents {U} y Fy fy h := by
    have hp := (OpenImmersion.spec f y h).presheaf
    refine ⟨⟨hp.rep, ?_⟩⟩
    intro U V ξ fst snd hs
    letI : AlgebraicGeometry.IsOpenImmersion snd.left := hp.property ξ fst snd hs
    change AlgebraicGeometry.IsImmersion snd.left
    infer_instance

/-- A closed immersion of groupoid fibrations is an immersion. -/
instance of_closedImmersion {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (f : X ⟶ Y) [ClosedImmersion f] : Immersion f where
  representable := ClosedImmersion.representable
  of_represents {U} y Fy fy h := by
    have hp := (ClosedImmersion.spec f y h).presheaf
    refine ⟨⟨hp.rep, ?_⟩⟩
    intro U V ξ fst snd hs
    letI : AlgebraicGeometry.IsClosedImmersion snd.left := hp.property ξ fst snd hs
    change AlgebraicGeometry.IsImmersion snd.left
    infer_instance

/-- An immersion of groupoid fibrations is a monomorphism. -/
instance mono {S : Scheme.{u}} {X Y : GroupoidsOver S} {f : X ⟶ Y}
    [Immersion f] : Mono f where
  representable := Immersion.representable
  of_represents {U} y Fy fy h := by
    have hp := (Immersion.spec f y h).presheaf
    have hm : (MorphismProperty.over
        (@AlgebraicGeometry.IsImmersion : MorphismProperty Scheme.{u})) ≤
        MorphismProperty.monomorphisms (Over S) := by
      intro U V g hg
      letI : AlgebraicGeometry.IsImmersion g.left := hg
      exact Over.mono_of_mono_left g
    have hm' : @CategoryTheory.Mono ((Over S)ᵒᵖ ⥤ Type u) _
        Fy.functorOfPoints (AlgebraicSpace.ofOver U).functorOfPoints fy :=
      MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
        (MorphismProperty.relative_monotone hm _ hp)
    exact ⟨fun {Z} g h e ↦ hm'.right_cancellation g h e⟩

end Immersion

end AlgebraicGeometry.Groupoids.Hom
