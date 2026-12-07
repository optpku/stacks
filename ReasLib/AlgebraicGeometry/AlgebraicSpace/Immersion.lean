module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Separation

/-!
# Immersions of algebraic spaces

A morphism of algebraic spaces over a scheme `S` is an immersion, closed immersion, or
open immersion when its transformation of functors of points is representable and all
represented pullbacks have the corresponding scheme morphism property.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry

namespace AlgebraicSpace

/-- Separatedness of an algebraic-space morphism is the corresponding
separatedness predicate on its functor-of-points transformation. -/
abbrev Separated {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop :=
  FormalAlgebraicSpace.Separated (f : X.functorOfPoints ⟶ Y.functorOfPoints)

/-- A morphism of algebraic spaces over `S` is an immersion if its transformation of functors
of points is representable and every represented pullback is an immersion of schemes. -/
class IsImmersion {S : Scheme.{u}} {F G : AlgebraicSpace S} (f : F ⟶ G) : Prop where
  /-- The underlying transformation of functors of points has the relative immersion
  property. -/
  presheaf : (over (@AlgebraicGeometry.IsImmersion : MorphismProperty Scheme.{u})).presheaf f

/-- A morphism of algebraic spaces over `S` is a closed immersion if its transformation of
functors of points is representable and every represented pullback is a closed immersion
of schemes. -/
class IsClosedImmersion {S : Scheme.{u}} {F G : AlgebraicSpace S} (f : F ⟶ G) : Prop where
  /-- The underlying transformation of functors of points has the relative closed-immersion
  property. -/
  presheaf :
    (over (@AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u})).presheaf f

/-- A morphism of algebraic spaces over `S` is an open immersion if its transformation of
functors of points is representable and every represented pullback is an open immersion
of schemes. -/
class IsOpenImmersion {S : Scheme.{u}} {F G : AlgebraicSpace S} (f : F ⟶ G) : Prop where
  /-- The underlying transformation of functors of points has the relative open-immersion
  property. -/
  presheaf : (over (@AlgebraicGeometry.IsOpenImmersion : MorphismProperty Scheme.{u})).presheaf f

/-- A morphism of algebraic spaces is an immersion iff the corresponding transformation of
functors of points has the relative immersion property. -/
theorem isImmersion_iff {S : Scheme.{u}} {F G : AlgebraicSpace S} (f : F ⟶ G) :
    IsImmersion f ↔
      (over (@AlgebraicGeometry.IsImmersion : MorphismProperty Scheme.{u})).presheaf f :=
  ⟨fun h ↦ h.presheaf, fun h ↦ ⟨h⟩⟩

/-- A morphism of algebraic spaces is an immersion iff it is representable and every
represented pullback over a scheme is an immersion of schemes. -/
theorem IsImmersion.spec {S : Scheme.{u}} {F G : AlgebraicSpace S} (f : F ⟶ G) :
    IsImmersion f ↔
      yoneda.relativelyRepresentable f ∧
        ∀ ⦃U V : Over S⦄ (ξ : yoneda.obj U ⟶ G.functorOfPoints)
          (fst : yoneda.obj V ⟶ F.functorOfPoints) (snd : V ⟶ U),
          IsPullback fst (yoneda.map snd) f ξ → AlgebraicGeometry.IsImmersion snd.left :=
  isImmersion_iff f

/-- The identity morphism of an algebraic space is an immersion. -/
instance IsImmersion.id {S : Scheme.{u}} {F : AlgebraicSpace S} : IsImmersion (𝟙 F) := by
  constructor
  change (over (@AlgebraicGeometry.IsImmersion : MorphismProperty Scheme.{u})).presheaf
    (𝟙 F.functorOfPoints)
  refine ⟨Functor.relativelyRepresentable.of_isIso yoneda _, ?_⟩
  intro U V ξ fst snd h
  have : IsIso (yoneda.map snd) := h.isIso_snd_of_isIso
  have : IsIso snd := isIso_of_reflects_iso snd yoneda
  have : IsIso snd.left := inferInstanceAs (IsIso ((Over.forget S).map snd))
  change AlgebraicGeometry.IsImmersion snd.left
  infer_instance

/-- A morphism of algebraic spaces is a closed immersion iff the corresponding transformation of
functors of points has the relative closed-immersion property. -/
theorem isClosedImmersion_iff {S : Scheme.{u}} {F G : AlgebraicSpace S} (f : F ⟶ G) :
    IsClosedImmersion f ↔
      (over (@AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u})).presheaf f :=
  ⟨fun h ↦ h.presheaf, fun h ↦ ⟨h⟩⟩

/-- A morphism of algebraic spaces is a closed immersion iff it is representable and every
represented pullback over a scheme is a closed immersion of schemes. -/
theorem IsClosedImmersion.spec {S : Scheme.{u}} {F G : AlgebraicSpace S} (f : F ⟶ G) :
    IsClosedImmersion f ↔
      yoneda.relativelyRepresentable f ∧
        ∀ ⦃U V : Over S⦄ (ξ : yoneda.obj U ⟶ G.functorOfPoints)
          (fst : yoneda.obj V ⟶ F.functorOfPoints) (snd : V ⟶ U),
          IsPullback fst (yoneda.map snd) f ξ → AlgebraicGeometry.IsClosedImmersion snd.left :=
  isClosedImmersion_iff f

/-- The identity morphism of an algebraic space is a closed immersion. -/
instance IsClosedImmersion.id {S : Scheme.{u}} {F : AlgebraicSpace S} :
    IsClosedImmersion (𝟙 F) := by
  constructor
  change (over (@AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u})).presheaf
    (𝟙 F.functorOfPoints)
  refine ⟨Functor.relativelyRepresentable.of_isIso yoneda _, ?_⟩
  intro U V ξ fst snd h
  have : IsIso (yoneda.map snd) := h.isIso_snd_of_isIso
  have : IsIso snd := isIso_of_reflects_iso snd yoneda
  have : IsIso snd.left := inferInstanceAs (IsIso ((Over.forget S).map snd))
  change AlgebraicGeometry.IsClosedImmersion snd.left
  infer_instance

/-- A morphism of algebraic spaces is an open immersion iff the corresponding transformation of
functors of points has the relative open-immersion property. -/
theorem isOpenImmersion_iff {S : Scheme.{u}} {F G : AlgebraicSpace S} (f : F ⟶ G) :
    IsOpenImmersion f ↔
      (over (@AlgebraicGeometry.IsOpenImmersion : MorphismProperty Scheme.{u})).presheaf f :=
  ⟨fun h ↦ h.presheaf, fun h ↦ ⟨h⟩⟩

/-- A morphism of algebraic spaces is an open immersion iff it is representable and every
represented pullback over a scheme is an open immersion of schemes. -/
theorem IsOpenImmersion.spec {S : Scheme.{u}} {F G : AlgebraicSpace S} (f : F ⟶ G) :
    IsOpenImmersion f ↔
      yoneda.relativelyRepresentable f ∧
        ∀ ⦃U V : Over S⦄ (ξ : yoneda.obj U ⟶ G.functorOfPoints)
          (fst : yoneda.obj V ⟶ F.functorOfPoints) (snd : V ⟶ U),
          IsPullback fst (yoneda.map snd) f ξ → AlgebraicGeometry.IsOpenImmersion snd.left :=
  isOpenImmersion_iff f

/-- The identity morphism of an algebraic space is an open immersion. -/
instance IsOpenImmersion.id {S : Scheme.{u}} {F : AlgebraicSpace S} :
    IsOpenImmersion (𝟙 F) := by
  constructor
  change (over (@AlgebraicGeometry.IsOpenImmersion : MorphismProperty Scheme.{u})).presheaf
    (𝟙 F.functorOfPoints)
  refine ⟨Functor.relativelyRepresentable.of_isIso yoneda _, ?_⟩
  intro U V ξ fst snd h
  have : IsIso (yoneda.map snd) := h.isIso_snd_of_isIso
  have : IsIso snd := isIso_of_reflects_iso snd yoneda
  have : IsIso snd.left := inferInstanceAs (IsIso ((Over.forget S).map snd))
  change AlgebraicGeometry.IsOpenImmersion snd.left
  infer_instance

/-- An open immersion of algebraic spaces is an immersion. -/
instance IsImmersion.ofIsOpenImmersion {S : Scheme.{u}} {F G : AlgebraicSpace S}
    {f : F ⟶ G} [IsOpenImmersion f] : IsImmersion f := by
  refine ⟨MorphismProperty.relative_monotone ?_ _ (IsOpenImmersion.presheaf (f := f))⟩
  intro U V g hg
  letI : AlgebraicGeometry.IsOpenImmersion g.left := hg
  change AlgebraicGeometry.IsImmersion g.left
  infer_instance

/-- A closed immersion of algebraic spaces is an immersion. -/
instance IsImmersion.ofIsClosedImmersion {S : Scheme.{u}} {F G : AlgebraicSpace S}
    {f : F ⟶ G} [IsClosedImmersion f] : IsImmersion f := by
  refine ⟨MorphismProperty.relative_monotone ?_ _ (IsClosedImmersion.presheaf (f := f))⟩
  intro U V g hg
  letI : AlgebraicGeometry.IsClosedImmersion g.left := hg
  change AlgebraicGeometry.IsImmersion g.left
  infer_instance

end AlgebraicSpace

end AlgebraicGeometry

/-- An immersion of algebraic spaces is a monomorphism. -/
theorem AlgebraicGeometry.AlgebraicSpace.IsImmersion.mono
    {S : Scheme.{u}} {F G : AlgebraicGeometry.AlgebraicSpace S} {f : F ⟶ G}
    [AlgebraicGeometry.AlgebraicSpace.IsImmersion f] : Mono f := by
  have hf : Mono (C := (Over S)ᵒᵖ ⥤ Type u) (X := F.functorOfPoints) (Y := G.functorOfPoints) f :=
    MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
      (MorphismProperty.relative_monotone (P := over (@AlgebraicGeometry.IsImmersion))
        (P' := monomorphisms (Over S)) (by
          intro U V g hg
          letI : AlgebraicGeometry.IsImmersion g.left := hg
          change Mono g
          exact Over.mono_of_mono_left g) _
        (AlgebraicGeometry.AlgebraicSpace.IsImmersion.presheaf (f := f)))
  exact ⟨fun {Z} a b h ↦ (cancel_mono (C := (Over S)ᵒᵖ ⥤ Type u) f).1 h⟩

private theorem AlgebraicGeometry.AlgebraicSpace.mono_functorOfPoints
    {S : Scheme.{u}} {F G : AlgebraicGeometry.AlgebraicSpace S} (f : F ⟶ G) [Mono f] :
    Mono (C := (Over S)ᵒᵖ ⥤ Type u) (X := F.functorOfPoints) (Y := G.functorOfPoints) f := by
  constructor
  intro Z a b h
  apply hom_ext_yoneda
  intro U t
  have h' : (NatTrans.vcomp t a : AlgebraicGeometry.AlgebraicSpace.ofOver U ⟶ F) ≫ f =
      (NatTrans.vcomp t b : AlgebraicGeometry.AlgebraicSpace.ofOver U ⟶ F) ≫ f :=
    congrArg (fun k ↦ NatTrans.vcomp t k) h
  exact (cancel_mono f).1 h'

/-- An immersion of algebraic spaces is a separated morphism. -/
theorem AlgebraicGeometry.AlgebraicSpace.IsImmersion.separated
    {S : Scheme.{u}} {F G : AlgebraicGeometry.AlgebraicSpace S} {f : F ⟶ G}
    [AlgebraicGeometry.AlgebraicSpace.IsImmersion f] :
    AlgebraicGeometry.AlgebraicSpace.Separated f := by
  letI : Mono f := AlgebraicGeometry.AlgebraicSpace.IsImmersion.mono
  letI : Mono (C := (Over S)ᵒᵖ ⥤ Type u) (X := F.functorOfPoints) (Y := G.functorOfPoints) f :=
    AlgebraicGeometry.AlgebraicSpace.mono_functorOfPoints f
  constructor
  change (over (@AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u})).presheaf
    (pullback.diagonal (C := (Over S)ᵒᵖ ⥤ Type u) f)
  refine ⟨Functor.relativelyRepresentable.of_isIso yoneda _, ?_⟩
  intro U V ξ fst snd h
  have : IsIso (yoneda.map snd) := h.isIso_snd_of_isIso
  have : IsIso snd := isIso_of_reflects_iso snd yoneda
  have : IsIso snd.left := inferInstanceAs (IsIso ((Over.forget S).map snd))
  change AlgebraicGeometry.IsClosedImmersion snd.left
  infer_instance

attribute [instance] AlgebraicGeometry.AlgebraicSpace.IsImmersion.mono
  AlgebraicGeometry.AlgebraicSpace.IsImmersion.separated

namespace AlgebraicGeometry

namespace AlgebraicSpace

/-- If `g` is a monomorphism of algebraic spaces and `f ≫ g` has a relative scheme morphism
property `P`, then `f` has the same relative property. -/
theorem over_presheaf_of_comp {S : Scheme.{u}} {F G H : AlgebraicSpace S}
    {P : MorphismProperty Scheme.{u}} (f : F ⟶ G) (g : G ⟶ H) [Mono g]
    (hfg : (over P).presheaf (f ≫ g)) : (over P).presheaf f := by
  letI : Mono (C := (Over S)ᵒᵖ ⥤ Type u) (X := G.functorOfPoints) (Y := H.functorOfPoints) g :=
    mono_functorOfPoints g
  refine ⟨?_, ?_⟩
  · intro U ξ
    obtain ⟨V, snd, fst, h⟩ := hfg.rep (ξ ≫ g)
    refine ⟨V, snd, fst, ?_⟩
    have hw : fst ≫ f = yoneda.map snd ≫ ξ :=
      (cancel_mono (C := (Over S)ᵒᵖ ⥤ Type u) g).1 (by
        simpa only [Category.assoc] using h.w)
    have hmono : IsPullback (C := (Over S)ᵒᵖ ⥤ Type u) ξ (𝟙 _) g (ξ ≫ g) :=
      IsPullback.of_vert_isIso_mono ⟨by simp⟩
    exact IsPullback.of_bot (by simpa using h) hw hmono
  · intro U V ξ fst snd h
    have hmono : IsPullback (C := (Over S)ᵒᵖ ⥤ Type u) ξ (𝟙 _) g (ξ ≫ g) :=
      IsPullback.of_vert_isIso_mono ⟨by simp⟩
    exact hfg.property (ξ ≫ g) fst snd (by simpa using h.paste_vert hmono)

namespace IsImmersion

/-- If two immersions into an algebraic space factor as `j ≫ i₂ = i₁`, then `j` is
an immersion. -/
theorem of_comp {S : Scheme.{u}} {F F₁ F₂ : AlgebraicSpace S}
    (i₁ : F₁ ⟶ F) (i₂ : F₂ ⟶ F) (j : F₁ ⟶ F₂) [IsImmersion i₁] [IsImmersion i₂]
    (h : j ≫ i₂ = i₁) : IsImmersion j := by
  refine ⟨over_presheaf_of_comp j i₂ ?_⟩
  have : IsImmersion (j ≫ i₂) := h.symm ▸ (inferInstance : IsImmersion i₁)
  exact IsImmersion.presheaf (f := j ≫ i₂)

end IsImmersion

namespace IsClosedImmersion

/-- If two closed immersions into an algebraic space factor as `j ≫ i₂ = i₁`, then `j` is
a closed immersion. -/
theorem of_comp {S : Scheme.{u}} {F F₁ F₂ : AlgebraicSpace S}
    (i₁ : F₁ ⟶ F) (i₂ : F₂ ⟶ F) (j : F₁ ⟶ F₂)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂] (h : j ≫ i₂ = i₁) :
    IsClosedImmersion j := by
  refine ⟨over_presheaf_of_comp j i₂ ?_⟩
  have : IsClosedImmersion (j ≫ i₂) := h.symm ▸ (inferInstance : IsClosedImmersion i₁)
  exact IsClosedImmersion.presheaf (f := j ≫ i₂)

end IsClosedImmersion

namespace IsOpenImmersion

/-- If two open immersions into an algebraic space factor as `j ≫ i₂ = i₁`, then `j` is
an open immersion. -/
theorem of_comp {S : Scheme.{u}} {F F₁ F₂ : AlgebraicSpace S}
    (i₁ : F₁ ⟶ F) (i₂ : F₂ ⟶ F) (j : F₁ ⟶ F₂) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    (h : j ≫ i₂ = i₁) : IsOpenImmersion j := by
  refine ⟨over_presheaf_of_comp j i₂ ?_⟩
  have : IsOpenImmersion (j ≫ i₂) := h.symm ▸ (inferInstance : IsOpenImmersion i₁)
  exact IsOpenImmersion.presheaf (f := j ≫ i₂)

end IsOpenImmersion

end AlgebraicSpace

end AlgebraicGeometry
