module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.LowerShriek
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward.Composition
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Composition
public import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change for modules on ringed sites

This file separates three reusable layers: pseudofunctorial direct and inverse images for a
commutative square, the formal mate of an arbitrary inverse-image/direct-image comparison, and
the bridge from pushforward presentations of vertical inverse images to those comparisons.
Geometric criteria for producing a presentation or comparison remain in their site-specific leaf.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u₀ v₀ u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ u₅ v₅ w z

namespace RingedSite.Hom

namespace CommSq

variable {X : RingedSite.{u₀, v₀, w}} {X' : RingedSite.{u₁, v₁, w}}
variable {Y : RingedSite.{u₂, v₂, w}} {Y' : RingedSite.{u₃, v₃, w}}

/-- The pseudofunctorial direct-image isomorphism attached to a commutative square of
ringed-site morphisms. This is the presentation-independent formal core of direct-image base
change when the two vertical inverse images are themselves presented as direct images. -/
@[stacks 0FN4 "(1), pushforward core"]
noncomputable def pushforwardIso
    {i : Hom X X'} {f' : Hom X' Y'} {f : Hom X Y} {j : Hom Y Y'}
    (h : Hom.comp i f' = Hom.comp f j) :
    i.modulePushforward.{z} ⋙ f'.modulePushforward.{z} ≅
      f.modulePushforward.{z} ⋙ j.modulePushforward.{z} :=
  modulePushforwardCompIso.{z} i f' ≪≫
    eqToIso (congrArg (fun k : Hom X Y' ↦ k.modulePushforward.{z}) h) ≪≫
      (modulePushforwardCompIso.{z} f j).symm

section Pullback

variable {i : Hom X X'} {f' : Hom X' Y'} {f : Hom X Y} {j : Hom Y Y'}
variable [(i.modulePushforward.{z}).IsRightAdjoint]
variable [(f'.modulePushforward.{z}).IsRightAdjoint]
variable [(f.modulePushforward.{z}).IsRightAdjoint]
variable [(j.modulePushforward.{z}).IsRightAdjoint]

/-- The inverse-image comparison for a commutative square, obtained canonically as the mate of
`CommSq.pushforwardIso`.  Unlike an implementation through pullback composition, this interface
does not require callers to provide adjointness instances for either composite morphism. -/
@[stacks 0FN4 "(2), pullback core"]
noncomputable def pullbackIso (h : Hom.comp i f' = Hom.comp f j) :
    f'.modulePullback.{z} ⋙ i.modulePullback.{z} ≅
      j.modulePullback.{z} ⋙ f.modulePullback.{z} :=
  ((conjugateIsoEquiv
    ((modulePullbackPushforwardAdjunction.{z} f').comp
      (modulePullbackPushforwardAdjunction.{z} i))
    ((modulePullbackPushforwardAdjunction.{z} j).comp
      (modulePullbackPushforwardAdjunction.{z} f))).symm
        (pushforwardIso h)).symm

end Pullback

-- The displayed isomorphism is assembled entirely from the canonical composition comparisons
-- and equality transport for module pushforwards.

end CommSq

namespace BaseChange

variable {X' : RingedSite.{u₀, v₀, w}} {X : RingedSite.{u₁, v₁, w}}
variable {Y' : RingedSite.{u₂, v₂, w}} {Y : RingedSite.{u₃, v₃, w}}
variable (g' : Hom X' X) (f' : Hom X' Y') (f : Hom X Y) (g : Hom Y' Y)
variable [(g'.modulePushforward.{z}).IsRightAdjoint]
variable [(f'.modulePushforward.{z}).IsRightAdjoint]
variable [(f.modulePushforward.{z}).IsRightAdjoint]
variable [(g.modulePushforward.{z}).IsRightAdjoint]

/-- The module base-change map obtained as the mate of a square of pullback functors.  The
natural transformation is primary; invertibility is a separate Beck--Chevalley property. -/
@[stacks 0FN3 "base-change map", stacks 0FN4 "base-change map"]
noncomputable def comparison
    (square :
      TwoSquare g.modulePullback.{z} f.modulePullback.{z}
        f'.modulePullback.{z} g'.modulePullback.{z}) :
    f.modulePushforward.{z} ⋙ g.modulePullback.{z} ⟶
      g'.modulePullback.{z} ⋙ f'.modulePushforward.{z} :=
  (mateEquiv
    (modulePullbackPushforwardAdjunction.{z} f)
    (modulePullbackPushforwardAdjunction.{z} f') square).natTrans

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The component formula for the specified comparison: the unit at the lower pullback,
the given square, and the counit at the upper pullback. -/
theorem comparison_app
    (square : TwoSquare g.modulePullback.{z} f.modulePullback.{z}
      f'.modulePullback.{z} g'.modulePullback.{z}) (M : ModuleCat.{z} X) :
    (comparison g' f' f g square).app M =
      (modulePullbackPushforwardAdjunction f').unit.app _ ≫
        f'.modulePushforward.map (square.app (f.modulePushforward.obj M)) ≫
        f'.modulePushforward.map
          (g'.modulePullback.map ((modulePullbackPushforwardAdjunction f).counit.app M)) := by
  dsimp [comparison, mateEquiv]
  simp only [Category.id_comp, Category.comp_id]

/-- The counit characterization of the same base-change map. -/
theorem comparison_counit
    (square : TwoSquare g.modulePullback.{z} f.modulePullback.{z}
      f'.modulePullback.{z} g'.modulePullback.{z}) (M : ModuleCat.{z} X) :
    f'.modulePullback.map ((comparison g' f' f g square).app M) ≫
        (modulePullbackPushforwardAdjunction f').counit.app _ =
      square.app (f.modulePushforward.obj M) ≫
        g'.modulePullback.map ((modulePullbackPushforwardAdjunction f).counit.app M) :=
  mateEquiv_counit _ _ square M

/-- The unit characterization, without an invertibility assumption on the comparison. -/
theorem unit_comparison
    (square : TwoSquare g.modulePullback.{z} f.modulePullback.{z}
      f'.modulePullback.{z} g'.modulePullback.{z}) (N : ModuleCat.{z} Y) :
    g.modulePullback.map ((modulePullbackPushforwardAdjunction f).unit.app N) ≫
        (comparison g' f' f g square).app (f.modulePullback.obj N) =
      (modulePullbackPushforwardAdjunction f').unit.app _ ≫
        f'.modulePushforward.map (square.app N) :=
  unit_mateEquiv _ _ square N

/-- The module base-change map attached to a strictly commutative square of ringed-site
morphisms. -/
@[stacks 0FN4 "strict square base-change map"]
noncomputable def comparisonOfCommSq
    (h : Hom.comp g' f = Hom.comp f' g) :
    f.modulePushforward.{z} ⋙ g.modulePullback.{z} ⟶
      g'.modulePullback.{z} ⋙ f'.modulePushforward.{z} :=
  comparison g' f' f g
    (CommSq.pullbackIso h).inv

/-- An invertible module base-change map, packaged as its canonical natural isomorphism. -/
noncomputable def comparisonIso
    (square :
      TwoSquare g.modulePullback.{z} f.modulePullback.{z}
        f'.modulePullback.{z} g'.modulePullback.{z})
    [IsIso (comparison g' f' f g square)] :
    f.modulePushforward.{z} ⋙ g.modulePullback.{z} ≅
      g'.modulePullback.{z} ⋙ f'.modulePushforward.{z} :=
  asIso (comparison g' f' f g square)

section LowerShriek

variable [(g'.modulePullback.{z}).IsRightAdjoint]
variable [(g.modulePullback.{z}).IsRightAdjoint]

/-- The lower-shriek mate of a module base-change map. -/
@[stacks 0FN3 "lower-shriek mate", stacks 0FN4 "lower-shriek mate"]
noncomputable def mate
    (α :
      f.modulePushforward.{z} ⋙ g.modulePullback.{z} ⟶
        g'.modulePullback.{z} ⋙ f'.modulePushforward.{z}) :
    f'.modulePullback.{z} ⋙ g'.moduleLowerShriek ⟶
      g.moduleLowerShriek ⋙ f.modulePullback.{z} :=
  (conjugateEquiv
    ((moduleLowerShriek.adjunction g).comp
      (modulePullbackPushforwardAdjunction.{z} f))
    ((modulePullbackPushforwardAdjunction.{z} f').comp
      (moduleLowerShriek.adjunction g'))).symm α

/-- The lower-shriek mate of an invertible module base-change map is invertible. -/
instance mate_isIso
    (α :
      f.modulePushforward.{z} ⋙ g.modulePullback.{z} ⟶
        g'.modulePullback.{z} ⋙ f'.modulePushforward.{z})
    [IsIso α] :
    IsIso (mate g' f' f g α) := by
  unfold mate
  infer_instance

/-- The lower-shriek mate of an explicit module base-change isomorphism. Taking an isomorphism
as input keeps the inverse data independent of any deferred `IsIso` proof. -/
noncomputable def mateIso
    (e :
      f.modulePushforward.{z} ⋙ g.modulePullback.{z} ≅
        g'.modulePullback.{z} ⋙ f'.modulePushforward.{z}) :
    f'.modulePullback.{z} ⋙ g'.moduleLowerShriek ≅
      g.moduleLowerShriek ⋙ f.modulePullback.{z} :=
  (conjugateIsoEquiv
    ((moduleLowerShriek.adjunction g).comp
      (modulePullbackPushforwardAdjunction.{z} f))
    ((modulePullbackPushforwardAdjunction.{z} f').comp
      (moduleLowerShriek.adjunction g'))).symm e

/-- The forward map of `mateIso` is the lower-shriek mate of the forward base-change map. -/
theorem mateIso_hom
    (e :
      f.modulePushforward.{z} ⋙ g.modulePullback.{z} ≅
        g'.modulePullback.{z} ⋙ f'.modulePushforward.{z}) :
    (mateIso g' f' f g e).hom = mate g' f' f g e.hom := rfl

end LowerShriek

end BaseChange

namespace BaseChange

section Identity

variable (X : RingedSite.{u₀, v₀, w})

/-- Identity ringed-site morphism, including the identity structure-ring map. -/
abbrev identityHom : Hom X X := CategoryTheory.RingedSiteMap.id _ _

/-- The canonical normalization of the identity module direct image. -/
noncomputable def identityPushforwardIso :
    (identityHom X).modulePushforward.{z} ≅ 𝟭 (ModuleCat.{z} X) :=
  SheafOfModules.pushforwardId X.structureSheaf

/-- The identity module pushforward is a right adjoint via its explicit identity iso. -/
instance identityPushforward_isRightAdjoint :
    ((identityHom X).modulePushforward.{z}).IsRightAdjoint :=
  Functor.isRightAdjoint_of_iso (identityPushforwardIso X).symm

/-- The canonical normalization of the chosen identity module inverse image. -/
noncomputable def identityPullbackIso :
    (identityHom X).modulePullback.{z} ≅ 𝟭 (ModuleCat.{z} X) :=
  SheafOfModules.pullbackId X.structureSheaf

/-- The identity square uses the actual chosen pullback on all four sides. -/
noncomputable def identitySquare :
    TwoSquare (identityHom X).modulePullback.{z} (identityHom X).modulePullback.{z}
      (identityHom X).modulePullback.{z} (identityHom X).modulePullback.{z} := 𝟙 _

/-- Source normalization for the identity base-change map. -/
noncomputable def identitySourceIso :
    (identityHom X).modulePushforward.{z} ⋙ (identityHom X).modulePullback.{z} ≅
      𝟭 (ModuleCat.{z} X) :=
  Functor.isoWhiskerRight (identityPushforwardIso X) _ ≪≫
    Functor.leftUnitor _ ≪≫ identityPullbackIso X

/-- Target normalization for the identity base-change map. -/
noncomputable def identityTargetIso :
    (identityHom X).modulePullback.{z} ⋙ (identityHom X).modulePushforward.{z} ≅
      𝟭 (ModuleCat.{z} X) :=
  Functor.isoWhiskerLeft _ (identityPushforwardIso X) ≪≫
    Functor.rightUnitor _ ≪≫ identityPullbackIso X

/-- The identity square comparison normalizes to the identity, despite the use of a chosen
left adjoint in `modulePullback`. -/
theorem comparison_identity :
    comparison (identityHom X) (identityHom X) (identityHom X) (identityHom X)
        (identitySquare X) =
      (identitySourceIso X).hom ≫ (identityTargetIso X).inv := sorry

end Identity

section Pasting

open scoped TwoSquare

variable {X₀ : RingedSite.{u₀, v₀, w}} {X₁ : RingedSite.{u₁, v₁, w}}
variable {X₂ : RingedSite.{u₂, v₂, w}} {Y₀ : RingedSite.{u₃, v₃, w}}
variable {Y₁ : RingedSite.{u₄, v₄, w}} {Y₂ : RingedSite.{u₅, v₅, w}}
variable (f₀ : Hom X₀ Y₀) (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂)
variable [(f₀.modulePushforward.{z}).IsRightAdjoint]
variable [(f₁.modulePushforward.{z}).IsRightAdjoint]
variable [(f₂.modulePushforward.{z}).IsRightAdjoint]
variable (a : Hom X₁ X₀) (b : Hom Y₁ Y₀)
variable (c : Hom X₂ X₁) (d : Hom Y₂ Y₁)
variable [(a.modulePushforward.{z}).IsRightAdjoint]
variable [(b.modulePushforward.{z}).IsRightAdjoint]
variable [(c.modulePushforward.{z}).IsRightAdjoint]
variable [(d.modulePushforward.{z}).IsRightAdjoint]

/-- Horizontal pasting of pullback squares becomes vertical pasting of the *specified*
module comparisons. `TwoSquare.hComp` and `vComp` insert all five associators; no adjunction
for a composite ringed-site morphism is chosen here. -/
theorem comparison_hcomp
    (α : TwoSquare b.modulePullback.{z} f₀.modulePullback.{z}
      f₁.modulePullback.{z} a.modulePullback.{z})
    (β : TwoSquare d.modulePullback.{z} f₁.modulePullback.{z}
      f₂.modulePullback.{z} c.modulePullback.{z}) :
    (mateEquiv (modulePullbackPushforwardAdjunction f₀)
      (modulePullbackPushforwardAdjunction f₂) (α ≫ₕ β)).natTrans =
      (TwoSquare.vComp (comparison a f₁ f₀ b α) (comparison c f₂ f₁ d β)).natTrans :=
  mateEquiv_vcomp _ _ _ α β

attribute [local instance] modulePushforwardComp_isRightAdjoint

/-- The horizontal paste transported to the chosen pullbacks of the composite morphisms.
The transport is the existing canonical pullback composition iso. -/
noncomputable def hcompSquare
    (α : TwoSquare b.modulePullback.{z} f₀.modulePullback.{z}
      f₁.modulePullback.{z} a.modulePullback.{z})
    (β : TwoSquare d.modulePullback.{z} f₁.modulePullback.{z}
      f₂.modulePullback.{z} c.modulePullback.{z}) :
    TwoSquare (Hom.comp d b).modulePullback.{z} f₀.modulePullback.{z}
      f₂.modulePullback.{z} (Hom.comp c a).modulePullback.{z} :=
  Functor.whiskerRight (modulePullbackCompIso d b).hom _ ≫
    (α ≫ₕ β).natTrans ≫ Functor.whiskerLeft _ (modulePullbackCompIso c a).inv

/-- Horizontal pasting for the original `comparison`, including normalization from the
chosen pullbacks of composite morphisms. -/
theorem comparison_hcomp_comp
    (α : TwoSquare b.modulePullback.{z} f₀.modulePullback.{z}
      f₁.modulePullback.{z} a.modulePullback.{z})
    (β : TwoSquare d.modulePullback.{z} f₁.modulePullback.{z}
      f₂.modulePullback.{z} c.modulePullback.{z}) :
    comparison (Hom.comp c a) f₂ f₀ (Hom.comp d b)
        (hcompSquare f₀ f₁ f₂ a b c d α β) =
      Functor.whiskerLeft _ (modulePullbackCompIso d b).hom ≫
        (TwoSquare.vComp (comparison a f₁ f₀ b α)
          (comparison c f₂ f₁ d β)).natTrans ≫
        Functor.whiskerRight (modulePullbackCompIso c a).inv _ := sorry

end Pasting

section VerticalPasting

open scoped TwoSquare

variable {X₀ : RingedSite.{u₀, v₀, w}} {X₁ : RingedSite.{u₁, v₁, w}}
variable {Y₀ : RingedSite.{u₂, v₂, w}} {Y₁ : RingedSite.{u₃, v₃, w}}
variable {Z₀ : RingedSite.{u₄, v₄, w}} {Z₁ : RingedSite.{u₅, v₅, w}}
variable (f₀ : Hom X₀ Y₀) (f₁ : Hom X₁ Y₁)
variable (k₀ : Hom Y₀ Z₀) (k₁ : Hom Y₁ Z₁)
variable (a : Hom X₁ X₀) (b : Hom Y₁ Y₀) (c : Hom Z₁ Z₀)
variable [(f₀.modulePushforward.{z}).IsRightAdjoint]
variable [(f₁.modulePushforward.{z}).IsRightAdjoint]
variable [(k₀.modulePushforward.{z}).IsRightAdjoint]
variable [(k₁.modulePushforward.{z}).IsRightAdjoint]
variable [(a.modulePushforward.{z}).IsRightAdjoint]
variable [(b.modulePushforward.{z}).IsRightAdjoint]
variable [(c.modulePushforward.{z}).IsRightAdjoint]

/-- Vertical pasting, using the composite of the existing adjunctions. The right adjoints
occur in reverse order. This avoids silently identifying a chosen composite pullback with a
composite of chosen pullbacks. -/
theorem comparison_vcomp
    (α : TwoSquare c.modulePullback.{z} k₀.modulePullback.{z}
      k₁.modulePullback.{z} b.modulePullback.{z})
    (β : TwoSquare b.modulePullback.{z} f₀.modulePullback.{z}
      f₁.modulePullback.{z} a.modulePullback.{z}) :
    (mateEquiv
      ((modulePullbackPushforwardAdjunction k₀).comp
        (modulePullbackPushforwardAdjunction f₀))
      ((modulePullbackPushforwardAdjunction k₁).comp
        (modulePullbackPushforwardAdjunction f₁)) (α ≫ᵥ β)).natTrans =
      (TwoSquare.hComp (comparison a f₁ f₀ b β) (comparison b k₁ k₀ c α)).natTrans :=
  mateEquiv_hcomp _ _ _ _ α β

attribute [local instance] modulePushforwardComp_isRightAdjoint

/-- The vertical paste on the chosen pullbacks of the composite ringed-site morphisms. -/
noncomputable def vcompSquare
    (α : TwoSquare c.modulePullback.{z} k₀.modulePullback.{z}
      k₁.modulePullback.{z} b.modulePullback.{z})
    (β : TwoSquare b.modulePullback.{z} f₀.modulePullback.{z}
      f₁.modulePullback.{z} a.modulePullback.{z}) :
    TwoSquare c.modulePullback.{z} (Hom.comp f₀ k₀).modulePullback.{z}
      (Hom.comp f₁ k₁).modulePullback.{z} a.modulePullback.{z} :=
  Functor.whiskerLeft _ (modulePullbackCompIso f₁ k₁).hom ≫
    (α ≫ᵥ β).natTrans ≫ Functor.whiskerRight (modulePullbackCompIso f₀ k₀).inv _

/-- Vertical pasting for the original comparison. The pullback transports are mates of the
pushforward composition isos appearing on the right, with respect to the existing adjunctions. -/
theorem comparison_vcomp_comp
    (α : TwoSquare c.modulePullback.{z} k₀.modulePullback.{z}
      k₁.modulePullback.{z} b.modulePullback.{z})
    (β : TwoSquare b.modulePullback.{z} f₀.modulePullback.{z}
      f₁.modulePullback.{z} a.modulePullback.{z}) :
    comparison a (Hom.comp f₁ k₁) (Hom.comp f₀ k₀) c
        (vcompSquare f₀ f₁ k₀ k₁ a b c α β) =
      Functor.whiskerRight (modulePushforwardCompIso f₀ k₀).inv _ ≫
        (TwoSquare.hComp (comparison a f₁ f₀ b β)
          (comparison b k₁ k₀ c α)).natTrans ≫
        Functor.whiskerLeft _ (modulePushforwardCompIso f₁ k₁).hom := sorry

end VerticalPasting

end BaseChange

/-- A presentation of a module pullback as a direct image along a reverse ringed-site morphism. -/
@[stacks 0FN4 "vertical pullback presentation"]
structure PullbackPresentation
    {X' : RingedSite.{u₀, v₀, w}} {X : RingedSite.{u₁, v₁, w}}
    (g : Hom X' X) [(g.modulePushforward.{z}).IsRightAdjoint] where
  /-- The reverse morphism whose direct image presents `g`'s module pullback. -/
  pushforwardHom : Hom X X'
  /-- The chosen identification of module pullback with the presenting direct image. -/
  iso : g.modulePullback.{z} ≅ pushforwardHom.modulePushforward.{z}

namespace PullbackPresentation

variable {X' : RingedSite.{u₀, v₀, w}} {X : RingedSite.{u₁, v₁, w}}
variable {Y' : RingedSite.{u₂, v₂, w}} {Y : RingedSite.{u₃, v₃, w}}
variable {g' : Hom X' X} {f' : Hom X' Y'} {f : Hom X Y} {g : Hom Y' Y}
variable [(g'.modulePushforward.{z}).IsRightAdjoint]
variable [(g.modulePushforward.{z}).IsRightAdjoint]

/-- The module base-change isomorphism obtained from pullback presentations and an arbitrary
isomorphism between the two reverse direct-image composites. -/
@[stacks 0FN4 "pushforward-isomorphism core"]
noncomputable def isoOfPushforwardIso
    (pg' : PullbackPresentation g') (pg : PullbackPresentation g)
    (e : pg'.pushforwardHom.modulePushforward.{z} ⋙ f'.modulePushforward.{z} ≅
      f.modulePushforward.{z} ⋙ pg.pushforwardHom.modulePushforward.{z}) :
    f.modulePushforward.{z} ⋙ g.modulePullback.{z} ≅
      g'.modulePullback.{z} ⋙ f'.modulePushforward.{z} :=
  (Functor.isoWhiskerRight pg'.iso f'.modulePushforward.{z} ≪≫
    e ≪≫
      Functor.isoWhiskerLeft f.modulePushforward.{z} pg.iso.symm).symm

/-- The base-change isomorphism supplied by compatible direct-image presentations of the two
vertical module pullbacks and a strictly commutative reverse square. -/
@[stacks 0FN4 "(1), pullback presentation"]
noncomputable def baseChangeIso
    (pg' : PullbackPresentation g') (pg : PullbackPresentation g)
    (h : Hom.comp pg'.pushforwardHom f' = Hom.comp f pg.pushforwardHom) :
    f.modulePushforward.{z} ⋙ g.modulePullback.{z} ≅
      g'.modulePullback.{z} ⋙ f'.modulePushforward.{z} :=
  isoOfPushforwardIso pg' pg (CommSq.pushforwardIso h)

/-- The canonical map underlying base change from compatible pullback presentations. -/
@[stacks 0FN4 "(1), comparison"]
noncomputable def comparison
    (pg' : PullbackPresentation g') (pg : PullbackPresentation g)
    (h : Hom.comp pg'.pushforwardHom f' = Hom.comp f pg.pushforwardHom) :
    f.modulePushforward.{z} ⋙ g.modulePullback.{z} ⟶
      g'.modulePullback.{z} ⋙ f'.modulePushforward.{z} :=
  (baseChangeIso pg' pg h).hom

/-- The comparison arising from compatible pullback presentations is invertible. -/
theorem comparison_isIso
    (pg' : PullbackPresentation g') (pg : PullbackPresentation g)
    (h : Hom.comp pg'.pushforwardHom f' = Hom.comp f pg.pushforwardHom) :
    IsIso (comparison pg' pg h) := by
  unfold comparison
  infer_instance

/-- Compatible pullback presentations give the lower-shriek base-change isomorphism. -/
@[stacks 0FN4 "(2), pullback presentation"]
noncomputable def lowerShriekIso
    [(f'.modulePushforward.{z}).IsRightAdjoint]
    [(f.modulePushforward.{z}).IsRightAdjoint]
    [(g'.modulePullback.{z}).IsRightAdjoint]
    [(g.modulePullback.{z}).IsRightAdjoint]
    (pg' : PullbackPresentation g') (pg : PullbackPresentation g)
    (h : Hom.comp pg'.pushforwardHom f' = Hom.comp f pg.pushforwardHom) :
    f'.modulePullback.{z} ⋙ g'.moduleLowerShriek ≅
      g.moduleLowerShriek ⋙ f.modulePullback.{z} :=
  BaseChange.mateIso g' f' f g
    (baseChangeIso pg' pg h)

end PullbackPresentation

end RingedSite.Hom
