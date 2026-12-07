module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small
public import Mathlib.CategoryTheory.Adjunction.CompositionIso

/-!
# Glueing sheaves on small étale sites

A sheaf on the big étale site of a scheme determines a sheaf on the small
étale site of every scheme over the base. This module packages the compatible
systems obtained in this way and their componentwise morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.SmallGlueing

variable {S : Scheme.{u}}

/-- Pullback of Type-valued sheaves along base change on small étale sites. -/
noncomputable def pullback {T T' : Over S} (f : T' ⟶ T) :
    Sheaf T.left.smallEtaleTopology (Type (u + 1)) ⥤
      Sheaf T'.left.smallEtaleTopology (Type (u + 1)) :=
  (smallEtalePullback f.left).sheafPullback (Type (u + 1))
    T.left.smallEtaleTopology T'.left.smallEtaleTopology

/-- Pullback along an identity is canonically isomorphic to the identity on small étale sheaves. -/
noncomputable def pullbackId (T : Over S) :
    pullback (𝟙 T) ≅ 𝟭 (Sheaf T.left.smallEtaleTopology (Type (u + 1))) :=
  let siteIso : smallEtalePullback (𝟙 T.left) ≅ 𝟭 T.left.Etale :=
    conjugateIsoEquiv
      (MorphismProperty.Over.mapPullbackAdj @Etale ⊤ (𝟙 T.left)
        (inferInstance : Etale (𝟙 T.left)) trivial)
      (Adjunction.id)
      (MorphismProperty.Over.mapId (P := @Etale) (Q := ⊤) T.left).symm
  let e := Adjunction.leftAdjointIdIso
    ((smallEtalePullback (𝟙 T.left)).sheafAdjunctionContinuous (Type (u + 1))
      T.left.smallEtaleTopology T.left.smallEtaleTopology)
    (Functor.sheafPushforwardContinuousId' siteIso
      (Type (u + 1)) T.left.smallEtaleTopology)
  NatIso.ofComponents (fun F ↦ e.app F) (fun f ↦ e.hom.naturality f)

/-- Successive pullbacks of small étale sheaves are canonically isomorphic to pullback along the
composite. -/
noncomputable def pullbackComp {T T' T'' : Over S}
    (f : T' ⟶ T) (g : T'' ⟶ T') :
    pullback f ⋙ pullback g ≅ pullback (g ≫ f) :=
  let siteIso : smallEtalePullback f.left ⋙ smallEtalePullback g.left ≅
      smallEtalePullback (g ≫ f).left :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g.left f.left).symm
  let e := Adjunction.leftAdjointCompIso
    ((smallEtalePullback f.left).sheafAdjunctionContinuous (Type (u + 1))
      T.left.smallEtaleTopology T'.left.smallEtaleTopology)
    ((smallEtalePullback g.left).sheafAdjunctionContinuous (Type (u + 1))
      T'.left.smallEtaleTopology T''.left.smallEtaleTopology)
    ((smallEtalePullback (g ≫ f).left).sheafAdjunctionContinuous (Type (u + 1))
      T.left.smallEtaleTopology T''.left.smallEtaleTopology)
    (Functor.sheafPushforwardContinuousComp' siteIso
      (Type (u + 1)) T.left.smallEtaleTopology T'.left.smallEtaleTopology
        T''.left.smallEtaleTopology)
  NatIso.ofComponents (fun F ↦ e.app F) (fun f ↦ e.hom.naturality f)

/-- A compatible system of sheaves on the small étale sites of schemes over a fixed base. -/
structure Object (S : Scheme.{u}) where
  /-- The sheaf on the small étale site of a scheme over the base. -/
  obj (T : Over S) : Sheaf T.left.smallEtaleTopology (Type (u + 1))
  /-- The comparison from pullback of the sheaf over the target to the sheaf over the source. -/
  transition {T T' : Over S} (f : T' ⟶ T) : (pullback f).obj (obj T) ⟶ obj T'
  /-- The transition along an identity is the canonical identity comparison. -/
  transition_id (T : Over S) : transition (𝟙 T) = (pullbackId T).hom.app (obj T)
  /-- Transition maps satisfy the pullback cocycle condition. -/
  transition_comp {T T' T'' : Over S} (f : T' ⟶ T) (g : T'' ⟶ T') :
    CommSq ((pullbackComp f g).hom.app (obj T)) ((pullback g).map (transition f))
      (transition (g ≫ f)) (transition g)
  /-- A transition along an étale morphism is invertible. -/
  transition_isIso {T T' : Over S} (f : T' ⟶ T) (hf : Etale f.left) :
    IsIso (transition f)

namespace Object

/-- The fields of a compatible small-étale system express identity, composition, and étale
invertibility of its transition maps. -/
theorem spec (F : Object S) :
    (∀ T : Over S, F.transition (𝟙 T) = (pullbackId T).hom.app (F.obj T)) ∧
      (∀ {T T' T'' : Over S} (f : T' ⟶ T) (g : T'' ⟶ T'),
        CommSq ((pullbackComp f g).hom.app (F.obj T))
          ((pullback g).map (F.transition f)) (F.transition (g ≫ f)) (F.transition g)) ∧
      (∀ {T T' : Over S} (f : T' ⟶ T) (hf : Etale f.left), IsIso (F.transition f)) :=
  ⟨F.transition_id, F.transition_comp, F.transition_isIso⟩

end Object

/-- A morphism of compatible small-étale systems is a componentwise sheaf morphism commuting
with every transition map. -/
@[ext]
structure Hom (F G : Object S) where
  /-- The component over a scheme above the base. -/
  app (T : Over S) : F.obj T ⟶ G.obj T
  /-- Component maps commute with pullback transitions. -/
  naturality {T T' : Over S} (f : T' ⟶ T) :
    CommSq ((pullback f).map (app T)) (F.transition f) (G.transition f) (app T')

namespace Hom

theorem ext_app {F G : Object S} {α β : Hom F G}
    (h : ∀ T, α.app T = β.app T) : α = β := by
  cases α with
  | mk appα natα =>
    cases β with
    | mk appβ natβ =>
      dsimp at h ⊢
      congr
      funext T
      exact h T

/-- The identity compatible morphism. -/
def id (F : Object S) : Hom F F where
  app T := 𝟙 (F.obj T)
  naturality _ := by simp

/-- Composition of compatible morphisms. -/
def comp {F G H : Object S} (α : Hom F G) (β : Hom G H) : Hom F H where
  app T := α.app T ≫ β.app T
  naturality {T T'} f := by
    simpa only [Functor.map_comp] using
      CommSq.horiz_comp (α.naturality f) (β.naturality f)

end Hom

/-- The category of compatible systems, bundled without installing a global category instance on
the explicit object structure. -/
noncomputable def category (S : Scheme.{u}) : Cat :=
  { α := Object S
    str :=
      { Hom := Hom
        id := Hom.id
        comp := Hom.comp
        id_comp := by
          intro F G α
          apply Hom.ext_app
          intro T
          simp [Hom.comp, Hom.id]
        comp_id := by
          intro F G α
          apply Hom.ext_app
          intro T
          simp [Hom.comp, Hom.id]
        assoc := by
          intro F G H K α β γ
          apply Hom.ext_app
          intro T
          simp [Hom.comp] } }

/-! The projection from a base-changed small étale object to its original object,
viewed in the big over-category. -/
noncomputable def fromSheafProjection
    {T T' : Over S} (f : T' ⟶ T) (U : T.left.Etale) :
    (SmallToBig.relocalizationFunctor T'.hom).obj
        ((smallEtalePullback f.left).obj U) ⟶
      (SmallToBig.relocalizationFunctor T.hom).obj U :=
  Over.homMk (pullback.fst U.hom f.left) (by
    change pullback.fst U.hom f.left ≫ (U.hom ≫ T.hom) =
      pullback.snd U.hom f.left ≫ T'.hom
    rw [← Category.assoc, pullback.condition]
    exact congrArg (fun k => pullback.snd U.hom f.left ≫ k) f.w)

/-- The map adjoint to the canonical transition from a big étale sheaf, expressed through direct
small-site base change. -/
noncomputable def fromSheafTransitionAdjoint
    (𝒢 : Sheaf (S.overGrothendieckTopology @Etale) (Type (u + 1)))
    {T T' : Over S} (f : T' ⟶ T) :
    (SmallToBig.inverseImage T.hom).obj 𝒢 ⟶
      ((smallEtalePullback f.left).sheafPushforwardContinuous (Type (u + 1))
        T.left.smallEtaleTopology T'.left.smallEtaleTopology).obj
          ((SmallToBig.inverseImage T'.hom).obj 𝒢) :=
  ObjectProperty.homMk
    { app := fun U ↦
        𝒢.1.map
          (fromSheafProjection f U.unop).op
      naturality U V g := by
        change 𝒢.1.map ((SmallToBig.relocalizationFunctor T.hom).map g.unop).op ≫
            𝒢.1.map (fromSheafProjection f V.unop).op =
          𝒢.1.map (fromSheafProjection f U.unop).op ≫
            𝒢.1.map
              ((SmallToBig.relocalizationFunctor T'.hom).map
                ((smallEtalePullback f.left).map g.unop)).op
        have hproj :
            (SmallToBig.relocalizationFunctor T'.hom).map
                ((smallEtalePullback f.left).map g.unop) ≫
                fromSheafProjection f U.unop =
              fromSheafProjection f V.unop ≫
                (SmallToBig.relocalizationFunctor T.hom).map g.unop := by
          ext : 1
          change pullback.lift (pullback.fst V.unop.hom f.left ≫ g.unop.left)
            (pullback.snd V.unop.hom f.left) _ ≫ pullback.fst U.unop.hom f.left =
              pullback.fst V.unop.hom f.left ≫ g.unop.left
          exact pullback.lift_fst (f := U.unop.hom) (g := f.left) _ _ _
        simpa only [op_comp, Functor.map_comp] using
          congrArg (fun k => 𝒢.1.map k.op) hproj.symm
      }

/-- The canonical transition of the compatible system associated to a big étale sheaf. -/
noncomputable def fromSheafTransition
    (𝒢 : Sheaf (S.overGrothendieckTopology @Etale) (Type (u + 1)))
    {T T' : Over S} (f : T' ⟶ T) :
    (pullback f).obj ((SmallToBig.inverseImage T.hom).obj 𝒢) ⟶
      (SmallToBig.inverseImage T'.hom).obj 𝒢 :=
  ((smallEtalePullback f.left).sheafAdjunctionContinuous (Type (u + 1))
    T.left.smallEtaleTopology T'.left.smallEtaleTopology).homEquiv _ _ |>.symm
      (fromSheafTransitionAdjoint 𝒢 f)

/-- The transition induced by restriction is natural in the big étale sheaf. -/
theorem fromSheafTransition_naturality
    {𝒢 ℋ : Sheaf (S.overGrothendieckTopology @Etale) (Type (u + 1))}
    (η : 𝒢 ⟶ ℋ) {T T' : Over S} (f : T' ⟶ T) :
    CommSq ((pullback f).map ((SmallToBig.inverseImage T.hom).map η))
      (fromSheafTransition 𝒢 f) (fromSheafTransition ℋ f)
      ((SmallToBig.inverseImage T'.hom).map η) := by
  constructor
  apply Adjunction.homEquiv_naturality_right_square
    ((smallEtalePullback f.left).sheafAdjunctionContinuous (Type (u + 1))
      T.left.smallEtaleTopology T'.left.smallEtaleTopology)
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  exact (η.hom.naturality (fromSheafProjection f U.unop).op).symm

namespace Object

/-- The compatible system of small-étale sheaves obtained by restricting a big étale sheaf. -/
noncomputable def ofSheaf
    (𝒢 : Sheaf (S.overGrothendieckTopology @Etale) (Type (u + 1))) : Object S where
  obj T := (SmallToBig.inverseImage T.hom).obj 𝒢
  transition f := fromSheafTransition 𝒢 f
  transition_id _ := sorry
  transition_comp _ _ := sorry
  transition_isIso _ _ := sorry

end Object

/-- A morphism of big étale sheaves induces the componentwise compatible morphism between their
small-étale systems. -/
noncomputable def fromSheafMap
    {𝒢 ℋ : Sheaf (S.overGrothendieckTopology @Etale) (Type (u + 1))} (η : 𝒢 ⟶ ℋ) :
    Hom (Object.ofSheaf 𝒢) (Object.ofSheaf ℋ) where
  app T := (SmallToBig.inverseImage T.hom).map η
  naturality f := fromSheafTransition_naturality η f

/-- Restriction of big étale sheaves to their compatible systems on all small étale sites. -/
noncomputable def fromSheaf (S : Scheme.{u}) :
    Sheaf (S.overGrothendieckTopology @Etale) (Type (u + 1)) ⥤ category S where
  obj := Object.ofSheaf
  map := fromSheafMap
  map_id := by
    intro 𝒢
    apply Hom.ext_app
    intro T
    change (SmallToBig.inverseImage T.hom).map (𝟙 𝒢) =
      𝟙 ((SmallToBig.inverseImage T.hom).obj 𝒢)
    exact (SmallToBig.inverseImage T.hom).map_id 𝒢
  map_comp := by
    intro 𝒢 ℋ 𝒦 η θ
    apply Hom.ext_app
    intro T
    change (SmallToBig.inverseImage T.hom).map η ≫
      (SmallToBig.inverseImage T.hom).map θ =
      (SmallToBig.inverseImage T.hom).map (η ≫ θ)
    exact (Functor.map_comp _ η θ).symm

/-- Restriction from the big étale site to compatible sheaves on all small étale sites is an
equivalence of categories. -/
theorem fromSheaf_isEquivalence (S : Scheme.{u}) :
    Functor.IsEquivalence (fromSheaf S) := sorry

end AlgebraicGeometry.Scheme.Etale.SmallGlueing
