module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.Representable

/-!
# Groupoid schemes as groupoids in algebraic spaces

A groupoid scheme over `S` determines a groupoid in algebraic spaces over `S`
by applying `ofOver` to the object scheme, arrow scheme, and structure maps.
The represented endpoints are transparent to inference, so morphism properties
transfer through the generic instances for represented scheme morphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

open AlgebraicGeometry.AlgebraicSpace

private theorem ofOverMap_comp {S : Scheme.{u}} {U V W : Over S}
    (f : U ⟶ V) (g : V ⟶ W) :
    ofOverMap (f ≫ g) = ofOverMap f ≫ ofOverMap g := by
  exact yoneda.map_comp f g

private theorem ofOverMap_id {S : Scheme.{u}} (U : Over S) :
    ofOverMap (𝟙 U) = 𝟙 (ofOver U) := by
  exact yoneda.map_id U

/-- The object scheme of a groupoid scheme, as an algebraic space over `S`. -/
@[reducible]
def objectOver {S : Scheme.{u}} (G : GroupoidScheme S) :
    Over (ofOver (Over.mk (𝟙 S))) :=
  { left := ofOver G.U
    right := Discrete.mk PUnit.unit
    hom := SchemeRealization.toBase (ofOver G.U) }

/-- The arrow scheme of a groupoid scheme, as an algebraic space over `S`. -/
@[reducible]
def arrowOver {S : Scheme.{u}} (G : GroupoidScheme S) :
    Over (ofOver (Over.mk (𝟙 S))) :=
  { left := ofOver G.R
    right := Discrete.mk PUnit.unit
    hom := SchemeRealization.toBase (ofOver G.R) }

/-- The source morphism of a groupoid scheme, as a morphism of algebraic spaces. -/
@[reducible]
def sourceOver {S : Scheme.{u}} (G : GroupoidScheme S) :
    arrowOver G ⟶ objectOver G :=
  { left := ofOverMap G.s
    right := 𝟙 _
    w := by
      change ofOverMap G.s ≫ SchemeRealization.toBase (ofOver G.U) =
        SchemeRealization.toBase (ofOver G.R) ≫ 𝟙 _
      simpa only [Category.comp_id] using
        SchemeRealization.eq_toBase (ofOverMap G.s ≫ SchemeRealization.toBase (ofOver G.U)) }

/-- The target morphism of a groupoid scheme, as a morphism of algebraic spaces. -/
@[reducible]
def targetOver {S : Scheme.{u}} (G : GroupoidScheme S) :
    arrowOver G ⟶ objectOver G :=
  { left := ofOverMap G.t
    right := 𝟙 _
    w := by
      change ofOverMap G.t ≫ SchemeRealization.toBase (ofOver G.U) =
        SchemeRealization.toBase (ofOver G.R) ≫ 𝟙 _
      simpa only [Category.comp_id] using
        SchemeRealization.eq_toBase (ofOverMap G.t ≫ SchemeRealization.toBase (ofOver G.U)) }

/-- The identity-arrow morphism of a groupoid scheme, as a morphism of algebraic
spaces. -/
def identityOver {S : Scheme.{u}} (G : GroupoidScheme S) :
    objectOver G ⟶ arrowOver G :=
  Over.homMk (ofOverMap G.e)
    (SchemeRealization.eq_toBase (ofOverMap G.e ≫ SchemeRealization.toBase (ofOver G.R)))

/-- The inverse-arrow morphism of a groupoid scheme, as a morphism of algebraic
spaces. -/
def inverseOver {S : Scheme.{u}} (G : GroupoidScheme S) :
    arrowOver G ⟶ arrowOver G :=
  Over.homMk (ofOverMap G.i)
    (SchemeRealization.eq_toBase (ofOverMap G.i ≫ SchemeRealization.toBase (ofOver G.R)))

/-- The two projections of the algebraic-space kernel pair commute with source
and target. -/
private theorem kernelPairToOfOver_condition {S : Scheme.{u}} (G : GroupoidScheme S) :
    (pullback.fst (sourceOver G) (targetOver G)).left ≫ ofOverMap G.s =
      (pullback.snd (sourceOver G) (targetOver G)).left ≫ ofOverMap G.t :=
  by
    have h := pullback.condition (f := sourceOver G) (g := targetOver G)
    exact congrArg (fun f => f.left) h

/-- Comparison from the algebraic-space kernel pair of `sourceOver` and
`targetOver` to `ofOver` of the scheme-theoretic fibre product. -/
def kernelPairToOfOver {S : Scheme.{u}} (G : GroupoidScheme S) :
    (pullback (sourceOver G) (targetOver G)).left ⟶ ofOver (pullback G.s G.t) :=
  ((pullback.lift (pullback.fst (sourceOver G) (targetOver G)).left
        (pullback.snd (sourceOver G) (targetOver G)).left
        (by exact kernelPairToOfOver_condition G) :
      (pullback (sourceOver G) (targetOver G)).left.functorOfPoints ⟶
        pullback (yoneda.map G.s) (yoneda.map G.t)) ≫
      (PreservesPullback.iso yoneda G.s G.t).inv :
    (pullback (sourceOver G) (targetOver G)).left.functorOfPoints ⟶
      (ofOver (pullback G.s G.t)).functorOfPoints)

/-- The comparison from the algebraic-space kernel pair to the represented
scheme-theoretic fibre product has the expected projections. -/
private theorem kernelPairToOfOver_fst {S : Scheme.{u}} (G : GroupoidScheme S) :
    kernelPairToOfOver G ≫ ofOverMap (pullback.fst G.s G.t) =
      (pullback.fst (sourceOver G) (targetOver G)).left := by
  change
    ((pullback.lift (pullback.fst (sourceOver G) (targetOver G)).left
        (pullback.snd (sourceOver G) (targetOver G)).left _ :
      (pullback (sourceOver G) (targetOver G)).left.functorOfPoints ⟶
        pullback (yoneda.map G.s) (yoneda.map G.t)) ≫
      (PreservesPullback.iso yoneda G.s G.t).inv ≫
        yoneda.map (pullback.fst G.s G.t)) =
      (pullback.fst (sourceOver G) (targetOver G)).left
  rw [PreservesPullback.iso_inv_fst, pullback.lift_fst]

private theorem kernelPairToOfOver_snd {S : Scheme.{u}} (G : GroupoidScheme S) :
    kernelPairToOfOver G ≫ ofOverMap (pullback.snd G.s G.t) =
      (pullback.snd (sourceOver G) (targetOver G)).left := by
  change
    ((pullback.lift (pullback.fst (sourceOver G) (targetOver G)).left
        (pullback.snd (sourceOver G) (targetOver G)).left _ :
      (pullback (sourceOver G) (targetOver G)).left.functorOfPoints ⟶
        pullback (yoneda.map G.s) (yoneda.map G.t)) ≫
      (PreservesPullback.iso yoneda G.s G.t).inv ≫
        yoneda.map (pullback.snd G.s G.t)) =
      (pullback.snd (sourceOver G) (targetOver G)).left
  rw [PreservesPullback.iso_inv_snd, pullback.lift_snd]

private theorem kernelPairToOfOver_lift {S : Scheme.{u}} (G : GroupoidScheme S)
    {W : (Over S)ᵒᵖ ⥤ Type u}
    (p : W ⟶ (pullback (sourceOver G) (targetOver G)).left.functorOfPoints)
    (a b : W ⟶ yoneda.obj G.R)
    (h : a ≫ yoneda.map G.s = b ≫ yoneda.map G.t)
    (hp_fst : p ≫ (pullback.fst (sourceOver G) (targetOver G)).left = a)
    (hp_snd : p ≫ (pullback.snd (sourceOver G) (targetOver G)).left = b) :
    p ≫ kernelPairToOfOver G =
      (pullback.lift a b h : W ⟶ pullback (yoneda.map G.s) (yoneda.map G.t)) ≫
        (PreservesPullback.iso yoneda G.s G.t).inv := by
  apply (cancel_mono (PreservesPullback.iso yoneda G.s G.t).hom).1
  apply pullback.hom_ext
  · calc
      ((p ≫ kernelPairToOfOver G) ≫
          (PreservesPullback.iso yoneda G.s G.t).hom) ≫
            pullback.fst (yoneda.map G.s) (yoneda.map G.t) = a := by
              have hKfst :
                  kernelPairToOfOver G ≫ yoneda.map (pullback.fst G.s G.t) =
                    (pullback.fst (sourceOver G) (targetOver G)).left := by
                change kernelPairToOfOver G ≫
                  ofOverMap (pullback.fst G.s G.t) = _
                exact kernelPairToOfOver_fst G
              calc
                _ = (p ≫ kernelPairToOfOver G) ≫
                    ((PreservesPullback.iso yoneda G.s G.t).hom ≫
                      pullback.fst (yoneda.map G.s) (yoneda.map G.t)) := by
                        rw [Category.assoc]
                _ = (p ≫ kernelPairToOfOver G) ≫
                    yoneda.map (pullback.fst G.s G.t) := by
                  exact congrArg (fun q => (p ≫ kernelPairToOfOver G) ≫ q)
                    (PreservesPullback.iso_hom_fst yoneda G.s G.t)
                _ = p ≫ (kernelPairToOfOver G ≫
                    yoneda.map (pullback.fst G.s G.t)) := by
                  rw [Category.assoc]
                _ = a := by
                  calc
                    _ = p ≫ (pullback.fst (sourceOver G) (targetOver G)).left := by
                      exact congrArg (fun q => p ≫ q) hKfst
                    _ = a := hp_fst
      _ = ((pullback.lift a b h ≫
          (PreservesPullback.iso yoneda G.s G.t).inv) ≫
            (PreservesPullback.iso yoneda G.s G.t).hom ≫
              pullback.fst (yoneda.map G.s) (yoneda.map G.t)) := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
  · calc
      ((p ≫ kernelPairToOfOver G) ≫
          (PreservesPullback.iso yoneda G.s G.t).hom) ≫
            pullback.snd (yoneda.map G.s) (yoneda.map G.t) = b := by
              have hKsnd :
                  kernelPairToOfOver G ≫ yoneda.map (pullback.snd G.s G.t) =
                    (pullback.snd (sourceOver G) (targetOver G)).left := by
                change kernelPairToOfOver G ≫
                  ofOverMap (pullback.snd G.s G.t) = _
                exact kernelPairToOfOver_snd G
              calc
                _ = (p ≫ kernelPairToOfOver G) ≫
                    ((PreservesPullback.iso yoneda G.s G.t).hom ≫
                      pullback.snd (yoneda.map G.s) (yoneda.map G.t)) := by
                        rw [Category.assoc]
                _ = (p ≫ kernelPairToOfOver G) ≫
                    yoneda.map (pullback.snd G.s G.t) := by
                  exact congrArg (fun q => (p ≫ kernelPairToOfOver G) ≫ q)
                    (PreservesPullback.iso_hom_snd yoneda G.s G.t)
                _ = p ≫ (kernelPairToOfOver G ≫
                    yoneda.map (pullback.snd G.s G.t)) := by
                  rw [Category.assoc]
                _ = b := by
                  calc
                    _ = p ≫ (pullback.snd (sourceOver G) (targetOver G)).left := by
                      exact congrArg (fun q => p ≫ q) hKsnd
                    _ = b := hp_snd
      _ = ((pullback.lift a b h ≫
          (PreservesPullback.iso yoneda G.s G.t).inv) ≫
            (PreservesPullback.iso yoneda G.s G.t).hom ≫
              pullback.snd (yoneda.map G.s) (yoneda.map G.t)) := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]

/-- The composition morphism of a groupoid scheme lies over `S` as an algebraic
space. -/
private theorem composeOver_w {S : Scheme.{u}} (G : GroupoidScheme S) :
    (kernelPairToOfOver G ≫ ofOverMap G.c) ≫ (arrowOver G).hom =
      (pullback (sourceOver G) (targetOver G)).hom :=
  by
    exact (SchemeRealization.eq_toBase _).trans
      (SchemeRealization.eq_toBase _).symm

/-- The composition morphism of a groupoid scheme, as a morphism of algebraic
spaces out of the kernel pair. -/
def composeOver {S : Scheme.{u}} (G : GroupoidScheme S) :
    pullback (sourceOver G) (targetOver G) ⟶ arrowOver G :=
  Over.homMk (kernelPairToOfOver G ≫ ofOverMap G.c) (by exact composeOver_w G)

/-- The source of a composite is the source of its earlier arrow. -/
private theorem ofScheme_comp_source {S : Scheme.{u}} (G : GroupoidScheme S) :
    (composeOver G) ≫ (sourceOver G) = pullback.snd (sourceOver G) (targetOver G) ≫ (sourceOver G) :=
  by
    ext
    change
      (kernelPairToOfOver G ≫ ofOverMap G.c) ≫ ofOverMap G.s =
        (pullback.snd (sourceOver G) (targetOver G)).left ≫ ofOverMap G.s
    rw [Category.assoc, ← ofOverMap_comp, G.comp_source, ofOverMap_comp,
      ← Category.assoc, kernelPairToOfOver_snd]

/-- The target of a composite is the target of its later arrow. -/
private theorem ofScheme_comp_target {S : Scheme.{u}} (G : GroupoidScheme S) :
    (composeOver G) ≫ (targetOver G) = pullback.fst (sourceOver G) (targetOver G) ≫ (targetOver G) :=
  by
    ext
    change
      (kernelPairToOfOver G ≫ ofOverMap G.c) ≫ ofOverMap G.t =
        (pullback.fst (sourceOver G) (targetOver G)).left ≫ ofOverMap G.t
    rw [Category.assoc, ← ofOverMap_comp, G.comp_target, ofOverMap_comp,
      ← Category.assoc, kernelPairToOfOver_fst]

/-- Transport a pullback lift from schemes to the represented presheaves. -/
private theorem ofScheme_lift_comp {S : Scheme.{u}}
    {V X Y Z Q : Over S} (f : X ⟶ Z) (g : Y ⟶ Z) (c : pullback f g ⟶ Q)
    {W : (Over S)ᵒᵖ ⥤ Type u} (p : W ⟶ yoneda.obj V)
    (a : V ⟶ X) (b : V ⟶ Y) (h : a ≫ f = b ≫ g)
    (h' : (p ≫ yoneda.map a) ≫ yoneda.map f =
      (p ≫ yoneda.map b) ≫ yoneda.map g) :
    pullback.lift (p ≫ yoneda.map a) (p ≫ yoneda.map b) h' ≫
        ((PreservesPullback.iso yoneda f g).inv ≫ yoneda.map c) =
      p ≫ yoneda.map (pullback.lift a b h ≫ c) := by
  have hlift :
      pullback.lift (p ≫ yoneda.map a) (p ≫ yoneda.map b) h' ≫
          (PreservesPullback.iso yoneda f g).inv =
        p ≫ yoneda.map (pullback.lift a b h) := by
    apply (cancel_mono (PreservesPullback.iso yoneda f g).hom).1
    apply pullback.hom_ext
    · simp only [Category.assoc, PreservesPullback.iso_hom_fst,
        PreservesPullback.iso_inv_fst, ← yoneda.map_comp, pullback.lift_fst]
    · simp only [Category.assoc, PreservesPullback.iso_hom_snd,
        PreservesPullback.iso_inv_snd, ← yoneda.map_comp, pullback.lift_snd]
  rw [← Category.assoc, hlift, Category.assoc, ← yoneda.map_comp]

/-- Identity arrows have the specified source. -/
private theorem ofScheme_identity_source {S : Scheme.{u}} (G : GroupoidScheme S) :
    (identityOver G) ≫ (sourceOver G) = 𝟙 (objectOver G) :=
  by
    ext
    change ofOverMap G.e ≫ ofOverMap G.s = 𝟙 _
    rw [← ofOverMap_comp, ← ofOverMap_id]
    exact congrArg ofOverMap G.identity_source

/-- Identity arrows have the specified target. -/
private theorem ofScheme_identity_target {S : Scheme.{u}} (G : GroupoidScheme S) :
    (identityOver G) ≫ (targetOver G) = 𝟙 (objectOver G) :=
  by
    ext
    change ofOverMap G.e ≫ ofOverMap G.t = 𝟙 _
    rw [← ofOverMap_comp, ← ofOverMap_id]
    exact congrArg ofOverMap G.identity_target

/-- Inversion exchanges source with target. -/
private theorem ofScheme_inverse_source {S : Scheme.{u}} (G : GroupoidScheme S) :
    (inverseOver G) ≫ (sourceOver G) = (targetOver G) :=
  by
    ext
    change ofOverMap G.i ≫ ofOverMap G.s = ofOverMap G.t
    rw [← ofOverMap_comp]
    exact congrArg ofOverMap G.inverse_source

/-- Inversion exchanges target with source. -/
private theorem ofScheme_inverse_target {S : Scheme.{u}} (G : GroupoidScheme S) :
    (inverseOver G) ≫ (targetOver G) = (sourceOver G) :=
  by
    ext
    change ofOverMap G.i ≫ ofOverMap G.t = ofOverMap G.s
    rw [← ofOverMap_comp]
    exact congrArg ofOverMap G.inverse_target

/-- Composition of represented arrows is associative on every object of points over the base. -/
private theorem ofScheme_associativity {S : Scheme.{u}} (G : GroupoidScheme S) :
    ∀ {T : Over (ofOver (Over.mk (𝟙 S)))} (a b d : T ⟶ (arrowOver G))
      (h_ab : a ≫ (sourceOver G) = b ≫ (targetOver G)) (h_bd : b ≫ (sourceOver G) = d ≫ (targetOver G))
      (h_ab_d : (pullback.lift a b h_ab ≫ (composeOver G)) ≫ (sourceOver G) = d ≫ (targetOver G))
      (h_a_bd : a ≫ (sourceOver G) = (pullback.lift b d h_bd ≫ (composeOver G)) ≫ (targetOver G)),
      pullback.lift (pullback.lift a b h_ab ≫ (composeOver G)) d h_ab_d ≫ (composeOver G) =
        pullback.lift a (pullback.lift b d h_bd ≫ (composeOver G)) h_a_bd ≫ (composeOver G) :=
  by
    intro T a b d h_ab h_bd h_ab_d h_a_bd
    let a' : T.left.functorOfPoints ⟶ yoneda.obj G.R := a.left
    let b' : T.left.functorOfPoints ⟶ yoneda.obj G.R := b.left
    let d' : T.left.functorOfPoints ⟶ yoneda.obj G.R := d.left
    have h_ab' : a' ≫ yoneda.map G.s = b' ≫ yoneda.map G.t := by
      change a.left ≫ ofOverMap G.s = b.left ≫ ofOverMap G.t
      exact congrArg (fun k => k.left) h_ab
    have h_bd' : b' ≫ yoneda.map G.s = d' ≫ yoneda.map G.t := by
      change b.left ≫ ofOverMap G.s = d.left ≫ ofOverMap G.t
      exact congrArg (fun k => k.left) h_bd
    let p_ab0 : T.left.functorOfPoints ⟶
        (pullback (sourceOver G) (targetOver G)).left.functorOfPoints :=
      (pullback.lift a b h_ab).left
    have hp_ab0_fst :
        p_ab0 ≫ (pullback.fst (sourceOver G) (targetOver G)).left = a' := by
      change
        (pullback.lift a b h_ab).left ≫
            (pullback.fst (sourceOver G) (targetOver G)).left = a.left
      exact congrArg (fun k => k.left) (pullback.lift_fst a b h_ab)
    have hp_ab0_snd :
        p_ab0 ≫ (pullback.snd (sourceOver G) (targetOver G)).left = b' := by
      change
        (pullback.lift a b h_ab).left ≫
            (pullback.snd (sourceOver G) (targetOver G)).left = b.left
      exact congrArg (fun k => k.left) (pullback.lift_snd a b h_ab)
    have habK :
        p_ab0 ≫ kernelPairToOfOver G =
          pullback.lift a' b' h_ab' ≫
            (PreservesPullback.iso yoneda G.s G.t).inv := by
      exact kernelPairToOfOver_lift G p_ab0 a' b' h_ab' hp_ab0_fst hp_ab0_snd
    let p_bd0 : T.left.functorOfPoints ⟶
        (pullback (sourceOver G) (targetOver G)).left.functorOfPoints :=
      (pullback.lift b d h_bd).left
    have hp_bd0_fst :
        p_bd0 ≫ (pullback.fst (sourceOver G) (targetOver G)).left = b' := by
      change
        (pullback.lift b d h_bd).left ≫
            (pullback.fst (sourceOver G) (targetOver G)).left = b.left
      exact congrArg (fun k => k.left) (pullback.lift_fst b d h_bd)
    have hp_bd0_snd :
        p_bd0 ≫ (pullback.snd (sourceOver G) (targetOver G)).left = d' := by
      change
        (pullback.lift b d h_bd).left ≫
            (pullback.snd (sourceOver G) (targetOver G)).left = d.left
      exact congrArg (fun k => k.left) (pullback.lift_snd b d h_bd)
    have hbdK :
        p_bd0 ≫ kernelPairToOfOver G =
          pullback.lift b' d' h_bd' ≫
            (PreservesPullback.iso yoneda G.s G.t).inv := by
      exact kernelPairToOfOver_lift G p_bd0 b' d' h_bd' hp_bd0_fst hp_bd0_snd
    have h_ab_d' :
        (pullback.lift a' b' h_ab' ≫
          ((PreservesPullback.iso yoneda G.s G.t).inv ≫ yoneda.map G.c)) ≫
            yoneda.map G.s = d' ≫ yoneda.map G.t := by
      have hh := congrArg (fun k => k.left) h_ab_d
      change
        (p_ab0 ≫ kernelPairToOfOver G) ≫
          ofOverMap G.c ≫ ofOverMap G.s =
            d.left ≫ ofOverMap G.t at hh
      rw [habK] at hh
      change
        (pullback.lift a' b' h_ab' ≫
          (PreservesPullback.iso yoneda G.s G.t).inv ≫ yoneda.map G.c) ≫
            yoneda.map G.s = d' ≫ yoneda.map G.t at hh
      exact hh
    have h_a_bd' :
        a' ≫ yoneda.map G.s =
          (pullback.lift b' d' h_bd' ≫
            ((PreservesPullback.iso yoneda G.s G.t).inv ≫ yoneda.map G.c)) ≫
              yoneda.map G.t := by
      have hh := congrArg (fun k => k.left) h_a_bd
      change
        a.left ≫ ofOverMap G.s =
          (p_bd0 ≫ kernelPairToOfOver G) ≫
            ofOverMap G.c ≫ ofOverMap G.t at hh
      rw [hbdK] at hh
      change
        a' ≫ yoneda.map G.s =
          (pullback.lift b' d' h_bd' ≫
            (PreservesPullback.iso yoneda G.s G.t).inv ≫ yoneda.map G.c) ≫
              yoneda.map G.t at hh
      exact hh
    -- A pair of composable arrows, followed by a third arrow.
    let σ := pullback.snd G.s G.t ≫ G.s
    let x := pullback.fst σ G.t ≫ pullback.fst G.s G.t
    let y := pullback.fst σ G.t ≫ pullback.snd G.s G.t
    let z := pullback.snd σ G.t
    have hxy : x ≫ G.s = y ≫ G.t := by
      simp only [x, y, Category.assoc, pullback.condition]
    have hyz : y ≫ G.s = z ≫ G.t := by
      simpa only [y, z, σ, Category.assoc] using
        (pullback.condition (f := σ) (g := G.t))
    have hxy_z : (pullback.lift x y hxy ≫ G.c) ≫ G.s = z ≫ G.t := by
      simpa only [Category.assoc, G.comp_source, pullback.lift_snd_assoc] using hyz
    have hx_yz : x ≫ G.s = (pullback.lift y z hyz ≫ G.c) ≫ G.t := by
      simpa only [Category.assoc, G.comp_target, pullback.lift_fst_assoc] using hxy
    let p_ab := pullback.lift a' b' h_ab' ≫
      (PreservesPullback.iso yoneda G.s G.t).inv
    have hp_ab : p_ab ≫ yoneda.map σ = d' ≫ yoneda.map G.t := by
      simpa only [p_ab, σ, yoneda.map_comp, Category.assoc,
        PreservesPullback.iso_inv_snd_assoc, pullback.lift_snd_assoc] using h_bd'
    let p := pullback.lift p_ab d' hp_ab ≫
      (PreservesPullback.iso yoneda σ G.t).inv
    have hpx : p ≫ yoneda.map x = a' := by
      simp only [p, x, p_ab, yoneda.map_comp, Category.assoc,
        PreservesPullback.iso_inv_fst_assoc, PreservesPullback.iso_inv_fst,
        pullback.lift_fst_assoc, pullback.lift_fst]
    have hpy : p ≫ yoneda.map y = b' := by
      simp only [p, y, p_ab, yoneda.map_comp, Category.assoc,
        PreservesPullback.iso_inv_fst_assoc, PreservesPullback.iso_inv_snd,
        pullback.lift_fst_assoc, pullback.lift_snd]
    have hpz : p ≫ yoneda.map z = d' := by
      simp only [p, z, yoneda.map_comp, Category.assoc,
        PreservesPullback.iso_inv_snd_assoc, PreservesPullback.iso_inv_snd,
        pullback.lift_snd]
    let c' := (PreservesPullback.iso yoneda G.s G.t).inv ≫ yoneda.map G.c
    have hxy_map : pullback.lift a' b' h_ab' ≫ c' =
        p ≫ yoneda.map (pullback.lift x y hxy ≫ G.c) := by
      simpa only [c', hpx, hpy] using
        (ofScheme_lift_comp G.s G.t G.c p x y hxy
          (by rw [hpx, hpy]; exact h_ab'))
    have hyz_map : pullback.lift b' d' h_bd' ≫ c' =
        p ≫ yoneda.map (pullback.lift y z hyz ≫ G.c) := by
      simpa only [c', hpy, hpz] using
        (ofScheme_lift_comp G.s G.t G.c p y z hyz
          (by rw [hpy, hpz]; exact h_bd'))
    have hleft :
        pullback.lift (pullback.lift a' b' h_ab' ≫ c') d' h_ab_d' ≫ c' =
          p ≫ yoneda.map
            (pullback.lift (pullback.lift x y hxy ≫ G.c) z hxy_z ≫ G.c) := by
      simpa only [← hxy_map, hpz] using
        (ofScheme_lift_comp G.s G.t G.c p
          (pullback.lift x y hxy ≫ G.c) z hxy_z
          (by rw [← hxy_map, hpz]; exact h_ab_d'))
    have hright :
        pullback.lift a' (pullback.lift b' d' h_bd' ≫ c') h_a_bd' ≫ c' =
          p ≫ yoneda.map
            (pullback.lift x (pullback.lift y z hyz ≫ G.c) hx_yz ≫ G.c) := by
      simpa only [hpx, ← hyz_map] using
        (ofScheme_lift_comp G.s G.t G.c p x
          (pullback.lift y z hyz ≫ G.c) hx_yz
          (by rw [hpx, ← hyz_map]; exact h_a_bd'))
    have hqleft :
        ((pullback.lift a b h_ab ≫ composeOver G).left :
          T.left.functorOfPoints ⟶ yoneda.obj G.R) =
          pullback.lift a' b' h_ab' ≫ c' := by
      change
        (p_ab0 ≫ kernelPairToOfOver G) ≫
            ofOverMap G.c = _
      rw [habK]
      simp only [c', ofOverMap]
      exact Category.assoc _ _ _
    have hqbdleft :
        ((pullback.lift b d h_bd ≫ composeOver G).left :
          T.left.functorOfPoints ⟶ yoneda.obj G.R) =
          pullback.lift b' d' h_bd' ≫ c' := by
      change
        (p_bd0 ≫ kernelPairToOfOver G) ≫
            ofOverMap G.c = _
      rw [hbdK]
      simp only [c', ofOverMap]
      exact Category.assoc _ _ _
    let p_outer_ab : T.left.functorOfPoints ⟶
        (pullback (sourceOver G) (targetOver G)).left.functorOfPoints :=
      (pullback.lift (pullback.lift a b h_ab ≫ composeOver G) d h_ab_d).left
    have hp_outer_ab_fst :
        p_outer_ab ≫ (pullback.fst (sourceOver G) (targetOver G)).left =
          pullback.lift a' b' h_ab' ≫ c' := by
      change
        (pullback.lift (pullback.lift a b h_ab ≫ composeOver G) d h_ab_d).left ≫
            (pullback.fst (sourceOver G) (targetOver G)).left = _
      have hh := congrArg (fun k => k.left)
        (pullback.lift_fst (pullback.lift a b h_ab ≫ composeOver G) d h_ab_d)
      exact hh.trans hqleft
    have hp_outer_ab_snd :
        p_outer_ab ≫ (pullback.snd (sourceOver G) (targetOver G)).left = d' := by
      change
        (pullback.lift (pullback.lift a b h_ab ≫ composeOver G) d h_ab_d).left ≫
            (pullback.snd (sourceOver G) (targetOver G)).left = d.left
      exact congrArg (fun k => k.left)
        (pullback.lift_snd (pullback.lift a b h_ab ≫ composeOver G) d h_ab_d)
    let p_outer_a_bd : T.left.functorOfPoints ⟶
        (pullback (sourceOver G) (targetOver G)).left.functorOfPoints :=
      (pullback.lift a (pullback.lift b d h_bd ≫ composeOver G) h_a_bd).left
    have hp_outer_a_bd_fst :
        p_outer_a_bd ≫ (pullback.fst (sourceOver G) (targetOver G)).left = a' := by
      change
        (pullback.lift a (pullback.lift b d h_bd ≫ composeOver G) h_a_bd).left ≫
            (pullback.fst (sourceOver G) (targetOver G)).left = a.left
      exact congrArg (fun k => k.left)
        (pullback.lift_fst a (pullback.lift b d h_bd ≫ composeOver G) h_a_bd)
    have hp_outer_a_bd_snd :
        p_outer_a_bd ≫ (pullback.snd (sourceOver G) (targetOver G)).left =
          pullback.lift b' d' h_bd' ≫ c' := by
      change
        (pullback.lift a (pullback.lift b d h_bd ≫ composeOver G) h_a_bd).left ≫
            (pullback.snd (sourceOver G) (targetOver G)).left = _
      have hh := congrArg (fun k => k.left)
        (pullback.lift_snd a (pullback.lift b d h_bd ≫ composeOver G) h_a_bd)
      exact hh.trans hqbdleft
    have hleft_comp :
        (pullback.lift (pullback.lift a b h_ab ≫ composeOver G) d h_ab_d).left ≫
            (kernelPairToOfOver G ≫ ofOverMap G.c) =
          pullback.lift (pullback.lift a' b' h_ab' ≫ c') d' h_ab_d' ≫ c' := by
      have hk := kernelPairToOfOver_lift G p_outer_ab
        (pullback.lift a' b' h_ab' ≫ c') d' h_ab_d'
        hp_outer_ab_fst hp_outer_ab_snd
      change
        (p_outer_ab ≫ kernelPairToOfOver G) ≫ ofOverMap G.c = _
      rw [hk]
      simp only [c', ofOverMap]
      exact Category.assoc _ _ _
    have hright_comp :
        (pullback.lift a (pullback.lift b d h_bd ≫ composeOver G) h_a_bd).left ≫
            (kernelPairToOfOver G ≫ ofOverMap G.c) =
          pullback.lift a' (pullback.lift b' d' h_bd' ≫ c') h_a_bd' ≫ c' := by
      have hk := kernelPairToOfOver_lift G p_outer_a_bd a'
        (pullback.lift b' d' h_bd' ≫ c') h_a_bd'
        hp_outer_a_bd_fst hp_outer_a_bd_snd
      change
        (p_outer_a_bd ≫ kernelPairToOfOver G) ≫ ofOverMap G.c = _
      rw [hk]
      simp only [c', ofOverMap]
      exact Category.assoc _ _ _
    ext
    change
      (pullback.lift (pullback.lift a b h_ab ≫ composeOver G) d h_ab_d).left ≫
          (kernelPairToOfOver G ≫ ofOverMap G.c) =
        (pullback.lift a (pullback.lift b d h_bd ≫ composeOver G) h_a_bd).left ≫
          (kernelPairToOfOver G ≫ ofOverMap G.c)
    rw [hleft_comp, hright_comp]
    calc
      _ = p ≫ yoneda.map
          (pullback.lift (pullback.lift x y hxy ≫ G.c) z hxy_z ≫ G.c) := hleft
      _ = p ≫ yoneda.map
          (pullback.lift x (pullback.lift y z hyz ≫ G.c) hx_yz ≫ G.c) := by
            rw [G.associativity x y z hxy hyz hxy_z hx_yz]
      _ = _ := hright.symm

/-- Composing an arrow with the identity at its source does not change it. -/
private theorem ofScheme_right_identity {S : Scheme.{u}} (G : GroupoidScheme S) :
    ∀ {T : Over (ofOver (Over.mk (𝟙 S)))} (a : T ⟶ (arrowOver G))
      (h : a ≫ (sourceOver G) = ((a ≫ (sourceOver G)) ≫ (identityOver G)) ≫ (targetOver G)),
      pullback.lift a ((a ≫ (sourceOver G)) ≫ (identityOver G)) h ≫ (composeOver G) = a :=
  by
    intro T a h
    let a' : T.left.functorOfPoints ⟶ yoneda.obj G.R := a.left
    let b' : T.left.functorOfPoints ⟶ yoneda.obj G.R :=
      (a.left ≫ ofOverMap G.s) ≫ ofOverMap G.e
    have h' : a' ≫ yoneda.map G.s = b' ≫ yoneda.map G.t := by
      change a.left ≫ ofOverMap G.s =
        ((a.left ≫ ofOverMap G.s) ≫ ofOverMap G.e) ≫ ofOverMap G.t
      exact congrArg (fun k => k.left) h
    let p : T.left.functorOfPoints ⟶
        (pullback (sourceOver G) (targetOver G)).left.functorOfPoints :=
      (pullback.lift a ((a ≫ sourceOver G) ≫ identityOver G) h).left
    have hp_fst :
        p ≫ (pullback.fst (sourceOver G) (targetOver G)).left = a' := by
      change
        (pullback.lift a ((a ≫ sourceOver G) ≫ identityOver G) h).left ≫
            (pullback.fst (sourceOver G) (targetOver G)).left = a.left
      exact congrArg (fun k => k.left)
        (pullback.lift_fst a ((a ≫ sourceOver G) ≫ identityOver G) h)
    have hp_snd :
        p ≫ (pullback.snd (sourceOver G) (targetOver G)).left = b' := by
      change
        (pullback.lift a ((a ≫ sourceOver G) ≫ identityOver G) h).left ≫
            (pullback.snd (sourceOver G) (targetOver G)).left = _
      have hh := congrArg (fun k => k.left)
        (pullback.lift_snd a ((a ≫ sourceOver G) ≫ identityOver G) h)
      exact hh
    have hk := kernelPairToOfOver_lift G p a' b' h' hp_fst hp_snd
    have h0 : 𝟙 G.R ≫ G.s = ((𝟙 G.R ≫ G.s) ≫ G.e) ≫ G.t := by
      simp [Category.assoc, G.identity_target]
    have hcomp :
        pullback.lift a' b' h' ≫
            ((PreservesPullback.iso yoneda G.s G.t).inv ≫ yoneda.map G.c) = a' := by
      have hh := ofScheme_lift_comp G.s G.t G.c a' (𝟙 G.R)
        ((𝟙 G.R ≫ G.s) ≫ G.e) h0
        (by
          change a' ≫ yoneda.map G.s = b' ≫ yoneda.map G.t
          exact h')
      rw [G.right_identity (𝟙 G.R) h0] at hh
      exact hh
    ext
    change p ≫ (kernelPairToOfOver G ≫ ofOverMap G.c) = a.left
    calc
      _ = (p ≫ kernelPairToOfOver G) ≫ ofOverMap G.c := by rw [Category.assoc]
      _ = (pullback.lift a' b' h' ≫
        (PreservesPullback.iso yoneda G.s G.t).inv) ≫ ofOverMap G.c := by
          rw [hk]
          rfl
      _ = a.left := by
        change pullback.lift a' b' h' ≫
          ((PreservesPullback.iso yoneda G.s G.t).inv ≫ yoneda.map G.c) = a'
        exact hcomp

/-- Composing the identity at the target of an arrow with that arrow does not change it. -/
private theorem ofScheme_left_identity {S : Scheme.{u}} (G : GroupoidScheme S) :
    ∀ {T : Over (ofOver (Over.mk (𝟙 S)))} (a : T ⟶ (arrowOver G))
      (h : ((a ≫ (targetOver G)) ≫ (identityOver G)) ≫ (sourceOver G) = a ≫ (targetOver G)),
      pullback.lift ((a ≫ (targetOver G)) ≫ (identityOver G)) a h ≫ (composeOver G) = a :=
  by
    intro T a h
    let a' : T.left.functorOfPoints ⟶ yoneda.obj G.R := a.left
    let b' : T.left.functorOfPoints ⟶ yoneda.obj G.R :=
      (a.left ≫ ofOverMap G.t) ≫ ofOverMap G.e
    have h' : b' ≫ yoneda.map G.s = a' ≫ yoneda.map G.t := by
      change ((a.left ≫ ofOverMap G.t) ≫ ofOverMap G.e) ≫ ofOverMap G.s =
        a.left ≫ ofOverMap G.t
      exact congrArg (fun k => k.left) h
    let p : T.left.functorOfPoints ⟶
        (pullback (sourceOver G) (targetOver G)).left.functorOfPoints :=
      (pullback.lift ((a ≫ targetOver G) ≫ identityOver G) a h).left
    have hp_fst :
        p ≫ (pullback.fst (sourceOver G) (targetOver G)).left = b' := by
      change
        (pullback.lift ((a ≫ targetOver G) ≫ identityOver G) a h).left ≫
            (pullback.fst (sourceOver G) (targetOver G)).left = _
      have hh := congrArg (fun k => k.left)
        (pullback.lift_fst ((a ≫ targetOver G) ≫ identityOver G) a h)
      exact hh
    have hp_snd :
        p ≫ (pullback.snd (sourceOver G) (targetOver G)).left = a' := by
      change
        (pullback.lift ((a ≫ targetOver G) ≫ identityOver G) a h).left ≫
            (pullback.snd (sourceOver G) (targetOver G)).left = a.left
      exact congrArg (fun k => k.left)
        (pullback.lift_snd ((a ≫ targetOver G) ≫ identityOver G) a h)
    have hk := kernelPairToOfOver_lift G p b' a' h' hp_fst hp_snd
    have h0 : ((𝟙 G.R ≫ G.t) ≫ G.e) ≫ G.s = 𝟙 G.R ≫ G.t := by
      simp [Category.assoc, G.identity_source]
    have hcomp :
        pullback.lift b' a' h' ≫
            ((PreservesPullback.iso yoneda G.s G.t).inv ≫ yoneda.map G.c) = a' := by
      have hh := ofScheme_lift_comp G.s G.t G.c a'
        ((𝟙 G.R ≫ G.t) ≫ G.e) (𝟙 G.R) h0
        (by
          exact congrArg (fun q => a' ≫ yoneda.map q) h0)
      rw [G.left_identity (𝟙 G.R) h0] at hh
      exact hh
    ext
    change p ≫ (kernelPairToOfOver G ≫ ofOverMap G.c) = a.left
    calc
      _ = (p ≫ kernelPairToOfOver G) ≫ ofOverMap G.c := by rw [Category.assoc]
      _ = (pullback.lift b' a' h' ≫
        (PreservesPullback.iso yoneda G.s G.t).inv) ≫ ofOverMap G.c := by
          rw [hk]
          rfl
      _ = a.left := by
        change pullback.lift b' a' h' ≫
          ((PreservesPullback.iso yoneda G.s G.t).inv ≫ yoneda.map G.c) = a'
        exact hcomp

/-- Composing an arrow after its inverse gives the identity at its target. -/
private theorem ofScheme_inverse_comp {S : Scheme.{u}} (G : GroupoidScheme S) :
    ∀ {T : Over (ofOver (Over.mk (𝟙 S)))} (a : T ⟶ (arrowOver G))
      (h : a ≫ (sourceOver G) = (a ≫ (inverseOver G)) ≫ (targetOver G)),
      pullback.lift a (a ≫ (inverseOver G)) h ≫ (composeOver G) = (a ≫ (targetOver G)) ≫ (identityOver G) :=
  by
    intro T a h
    let a' : T.left.functorOfPoints ⟶ yoneda.obj G.R := a.left
    let b' : T.left.functorOfPoints ⟶ yoneda.obj G.R :=
      a.left ≫ ofOverMap G.i
    have h' : a' ≫ yoneda.map G.s = b' ≫ yoneda.map G.t := by
      change a.left ≫ ofOverMap G.s =
        (a.left ≫ ofOverMap G.i) ≫ ofOverMap G.t
      exact congrArg (fun k => k.left) h
    let p : T.left.functorOfPoints ⟶
        (pullback (sourceOver G) (targetOver G)).left.functorOfPoints :=
      (pullback.lift a (a ≫ inverseOver G) h).left
    have hp_fst :
        p ≫ (pullback.fst (sourceOver G) (targetOver G)).left = a' := by
      change
        (pullback.lift a (a ≫ inverseOver G) h).left ≫
            (pullback.fst (sourceOver G) (targetOver G)).left = a.left
      exact congrArg (fun k => k.left) (pullback.lift_fst a (a ≫ inverseOver G) h)
    have hp_snd :
        p ≫ (pullback.snd (sourceOver G) (targetOver G)).left = b' := by
      change
        (pullback.lift a (a ≫ inverseOver G) h).left ≫
            (pullback.snd (sourceOver G) (targetOver G)).left = _
      have hh := congrArg (fun k => k.left)
        (pullback.lift_snd a (a ≫ inverseOver G) h)
      exact hh
    have hk := kernelPairToOfOver_lift G p a' b' h' hp_fst hp_snd
    have h0 : 𝟙 G.R ≫ G.s = (𝟙 G.R ≫ G.i) ≫ G.t := by
      simp [G.inverse_target]
    have hcomp :
        pullback.lift a' b' h' ≫
            ((PreservesPullback.iso yoneda G.s G.t).inv ≫ yoneda.map G.c) =
          (a' ≫ yoneda.map G.t) ≫ yoneda.map G.e := by
      have hh := ofScheme_lift_comp G.s G.t G.c a' (𝟙 G.R) (𝟙 G.R ≫ G.i) h0
        (by exact congrArg (fun q => a' ≫ yoneda.map q) h0)
      rw [G.inverse_comp (𝟙 G.R) h0] at hh
      exact hh
    ext
    change p ≫ (kernelPairToOfOver G ≫ ofOverMap G.c) =
      (a' ≫ yoneda.map G.t) ≫ yoneda.map G.e
    calc
      _ = (p ≫ kernelPairToOfOver G) ≫ ofOverMap G.c := by rw [Category.assoc]
      _ = (pullback.lift a' b' h' ≫
        (PreservesPullback.iso yoneda G.s G.t).inv) ≫ ofOverMap G.c := by
          rw [hk]
          rfl
      _ = (a' ≫ yoneda.map G.t) ≫ yoneda.map G.e := by
        change pullback.lift a' b' h' ≫
          ((PreservesPullback.iso yoneda G.s G.t).inv ≫ yoneda.map G.c) = _
        exact hcomp

/-- Composing the inverse of an arrow after it gives the identity at its source. -/
private theorem ofScheme_comp_inverse {S : Scheme.{u}} (G : GroupoidScheme S) :
    ∀ {T : Over (ofOver (Over.mk (𝟙 S)))} (a : T ⟶ (arrowOver G))
      (h : (a ≫ (inverseOver G)) ≫ (sourceOver G) = a ≫ (targetOver G)),
      pullback.lift (a ≫ (inverseOver G)) a h ≫ (composeOver G) = (a ≫ (sourceOver G)) ≫ (identityOver G) :=
  by
    intro T a h
    let a' : T.left.functorOfPoints ⟶ yoneda.obj G.R := a.left
    let b' : T.left.functorOfPoints ⟶ yoneda.obj G.R :=
      a.left ≫ ofOverMap G.i
    have h' : b' ≫ yoneda.map G.s = a' ≫ yoneda.map G.t := by
      change (a.left ≫ ofOverMap G.i) ≫ ofOverMap G.s =
        a.left ≫ ofOverMap G.t
      exact congrArg (fun k => k.left) h
    let p : T.left.functorOfPoints ⟶
        (pullback (sourceOver G) (targetOver G)).left.functorOfPoints :=
      (pullback.lift (a ≫ inverseOver G) a h).left
    have hp_fst :
        p ≫ (pullback.fst (sourceOver G) (targetOver G)).left = b' := by
      change
        (pullback.lift (a ≫ inverseOver G) a h).left ≫
            (pullback.fst (sourceOver G) (targetOver G)).left = _
      have hh := congrArg (fun k => k.left)
        (pullback.lift_fst (a ≫ inverseOver G) a h)
      exact hh
    have hp_snd :
        p ≫ (pullback.snd (sourceOver G) (targetOver G)).left = a' := by
      change
        (pullback.lift (a ≫ inverseOver G) a h).left ≫
            (pullback.snd (sourceOver G) (targetOver G)).left = a.left
      exact congrArg (fun k => k.left)
        (pullback.lift_snd (a ≫ inverseOver G) a h)
    have hk := kernelPairToOfOver_lift G p b' a' h' hp_fst hp_snd
    have h0 : (𝟙 G.R ≫ G.i) ≫ G.s = 𝟙 G.R ≫ G.t := by
      simp [G.inverse_source]
    have hcomp :
        pullback.lift b' a' h' ≫
            ((PreservesPullback.iso yoneda G.s G.t).inv ≫ yoneda.map G.c) =
          (a' ≫ yoneda.map G.s) ≫ yoneda.map G.e := by
      have hh := ofScheme_lift_comp G.s G.t G.c a'
        (𝟙 G.R ≫ G.i) (𝟙 G.R) h0
        (by exact congrArg (fun q => a' ≫ yoneda.map q) h0)
      rw [G.comp_inverse (𝟙 G.R) h0] at hh
      exact hh
    ext
    change p ≫ (kernelPairToOfOver G ≫ ofOverMap G.c) =
      (a' ≫ yoneda.map G.s) ≫ yoneda.map G.e
    calc
      _ = (p ≫ kernelPairToOfOver G) ≫ ofOverMap G.c := by rw [Category.assoc]
      _ = (pullback.lift b' a' h' ≫
        (PreservesPullback.iso yoneda G.s G.t).inv) ≫ ofOverMap G.c := by
          rw [hk]
          rfl
      _ = (a' ≫ yoneda.map G.s) ≫ yoneda.map G.e := by
        change pullback.lift b' a' h' ≫
          ((PreservesPullback.iso yoneda G.s G.t).inv ≫ yoneda.map G.c) = _
        exact hcomp

/-- A groupoid scheme over `S`, regarded as a groupoid in algebraic spaces over
`S` by applying `ofOver` to objects, arrows, and structure maps. -/
@[reducible]
def ofScheme {S : Scheme.{u}} (G : GroupoidScheme S) :
    GroupoidAlgebraicSpace (ofOver (Over.mk (𝟙 S))) where
  U := objectOver G
  R := arrowOver G
  s := sourceOver G
  t := targetOver G
  c := composeOver G
  e := identityOver G
  i := inverseOver G
  comp_source := by exact ofScheme_comp_source G
  comp_target := by exact ofScheme_comp_target G
  identity_source := by exact ofScheme_identity_source G
  identity_target := by exact ofScheme_identity_target G
  inverse_source := by exact ofScheme_inverse_source G
  inverse_target := by exact ofScheme_inverse_target G
  associativity := by exact ofScheme_associativity G
  right_identity := by exact ofScheme_right_identity G
  left_identity := by exact ofScheme_left_identity G
  inverse_comp := by exact ofScheme_inverse_comp G
  comp_inverse := by exact ofScheme_comp_inverse G

/-- The object space of `ofScheme G` is `ofOver` of the object scheme. -/
theorem ofScheme_U {S : Scheme.{u}} (G : GroupoidScheme S) :
    (ofScheme G).U.left = ofOver G.U :=
  rfl

/-- The arrow space of `ofScheme G` is `ofOver` of the arrow scheme. -/
theorem ofScheme_R {S : Scheme.{u}} (G : GroupoidScheme S) :
    (ofScheme G).R.left = ofOver G.R :=
  rfl

end AlgebraicGeometry.GroupoidAlgebraicSpace
