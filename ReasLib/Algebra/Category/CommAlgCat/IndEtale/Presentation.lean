module

public import ReasLib.RingTheory.Etale.SmallPresentation
public import ReasLib.Algebra.Category.CommAlgCat.IndEtale.Objects
public import Mathlib.Algebra.Ring.Shrink

/-!
# Explicit ind-étale presentation data

The finite étale presentation/factorization layer is provided by
`ReasLib.RingTheory.Etale.SmallPresentation`; this file retains the
owner-specific raw ind-étale presentation interface.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits TensorProduct
noncomputable section
universe u v w x

namespace CommAlgCat.IndEtale

/-- A filtered diagram of étale algebras over the lifted base, with compatible
structure maps and a colimit witness identifying its colimit with the lifted target. -/
structure RawPresentation {A : Type u} [CommRing A] (D : IndEtale.{v} A) where
  /-- The bundled category indexing the presentation. -/
  Index : Cat.{max u v, max u v}
  /-- The index is filtered. -/
  filtered : IsFiltered Index
  diagram : Index ⥤ CommRingCat.{max u v}
  fromBase : (Functor.const Index).obj (CommRingCat.of (ULift.{v} A)) ⟶ diagram
  toTarget : diagram ⟶ (Functor.const Index).obj (CommRingCat.of (ULift.{u} D))
  isColimit : IsColimit (Cocone.mk _ toTarget)
  etale : ∀ i, (fromBase.app i).hom.Etale
  comm : ∀ i, fromBase.app i ≫ toTarget.app i =
    CommRingCat.ofHom (algebraMap A D).ulift


/-- The filtered étale diagram, structure maps, and colimit witness supplied by
an ind-étale algebra. -/
def rawPresentation {A : Type u} [CommRing A] (D : IndEtale.{v} A) :
    RawPresentation D := by
  let h := D.property
  let J := h.choose
  let hJ := h.choose_spec
  -- The supplied ind-étale witness fixes the category structure on its selected index;
  -- the following functors and bundled category must use precisely this structure.
  letI := hJ.choose
  let hcat := hJ.choose_spec
  let hfiltered := hcat.choose_spec
  let F := hfiltered.choose
  let hF := hfiltered.choose_spec
  let t := hF.choose
  let ht := hF.choose_spec
  let s := ht.choose
  let hs := ht.choose_spec
  let hc := hs.choose
  let hst := hs.choose_spec
  exact ⟨Cat.of J, hcat.choose, F, t, s, hc, fun i ↦ (hst i).1, fun i ↦ (hst i).2⟩

namespace RawPresentation

variable {A : Type u} [CommRing A] {D : IndEtale.{v} A} (P : RawPresentation D)

/-- A stage of the presentation, bundled with its scalar action from the lifted base. -/
def stage (i : P.Index) : CommAlgCat.{max u v} A :=
  @CommAlgCat.of A _ (P.diagram.obj i) _
    (((P.fromBase.app i).hom.comp ULift.ringEquiv.symm.toRingHom).toAlgebra)

/-- The scalar action on a bundled presentation stage. -/
@[reducible]
def stageAlgebra (i : P.Index) : Algebra A (P.stage i) := inferInstance

/-- Each bundled stage is étale over the original base. -/
theorem stageEtale (i : P.Index) : Algebra.Etale A (P.stage i) := by
  exact @Algebra.Etale.comp A (ULift.{v} A) (P.stage i) _ _
    (ULift.ringEquiv.symm.toRingHom.toAlgebra) _ (P.stageAlgebra i)
    ((P.fromBase.app i).hom.toAlgebra)
    (@IsScalarTower.of_algebraMap_eq A (ULift.{v} A) (P.stage i) _ _ _
      (ULift.ringEquiv.symm.toRingHom.toAlgebra) ((P.fromBase.app i).hom.toAlgebra)
      (P.stageAlgebra i) (fun _ ↦ rfl))
    (RingHom.Etale.of_bijective (f := (ULift.ringEquiv : ULift.{v} A ≃+* A).symm.toRingHom)
      ULift.ringEquiv.symm.bijective).toAlgebra (P.etale i).toAlgebra

/-- The stage map to the input algebra, with the scalar lift removed. -/
def stageToTarget (i : P.Index) : P.stage i →ₐ[A] D where
  toRingHom := ULift.ringEquiv.toRingHom.comp (P.toTarget.app i).hom
  commutes' := by
    intro a
    change ULift.ringEquiv ((P.toTarget.app i).hom
      ((P.fromBase.app i).hom (ULift.up a))) = algebraMap A D a
    have h := congrArg CommRingCat.Hom.hom (P.comm i)
    have h' := congrArg (fun g => g (ULift.up a)) h
    have h'' := congrArg (fun z => ULift.ringEquiv z) h'
    change ULift.ringEquiv ((P.toTarget.app i).hom
      ((P.fromBase.app i).hom (ULift.up a))) = algebraMap A D a at h''
    exact h''

/-- Descend a compatible family of stage maps to a ring in any universe.
The range of the polynomial evaluation is small enough for the original
colimit eliminator; its inclusion then returns the map to the given target. -/
def descRing {T : Type w} [CommRing T]
    (maps : ∀ i, P.stage i →+* T)
    (naturality : ∀ {i j} (f : i ⟶ j),
      (maps j).comp (P.diagram.map f).hom = maps i) : D →+* T := by
  let evaluation : MvPolynomial (Σ i : P.Index, P.stage i) ℤ →+* T :=
    MvPolynomial.eval₂Hom (Int.castRingHom T) (fun x ↦ maps x.1 x.2)
  -- The supplied colimit eliminates into rings in its own universe. Shrinking the
  -- range of this fixed evaluation gives such a ring; `Shrink` requires its scoped smallness.
  letI : Small.{max u v} evaluation.range :=
    small_of_surjective evaluation.rangeRestrict_surjective
  let c : Cocone P.diagram :=
    { pt := CommRingCat.of (Shrink.{max u v} evaluation.range)
      ι :=
        { app i := CommRingCat.ofHom
            ((Shrink.ringEquiv evaluation.range).symm.toRingHom.comp
              ((maps i).codRestrict evaluation.range
                (fun x ↦ ⟨MvPolynomial.X ⟨i, x⟩, by simp [evaluation]⟩)))
          naturality := sorry } }
  exact evaluation.range.subtype.comp
    ((Shrink.ringEquiv evaluation.range).toRingHom.comp
      ((P.isColimit.desc c).hom.comp ULift.ringEquiv.symm.toRingHom))

/-- The universe-independent descent map recovers its prescribed stage maps. -/
theorem descRing_comp {T : Type w} [CommRing T]
    (maps : ∀ i, P.stage i →+* T)
    (naturality : ∀ {i j} (f : i ⟶ j),
      (maps j).comp (P.diagram.map f).hom = maps i) (i : P.Index) :
    (P.descRing maps naturality).comp (P.stageToTarget i).toRingHom = maps i := sorry

end RawPresentation

/-- A compatible family of algebra maps on all étale stages mapping to `D`.
This is used internally to descend the explicit factorization maps. -/
structure EtaleStageCocone {A : Type u} [CommRing A] (D : IndEtale.{u} A)
    (T : Type u) [CommRing T] [Algebra A T] where
  app : ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra.Etale A B],
    (B →ₐ[A] D) → B →ₐ[A] T
  naturality : ∀ (B B' : Type u) [CommRing B] [CommRing B']
    [Algebra A B] [Algebra A B'] [Algebra.Etale A B] [Algebra.Etale A B']
    (g : B →ₐ[A] B') (f : B' →ₐ[A] D),
    (app B' f).comp g = app B (f.comp g)

namespace EtaleStageCocone

variable {A : Type u} [CommRing A] {D : IndEtale.{u} A}
    {T : Type u} [CommRing T] [Algebra A T] (c : EtaleStageCocone D T)

/-- Restrict the compatible stage maps to the input algebra's original diagram. -/
def rawCocone : Cocone (rawPresentation D).diagram where
  pt := CommRingCat.of T
  ι :=
    { app i := CommRingCat.ofHom
        (@EtaleStageCocone.app _ _ _ _ _ _ c ((rawPresentation D).stage i)
          _ _ ((rawPresentation D).stageEtale i)
          ((rawPresentation D).stageToTarget i)).toRingHom
      naturality := sorry }

/-- Descent along the original, supplied ind-étale colimit witness. -/
def desc : D →ₐ[A] T where
  toRingHom := ((rawPresentation D).isColimit.desc c.rawCocone).hom.comp
    ULift.ringEquiv.symm.toRingHom
  commutes' := sorry

/-- The descended map restricts to the designated map on each étale stage. -/
theorem desc_comp (B : Type u) [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (f : B →ₐ[A] D) :
    c.desc.comp f = c.app B f := sorry

end EtaleStageCocone


end CommAlgCat.IndEtale
