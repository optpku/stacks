module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent.Adjunction
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory Limits

universe u

/- Lemma 39.14.4: for a morphism `f : G ⟶ H` of groupoid schemes whose object map is qcqs,
whose target square is cartesian, and whose codomain source and target maps are flat, equivariant
the explicit equivariant pushforward is right adjoint to pullback. -/
@[stacks 09VH] #check
  (AlgebraicGeometry.GroupoidScheme.QCoh.pullbackPushforwardAdjunctionOfTargetSquare :
    ∀ {S : Scheme.{u}} {G H : GroupoidScheme S} (f : GroupoidScheme.Hom G H)
      (hcart : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
      [QuasiCompact f.obj.left] [QuasiSeparated f.obj.left]
      [Flat H.s.left] [Flat H.t.left],
      (GroupoidScheme.QCoh.pullback f) ⊣ (GroupoidScheme.QCoh.pushforward f hcart))

#check
  (GroupoidScheme.QCoh.pushforward_obj :
    ∀ {S : Scheme.{u}} {G H : GroupoidScheme S} (f : GroupoidScheme.Hom G H)
      (hcart : IsPullback f.arrow.left G.t.left H.t.left f.obj.left)
      [QuasiCompact f.obj.left] [QuasiSeparated f.obj.left]
      [Flat H.s.left] [Flat H.t.left] (A : G.QCoh),
      ((GroupoidScheme.QCoh.pushforward f hcart).obj A).obj =
        (Scheme.QCoh.pushforward f.obj.left).obj A.obj)
