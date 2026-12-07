module

public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace.AffinePlane
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RightAdjoint.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyOfType
public import ReasLib.RingTheory.RingHom.Perfect.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- For the blowup of the affine plane at the origin, derived pullback of the
right adjoint on the structure sheaf and the right adjoint of its derived pullback
are not isomorphic (Stacks, Tag 0AAC). On the exceptional divisor these are
`O_E(-1)[0]` and `O_E(-2)[1]`, respectively.

The legacy name refers to failure of base change at the level of objects. No
comparison map is asserted here: the canonical right mate is not invertible in
this square, so its inverse cannot be used to define such a map. -/
theorem blowupOriginBaseChange_not_isIso (k : Type u) [Field k] :
    let Y := Spec (CommRingCat.of (PuncturedAffinePlane.coordinateRing k))
    let I := Scheme.idealSheafDataOfIdealOnSpec (PuncturedAffinePlane.originIdeal k)
    ∀ {X : Scheme.{u}} (f : X ⟶ Y) [IsBlowup f I]
      [IsProper f] [LocallyOfType RingHom.IsPerfectRingMap f]
      (f' : (I.comap f).subscheme ⟶ I.subscheme)
      [QuasiCompact f'] [QuasiSeparated f']
      (sq : IsPullback (I.comap f).subschemeι f' f I.subschemeι)
      [LocallyOfType RingHom.IsPerfectRingMap I.subschemeι]
      (a : DerivedQCoh Y ⥤ DerivedQCoh X)
      (a' : DerivedQCoh I.subscheme ⥤ DerivedQCoh (I.comap f).subscheme)
      (fAdjunction : pushforwardCohomologyIn f ⊣ a)
      (f'Adjunction : pushforwardCohomologyIn f' ⊣ a'),
      ¬ Nonempty
        ((pullback (I.comap f).subschemeι).obj (a.obj (structureSheaf Y)) ≅
          a'.obj ((pullback I.subschemeι).obj (structureSheaf Y))) := sorry

/-- For the blowup of the affine plane at the origin, the blowup morphism and
the origin immersion are not Tor independent. -/
theorem blowupOrigin_not_torIndependent (k : Type u) [Field k] :
    let Y := Spec (CommRingCat.of (PuncturedAffinePlane.coordinateRing k))
    let I := Scheme.idealSheafDataOfIdealOnSpec (PuncturedAffinePlane.originIdeal k)
    ∀ {X : Scheme.{u}} (f : X ⟶ Y) [IsBlowup f I]
      [IsProper f] [LocallyOfType RingHom.IsPerfectRingMap f]
      [LocallyOfType RingHom.IsPerfectRingMap I.subschemeι],
      ¬ Scheme.TorIndependentOver (Over.mk f) (Over.mk I.subschemeι) := sorry

end AlgebraicGeometry.Scheme.DerivedQCoh
