module

public import ReasLib.Algebra.Category.ModuleCat.FlatLift.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.FlatLift.ObstructionBaseChange
import StacksCheckRecall

/-!
# Flat lifts along a nilpotent tensor-pushout diagram
-/

@[expose] public section

open CategoryTheory.ModuleCat

universe u

/- Lemma 93.12.2, finite-module tensor-pushout version: the squares express
`P = P' ⊗[A'] A` and `Q = Q' ⊗[P'] P`. The source proof explicitly uses that
`M` is finite in its Ext base-change step. For Noetherian rings, flat
horizontal arrows, and surjective vertical arrows with nilpotent kernels,
if `J' ⊆ P'` satisfies `P' ⧸ J' ≃ Q' ⧸ J' Q'` and every `M_g` for `g ∈ J'`
has an `A'`-flat `(P')_g`-lift, then the finite `A`-flat `P`-module `M`
has an `A'`-flat `P'`-lift if and only if `M ⊗[P] Q` has an `A'`-flat
`Q'`-lift. Nilpotence of the other vertical kernels follows by pushout. -/
@[stacks 0DZ2]
#check (ModuleCat.SquareZeroExtension.existsFlatLift_iff_pushout_of_nilpotent_of_finite :
    ∀ {A' A P' P Q' Q : Type u}
    [CommRing A'] [CommRing A] [CommRing P'] [CommRing P] [CommRing Q'] [CommRing Q]
    [Algebra A' A] [Algebra A' P'] [Algebra A' Q']
    [Algebra A P] [Algebra P' P] [Algebra P' Q'] [Algebra P Q] [Algebra Q' Q]
    [Algebra A' P] [Algebra P' Q]
    [IsScalarTower A' A P] [IsScalarTower A' P' P] [IsScalarTower A' P' Q']
    [IsScalarTower P' P Q] [IsScalarTower P' Q' Q]
    (hpushAP : Algebra.IsPushout A' P' A P)
    (hpushPQ : Algebra.IsPushout P' Q' P Q)
    [IsNoetherianRing A'] [IsNoetherianRing A] [IsNoetherianRing P']
    [IsNoetherianRing P] [IsNoetherianRing Q'] [IsNoetherianRing Q]
    [Module.Flat A' P'] [Module.Flat P' Q'] [Module.Flat A P] [Module.Flat P Q]
    (hsurjA : Function.Surjective (algebraMap A' A))
    (hkerA : IsNilpotent (RingHom.ker (algebraMap A' A)))
    (hsurjP : Function.Surjective (algebraMap P' P))
    (hsurjQ : Function.Surjective (algebraMap Q' Q))
    (J' : Ideal P')
    (hJ : Function.Bijective ((algebraMap P' Q').quotientByIdeal J'))
    (M : ModuleCat.{u} P) [Module.Finite P M]
    (hMflat : Module.Flat A ((ModuleCat.restrictScalars (algebraMap A P)).obj M))
    (hloc : ∀ g ∈ J', NilpotentLift.existsFlatLift_away A' P' g M),
    NilpotentLift.existsFlatLift A' P' M ↔
      NilpotentLift.existsFlatLift A' Q' ((ModuleCat.extendScalars (algebraMap P Q)).obj M))

/- Compatibility check for the older ring-pullback interface. -/
#check @CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift_iff_existsFlatLift_extendScalars

end
