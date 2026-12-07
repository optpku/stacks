module

import StacksCheckRecall
public import ReasLib.RingTheory.CotangentComplex.NaiveComparison.Self
public import ReasLib.RingTheory.CotangentComplex.DerivedExt
public import ReasLib.RingTheory.RingHom.SquareZero.DerivedObstruction

/-!
# Deformations of ring maps and the cotangent complex

The obstruction, translation torsor, and automorphism comparison for a
square-zero deformation are supplied by the full cotangent complex.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory DerivedCategory
open Algebra.CotangentComplex RingHom.SquareZeroExtension
open scoped DerivedExt

variable {A' A : Type u} [CommRing A'] [CommRing A]
variable (π : A' →+* A) [π.IsSquareZeroExtension]
variable (B : Type u) [CommRing B] [Algebra A B]
variable {N : Type u} [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
variable (c : KernelModule π →ₗ[A] N)

/- Lemma 92.16.1
The canonical Ext² obstruction vanishes precisely when the square-zero deformation
problem has a solution. Given a solution, its isomorphism classes form a torsor
under Ext¹, and its compatible automorphisms are canonically Ext⁰.
-/
@[stacks 08SP] #check
  (RingHom.SquareZeroExtension.existenceObstruction_eq_zero_iff π B c :
    existenceObstruction π B c = 0 ↔
      Nonempty (Solution (B := B) (N := N) π c))

@[stacks 08SP] #check (RingHom.SquareZeroExtension.derivedAddTorsor π B c :
  Solution (B := B) (N := N) π c →
    AddTorsor (Ext⁽(1 : ℤ)⁾(derived A B, coeffSingle B N)) (IsoClass π B c))

@[stacks 08SP] #check (RingHom.SquareZeroExtension.autEquiv π B c :
  (S : Solution (B := B) (N := N) π c) →
    Ext⁽(0 : ℤ)⁾(derived A B, coeffSingle B N) ≃ FittingMap (compare S S))
