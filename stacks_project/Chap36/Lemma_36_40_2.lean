module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.PrincipalOpen.KoszulDetection

@[expose] public section

open CategoryTheory
open DerivedCategory.TStructure
open scoped DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

open RingedSpace.ModuleDerived.Koszul
open RingedSpace.OpenSubspace.Pushforward
open KoszulComplex.PowerTower
open PrincipalOpenCech

/- Lemma 36.40.2 (1): vanishing of `Ext⁽n⁾(K, E.obj)` for every `n ≤ a + 1`, where
`K` is the affine stage-zero Koszul object associated to `f`, makes the upper truncation
at `a` of the canonical map `E.obj ⟶ Rj_*(E.obj|_U)` an isomorphism. -/
-- The printed Stacks implication is false: A = k[x], f = (x), E = O_X, a = 0 gives A → A[1/x], not an iso.
@[stacks 0GEK] #check
  (AlgebraicGeometry.Scheme.DerivedQCoh.truncLEOpenUnit_isIso_of_extSubsingleton :
    ∀ {A : Type u} [CommRing A] {r : ℕ}
      (f : Fin r → A)
      (E : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent
        (Spec (CommRingCat.of A)))
      (a : ℤ),
      (∀ n : ℤ, n ≤ a + 1 →
        Subsingleton
          (Ext⁽n⁾(
            (affineDerivedTilde A).obj (derivedStage f 0), E.obj))) →
        IsIso
          ((t.truncLE a).map
            ((derivedAdjunction (Spec (CommRingCat.of A)).toRingedSpace
              (openSubset f)).unit.app E.obj)))

/- Lemma 36.40.2 (2): if the upper truncation at `a` of the canonical map
`E.obj ⟶ Rj_*(E.obj|_U)` is an isomorphism, then `Ext⁽n⁾(K, E.obj)` vanishes for every
`n ≤ a - 1`, where `K` is the affine stage-zero Koszul object associated to `f`. -/
@[stacks 0GEK] #check
  (AlgebraicGeometry.Scheme.DerivedQCoh.extSubsingleton_pred_of_truncLEOpenUnit_isIso :
    ∀ {A : Type u} [CommRing A] {r : ℕ}
      (f : Fin r → A)
      (E : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent
        (Spec (CommRingCat.of A)))
      (a : ℤ),
      IsIso
          ((t.truncLE a).map
            ((derivedAdjunction (Spec (CommRingCat.of A)).toRingedSpace
              (openSubset f)).unit.app E.obj)) →
        ∀ n : ℤ, n ≤ a - 1 →
          Subsingleton
            (Ext⁽n⁾(
              (affineDerivedTilde A).obj (derivedStage f 0), E.obj)))

end AlgebraicGeometry.Scheme.DerivedQCoh
