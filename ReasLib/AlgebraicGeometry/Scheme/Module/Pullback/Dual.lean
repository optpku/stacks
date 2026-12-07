module

public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive
public import ReasLib.CategoryTheory.Monoidal.Closed.LaxMonoidal.Dualizable
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree.Dualizable
public import ReasLib.CategoryTheory.Monoidal.Duality.Functor
public import ReasLib.CategoryTheory.Monoidal.Duality.Comparison

/-!
# Pullback of dual scheme modules

This file constructs the canonical comparison from the pullback of a module dual to the dual
of its pullback and records its invertibility for finite locally free modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The canonical comparison from the pullback of a module dual to the dual of its pullback. -/
noncomputable def pullbackDualComparison {Z Z' : Scheme.{u}} (g : Z' ⟶ Z)
    (N : Z.Modules) :
    (pullback g).obj (dual N) ⟶ dual ((pullback g).obj N) :=
  @Functor.LaxMonoidal.InternalHom.comparison _ _ _ _ _ _
      (pullback g) (pullbackMonoidal g).toLaxMonoidal N (𝟙_ Z.Modules) _ _ ≫
    (ihom ((pullback g).obj N)).map (pullbackUnitIso g).hom

/-- The comparison is contravariantly natural in the module. In particular it is
compatible with every change of a finite free chart. -/
theorem pullbackDualComparison_naturality {Z Z' : Scheme.{u}} (g : Z' ⟶ Z)
    {N M : Z.Modules} (h : N ⟶ M) :
    (pullback g).map (dualMap h) ≫ pullbackDualComparison g N =
      pullbackDualComparison g M ≫ dualMap ((pullback g).map h) := by
  letI : (pullback g).Monoidal := pullbackMonoidal g
  unfold pullbackDualComparison dualMap
  rw [← Category.assoc,
    ← Functor.LaxMonoidal.InternalHom.naturality_left,
    Category.assoc, MonoidalClosed.pre_comm_ihom_map]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The dual-pullback isomorphism obtained from the explicit finite-coordinate pairing.
Its inverse is constructed by the two tensor adjunctions, rather than selected from an
invertibility assertion about the comparison. -/
noncomputable def pullbackDualPairingIso {Z Z' : Scheme.{u}} (g : Z' ⟶ Z)
    (N : Z.Modules) (q : N.LocalGeneratorsData) [q.IsLocallyFreeData] [q.IsFiniteType] :
    (pullback g).obj (dual N) ≅ dual ((pullback g).obj N) := by
  letI : (pullback g).Monoidal := pullbackMonoidal g
  let p : ExactPairing N (dual N) :=
    SheafOfModules.IsFiniteLocallyFree.finiteFreeExactPairing
      (X := Z.toRingedSpace) N q
  exact (p.braidedSwap.map (pullback g)).curryEvaluationIso

set_option backward.isDefEq.respectTransparency false in
/-- The explicit pairing construction has the prescribed canonical forward comparison. -/
theorem pullbackDualPairingIso_hom {Z Z' : Scheme.{u}} (g : Z' ⟶ Z)
    (N : Z.Modules) (q : N.LocalGeneratorsData) [q.IsLocallyFreeData] [q.IsFiniteType] :
    (pullbackDualPairingIso g N q).hom = pullbackDualComparison g N := by
  letI : (pullback g).Monoidal := pullbackMonoidal g
  unfold pullbackDualPairingIso
  rw [ExactPairing.curryEvaluationIso_hom]
  apply uncurry_injective
  rw [uncurry_curry]
  unfold pullbackDualComparison
  rw [uncurry_natural_right, Functor.LaxMonoidal.InternalHom.uncurry_comparison]
  have he :
      (SheafOfModules.IsFiniteLocallyFree.finiteFreeExactPairing
        (X := Z.toRingedSpace) N q).braidedSwap.evaluation' =
        (ihom.ev N).app (𝟙_ Z.Modules) := by
    change (β_ N (dual N)).hom ≫ MonoidalClosed.Dual.evaluation N = _
    simp only [MonoidalClosed.Dual.evaluation, ← Category.assoc,
      SymmetricCategory.symmetry, Category.id_comp]
  change Functor.LaxMonoidal.μ (pullback g) N (dual N) ≫
      (pullback g).map _ ≫ (pullbackUnitIso g).hom = _
  rw [he]
  simp only [Functor.LaxMonoidal.InternalHom.evaluation, Category.assoc]

/-- The explicit dual-pullback isomorphism is independent of coordinates. -/
theorem pullbackDualPairingIso_independent {Z Z' : Scheme.{u}} (g : Z' ⟶ Z)
    (N : Z.Modules) (q p : N.LocalGeneratorsData)
    [q.IsLocallyFreeData] [q.IsFiniteType] [p.IsLocallyFreeData] [p.IsFiniteType] :
    pullbackDualPairingIso g N q = pullbackDualPairingIso g N p := by
  apply Iso.ext
  rw [pullbackDualPairingIso_hom, pullbackDualPairingIso_hom]

/-- The dual-pullback comparison is invertible for a finite locally free module. -/
noncomputable instance pullbackDualComparison_isIso {Z Z' : Scheme.{u}} (g : Z' ⟶ Z)
    (N : Z.Modules) [hN : IsFiniteLocallyFree N] :
    IsIso (pullbackDualComparison g N) := by
  obtain ⟨q, hfree, hfinite⟩ := hN.exists_data
  letI := hfree
  letI := hfinite
  rw [← pullbackDualPairingIso_hom g N q]
  infer_instance

/-- The canonical dual-pullback isomorphism, with the inverse supplied by explicit pairing
and the original canonical comparison as its forward map. -/
noncomputable def pullbackDualIso {Z Z' : Scheme.{u}} (g : Z' ⟶ Z)
    (N : Z.Modules) (hN : IsFiniteLocallyFree N) :
    (pullback g).obj (dual N) ≅ dual ((pullback g).obj N) :=
  letI := hN
  asIso (pullbackDualComparison g N)

/-- The global dual isomorphism has the specified canonical comparison as its forward map. -/
@[simp]
theorem pullbackDualIso_hom {Z Z' : Scheme.{u}} (g : Z' ⟶ Z)
    (N : Z.Modules) (hN : IsFiniteLocallyFree N) :
    (pullbackDualIso g N hN).hom = pullbackDualComparison g N := rfl

/-- The global inverse is a right inverse to the canonical dual comparison. -/
@[simp, reassoc]
theorem pullbackDualComparison_inv_id {Z Z' : Scheme.{u}} (g : Z' ⟶ Z)
    (N : Z.Modules) (hN : IsFiniteLocallyFree N) :
    pullbackDualComparison g N ≫ (pullbackDualIso g N hN).inv = 𝟙 _ :=
  (pullbackDualIso g N hN).hom_inv_id

/-- The global inverse is also a left inverse to the canonical dual comparison. -/
@[simp, reassoc]
theorem pullbackDualComparison_id_inv {Z Z' : Scheme.{u}} (g : Z' ⟶ Z)
    (N : Z.Modules) (hN : IsFiniteLocallyFree N) :
    (pullbackDualIso g N hN).inv ≫ pullbackDualComparison g N = 𝟙 _ :=
  (pullbackDualIso g N hN).inv_hom_id

/-- The unique global inverse commutes with module morphisms, hence with transitions
between local finite free charts. No chart or local Hom model is selected by this construction. -/
theorem pullbackDualIso_inv_naturality {Z Z' : Scheme.{u}} (g : Z' ⟶ Z)
    {N M : Z.Modules} (h : N ⟶ M)
    (hN : IsFiniteLocallyFree N) (hM : IsFiniteLocallyFree M) :
    dualMap ((pullback g).map h) ≫ (pullbackDualIso g N hN).inv =
      (pullbackDualIso g M hM).inv ≫ (pullback g).map (dualMap h) := by
  calc
    dualMap ((pullback g).map h) ≫ (pullbackDualIso g N hN).inv =
        (pullbackDualIso g M hM).inv ≫
          (pullbackDualComparison g M ≫ dualMap ((pullback g).map h)) ≫
            (pullbackDualIso g N hN).inv := by
      simp only [← Category.assoc, pullbackDualComparison_id_inv, Category.id_comp]
    _ = (pullbackDualIso g M hM).inv ≫
          ((pullback g).map (dualMap h) ≫ pullbackDualComparison g N) ≫
            (pullbackDualIso g N hN).inv := by
      rw [pullbackDualComparison_naturality]
    _ = (pullbackDualIso g M hM).inv ≫ (pullback g).map (dualMap h) := by
      simp only [Category.assoc, pullbackDualComparison_inv_id, Category.comp_id]

end AlgebraicGeometry.Scheme.Modules
