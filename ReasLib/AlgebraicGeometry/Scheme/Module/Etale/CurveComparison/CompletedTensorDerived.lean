module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteTensorAction
public import ReasLib.RepresentationTheory.CompletedGroupRing.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open scoped MonoidAlgebra TensorProduct

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

namespace CompactRepresentation

variable (Λ G : Type u) [CommRing Λ] [Finite Λ]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- The actual completed-ring action at each finite continuous quotient uses
its actual finite action kernel, never a kernel of an infinite discrete action. -/
def finiteCompletedAction (M : Cat Λ G) (U : OpenInvariantSubmodule Λ G M) :
    completedGroupRing Λ G →+* Module.End Λ (OpenInvariantSubmodule.quotient U) :=
  (OpenInvariantSubmodule.groupAlgebraAction U).toRingHom.comp
    (completedGroupRing.π Λ G (OpenInvariantSubmodule.normalKernel U))

omit [Finite Λ] [IsTopologicalGroup G] [CompactSpace G] in
/-- The augmentation can be computed in any finite quotient coordinate. -/
theorem completedAugmentation_eq_sum (N : OpenNormalSubgroup G)
    (r : completedGroupRing Λ G) :
    completedGroupRing.augmentation Λ G r =
      (completedGroupRing.π Λ G N r).coeff.sum (fun _ c ↦ c) := by
  classical
  have h (s : MonoidAlgebra Λ (G ⧸ N.toSubgroup)) :
      (CompletedGroupRing.transition Λ G (show N ≤ ⊤ from le_top) s).coeff 1 =
        s.coeff.sum (fun _ c ↦ c) := by
    induction s using MonoidAlgebra.induction_linear with
    | zero => simp
    | add s t hs ht =>
        simpa [MonoidAlgebra.coeff_add, Finsupp.sum_add_index] using congrArg₂ (· + ·) hs ht
    | single q c =>
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        have hg : (QuotientGroup.mk g : G ⧸ (⊤ : OpenNormalSubgroup G).toSubgroup) = 1 :=
          (QuotientGroup.eq_one_iff g).mpr (OpenNormalSubgroup.mem_top g)
        simp [CompletedGroupRing.transition, hg, MonoidAlgebra.coeff_single]
  change (r.val ⊤).coeff 1 = _
  rw [← r.property (show N ≤ ⊤ from le_top)]
  exact h _

/-- The tensor stage is balanced for the specified finite-stage action of the
actual completed ring; Λ is its right trivial module via augmentation. -/
theorem finiteCompletedTensor_balanced (M : Cat Λ G) (U : OpenInvariantSubmodule Λ G M)
    (r : completedGroupRing Λ G) (a : Λ) (m : OpenInvariantSubmodule.quotient U) :
    (OpenInvariantSubmodule.tensorRelations U).mkQ
      (a ⊗ₜ[Λ] finiteCompletedAction Λ G M U r m) =
    (OpenInvariantSubmodule.tensorRelations U).mkQ
      ((completedGroupRing.augmentation Λ G r * a) ⊗ₜ[Λ] m) := by
  rw [completedAugmentation_eq_sum Λ G (OpenInvariantSubmodule.normalKernel U) r]
  exact OpenInvariantSubmodule.tensor_balanced U
      (completedGroupRing.π Λ G (OpenInvariantSubmodule.normalKernel U) r) a m

/-- Functorial completed tensor, using the specified finite-projection
comparison with the actual compact quotient. -/
def completedTensorFunctor : Cat Λ G ⥤ CompactModule Λ where
  obj := completedTrivialTensor Λ G
  map {M N} f := (completedTensorComparison Λ G M).inv ≫
    coinvariantsMap Λ G f ≫ (completedTensorComparison Λ G N).hom
  map_id := by
    intro M
    change (completedTensorComparison Λ G M).inv ≫
      (coinvariantsFunctor Λ G).map (𝟙 M) ≫ (completedTensorComparison Λ G M).hom = _
    exact (congrArg (fun k : coinvariants Λ G M ⟶ coinvariants Λ G M ↦
      (completedTensorComparison Λ G M).inv ≫ k ≫ (completedTensorComparison Λ G M).hom)
        ((coinvariantsFunctor Λ G).map_id M)).trans
      ((congrArg (fun k ↦ (completedTensorComparison Λ G M).inv ≫ k)
        (Category.id_comp (completedTensorComparison Λ G M).hom)).trans
          (completedTensorComparison Λ G M).inv_hom_id)
  map_comp := by
    intro M N P f g
    change (completedTensorComparison Λ G M).inv ≫
      (coinvariantsFunctor Λ G).map (f ≫ g) ≫ (completedTensorComparison Λ G P).hom =
      ((completedTensorComparison Λ G M).inv ≫ (coinvariantsFunctor Λ G).map f ≫
        (completedTensorComparison Λ G N).hom) ≫
      ((completedTensorComparison Λ G N).inv ≫ (coinvariantsFunctor Λ G).map g ≫
        (completedTensorComparison Λ G P).hom)
    simp [Functor.map_comp, Category.assoc]

instance : (completedTensorFunctor Λ G).Additive where
  map_add {M N f g} := by
    change (completedTensorComparison Λ G M).inv ≫
      (coinvariantsFunctor Λ G).map (f + g) ≫ (completedTensorComparison Λ G N).hom = _
    simp [Functor.map_add, Preadditive.comp_add, Preadditive.add_comp,
      completedTensorFunctor]
    rfl

/-- The natural comparison has the actual finite-stage projection formula. -/
def completedTensorFunctorIso : coinvariantsFunctor Λ G ≅ completedTensorFunctor Λ G :=
  NatIso.ofComponents (completedTensorComparison Λ G) (by
    intro M N f
    change (coinvariantsFunctor Λ G).map f ≫ (completedTensorComparison Λ G N).hom =
      (completedTensorComparison Λ G M).hom ≫
        ((completedTensorComparison Λ G M).inv ≫
          (coinvariantsFunctor Λ G).map f ≫ (completedTensorComparison Λ G N).hom)
    simp)

/-- Apply the independently defined finite-stage completed tensor functor to
the compact projective chain. -/
def completedTensorChain {M : DiscreteModuleCat Λ G} (I : InjectiveResolution M) :=
  ((completedTensorFunctor Λ G).mapHomologicalComplex (ComplexShape.down ℕ)).obj (dualChain Λ G I)

def completedTensorChainComparison {M : DiscreteModuleCat Λ G} (I : InjectiveResolution M) :
    coinvariantChain Λ G I ≅ completedTensorChain Λ G I :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ completedTensorComparison Λ G (dual Λ G (I.cocomplex.X n))) (by
      intro i j hij
      exact ((completedTensorFunctorIso Λ G).hom.naturality ((dualChain Λ G I).d i j)).symm)

/-- Compactly derived completed tensor, not algebraic ModuleCat Tor. -/
def completedTensorHomology (i : ℕ) : Cat Λ G ⥤ CompactModule Λ :=
  (completedTensorFunctor Λ G).leftDerived i

/-- Derive the specified natural comparison, keeping its actual maps. -/
def continuousHomologyCompletedTensorIso (i : ℕ) :
    continuousHomology Λ G i ≅ completedTensorHomology Λ G i where
  hom := NatTrans.leftDerived (completedTensorFunctorIso Λ G).hom i
  inv := NatTrans.leftDerived (completedTensorFunctorIso Λ G).inv i
  hom_inv_id := by
    exact (NatTrans.leftDerived_comp (completedTensorFunctorIso Λ G).hom
      (completedTensorFunctorIso Λ G).inv i).symm.trans (by
        rw [Iso.hom_inv_id, NatTrans.leftDerived_id]
        rfl)
  inv_hom_id := by
    exact (NatTrans.leftDerived_comp (completedTensorFunctorIso Λ G).inv
      (completedTensorFunctorIso Λ G).hom i).symm.trans (by
        rw [Iso.inv_hom_id, NatTrans.leftDerived_id]
        rfl)

/-- The character comparison factors through the actual compact tensor
resolution and the actual restriction/evaluation chain comparison. -/
def completedTensorCharacterIso {M : DiscreteModuleCat Λ G}
    (I : InjectiveResolution M) (i : ℕ) :
    (CompactModule.forget Λ).obj ((completedTensorHomology Λ G i).obj (dual Λ G M)) ≅
      ModuleCat.of Λ (CharacterModule ((CategoryTheory.Action.ModuleCat.DiscreteModuleCat.derivedCohomologyFunctor Λ G i).obj M)) :=
  (CompactModule.forget Λ).mapIso ((continuousHomologyCompletedTensorIso Λ G i).app (dual Λ G M)).symm ≪≫
    derivedHomologyCharacterIso Λ G I i

end CompactRepresentation
