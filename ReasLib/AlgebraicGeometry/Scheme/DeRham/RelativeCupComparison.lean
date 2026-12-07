module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Complex.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Adjunction.Complex
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Kunneth.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.Derived.ExternalProduct
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.Derived.RelativeCupProduct
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.Composition.KFlat
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Wedge

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape
open AlgebraicGeometry.RingedSpace AlgebraicGeometry.Scheme.Hom
open CategoryTheory.MonoidalCategory SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.RelativeCupComparison

/-- The fibre product used for the external de Rham complex.  The order of the legs is
`Y ×ₛ X`, so that the first projection is the `Y`-projection. -/
abbrev product {S X Y : Scheme.{u}} (a : Y ⟶ S) (b : X ⟶ S) :=
  pullback a b

/-- The graph of `f : X ⟶ Y` over `S`, written with the two projections `(f,id)`. -/
noncomputable def graph {S X Y : Scheme.{u}} (a : Y ⟶ S) (b : X ⟶ S)
    (f : X ⟶ Y) (hf : f ≫ a = b) : X ⟶ product a b :=
  pullback.lift f (𝟙 X) hf

/-- The two projection formulae for the specified graph. -/
theorem graph_fst {S X Y : Scheme.{u}} (a : Y ⟶ S) (b : X ⟶ S)
    (f : X ⟶ Y) (hf : f ≫ a = b) :
    graph a b f hf ≫ pullback.fst a b = f := by
  exact pullback.lift_fst f (𝟙 X) hf

theorem graph_snd {S X Y : Scheme.{u}} (a : Y ⟶ S) (b : X ⟶ S)
    (f : X ⟶ Y) (hf : f ≫ a = b) :
    graph a b f hf ≫ pullback.snd a b = 𝟙 X := by
  exact pullback.lift_snd f (𝟙 X) hf

/-- The structure morphism of `Y ×ₛ X`, presented through its first projection. -/
abbrev productStructure {S X Y : Scheme.{u}} (a : Y ⟶ S) (b : X ⟶ S) :=
  (pullback.fst a b ≫ a).toLRSHom.toShHom

/-- The graph square on coefficient rings.  Its coefficient ring is `b⁻¹ O_S`; the
commuting equality is the graph identity `γ ≫ pr₁ ≫ a = b`. -/
theorem graph_structure_comm {S X Y : Scheme.{u}} (a : Y ⟶ S) (b : X ⟶ S)
    (f : X ⟶ Y) (hf : f ≫ a = b) :
    (graph a b f hf).toShHom ≫ productStructure a b =
      b.toLRSHom.toShHom ≫ (𝟙 S.toRingedSpace) := by
  rw [Category.comp_id]
  change (graph a b f hf ≫ (pullback.fst a b ≫ a)).toLRSHom.toShHom =
    b.toLRSHom.toShHom
  rw [← Category.assoc, graph_fst, hf]

/-- The canonical coefficient-site morphism from `b⁻¹ O_S` on `X` to the
product coefficient site, induced by the graph square. -/
noncomputable abbrev graphCoefficientHom {S X Y : Scheme.{u}} (a : Y ⟶ S) (b : X ⟶ S)
    (f : X ⟶ Y) (hf : f ≫ a = b) :=
  RingedSpace.DeRham.baseChangeHom
    (CommSq.mk (graph_structure_comm a b f hf))

/-- The coefficient-site pullback functor induced by `γ=(f,id)`. -/
noncomputable abbrev graphPullbackComplex {S X Y : Scheme.{u}} (a : Y ⟶ S) (b : X ⟶ S)
    (f : X ⟶ Y) (hf : f ≫ a = b)
    [((RingedSite.Hom.modulePushforward.{u})
      (graphCoefficientHom a b f hf)).IsRightAdjoint] :=
  RingedSite.Hom.modulePullbackComplex.{u} (graphCoefficientHom a b f hf)

/-- The coefficient square for the left factor on `X`. -/
theorem factor_structure_comm {S X Y : Scheme.{u}} (a : Y ⟶ S) (b : X ⟶ S)
    (f : X ⟶ Y) (hf : f ≫ a = b) :
    f.toShHom ≫ a.toShHom = b.toShHom ≫ (𝟙 S.toRingedSpace) := by
  rw [Category.comp_id]
  change (f ≫ a).toShHom = b.toShHom
  rw [hf]

/-- Pullback along `f`, with coefficient rings `a⁻¹ O_S` and `b⁻¹ O_S`.
The structure map is induced by `f ≫ a = b`, not by a choice of an isomorphism. -/
noncomputable abbrev factorCoefficientHom {S X Y : Scheme.{u}}
    (a : Y ⟶ S) (b : X ⟶ S) (f : X ⟶ Y) (hf : f ≫ a = b) :=
  RingedSpace.DeRham.baseChangeHom (CommSq.mk (factor_structure_comm a b f hf))

/-- The actual left factor `f⁻¹Ω_{Y/S}` as a complex of `b⁻¹ O_S`-modules. -/
noncomputable abbrev wedgeLeftFactor {S X Y : Scheme.{u}}
    (a : Y ⟶ S) (b : X ⟶ S) (f : X ⟶ Y) (hf : f ≫ a = b)
    [(RingedSite.Hom.modulePushforward.{u}
      (factorCoefficientHom a b f hf)).IsRightAdjoint] :=
  (RingedSite.Hom.modulePullbackComplex.{u} (factorCoefficientHom a b f hf)).obj
    ((RingedSpace.DeRham.complex a.toShHom).extend embeddingUpNat)

/-- The right factor `Ω_{X/S}` in the inverse-image coefficient category. -/
noncomputable abbrev wedgeRightFactor {S X : Scheme.{u}} (b : X ⟶ S) :=
  (RingedSpace.DeRham.complex b.toShHom).extend embeddingUpNat

/-- The actual wedge source `Tot(f⁻¹Ω_{Y/S} ⊗_{b⁻¹ O_S} Ω_{X/S})`.
This is formed on `X` from the two indicated factors.  It does not assert that
the coefficient comparison to the ordinary external tensor product is invertible. -/
noncomputable abbrev wedgeSource {S X Y : Scheme.{u}}
    (a : Y ⟶ S) (b : X ⟶ S) (f : X ⟶ Y) (hf : f ≫ a = b)
    [(RingedSite.Hom.modulePushforward.{u}
      (factorCoefficientHom a b f hf)).IsRightAdjoint] :
    CochainComplex (RingedSpace.DeRham.coefficientSite b.toShHom).ModuleCat ℤ :=
  HomologicalComplex.tensorObj (wedgeLeftFactor a b f hf) (wedgeRightFactor b)

/-- Composition of the graph with the first coefficient projection is the coefficient
map induced by `f`. This includes the structure-ring map, not just the continuous map. -/
theorem graph_leftCoefficientHom {S X Y : Scheme.{u}}
    (a : Y ⟶ S) (b : X ⟶ S) (f : X ⟶ Y) (hf : f ≫ a = b) :
    (graphCoefficientHom a b f hf).comp (Modules.Kunneth.leftCoefficientHom a b) =
      factorCoefficientHom a b f hf := sorry

/-- The second coefficient projection restricts to the identity along the graph. -/
theorem graph_rightCoefficientHom {S X Y : Scheme.{u}}
    (a : Y ⟶ S) (b : X ⟶ S) (f : X ⟶ Y) (hf : f ≫ a = b) :
    (graphCoefficientHom a b f hf).comp (Modules.Kunneth.rightCoefficientHom a b) =
      CategoryTheory.RingedSiteMap.id _ _ := sorry

section Factors

variable {S X Y : Scheme.{u}}
variable (a : Y ⟶ S) (b : X ⟶ S) (f : X ⟶ Y) (hf : f ≫ a = b)

/-- The graph's first projection, lifted to complexes using the canonical composition
isomorphism for module pullback. -/
noncomputable def graphLeftFactorIso :
    wedgeLeftFactor a b f hf ≅
      (graphPullbackComplex a b f hf).obj
        ((RingedSite.Hom.modulePullbackComplex.{u}
          (Modules.Kunneth.leftCoefficientHom a b)).obj
          ((RingedSpace.DeRham.complex a.toShHom).extend embeddingUpNat)) :=
  let e := eqToIso (congrArg
    (fun k : RingedSite.Hom (RingedSpace.DeRham.coefficientSite b.toShHom)
      (RingedSpace.DeRham.coefficientSite a.toShHom) ↦
        RingedSite.Hom.modulePullback.{u} k)
    (graph_leftCoefficientHom a b f hf).symm)
  ((NatIso.mapHomologicalComplex e (up ℤ)) ≪≫
    (Functor.mapHomologicalComplexCompIso
      (RingedSite.Hom.modulePullbackCompIso.{u}
        (graphCoefficientHom a b f hf) (Modules.Kunneth.leftCoefficientHom a b)).symm
      (up ℤ)).symm).app _

/-- The graph's second projection, normalized by the explicit identity pullback iso. -/
noncomputable def graphRightFactorIso :
    wedgeRightFactor b ≅
      (graphPullbackComplex a b f hf).obj
        ((RingedSite.Hom.modulePullbackComplex.{u}
          (Modules.Kunneth.rightCoefficientHom a b)).obj (wedgeRightFactor b)) :=
  let e := eqToIso (congrArg
    (fun k : RingedSite.Hom (RingedSpace.DeRham.coefficientSite b.toShHom)
      (RingedSpace.DeRham.coefficientSite b.toShHom) ↦
        RingedSite.Hom.modulePullback.{u} k)
    (graph_rightCoefficientHom a b f hf)) ≪≫
      SheafOfModules.pullbackId (RingedSpace.DeRham.coefficientSite b.toShHom).structureSheaf
  ((Functor.mapHomologicalComplexIdIso _ (up ℤ)).symm ≪≫
    (NatIso.mapHomologicalComplex e (up ℤ)).symm ≪≫
    (Functor.mapHomologicalComplexCompIso
      (RingedSite.Hom.modulePullbackCompIso.{u}
        (graphCoefficientHom a b f hf) (Modules.Kunneth.rightCoefficientHom a b)).symm
      (up ℤ)).symm).app _

/-- Apply the existing factor de Rham comparison, then the actual wedge on `X`. -/
noncomputable def relativeWedge :
    wedgeSource a b f hf ⟶ wedgeRightFactor b :=
  (RingedSpace.DeRham.pullbackMapInt
    (CommSq.mk (factor_structure_comm a b f hf)) ⊗ₘ 𝟙 (wedgeRightFactor b)) ≫
    RingedSpace.DeRham.wedgeInt b.toShHom

end Factors

section Chain

variable {S X Y : Scheme.{u}}
variable (a : Y ⟶ S) (b : X ⟶ S) (f : X ⟶ Y) (hf : f ≫ a = b)
variable (T : Hom.FiniteOrderDifferentialOperatorCat a ⥤
  Hom.FiniteOrderDifferentialOperatorCat b ⥤
    Hom.FiniteOrderDifferentialOperatorCat (pullback.fst a b ≫ a))
variable (hT : Hom.IsExternalTensorProductFunctor a b (Functor.uncurry.obj T))
variable [T.PreservesZeroMorphisms] [∀ M, (T.obj M).PreservesZeroMorphisms]
variable [HomologicalComplex.HasMapBifunctor
  (DeRham.Kunneth.extendedOperatorComplex a)
  (DeRham.Kunneth.extendedOperatorComplex b) T (up ℤ)]
variable [(RingedSite.Hom.modulePushforward.{u} (Modules.Kunneth.leftCoefficientHom a b)).IsRightAdjoint]
variable [(RingedSite.Hom.modulePushforward.{u} (Modules.Kunneth.rightCoefficientHom a b)).IsRightAdjoint]
variable [((RingedSite.Hom.modulePushforward.{u})
  (graphCoefficientHom a b f hf)).IsRightAdjoint]

/-- The graph pullback of the product coefficient tensor total.
This definition does not identify it with `Tot(f⁻¹Ω_{Y/S} ⊗ Ω_{X/S})`;
that identification needs pullback/composition and tensor/total compatibility. -/
noncomputable abbrev graphCoefficientTensorSource :
    CochainComplex
      (RingedSpace.DeRham.coefficientSite b.toLRSHom.toShHom).ModuleCat ℤ :=
  (graphPullbackComplex a b f hf).obj
    (Modules.Kunneth.coefficientTensorComplex a b
      (DeRham.Kunneth.extendedOperatorComplex a)
      (DeRham.Kunneth.extendedOperatorComplex b))

/-- The external-product complex on the product, in the same `a⁻¹O_S` coefficient category. -/
noncomputable abbrev externalSource :
    CochainComplex
      (RingedSpace.DeRham.coefficientSite (pullback.fst a b ≫ a).toLRSHom.toShHom).ModuleCat ℤ :=
  DeRham.Kunneth.externalDeRhamTotal a b T hT

/-- The canonical forward coefficient comparison pulled back along the graph.
In general this map is not invertible: already in degree zero, the coefficient
tensor comparison is a quotient from a tensor over the base ring to a tensor
over the product structure ring (Stacks, Section 0FM9). -/
noncomputable def graphCoefficientTensorToExternal :
    graphCoefficientTensorSource a b f hf ⟶
      (graphPullbackComplex a b f hf).obj (externalSource a b T hT) :=
  (graphPullbackComplex a b f hf).map
    (Modules.Kunneth.externalComparison a b T hT
      (DeRham.Kunneth.extendedOperatorComplex a)
      (DeRham.Kunneth.extendedOperatorComplex b))

/-- The component of the forward graph comparison is obtained by applying the
coefficient pullback functor to the existing total-complex comparison. -/
theorem graphCoefficientTensorToExternal_f (n : ℤ) :
    (graphCoefficientTensorToExternal a b f hf T hT).f n =
      ((graphPullbackComplex a b f hf).map
        (Modules.Kunneth.externalComparison a b T hT
          (DeRham.Kunneth.extendedOperatorComplex a)
          (DeRham.Kunneth.extendedOperatorComplex b))).f n := rfl

/-- The forward comparison obeys the total-complex differential law. -/
theorem graphCoefficientTensorToExternal_comm (i j : ℤ) (hij : (up ℤ).Rel i j) :
    (graphCoefficientTensorToExternal a b f hf T hT).f i ≫
        ((graphPullbackComplex a b f hf).obj (externalSource a b T hT)).d i j =
      (graphCoefficientTensorSource a b f hf).d i j ≫
        (graphCoefficientTensorToExternal a b f hf T hT).f j := by
  exact (graphCoefficientTensorToExternal a b f hf T hT).comm' i j hij

/-- Identification of the actual wedge source with the graph pullback of the coefficient
tensor total. The only inverses are the specified projection/composition identifications
and the explicit operator de Rham realization, never the external coefficient comparison. -/
noncomputable def wedgeSourceIso :
    wedgeSource a b f hf ≅ graphCoefficientTensorSource a b f hf :=
  let l := graphLeftFactorIso a b f hf ≪≫
    (graphPullbackComplex a b f hf).mapIso
      ((RingedSite.Hom.modulePullbackComplex.{u}
        (Modules.Kunneth.leftCoefficientHom a b)).mapIso
        (DeRham.Kunneth.operatorDeRhamIso a).symm)
  let r := graphRightFactorIso a b f hf ≪≫
    (graphPullbackComplex a b f hf).mapIso
      ((RingedSite.Hom.modulePullbackComplex.{u}
        (Modules.Kunneth.rightCoefficientHom a b)).mapIso
        (DeRham.Kunneth.operatorDeRhamIso b).symm)
  (tensorIso l r) ≪≫
    RingedSite.Hom.modulePullbackComplex.tensorIso (graphCoefficientHom a b f hf) _ _

/-- The required forward chain comparison from the actual tensor total on `X` to the
external total restricted along the graph. -/
noncomputable def wedgeToGraphExternal :
    wedgeSource a b f hf ⟶
      (graphPullbackComplex a b f hf).obj (externalSource a b T hT) :=
  (wedgeSourceIso a b f hf).hom ≫ graphCoefficientTensorToExternal a b f hf T hT

/-- Degreewise formula for the comparison from the actual wedge source. -/
theorem wedgeToGraphExternal_f (n : ℤ) :
    (wedgeToGraphExternal a b f hf T hT).f n =
      (wedgeSourceIso a b f hf).hom.f n ≫
        (graphCoefficientTensorToExternal a b f hf T hT).f n := rfl

variable [HomologicalComplex.HasMapBifunctor
  (DeRham.Kunneth.operatorComplex a) (DeRham.Kunneth.operatorComplex b) T (up ℕ)]

/-- Evaluation of external forms along the graph: forward Kunneth comparison followed by
the adjoint de Rham comparison of the graph square. -/
noncomputable def graphEvaluation :
    (graphPullbackComplex a b f hf).obj (externalSource a b T hT) ⟶
      wedgeRightFactor b :=
  (graphPullbackComplex a b f hf).map (DeRham.Kunneth.comparison a b T hT) ≫
    RingedSpace.DeRham.pullbackMapInt
      (CommSq.mk (graph_structure_comm a b f hf))

/-- Compatibility of external evaluation with factor pullback and wedge. The source here
is the actual `Tot(f⁻¹Ω ⊗ Ω)`, connected by the projection and tensor-total isomorphisms. -/
theorem graphEvaluation_factorization :
    wedgeToGraphExternal a b f hf T hT ≫ graphEvaluation a b f hf T hT =
      relativeWedge a b f hf := sorry

/-- Localizing the forward wedge/evaluation triangle preserves its direction.
This diagram uses ordinary graph pullback only inside the localized complex;
`graphEvaluationDerived` inserts the derived counit before reaching this diagram. -/
theorem graphEvaluation_localized_factorization :
    (RingedSite.Hom.moduleLocalization.{u}
      (RingedSpace.DeRham.coefficientSite b.toShHom)).map
      ((HomotopyCategory.quotient _ (up ℤ)).map
        (wedgeToGraphExternal a b f hf T hT)) ≫
      (RingedSite.Hom.moduleLocalization.{u}
        (RingedSpace.DeRham.coefficientSite b.toShHom)).map
        ((HomotopyCategory.quotient _ (up ℤ)).map
          (graphEvaluation a b f hf T hT)) =
      (RingedSite.Hom.moduleLocalization.{u}
        (RingedSpace.DeRham.coefficientSite b.toShHom)).map
        ((HomotopyCategory.quotient _ (up ℤ)).map
          (relativeWedge a b f hf)) := by
  rw [← Functor.map_comp, ← Functor.map_comp, graphEvaluation_factorization]

/-- The actual forward comparison satisfies the signed total differential law. -/
theorem wedgeToGraphExternal_comm (i j : ℤ) (hij : (up ℤ).Rel i j) :
    (wedgeToGraphExternal a b f hf T hT).f i ≫
        ((graphPullbackComplex a b f hf).obj (externalSource a b T hT)).d i j =
      (wedgeSource a b f hf).d i j ≫ (wedgeToGraphExternal a b f hf T hT).f j :=
  (wedgeToGraphExternal a b f hf T hT).comm' i j hij

end Chain

section DerivedGraph

variable {S X Y : Scheme.{u}}
variable (a : Y ⟶ S) (b : X ⟶ S) (f : X ⟶ Y) (hf : f ≫ a = b)
variable (T : Hom.FiniteOrderDifferentialOperatorCat a ⥤
  Hom.FiniteOrderDifferentialOperatorCat b ⥤
    Hom.FiniteOrderDifferentialOperatorCat (pullback.fst a b ≫ a))
variable (hT : Hom.IsExternalTensorProductFunctor a b (Functor.uncurry.obj T))
variable [T.PreservesZeroMorphisms] [∀ M, (T.obj M).PreservesZeroMorphisms]
variable [HomologicalComplex.HasMapBifunctor
  (DeRham.Kunneth.extendedOperatorComplex a)
  (DeRham.Kunneth.extendedOperatorComplex b) T (up ℤ)]
variable [HomologicalComplex.HasMapBifunctor
  (DeRham.Kunneth.operatorComplex a)
  (DeRham.Kunneth.operatorComplex b) T (up ℕ)]
variable [(RingedSite.Hom.modulePushforward.{u}
  (graphCoefficientHom a b f hf)).IsRightAdjoint]
/-- The canonical fiber-to-base coefficient morphism in the graph presentation. -/
noncomputable abbrev graphFiberHom :
    RingedSite.Hom
      (RingedSpace.DeRham.coefficientSite (productStructure a b))
      (RingedSpace.DeRham.coefficientSite (𝟙 S.toRingedSpace)) :=
  AlgebraicGeometry.Scheme.Modules.Kunneth.fiberCoefficientHom a b

variable [(RingedSite.Hom.modulePushforward.{u} (graphFiberHom a b)).IsRightAdjoint]
variable [(RingedSite.Hom.modulePushforward.{u}
  ((graphCoefficientHom a b f hf).comp (graphFiberHom a b))).IsRightAdjoint]

/-- The localized external de Rham object on the product coefficient site. -/
noncomputable abbrev graphExternalDerivedObject :
    AlgebraicGeometry.Scheme.Modules.Kunneth.CoefficientDerived
      (pullback.fst a b ≫ a) :=
  (RingedSite.Hom.moduleLocalization
      (RingedSpace.DeRham.coefficientSite
        (pullback.fst a b ≫ a).toLRSHom.toShHom)).obj
    ((HomotopyCategory.quotient _ (up ℤ)).obj
      (DeRham.Kunneth.externalDeRhamTotal a b T hT))

/-- The localized wedge target on `X`. -/
noncomputable abbrev graphWedgeDerivedObject :
    AlgebraicGeometry.Scheme.Modules.Kunneth.CoefficientDerived b :=
  (RingedSite.Hom.moduleLocalization
      (RingedSpace.DeRham.coefficientSite b.toLRSHom.toShHom)).obj
    ((HomotopyCategory.quotient _ (up ℤ)).obj (wedgeRightFactor b))

/-- The graph evaluation in the coefficient-derived category.  Its first leg is the canonical
total-left-derived counit for graph pullback, and its second leg is the localization of the
chain-level `graphEvaluation`. -/
noncomputable def graphEvaluationDerived
    [Functor.HasLeftDerivedFunctor
      (RingedSite.Hom.modulePullbackToDerived.{u} (graphCoefficientHom a b f hf))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite (productStructure a b)))] :
    (RingedSite.Hom.modulePullbackDerived.{u} (graphCoefficientHom a b f hf)).obj
        (graphExternalDerivedObject a b T hT) ⟶
      graphWedgeDerivedObject b :=
  (@Functor.totalLeftDerivedCounit _ _ _ _ _ _
      (RingedSite.Hom.modulePullbackToDerived.{u} (graphCoefficientHom a b f hf))
      (RingedSite.Hom.moduleLocalization.{u}
        (RingedSpace.DeRham.coefficientSite (productStructure a b)))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite (productStructure a b)))
      inferInstance inferInstance).app
        ((HomotopyCategory.quotient _ (up ℤ)).obj
          (DeRham.Kunneth.externalDeRhamTotal a b T hT)) ≫
    (RingedSite.Hom.moduleLocalization.{u}
      (RingedSpace.DeRham.coefficientSite b.toLRSHom.toShHom)).map
      ((HomotopyCategory.quotient _ (up ℤ)).map
        (graphEvaluation a b f hf T hT))

/-- The graph evaluation transposed across the canonical derived graph adjunction. -/
noncomputable def graphEvaluationDerivedAdjoint
    [Functor.HasLeftDerivedFunctor
      (RingedSite.Hom.modulePullbackToDerived.{u} (graphCoefficientHom a b f hf))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite (productStructure a b)))]
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived.{u} (graphCoefficientHom a b f hf))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite b.toShHom))]
    [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (graphCoefficientHom a b f hf)] :
    graphExternalDerivedObject a b T hT ⟶
      (RingedSite.Hom.modulePushforwardDerived.{u}
        (graphCoefficientHom a b f hf)).obj (graphWedgeDerivedObject b) :=
  (RingedSite.Hom.moduleDerivedAdjunction.{u} (graphCoefficientHom a b f hf)).homEquiv _ _
    (graphEvaluationDerived a b f hf T hT)

/-- Expanded graph restriction: derived unit, then the total-left-derived counit,
then the localization of the chain-level evaluation. -/
theorem graphEvaluationDerivedAdjoint_eq
    [Functor.HasLeftDerivedFunctor
      (RingedSite.Hom.modulePullbackToDerived.{u} (graphCoefficientHom a b f hf))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite (productStructure a b)))]
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived.{u} (graphCoefficientHom a b f hf))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite b.toShHom))]
    [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (graphCoefficientHom a b f hf)] :
    graphEvaluationDerivedAdjoint a b f hf T hT =
      (RingedSite.Hom.moduleDerivedAdjunction.{u}
        (graphCoefficientHom a b f hf)).unit.app
          (graphExternalDerivedObject a b T hT) ≫
      (RingedSite.Hom.modulePushforwardDerived.{u}
        (graphCoefficientHom a b f hf)).map
          (graphEvaluationDerived a b f hf T hT) := by
  simp only [graphEvaluationDerivedAdjoint, Adjunction.homEquiv_unit]
  rfl

/-- Expanded graph restriction formula: the derived unit followed by the
left-derived counit, then the localized ordinary evaluation. -/
theorem graphEvaluationDerivedAdjoint_formula
    [Functor.HasLeftDerivedFunctor
      (RingedSite.Hom.modulePullbackToDerived.{u} (graphCoefficientHom a b f hf))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite (productStructure a b)))]
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived.{u} (graphCoefficientHom a b f hf))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite b.toShHom))]
    [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (graphCoefficientHom a b f hf)] :
    graphEvaluationDerivedAdjoint a b f hf T hT =
      (RingedSite.Hom.moduleDerivedRestrictionUnitCounit.{u}
        (graphCoefficientHom a b f hf)).app
          ((HomotopyCategory.quotient _ (up ℤ)).obj
            (DeRham.Kunneth.externalDeRhamTotal a b T hT)) ≫
      (RingedSite.Hom.modulePushforwardDerived.{u}
        (graphCoefficientHom a b f hf)).map
          ((RingedSite.Hom.moduleLocalization.{u}
            (RingedSpace.DeRham.coefficientSite b.toShHom)).map
              ((HomotopyCategory.quotient _ (up ℤ)).map
                (graphEvaluation a b f hf T hT))) := by
  rw [graphEvaluationDerivedAdjoint_eq, graphEvaluationDerived, Functor.map_comp]
  simp only [RingedSite.Hom.moduleDerivedRestrictionUnitCounit,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.assoc]
  rfl

omit [(RingedSite.Hom.modulePushforward.{u}
    (graphCoefficientHom a b f hf)).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u} (graphFiberHom a b)).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u}
    ((graphCoefficientHom a b f hf).comp (graphFiberHom a b))).IsRightAdjoint] in
/-- The coefficient-site composite represented by the graph is the coefficient pushforward of
`b`.  This is a named identification of canonical coefficient maps. -/
theorem graphFiberCoefficientHom_comp :
    (graphCoefficientHom a b f hf).comp
        (graphFiberHom a b) =
      AlgebraicGeometry.Scheme.Modules.Kunneth.coefficientPushforwardHom b := by
  change (graphCoefficientHom a b f hf).comp
    (Modules.Kunneth.fiberCoefficientHom a b) = _
  rw [← Modules.Kunneth.rightFiberCoefficientHom_eq a b]
  change graphCoefficientHom a b f hf ≫
    (Modules.Kunneth.rightCoefficientHom a b ≫
      Modules.Kunneth.coefficientPushforwardHom b) = _
  rw [← Category.assoc]
  change ((graphCoefficientHom a b f hf).comp
    (Modules.Kunneth.rightCoefficientHom a b)).comp
      (Modules.Kunneth.coefficientPushforwardHom b) = _
  rw [graph_rightCoefficientHom a b f hf]
  rfl

omit [(RingedSite.Hom.modulePushforward.{u}
    (graphCoefficientHom a b f hf)).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u} (graphFiberHom a b)).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u}
    ((graphCoefficientHom a b f hf).comp (graphFiberHom a b))).IsRightAdjoint] in
@[simp]
theorem graphFiberCoefficientHom_comp_eq :
    (graphCoefficientHom a b f hf).comp
        (graphFiberHom a b) =
      AlgebraicGeometry.Scheme.Modules.Kunneth.coefficientPushforwardHom b :=
  graphFiberCoefficientHom_comp a b f hf

/-- The specified derived pullback-composition comparison for the graph and the fiber map is
invertible.  Its proof is a separate Prop certificate; no Iso is accepted as a construction
parameter below. -/
theorem graphFiberPullbackComparison_isIso
    [Functor.HasLeftDerivedFunctor
      (RingedSite.Hom.modulePullbackToDerived.{u} (graphCoefficientHom a b f hf))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite (productStructure a b)))]
    [Functor.HasLeftDerivedFunctor
      (RingedSite.Hom.modulePullbackToDerived.{u}
        (graphFiberHom a b))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite (𝟙 S.toRingedSpace)))]
    [Functor.HasLeftDerivedFunctor
      (RingedSite.Hom.modulePullbackToDerived.{u}
        ((graphCoefficientHom a b f hf).comp
          (graphFiberHom a b)))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite (𝟙 S.toRingedSpace)))] :
    IsIso (RingedSite.Hom.modulePullbackDerived.compComparison
      (graphCoefficientHom a b f hf)
      (graphFiberHom a b) :
      _ ⟶ _) := by
  exact RingedSite.Hom.modulePullbackDerived.compComparison_isIso
    (graphCoefficientHom a b f hf) (graphFiberHom a b)

/-- Objectwise transport from the graph--fiber composite direct image to the canonical direct
image attached to `b`.  The coefficient-morphism equality fixes the two presentations; the
remaining derived-functor proof irrelevance is recorded as this Prop certificate. -/
theorem graphFiberPushforward_obj_eq
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived.{u}
        ((graphCoefficientHom a b f hf).comp (graphFiberHom a b)))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite b.toShHom))]
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived.{u}
        (AlgebraicGeometry.Scheme.Modules.Kunneth.coefficientPushforwardHom b))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite b.toShHom))]
    (K : AlgebraicGeometry.Scheme.Modules.Kunneth.CoefficientDerived b) :
    (RingedSite.Hom.modulePushforwardDerived.{u}
      ((graphCoefficientHom a b f hf).comp (graphFiberHom a b))).obj K =
      (RingedSite.Hom.modulePushforwardDerived.{u}
        (AlgebraicGeometry.Scheme.Modules.Kunneth.coefficientPushforwardHom b)).obj K := by
  simp only [graphFiberCoefficientHom_comp a b f hf]

/-- The graph evaluation after the canonical derived direct image along the fiber map.  The
result is transported from the iterated direct image to the direct image of `b` by the canonical
derived pushforward comparison and the named coefficient-site equality above. -/
noncomputable def graphEvaluationDirectImage
    [Functor.HasLeftDerivedFunctor
      (RingedSite.Hom.modulePullbackToDerived.{u} (graphCoefficientHom a b f hf))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite (productStructure a b)))]
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived.{u} (graphCoefficientHom a b f hf))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite b.toShHom))]
    [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (graphCoefficientHom a b f hf)]
    [Functor.HasLeftDerivedFunctor
      (RingedSite.Hom.modulePullbackToDerived.{u} (graphFiberHom a b))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite (𝟙 S.toRingedSpace)))]
    [hCompositePullbackLeft :
      Functor.HasLeftDerivedFunctor
        (RingedSite.Hom.compositePullbackToDerived.{u}
          (graphCoefficientHom a b f hf) (graphFiberHom a b))
        (RingedSite.Hom.ModuleQis.{u}
          (RingedSpace.DeRham.coefficientSite (𝟙 S.toRingedSpace)))]
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived.{u} (graphFiberHom a b))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite (productStructure a b)))]
    [hCompositeRight :
      Functor.HasRightDerivedFunctor
        (RingedSite.Hom.modulePushforwardToDerived.{u}
          ((graphCoefficientHom a b f hf).comp (graphFiberHom a b)))
        (RingedSite.Hom.ModuleQis.{u}
          (RingedSpace.DeRham.coefficientSite b.toShHom))]
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived.{u}
        (AlgebraicGeometry.Scheme.Modules.Kunneth.coefficientPushforwardHom b))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite b.toShHom))]
    [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (graphFiberHom a b)]
    [hCompositePair :
      @RingedSite.Hom.DerivedAdjunction.HasPair _ _
        ((graphCoefficientHom a b f hf).comp (graphFiberHom a b))
        inferInstance inferInstance inferInstance hCompositeRight hCompositePullbackLeft] :
    (RingedSite.Hom.modulePushforwardDerived.{u} (graphFiberHom a b)).obj
        (graphExternalDerivedObject a b T hT) ⟶
      (show AlgebraicGeometry.Scheme.Modules.Kunneth.CoefficientDerived
          (𝟙 S) from
        (RingedSite.Hom.modulePushforwardDerived.{u}
          (AlgebraicGeometry.Scheme.Modules.Kunneth.coefficientPushforwardHom b)).obj
          (graphWedgeDerivedObject b)) :=
  letI := hCompositePullbackLeft
  letI := hCompositeRight
  letI := hCompositePair
  (RingedSite.Hom.modulePushforwardDerived.{u} (graphFiberHom a b)).map
      (graphEvaluationDerivedAdjoint a b f hf T hT) ≫
    (@RingedSite.Hom.modulePushforwardDerived.compIso.{u}
      _ _ _ (graphCoefficientHom a b f hf) (graphFiberHom a b)
      inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance hCompositeRight
      inferInstance inferInstance hCompositePullbackLeft
      inferInstance inferInstance hCompositePair
      (graphFiberPullbackComparison_isIso a b f hf)).hom.app
      (graphWedgeDerivedObject b) ≫
    eqToHom (graphFiberPushforward_obj_eq a b f hf
      (graphWedgeDerivedObject b))


section CupProduct

open Modules.Kunneth RelativeCupProduct

variable
  [(RingedSite.Hom.modulePushforward.{u} (leftCoefficientHom a b)).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u} (rightCoefficientHom a b)).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u} (coefficientPushforwardHom a)).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u} (coefficientPushforwardHom b)).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u} (fiberCoefficientHom a b)).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u} (rightFiberCoefficientHom a b)).IsRightAdjoint]
  [Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{u} (leftCoefficientHom a b))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite a))]
  [Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{u} (rightCoefficientHom a b))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite b))]
  [Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{u} (coefficientPushforwardHom a))
    (RingedSite.Hom.ModuleQis.{u}
      (RingedSpace.DeRham.coefficientSite (𝟙 S.toRingedSpace)))]
  [Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{u} (coefficientPushforwardHom b))
    (RingedSite.Hom.ModuleQis.{u}
      (RingedSpace.DeRham.coefficientSite (𝟙 S.toRingedSpace)))]
  [Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{u} (fiberCoefficientHom a b))
    (RingedSite.Hom.ModuleQis.{u}
      (RingedSpace.DeRham.coefficientSite (𝟙 S.toRingedSpace)))]
  [Functor.HasLeftDerivedFunctor
    (RingedSite.Hom.modulePullbackToDerived.{u} (rightFiberCoefficientHom a b))
    (RingedSite.Hom.ModuleQis.{u}
      (RingedSpace.DeRham.coefficientSite (𝟙 S.toRingedSpace)))]
  [Functor.HasRightDerivedFunctor
    (RingedSite.Hom.modulePushforwardToDerived.{u} (leftCoefficientHom a b))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite (pullback.fst a b ≫ a)))]
  [Functor.HasRightDerivedFunctor
    (RingedSite.Hom.modulePushforwardToDerived.{u} (rightCoefficientHom a b))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite (pullback.fst a b ≫ a)))]
  [Functor.HasRightDerivedFunctor
    (RingedSite.Hom.modulePushforwardToDerived.{u} (coefficientPushforwardHom a))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite a))]
  [Functor.HasRightDerivedFunctor
    (RingedSite.Hom.modulePushforwardToDerived.{u} (coefficientPushforwardHom b))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite b))]
  [Functor.HasRightDerivedFunctor
    (RingedSite.Hom.modulePushforwardToDerived.{u} (fiberCoefficientHom a b))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite (pullback.fst a b ≫ a)))]
  [Functor.HasRightDerivedFunctor
    (RingedSite.Hom.modulePushforwardToDerived.{u} (rightFiberCoefficientHom a b))
    (RingedSite.Hom.ModuleQis.{u} (coefficientSite (pullback.fst a b ≫ a)))]
  [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (leftCoefficientHom a b)]
  [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (rightCoefficientHom a b)]
  [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (coefficientPushforwardHom a)]
  [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (coefficientPushforwardHom b)]
  [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (fiberCoefficientHom a b)]
  [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (rightFiberCoefficientHom a b)]
  [hLeftComparison : IsIso (RingedSite.Hom.modulePullbackDerived.compComparison
    (leftCoefficientHom a b) (coefficientPushforwardHom a))]
  [hRightComparison : IsIso (RingedSite.Hom.modulePullbackDerived.compComparison
    (rightCoefficientHom a b) (coefficientPushforwardHom b))]
  [Functor.Monoidal
    (RingedSite.Hom.modulePullbackHomotopy.{u} (fiberCoefficientHom a b))]
  [HomotopyCategory.Koszul.TensorDescends
    (C := RingedSite.ModuleCat.{u} (coefficientSite (𝟙 S)))]
  [HomotopyCategory.Koszul.TensorDescends
    (C := RingedSite.ModuleCat.{u} (coefficientSite (pullback.fst a b ≫ a)))]
  [@CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Has
    (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 S))) _ _
    (RingedSite.Hom.moduleCat_hasDerivedCategory (coefficientSite (𝟙 S)))
    _ _ _ _ _ _ _]
  [@CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Has
    (RingedSite.ModuleCat.{u} (coefficientSite (pullback.fst a b ≫ a))) _ _
    (RingedSite.Hom.moduleCat_hasDerivedCategory
      (coefficientSite (pullback.fst a b ≫ a))) _ _ _ _ _ _ _]
  [PullbackTensorTargetIsLeftDerived a b]


variable
    [Functor.HasLeftDerivedFunctor
      (RingedSite.Hom.modulePullbackToDerived.{u} (graphCoefficientHom a b f hf))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite (productStructure a b)))]
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived.{u} (graphCoefficientHom a b f hf))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite b.toShHom))]
    [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (graphCoefficientHom a b f hf)]
    [Functor.HasLeftDerivedFunctor
      (RingedSite.Hom.modulePullbackToDerived.{u} (graphFiberHom a b))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite (𝟙 S.toRingedSpace)))]
    [hCompositePullbackLeft :
      Functor.HasLeftDerivedFunctor
        (RingedSite.Hom.compositePullbackToDerived.{u}
          (graphCoefficientHom a b f hf) (graphFiberHom a b))
        (RingedSite.Hom.ModuleQis.{u}
          (RingedSpace.DeRham.coefficientSite (𝟙 S.toRingedSpace)))]
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived.{u} (graphFiberHom a b))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite (productStructure a b)))]
    [hCompositeRight :
      Functor.HasRightDerivedFunctor
        (RingedSite.Hom.modulePushforwardToDerived.{u}
          ((graphCoefficientHom a b f hf).comp (graphFiberHom a b)))
        (RingedSite.Hom.ModuleQis.{u}
          (RingedSpace.DeRham.coefficientSite b.toShHom))]
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived.{u}
        (AlgebraicGeometry.Scheme.Modules.Kunneth.coefficientPushforwardHom b))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite b.toShHom))]
    [RingedSite.Hom.DerivedAdjunction.HasPair.{u} (graphFiberHom a b)]
    [hCompositePair :
      @RingedSite.Hom.DerivedAdjunction.HasPair _ _
        ((graphCoefficientHom a b f hf).comp (graphFiberHom a b))
        inferInstance inferInstance inferInstance hCompositeRight hCompositePullbackLeft]

/-- The existing relative cup product specialized to the operator de Rham complexes.
The target is the localized external total, before graph restriction or evaluation. -/
noncomputable def deRhamMap :
    ((coefficientDerivedTensor (𝟙 S)).obj
      ((RingedSite.Hom.modulePushforwardDerived.{u} (coefficientPushforwardHom a)).obj
        (coefficientObject a (DeRham.Kunneth.extendedOperatorComplex a)))).obj
      ((RingedSite.Hom.modulePushforwardDerived.{u} (coefficientPushforwardHom b)).obj
        (coefficientObject b (DeRham.Kunneth.extendedOperatorComplex b))) ⟶
      (RingedSite.Hom.modulePushforwardDerived.{u} (fiberCoefficientHom a b)).obj
        (graphExternalDerivedObject a b T hT) :=
  RelativeCupProduct.map a b T hT
    (DeRham.Kunneth.extendedOperatorComplex a)
    (DeRham.Kunneth.extendedOperatorComplex b)

/-- The complete relative de Rham cup product along the specified graph. Its target is
explicitly in `CoefficientDerived (𝟙 S)`, with direct image along `b`.
Graph restriction uses the derived adjunction and the total-left-derived counit;
ordinary graph pullback is used only after that counit. -/
noncomputable def deRhamCupProduct :
    ((coefficientDerivedTensor (𝟙 S)).obj
      ((RingedSite.Hom.modulePushforwardDerived.{u} (coefficientPushforwardHom a)).obj
        (coefficientObject a (DeRham.Kunneth.extendedOperatorComplex a)))).obj
      ((RingedSite.Hom.modulePushforwardDerived.{u} (coefficientPushforwardHom b)).obj
        (coefficientObject b (DeRham.Kunneth.extendedOperatorComplex b))) ⟶
      (show CoefficientDerived (𝟙 S) from
        (RingedSite.Hom.modulePushforwardDerived.{u} (coefficientPushforwardHom b)).obj
          (graphWedgeDerivedObject b)) :=
  deRhamMap a b T hT ≫ graphEvaluationDirectImage a b f hf T hT

/-- The full cup product first forms the existing external cup product and then applies
the graph unit, localized evaluation, canonical direct-image composition and transport. -/
theorem deRhamCupProduct_eq :
    deRhamCupProduct a b f hf T hT =
      deRhamMap a b T hT ≫
        (RingedSite.Hom.modulePushforwardDerived.{u} (graphFiberHom a b)).map
          (graphEvaluationDerivedAdjoint a b f hf T hT) ≫
        (@RingedSite.Hom.modulePushforwardDerived.compIso.{u}
          _ _ _ (graphCoefficientHom a b f hf) (graphFiberHom a b)
          inferInstance inferInstance inferInstance
          inferInstance inferInstance inferInstance inferInstance hCompositeRight
          inferInstance inferInstance hCompositePullbackLeft
          inferInstance inferInstance hCompositePair
          (graphFiberPullbackComparison_isIso a b f hf)).hom.app
          (graphWedgeDerivedObject b) ≫
        eqToHom (graphFiberPushforward_obj_eq a b f hf
          (graphWedgeDerivedObject b)) := rfl

/-- The full cup product first forms the existing external cup product and then applies
the graph unit, localized evaluation, canonical direct-image composition and transport. -/
theorem deRhamCupProduct_formula :
    deRhamCupProduct a b f hf T hT =
      deRhamMap a b T hT ≫
        (RingedSite.Hom.modulePushforwardDerived.{u} (graphFiberHom a b)).map
          ((RingedSite.Hom.moduleDerivedRestrictionUnitCounit.{u}
            (graphCoefficientHom a b f hf)).app
              ((HomotopyCategory.quotient _ (up ℤ)).obj
                (DeRham.Kunneth.externalDeRhamTotal a b T hT)) ≫
            (RingedSite.Hom.modulePushforwardDerived.{u}
              (graphCoefficientHom a b f hf)).map
                ((RingedSite.Hom.moduleLocalization.{u}
                  (RingedSpace.DeRham.coefficientSite b.toShHom)).map
                    ((HomotopyCategory.quotient _ (up ℤ)).map
                      (graphEvaluation a b f hf T hT)))) ≫
        (@RingedSite.Hom.modulePushforwardDerived.compIso.{u}
          _ _ _ (graphCoefficientHom a b f hf) (graphFiberHom a b)
          inferInstance inferInstance inferInstance
          inferInstance inferInstance inferInstance inferInstance hCompositeRight
          inferInstance inferInstance hCompositePullbackLeft
          inferInstance inferInstance hCompositePair
          (graphFiberPullbackComparison_isIso a b f hf)).hom.app
          (graphWedgeDerivedObject b) ≫
        eqToHom (graphFiberPushforward_obj_eq a b f hf
          (graphWedgeDerivedObject b)) := by
  rw [deRhamCupProduct_eq, graphEvaluationDerivedAdjoint_formula]

/-- The full formula also expands the external relative cup product into its canonical
two legs, relative tensor cup, and derived-to-ordinary comparison. -/
theorem deRhamCupProduct_expanded :
    deRhamCupProduct a b f hf T hT =
      ((@CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.functor
      (RingedSite.ModuleCat.{u} (coefficientSite (𝟙 S))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory (coefficientSite (𝟙 S)))
      _ _ _ _ _ _ _ _).map
      (Prod.mkHom (leftLeg a b (hComparison := hLeftComparison) (DeRham.Kunneth.extendedOperatorComplex a)) (rightLeg a b (hComparison := hRightComparison) (DeRham.Kunneth.extendedOperatorComplex b))) ≫
    cupProduct a b
      ((RingedSite.Hom.modulePullbackDerived.{u} (leftCoefficientHom a b)).obj
        (coefficientObject a (DeRham.Kunneth.extendedOperatorComplex a)))
      ((RingedSite.Hom.modulePullbackDerived.{u} (rightCoefficientHom a b)).obj
        (coefficientObject b (DeRham.Kunneth.extendedOperatorComplex b))) ≫
    (RingedSite.Hom.modulePushforwardDerived.{u} (fiberCoefficientHom a b)).map
      (derivedToCoefficientTensor a b (DeRham.Kunneth.extendedOperatorComplex a) (DeRham.Kunneth.extendedOperatorComplex b) ≫
        (RingedSite.Hom.moduleLocalization (coefficientSite (pullback.fst a b ≫ a))).map
          ((HomotopyCategory.quotient _ (up ℤ)).map
            (externalComparison a b T hT (DeRham.Kunneth.extendedOperatorComplex a) (DeRham.Kunneth.extendedOperatorComplex b))))) ≫
        (RingedSite.Hom.modulePushforwardDerived.{u} (graphFiberHom a b)).map
          (((RingedSite.Hom.moduleDerivedAdjunction.{u}
              (graphCoefficientHom a b f hf)).unit.app (graphExternalDerivedObject a b T hT) ≫
            (RingedSite.Hom.modulePushforwardDerived.{u}
              (graphCoefficientHom a b f hf)).map
                (((RingedSite.Hom.modulePullbackToDerived.{u}
                  (graphCoefficientHom a b f hf)).totalLeftDerivedCounit
                    (RingedSite.Hom.moduleLocalization.{u} (coefficientSite (pullback.fst a b ≫ a)))
                    (RingedSite.Hom.ModuleQis.{u} (coefficientSite (pullback.fst a b ≫ a)))).app
                      ((HomotopyCategory.quotient _ (up ℤ)).obj
                        (externalSource a b T hT)))) ≫
            (RingedSite.Hom.modulePushforwardDerived.{u}
              (graphCoefficientHom a b f hf)).map
                ((RingedSite.Hom.moduleLocalization.{u}
                  (RingedSpace.DeRham.coefficientSite b.toShHom)).map
                    ((HomotopyCategory.quotient _ (up ℤ)).map
                      (graphEvaluation a b f hf T hT)))) ≫
        (@RingedSite.Hom.modulePushforwardDerived.compIso.{u}
          _ _ _ (graphCoefficientHom a b f hf) (graphFiberHom a b)
          inferInstance inferInstance inferInstance
          inferInstance inferInstance inferInstance inferInstance hCompositeRight
          inferInstance inferInstance hCompositePullbackLeft
          inferInstance inferInstance hCompositePair
          (graphFiberPullbackComparison_isIso a b f hf)).hom.app
          (graphWedgeDerivedObject b) ≫
        eqToHom (graphFiberPushforward_obj_eq a b f hf
          (graphWedgeDerivedObject b)) := by
  rw [deRhamCupProduct_formula]
  rfl

end CupProduct

omit [(RingedSite.Hom.modulePushforward.{u} (graphFiberHom a b)).IsRightAdjoint]
  [(RingedSite.Hom.modulePushforward.{u}
    ((graphCoefficientHom a b f hf).comp (graphFiberHom a b))).IsRightAdjoint] in
/-- The forward wedge/evaluation triangle after direct image along `b`.
Both sides are morphisms in the final base category `CoefficientDerived (𝟙 S)`. -/
theorem graphEvaluation_pushforward_factorization
    [(RingedSite.Hom.modulePushforward.{u}
      (Modules.Kunneth.leftCoefficientHom a b)).IsRightAdjoint]
    [(RingedSite.Hom.modulePushforward.{u}
      (Modules.Kunneth.rightCoefficientHom a b)).IsRightAdjoint]
    [Functor.HasRightDerivedFunctor
      (RingedSite.Hom.modulePushforwardToDerived.{u}
        (Modules.Kunneth.coefficientPushforwardHom b))
      (RingedSite.Hom.ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite b.toShHom))] :
    let R : Modules.Kunneth.CoefficientDerived b ⥤
        Modules.Kunneth.CoefficientDerived (𝟙 S) :=
      RingedSite.Hom.modulePushforwardDerived.{u}
        (Modules.Kunneth.coefficientPushforwardHom b)
    let Q := RingedSite.Hom.moduleLocalization.{u}
      (RingedSpace.DeRham.coefficientSite b.toShHom)
    let q := HomotopyCategory.quotient
      (RingedSite.ModuleCat.{u} (RingedSpace.DeRham.coefficientSite b.toShHom)) (up ℤ)
    R.map (Q.map (q.map (wedgeToGraphExternal a b f hf T hT))) ≫
        R.map (Q.map (q.map (graphEvaluation a b f hf T hT))) =
      R.map (Q.map (q.map (relativeWedge a b f hf))) := by
  dsimp only
  rw [← Functor.map_comp, graphEvaluation_localized_factorization]

end DerivedGraph


end AlgebraicGeometry.Scheme.DeRham.RelativeCupComparison
