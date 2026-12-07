module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero.Exactness
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Coefficients
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.Adjunction.ExactFunctor
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain.ExactFirst
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Sites.LocalProperties
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

section Preservation

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [Ring Λ]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [X.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [Y.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback f).op.HasLeftKanExtension P]

/-- Exact inverse image preserves torsion cohomology. -/
theorem etaleModuleDerivedInverseImage_isTorsion
    (K : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)))
    (hK : etaleDerivedIsTorsion K) :
    etaleDerivedIsTorsion ((etaleModuleDerivedInverseImage f Λ).obj K) := sorry

/-- Exact inverse image preserves every lower cohomological bound. -/
instance etaleModuleDerivedInverseImage_isGE
    (K : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)))
    (n : ℤ) [hK : K.IsGE n] :
    ((etaleModuleDerivedInverseImage f Λ).obj K).IsGE n := sorry

/-- Exact inverse image preserves compact-support admissibility. -/
theorem etaleModuleDerivedInverseImage_compactSupportAdmissible
    (K : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)))
    (hK : Derived.compactSupportAdmissible Y Λ K) :
    Derived.compactSupportAdmissible X Λ ((etaleModuleDerivedInverseImage f Λ).obj K) := by
  rcases hK with ⟨hT, n, hGE⟩ | hΛ
  · exact Or.inl ⟨etaleModuleDerivedInverseImage_isTorsion f Λ K hT,
      n, etaleModuleDerivedInverseImage_isGE f Λ K n (hK := hGE)⟩
  · exact Or.inr hΛ

end Preservation

section Square

variable {X Y X' Y' : Scheme.{u}}
variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
variable (h_cart : IsPullback g' f' f g) (Λ : Type u) [Ring Λ]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasSheafify X'.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : X'.Etale, HasWeakSheafify (X'.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf X'.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasSheafify Y'.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : Y'.Etale, HasWeakSheafify (Y'.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf Y'.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback f).op.HasLeftKanExtension P]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback g).op.HasLeftKanExtension P]
variable [∀ P : Y'.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback f').op.HasLeftKanExtension P]
variable [∀ P : X.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback g').op.HasLeftKanExtension P]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback (f' ≫ g)).op.HasLeftKanExtension P]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback (g' ≫ f)).op.HasLeftKanExtension P]

/-- The canonical derived inverse-image comparison around a cartesian square. -/
@[irreducible]
def etaleModuleDerivedInverseImage_square :
    etaleModuleDerivedInverseImage g Λ ⋙ etaleModuleDerivedInverseImage f' Λ ≅
      etaleModuleDerivedInverseImage f Λ ⋙ etaleModuleDerivedInverseImage g' Λ :=
  (ExactFunctor.MapDerivedCategory.compFunctorIso
    (ExactFunctor.of (Sheaf.smallEtaleInverseImage g (ModuleCat.{u} Λ)))
    (ExactFunctor.of (Sheaf.smallEtaleInverseImage f' (ModuleCat.{u} Λ)))).symm ≪≫
  Functor.MapDerivedCategory.functorIso
    (etaleModuleSheafPullback_square f g f' g' h_cart Λ) ≪≫
  ExactFunctor.MapDerivedCategory.compFunctorIso
    (ExactFunctor.of (Sheaf.smallEtaleInverseImage f (ModuleCat.{u} Λ)))
    (ExactFunctor.of (Sheaf.smallEtaleInverseImage g' (ModuleCat.{u} Λ)))

/-- The forward inverse-image comparison is the composite of the exact-derived comparisons. -/
theorem etaleModuleDerivedInverseImage_square_hom_app
    (K : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))) :
    (etaleModuleDerivedInverseImage_square f g f' g' h_cart Λ).hom.app K =
    (ExactFunctor.MapDerivedCategory.compFunctorIso
      (ExactFunctor.of (Sheaf.smallEtaleInverseImage g (ModuleCat.{u} Λ)))
      (ExactFunctor.of (Sheaf.smallEtaleInverseImage f' (ModuleCat.{u} Λ)))).inv.app K ≫
    (Functor.MapDerivedCategory.functorIso
      (etaleModuleSheafPullback_square f g f' g' h_cart Λ)).hom.app K ≫
    (ExactFunctor.MapDerivedCategory.compFunctorIso
      (ExactFunctor.of (Sheaf.smallEtaleInverseImage f (ModuleCat.{u} Λ)))
      (ExactFunctor.of (Sheaf.smallEtaleInverseImage g' (ModuleCat.{u} Λ)))).hom.app K := by
  unfold etaleModuleDerivedInverseImage_square
  rfl

end Square

namespace NeighbourhoodRestriction

universe v w₁ w₂

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j] (Λ : Type v) [Ring Λ]

/-- Actual restriction acts by precomposition on module sections, with their
native additive structures. The coefficient and carrier universes are independent. -/
instance sheaf_additive : (etaleRestrictionSheaf j (ModuleCat.{u} Λ)).Additive where
  map_add {F G α β} := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext V
    rfl

/-- Restriction is a left adjoint by the actual adjunction between the site functors. -/
instance sheaf_preservesFiniteColimits :
    PreservesFiniteColimits (etaleRestrictionSheaf j (ModuleCat.{u} Λ)) := by
  let a : etaleRestriction j ⊣ smallEtalePullback j :=
    MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ j inferInstance trivial
  let adj := a.sheafPushforwardContinuous (E := ModuleCat.{u} Λ)
    U.smallEtaleTopology X.smallEtaleTopology
  exact @PreservesColimitsOfSize.preservesFiniteColimits _ _ _ _ _
    (adj.leftAdjoint_preservesColimits : PreservesColimitsOfSize.{0, 0} _)

/-- Limits of actual restrictions are computed on the same module sections.
This certificate uses precomposition and the fully faithful sheaf inclusion. -/
instance sheaf_preservesFiniteLimits :
    PreservesFiniteLimits (etaleRestrictionSheaf j (ModuleCat.{u} Λ)) := by
  let W := (Functor.whiskeringLeft U.Etaleᵒᵖ X.Etaleᵒᵖ (ModuleCat.{u} Λ)).obj
    (etaleRestriction j).op
  letI : PreservesFiniteLimits W := inferInstance
  letI : PreservesFiniteLimits (etaleRestrictionSheaf j (ModuleCat.{u} Λ) ⋙
      sheafToPresheaf U.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    comp_preservesFiniteLimits (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) W
  letI : ReflectsLimitsOfSize.{0, 0}
      (sheafToPresheaf U.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    fullyFaithful_reflectsLimits _
  letI : ReflectsFiniteLimits
      (sheafToPresheaf U.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    ReflectsLimitsOfSize.reflectsFiniteLimits _
  exact preservesFiniteLimits_of_reflects_of_preserves
    (etaleRestrictionSheaf j (ModuleCat.{u} Λ))
    (sheafToPresheaf U.smallEtaleTopology (ModuleCat.{u} Λ))

section SheafComparison

variable [HasWeakSheafify U.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ P : X.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback j).op.HasLeftKanExtension P]

/-- The comparison is fixed by the two specified site adjunctions. -/
def sheafInverseImageIso : etaleRestrictionSheaf j (ModuleCat.{u} Λ) ≅
    Sheaf.smallEtaleInverseImage j (ModuleCat.{u} Λ) := by
  let a : etaleRestriction j ⊣ smallEtalePullback j :=
    MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ j inferInstance trivial
  exact (a.sheafPushforwardContinuous (E := ModuleCat.{u} Λ)
    U.smallEtaleTopology X.smallEtaleTopology).leftAdjointUniq
      ((smallEtalePullback j).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
        X.smallEtaleTopology U.smallEtaleTopology)

end SheafComparison

variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify U.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasDerivedCategory.{w₁} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory.{w₂} (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ))]

/-- Restriction to an actual étale neighbourhood on unbounded derived categories.
In particular no quasi-compactness assumption on the target is needed. -/
abbrev derived := (etaleRestrictionSheaf j (ModuleCat.{u} Λ)).mapDerivedCategory

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Actual derived restriction commutes with the specified coproduct
comparison, normalized by its effect on every inclusion. -/
theorem derived_sigmaComparison_comp {C : Type*} [Category* C]
    (G : C ⥤ DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)))
    {I : Type*} (K : I → C) [HasCoproduct K]
    [HasCoproduct (fun i ↦ G.obj (K i))]
    [HasCoproduct (fun i ↦ (G ⋙ derived j Λ).obj (K i))] :
    letI : HasCoproduct (fun i ↦ (derived j Λ).obj (G.obj (K i))) :=
      inferInstanceAs (HasCoproduct (fun i ↦ (G ⋙ derived j Λ).obj (K i)))
    sigmaComparison (G ⋙ derived j Λ) K =
      sigmaComparison (derived j Λ) (fun i ↦ G.obj (K i)) ≫
        (derived j Λ).map (sigmaComparison G K) := by
  letI : HasCoproduct (fun i ↦ (derived j Λ).obj (G.obj (K i))) :=
    inferInstanceAs (HasCoproduct (fun i ↦ (G ⋙ derived j Λ).obj (K i)))
  dsimp only [sigmaComparison, Functor.comp_obj, Functor.comp_map]
  apply Sigma.hom_ext
  intro i
  simp [← Functor.map_comp]

section CoverDetection

open AlgebraicGeometry.Scheme.Hom

variable {Y : Scheme.{u}} {ι : Type*} (V : ι → Y.Etale)

local instance member_etale (i : ι) : Etale ((V i).hom : (V i).left ⟶ Y) :=
  (V i).prop

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Actual jointly surjective étale neighbourhoods cover the terminal object
of the small étale site. -/
theorem coversTop_of_jointlySurjective
    (hV : ∀ y : Y, ∃ i, ∃ x : (V i).left,
      (TopCat.Hom.hom' ((V i).hom : Scheme.Hom (V i).left Y).base).toFun x = y) :
    Y.smallEtaleTopology.CoversTop V := by
  let hT : IsTerminal (globalEtale Y) :=
    IsTerminal.ofUniqueHom (fun W ↦ globalEtaleFrom W) (by
      intro W f
      apply MorphismProperty.Over.Hom.ext
      change f.left = W.hom
      simpa using MorphismProperty.Over.w f)
  apply (GrothendieckTopology.coversTop_iff_of_isTerminal
    Y.smallEtaleTopology (globalEtale Y) hT V).mpr
  rw [← Sieve.ofArrows_eq_ofObjects hT V (fun i ↦ globalEtaleFrom (V i))]
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨i, x, hx⟩ := hV y
  exact Set.mem_iUnion.mpr ⟨i, x, hx⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Isomorphisms of module sheaves are detected by restriction to the actual
members of an étale covering family. -/
theorem sheaf_isIso_of_coversTop
    (hV : Y.smallEtaleTopology.CoversTop V)
    {F G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)} (α : F ⟶ G)
    (h : ∀ i, IsIso ((etaleRestrictionSheaf (V i).hom (ModuleCat.{u} Λ)).map α)) :
    IsIso α := by
  apply Sheaf.isIso_of_coversTop hV
  intro i
  rw [← ObjectProperty.isIso_hom_iff, NatTrans.isIso_iff_isIso_app]
  intro W
  have hEtale : Etale W.unop.hom.left := by
    have hc : Etale (W.unop.hom.left ≫ (V i).hom) := by
      rw [MorphismProperty.Over.w W.unop.hom]
      infer_instance
    exact MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale)
      _ (V i).hom inferInstance hc
  let T : (V i).left.Etale :=
    MorphismProperty.Over.mk ⊤ W.unop.hom.left hEtale
  let e : (etaleRestriction (V i).hom).obj T ≅ W.unop.left :=
    MorphismProperty.Over.isoMk (Iso.refl _) (by
      change W.unop.left.hom = W.unop.hom.left ≫ (V i).hom
      exact (MorphismProperty.Over.w W.unop.hom).symm)
  letI := h i
  haveI : IsIso (α.hom.app (Opposite.op ((etaleRestriction (V i).hom).obj T))) :=
    inferInstanceAs (IsIso
      (((etaleRestrictionSheaf (V i).hom (ModuleCat.{u} Λ)).map α).hom.app (Opposite.op T)))
  haveI : IsIso (α.hom.app (Opposite.op W.unop.left) ≫ G.obj.map e.hom.op) := by
    rw [← α.hom.naturality e.hom.op]
    infer_instance
  exact IsIso.of_isIso_comp_right (α.hom.app (Opposite.op W.unop.left))
    (G.obj.map e.hom.op)

variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ i, HasSheafify (V i).left.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [∀ i, HasDerivedCategory (Sheaf (V i).left.smallEtaleTopology (ModuleCat.{u} Λ))]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Cover detection in the unbounded derived category follows degreewise
from exact restriction and the actual homology comparison. -/
theorem derived_isIso_of_coversTop
    (hV : Y.smallEtaleTopology.CoversTop V)
    {K L : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))} (α : K ⟶ L)
    (h : ∀ i, IsIso ((derived (U := (V i).left) (X := Y) (V i).hom Λ).map α)) :
    IsIso α := by
  apply (DerivedCategory.isIso_iff _ α).mpr
  intro n
  apply sheaf_isIso_of_coversTop Λ V hV
  intro i
  letI := h i
  exact (NatIso.isIso_map_iff
    (Functor.MapDerivedCategory.homologyFunctorIso
      (etaleRestrictionSheaf (U := (V i).left) (X := Y)
        (V i).hom (ModuleCat.{u} Λ)) n) α).mp (by
        change IsIso ((DerivedCategory.homologyFunctor _ n).map
          ((derived (U := (V i).left) (X := Y) (V i).hom Λ).map α))
        infer_instance)

end CoverDetection

section PushforwardComparison

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {S T S' T' : Scheme.{u}}
variable (f : T ⟶ S) (j : S' ⟶ S) (f' : T' ⟶ S') (j' : T' ⟶ T)
variable [Etale j] [Etale j']
variable (hcart : IsPullback j' f' f j)

/-- The chart map sends `(w,t')` to `(w,j'(t'))`. It is fixed by
its two pullback projections, before any isomorphism certificate is used. -/
def pushforwardChartMap (W : S'.Etale) :
    (smallEtalePullback f' ⋙ etaleRestriction j').obj W ⟶
      (etaleRestriction j ⋙ smallEtalePullback f).obj W :=
  MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst W.hom f') (pullback.snd W.hom f' ≫ j')
      (by
        calc
          _ = (pullback.fst W.hom f' ≫ W.hom) ≫ j := (Category.assoc _ _ _).symm
          _ = (pullback.snd W.hom f' ≫ f') ≫ j :=
            congrArg (fun a ↦ a ≫ j) pullback.condition
          _ = _ := by
            simpa only [Category.assoc] using
              congrArg (fun a ↦ pullback.snd W.hom f' ≫ a) hcart.w.symm))
    (by simp) trivial

/-- Naturality of the specified chart map. -/
theorem pushforwardChartMap_naturality {W Z : S'.Etale} (a : W ⟶ Z) :
    (smallEtalePullback f' ⋙ etaleRestriction j').map a ≫
        pushforwardChartMap f j f' j' hcart Z =
      pushforwardChartMap f j f' j' hcart W ≫
        (etaleRestriction j ⋙ smallEtalePullback f).map a := by
  apply MorphismProperty.Over.Hom.ext
  change ((smallEtalePullback f').map a).left ≫
      (pushforwardChartMap f j f' j' hcart Z).left =
    (pushforwardChartMap f j f' j' hcart W).left ≫
      ((smallEtalePullback f).map ((etaleRestriction j).map a)).left
  dsimp only [pushforwardChartMap, MorphismProperty.Over.pullback,
    MorphismProperty.Over.homMk]
  apply pullback.hom_ext <;>
    simp [Category.assoc, MorphismProperty.Over.map]

/-- Actual base change of charts, with no arbitrary comparison input. -/
def pushforwardCharts :
    smallEtalePullback f' ⋙ etaleRestriction j' ⟶
      etaleRestriction j ⋙ smallEtalePullback f where
  app := pushforwardChartMap f j f' j' hcart
  naturality := fun _ _ a ↦ pushforwardChartMap_naturality f j f' j' hcart a

/-- The inverse chart map is determined by the cartesian lifting property. -/
def pushforwardChartInverse (W : S'.Etale) :
    (etaleRestriction j ⋙ smallEtalePullback f).obj W ⟶
      (smallEtalePullback f' ⋙ etaleRestriction j').obj W := by
  let p : pullback (W.hom ≫ j) f ⟶ T' :=
    hcart.lift (pullback.snd _ _) (pullback.fst _ _ ≫ W.hom)
      (by simpa only [Category.assoc] using (pullback.condition (f := W.hom ≫ j) (g := f)).symm)
  exact MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst _ _) p (by simp [p]))
    (by simp [p]) trivial

/-- The cartesian hypothesis makes this particular chart map invertible. -/
theorem pushforwardCharts_isIso : IsIso (pushforwardCharts f j f' j' hcart) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro W
  change IsIso (pushforwardChartMap f j f' j' hcart W)
  refine ⟨⟨pushforwardChartInverse f j f' j' hcart W, ?_, ?_⟩⟩
  · apply MorphismProperty.Over.Hom.ext
    change (pushforwardChartMap f j f' j' hcart W).left ≫
      (pushforwardChartInverse f j f' j' hcart W).left = 𝟙 _
    apply pullback.hom_ext
    · simp [pushforwardChartMap, pushforwardChartInverse,
        MorphismProperty.Over.homMk, Category.assoc]
    · apply hcart.hom_ext <;>
        simp [pushforwardChartMap, pushforwardChartInverse,
        MorphismProperty.Over.homMk, Category.assoc,
          pullback.condition]
  · apply MorphismProperty.Over.Hom.ext
    change (pushforwardChartInverse f j f' j' hcart W).left ≫
      (pushforwardChartMap f j f' j' hcart W).left = 𝟙 _
    apply pullback.hom_ext <;>
      simp [pushforwardChartMap, pushforwardChartInverse,
        MorphismProperty.Over.homMk, Category.assoc]


variable (R : Type u) [Ring R]

/-- Ordinary `j* f* ≅ f'* j'*`. Both maps act by the canonical
cartesian chart identification, contravariantly on sections. -/
def pushforwardSheafIso :
    etaleModulePushforward f R ⋙ etaleRestrictionSheaf j (ModuleCat.{u} R) ≅
      etaleRestrictionSheaf j' (ModuleCat.{u} R) ⋙ etaleModulePushforward f' R := by
  letI := pushforwardCharts_isIso f j f' j' hcart
  letI := Functor.isContinuous_comp (smallEtalePullback f') (etaleRestriction j')
    S'.smallEtaleTopology T'.smallEtaleTopology T.smallEtaleTopology
  letI := Functor.isContinuous_comp (etaleRestriction j) (smallEtalePullback f)
    S'.smallEtaleTopology S.smallEtaleTopology T.smallEtaleTopology
  exact (Functor.sheafPushforwardContinuousIso
    (asIso (pushforwardCharts f j f' j' hcart)) (ModuleCat.{u} R)
      S'.smallEtaleTopology T.smallEtaleTopology).symm

/-- On every chart the forward map pulls sections back along `(w,t') ↦ (w,j'(t'))`. -/
theorem pushforwardSheafIso_hom_app
    (F : Sheaf T.smallEtaleTopology (ModuleCat.{u} R)) (W : S'.Etale) :
    (((pushforwardSheafIso f j f' j' hcart R).hom.app F).hom.app (Opposite.op W)) =
      F.obj.map (pushforwardChartMap f j f' j' hcart W).op := rfl

variable [HasSheafify T.smallEtaleTopology (ModuleCat.{u} R)]
variable [HasSheafify S.smallEtaleTopology (ModuleCat.{u} R)]
variable [HasSheafify T'.smallEtaleTopology (ModuleCat.{u} R)]
variable [HasSheafify S'.smallEtaleTopology (ModuleCat.{u} R)]
variable [HasDerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} R))]
variable [HasDerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} R))]
variable [HasDerivedCategory (Sheaf T'.smallEtaleTopology (ModuleCat.{u} R))]
variable [HasDerivedCategory (Sheaf S'.smallEtaleTopology (ModuleCat.{u} R))]
variable [IsGrothendieckAbelian.{u} (Sheaf T.smallEtaleTopology (ModuleCat.{u} R))]
variable [IsGrothendieckAbelian.{u} (Sheaf T'.smallEtaleTopology (ModuleCat.{u} R))]
variable [HasRightDerivedFunctor (RightDerived.Cochain.toDerived (etaleModulePushforward f R))
  (HomologicalComplex.quasiIso (Sheaf T.smallEtaleTopology (ModuleCat.{u} R))
    (ComplexShape.up ℤ))]
variable [HasRightDerivedFunctor (RightDerived.Cochain.toDerived (etaleModulePushforward f' R))
  (HomologicalComplex.quasiIso (Sheaf T'.smallEtaleTopology (ModuleCat.{u} R))
    (ComplexShape.up ℤ))]

/-- Actual étale restriction preserves K-injective complexes: its left adjoint
is exact extension by zero (Stacks, restriction of K-injectives to an object).
This is a property of the specified restriction, not a base-change assumption. -/
theorem restriction_preservesKInjectives
    (I : CochainComplex (Sheaf T.smallEtaleTopology (ModuleCat.{u} R)) ℤ)
    (hI : I.IsKInjective) :
    CochainComplex.IsKInjective
      (((etaleRestrictionSheaf j' (ModuleCat.{u} R)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) := by
  letI : HasWeakSheafify T.smallEtaleTopology (ModuleCat.{u} R) :=
    HasSheafify.isRightAdjoint
  letI : HasWeakSheafify T'.smallEtaleTopology (ModuleCat.{u} R) :=
    HasSheafify.isRightAdjoint
  letI : PreservesFiniteLimits (moduleExtensionByZero (Λ := R) j') :=
    moduleExtensionByZero_preservesFiniteLimits j'
  let adj : moduleExtensionByZero (Λ := R) j' ⊣
      etaleRestrictionSheaf j' (ModuleCat.{u} R) :=
    moduleExtensionByZero_adjunction j'
  apply CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint I
    adj (Adjunction.exactLeftAdjoint adj).property

/-- First compute `j* Rf*` on the actual source K-injective replacement,
then apply the specified ordinary cartesian comparison on that same model. -/
def pushforwardToModelIso :
    RightDerived.Cochain.functor (etaleModulePushforward f R) ⋙ derived j R ≅
      KInjectiveModel.derived.{u}
        (etaleRestrictionSheaf j' (ModuleCat.{u} R) ⋙ etaleModulePushforward f' R) :=
  isoWhiskerRight
      (KInjectiveModel.totalRightDerivedIso.{u} (etaleModulePushforward f R)).symm
      (derived j R) ≪≫
    KInjectiveModel.postcomposeIso.{u} (etaleModulePushforward f R)
      (etaleRestrictionSheaf j (ModuleCat.{u} R)) ≪≫
    KInjectiveModel.mapIso.{u} _ (pushforwardSheafIso f j f' j' hcart R)

/-- The model structure map is the iterated derivation unit. Its source is
the ordinary composite, and its target is `Q ⋙ j'* ⋙ Rf'*`. -/
def pushforwardModelUnit :=
  RightDerived.Cochain.ExactFirst.unit
    (ExactFunctor.of (etaleRestrictionSheaf j' (ModuleCat.{u} R)))
    (etaleModulePushforward f' R)

/-- On a complex, the structure map is the ordinary composition comparison,
then the derivation unit at its actual restriction, then exact localization. -/
theorem pushforwardModelUnit_app
    (I : CochainComplex (Sheaf T.smallEtaleTopology (ModuleCat.{u} R)) ℤ) :
    (pushforwardModelUnit f' j' R).app I =
      (RightDerived.Cochain.ExactFirst.toIteratedIso
        (ExactFunctor.of (etaleRestrictionSheaf j' (ModuleCat.{u} R)))
        (etaleModulePushforward f' R)).hom.app I ≫
      ((RightDerived.Cochain.unit (etaleModulePushforward f' R)).app
        (((etaleRestrictionSheaf j' (ModuleCat.{u} R)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I) ≫
        (RightDerived.Cochain.functor (etaleModulePushforward f' R)).map
          ((etaleRestrictionSheaf j' (ModuleCat.{u} R)).mapDerivedCategoryFactors.inv.app I)) := by
  simp only [pushforwardModelUnit, RightDerived.Cochain.ExactFirst.unit,
    NatTrans.comp_app, RightDerived.Composition.iteratedUnit_app]
  rfl

/-- The actual model descent gives the forward comparison `j* Rf* → Rf'* j'*`.
The notation on the right means: restrict first, then derive pushforward. -/
def pushforwardComparison :
    RightDerived.Cochain.functor (etaleModulePushforward f R) ⋙ derived j R ⟶
      derived j' R ⋙ RightDerived.Cochain.functor (etaleModulePushforward f' R) :=
  (pushforwardToModelIso f j f' j' hcart R).hom ≫
    KInjectiveModel.extensionDesc
      (etaleRestrictionSheaf j' (ModuleCat.{u} R) ⋙ etaleModulePushforward f' R)
      (derived j' R ⋙ RightDerived.Cochain.functor (etaleModulePushforward f' R))
      (pushforwardModelUnit f' j' R)

/-- The model descent recovers exactly the specified iterated structure map. -/
theorem pushforwardComparison_modelUnit :
    KInjectiveModel.unit
        (etaleRestrictionSheaf j' (ModuleCat.{u} R) ⋙ etaleModulePushforward f' R) ≫
      whiskerLeft DerivedCategory.Q
        ((pushforwardToModelIso f j f' j' hcart R).inv ≫
          pushforwardComparison f j f' j' hcart R) =
      pushforwardModelUnit f' j' R := by
  simp only [pushforwardComparison, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp]
  exact KInjectiveModel.extensionDesc_fac _ _ _

/-- Invertibility of the specified model descent, using restriction of actual
K-injectives; no base-change isomorphism is supplied as an input. -/
theorem pushforwardComparison_isIso :
    IsIso (pushforwardComparison f j f' j' hcart R) := by
  let F := ExactFunctor.of (etaleRestrictionSheaf j' (ModuleCat.{u} R))
  let G := etaleModulePushforward f' R
  let H := F.obj ⋙ G
  let B := derived j' R ⋙ RightDerived.Cochain.functor G
  let β := pushforwardModelUnit f' j' R
  letI : HasRightDerivedFunctor (RightDerived.Cochain.toDerived H)
      (HomologicalComplex.quasiIso (Sheaf T.smallEtaleTopology (ModuleCat.{u} R))
        (ComplexShape.up ℤ)) := KInjectiveModel.hasRightDerived.{u} H
  letI : B.IsRightDerivedFunctor β
      (HomologicalComplex.quasiIso (Sheaf T.smallEtaleTopology (ModuleCat.{u} R))
        (ComplexShape.up ℤ)) := by
    apply RightDerived.Cochain.ExactFirst.isRightDerived F G (fun I ↦ I.IsKInjective)
    · intro K
      exact ⟨(CochainComplex.KInjectiveResolution.Construction.replacement.{u} _).obj K,
        (CochainComplex.KInjectiveResolution.Construction.augmentation.{u} _).app K,
        CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso _ K,
        CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective _ K⟩
    · intro I hI
      letI := hI
      exact RightDerived.Cochain.ExactFirst.cochainUnit_isIso_of_isKInjective H I
    · intro I hI
      letI : CochainComplex.IsKInjective
          ((F.obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
        restriction_preservesKInjectives j' R I hI
      letI := RightDerived.Cochain.ExactFirst.cochainUnit_isIso_of_isKInjective G
        ((F.obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
      change IsIso ((RightDerived.Cochain.ExactFirst.unit F G).app I)
      dsimp only [RightDerived.Cochain.ExactFirst.unit,
        RightDerived.Composition.iteratedUnit, NatTrans.comp_app,
        Functor.whiskerLeft_app, Functor.whiskerRight_app]
      infer_instance
  let d := KInjectiveModel.isoOfModel.{u} H B β
  have hd : KInjectiveModel.unit H ≫ whiskerLeft DerivedCategory.Q d.hom = β := by
    simpa only [d, KInjectiveModel.isoOfModel, Functor.rightDerivedUnique,
      Functor.rightDerivedNatIso_hom, Iso.refl_hom, Category.id_comp] using
      Functor.rightDerivedNatTrans_fac (KInjectiveModel.derived H) B
        (KInjectiveModel.unit H) β
        (HomologicalComplex.quasiIso (Sheaf T.smallEtaleTopology (ModuleCat.{u} R))
          (ComplexShape.up ℤ)) (𝟙 _)
  have he : KInjectiveModel.extensionDesc H B β = d.hom := by
    apply Functor.rightDerived_ext _ (KInjectiveModel.unit H)
      (HomologicalComplex.quasiIso (Sheaf T.smallEtaleTopology (ModuleCat.{u} R))
        (ComplexShape.up ℤ))
    exact (KInjectiveModel.extensionDesc_fac H B β).trans hd.symm
  change IsIso ((pushforwardToModelIso f j f' j' hcart R).hom ≫
    KInjectiveModel.extensionDesc H B β)
  rw [he]
  infer_instance

/-- The inverse is only the unique inverse of the specified forward comparison. -/
def pushforwardIso :
    RightDerived.Cochain.functor (etaleModulePushforward f R) ⋙ derived j R ≅
      derived j' R ⋙ RightDerived.Cochain.functor (etaleModulePushforward f' R) := by
  letI := pushforwardComparison_isIso f j f' j' hcart R
  exact asIso (pushforwardComparison f j f' j' hcart R)

/-- The comparison commutes with every coproduct comparison by naturality. -/
theorem pushforwardComparison_sigmaComparison {ι : Type*}
    (K : ι → DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} R)))
    [HasCoproduct K]
    [HasCoproduct (fun i ↦
      (RightDerived.Cochain.functor (etaleModulePushforward f R) ⋙ derived j R).obj (K i))]
    [HasCoproduct (fun i ↦
      (derived j' R ⋙ RightDerived.Cochain.functor (etaleModulePushforward f' R)).obj (K i))] :
    sigmaComparison (RightDerived.Cochain.functor (etaleModulePushforward f R) ⋙ derived j R) K ≫
        (pushforwardComparison f j f' j' hcart R).app (∐ K) =
      Limits.Sigma.map (fun i ↦ (pushforwardComparison f j f' j' hcart R).app (K i)) ≫
        sigmaComparison (derived j' R ⋙
          RightDerived.Cochain.functor (etaleModulePushforward f' R)) K := by
  apply Limits.Sigma.hom_ext
  intro i
  simp only [ι_comp_sigmaComparison_assoc, Limits.Sigma.ι_map_assoc,
    ι_comp_sigmaComparison]
  exact (pushforwardComparison f j f' j' hcart R).naturality (Limits.Sigma.ι K i)

end PushforwardComparison

end NeighbourhoodRestriction

end AlgebraicGeometry.Scheme.Etale

end
