module

public import ReasLib.CategoryTheory.Sites.TopologyComparison.Situation
public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise
public import ReasLib.CategoryTheory.Sites.Sheafification.FreeAbelianYoneda.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cohomology comparisons for an exact inverse image

The generic map is built from the exact-functor action on `Ext`, the canonical pullback of the
free abelian representable, and a coefficient morphism.  The topology-comparison specialization
uses the adjunction counit, so its source is an arbitrary fine-topology sheaf; membership in the
selected coefficient family is used only by the later injectivity theorem.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology
open CategoryTheory.Sheaf

noncomputable section

universe u v w z u' v' w'

namespace CategoryTheory.Sheaf.Cohomology

variable {C : Type u} [Category.{v} C]

/-- The Ext comparison induced by an exact inverse image, a specified map of
representing sheaves, and a coefficient morphism. The sites, coefficient universes,
and representing objects may differ. In particular this applies both to raised
representables in a topology comparison and to ordinary `H'` across equivalent sites. -/
@[stacks 0EZC "exact inverse-image cohomology map"]
noncomputable def mapOfExactPullback
    {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w'}]
    [HasExt.{z} (Sheaf J AddCommGrpCat.{w})]
    [HasExt.{z} (Sheaf K AddCommGrpCat.{w'})]
    (P : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w'})
    [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {A : Sheaf J AddCommGrpCat.{w}} {B : Sheaf K AddCommGrpCat.{w'}}
    (e : B ⟶ P.obj A)
    {F : Sheaf J AddCommGrpCat.{w}}
    (target : Sheaf K AddCommGrpCat.{w'}) (c : P.obj F ⟶ target) (p : ℕ) :
    (Abelian.extFunctorObj A p).obj F ⟶ (Abelian.extFunctorObj B p).obj target :=
  AddCommGrpCat.ofHom <|
    ((Abelian.Ext.mk₀ c).postcomp B (add_zero p)).comp
      (((Abelian.Ext.mk₀ e).precomp (P.obj F) (zero_add p)).comp
        (P.mapExtAddHom A F p))

/-- Naturality includes a coefficient square, so it applies equally to identity
coefficients and to adjunction counits. -/
theorem mapOfExactPullback_naturality
    {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w'}]
    [HasExt.{z} (Sheaf J AddCommGrpCat.{w})]
    [HasExt.{z} (Sheaf K AddCommGrpCat.{w'})]
    (P : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w'})
    [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {A : Sheaf J AddCommGrpCat.{w}} {B : Sheaf K AddCommGrpCat.{w'}}
    (e : B ⟶ P.obj A)
    {F G : Sheaf J AddCommGrpCat.{w}} {T T' : Sheaf K AddCommGrpCat.{w'}}
    (f : F ⟶ G) (g : T ⟶ T') (c : P.obj F ⟶ T) (d : P.obj G ⟶ T')
    (h : P.map f ≫ d = c ≫ g) (p : ℕ) :
    (Abelian.extFunctorObj A p).map f ≫ mapOfExactPullback P e T' d p =
      mapOfExactPullback P e T c p ≫ (Abelian.extFunctorObj B p).map g := by
  ext x
  change ((Abelian.Ext.mk₀ e).comp
      ((x.comp (Abelian.Ext.mk₀ f) (add_zero p)).mapExactFunctor P) (zero_add p)).comp
        (Abelian.Ext.mk₀ d) (add_zero p) =
    (((Abelian.Ext.mk₀ e).comp (x.mapExactFunctor P) (zero_add p)).comp
      (Abelian.Ext.mk₀ c) (add_zero p)).comp (Abelian.Ext.mk₀ g) (add_zero p)
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀]
  simp only [Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀, h]

/-- In degree zero the comparison is the specified composition of ordinary
morphisms, rather than an unspecified automorphism of sections. -/
theorem mapOfExactPullback_mk₀
    {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w'}]
    [HasExt.{z} (Sheaf J AddCommGrpCat.{w})]
    [HasExt.{z} (Sheaf K AddCommGrpCat.{w'})]
    (P : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w'})
    [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {A : Sheaf J AddCommGrpCat.{w}} {B : Sheaf K AddCommGrpCat.{w'}}
    (e : B ⟶ P.obj A) {F : Sheaf J AddCommGrpCat.{w}}
    (target : Sheaf K AddCommGrpCat.{w'}) (c : P.obj F ⟶ target) (f : A ⟶ F) :
    mapOfExactPullback P e target c 0 (Abelian.Ext.mk₀ f) =
      Abelian.Ext.mk₀ (e ≫ P.map f ≫ c) := by
  change ((Abelian.Ext.mk₀ e).comp ((Abelian.Ext.mk₀ f).mapExactFunctor P) (zero_add 0)).comp
    (Abelian.Ext.mk₀ c) (add_zero 0) = _
  rw [Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mk₀_comp_mk₀,
    Abelian.Ext.mk₀_comp_mk₀, Category.assoc]

/-- Assemble exact inverse-image maps for a family of coefficients. Only the
representing map and the coefficient natural transformation are input data;
invertibility is a separate, coefficient-dependent assertion. -/
noncomputable def natTransOfExactPullback
    {D : Type u'} [Category.{v'} D] {E : Type*} [Category* E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w'}]
    [HasExt.{z} (Sheaf J AddCommGrpCat.{w})]
    [HasExt.{z} (Sheaf K AddCommGrpCat.{w'})]
    (P : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w'})
    [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {A : Sheaf J AddCommGrpCat.{w}} {B : Sheaf K AddCommGrpCat.{w'}}
    (e : B ⟶ P.obj A)
    (F : E ⥤ Sheaf J AddCommGrpCat.{w})
    (G : E ⥤ Sheaf K AddCommGrpCat.{w'}) (c : F ⋙ P ⟶ G) (p : ℕ) :
    F ⋙ Abelian.extFunctorObj A p ⟶ G ⋙ Abelian.extFunctorObj B p where
  app X := mapOfExactPullback P e (G.obj X) (c.app X) p
  naturality _ _ f := mapOfExactPullback_naturality P e (F.map f) (G.map f)
    (c.app _) (c.app _) (c.naturality f) p

/-- Exact equivalences induce isomorphisms on Ext when both the representing map
and the coefficient map are isomorphisms. -/
theorem mapOfExactPullback_isIso
    {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w'}]
    [HasExt.{z} (Sheaf J AddCommGrpCat.{w})]
    [HasExt.{z} (Sheaf K AddCommGrpCat.{w'})]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{w})]
    (P : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w'})
    [P.Additive] [P.IsEquivalence]
    {A : Sheaf J AddCommGrpCat.{w}} {B : Sheaf K AddCommGrpCat.{w'}}
    (e : B ⟶ P.obj A) [IsIso e] {F : Sheaf J AddCommGrpCat.{w}}
    (target : Sheaf K AddCommGrpCat.{w'}) (c : P.obj F ⟶ target) [IsIso c] (p : ℕ) :
    IsIso (mapOfExactPullback P e target c p) := by
  let m := AddCommGrpCat.ofHom (P.mapExtAddHom A F p)
  haveI : IsIso m :=
    (ConcreteCategory.isIso_iff_bijective m).mpr
      (P.mapExt_bijective_of_preservesInjectiveObjects A F p)
  let pre := ((Abelian.extFunctor p).map e.op).app (P.obj F)
  haveI : IsIso pre := by
    dsimp [pre]
    infer_instance
  let post := (Abelian.extFunctorObj B p).map c
  haveI : IsIso post := by
    dsimp [post]
    infer_instance
  change IsIso (m ≫ pre ≫ post)
  exact IsIso.comp_isIso' (inferInstance : IsIso m)
    (IsIso.comp_isIso' (inferInstance : IsIso pre) (inferInstance : IsIso post))

end CategoryTheory.Sheaf.Cohomology

namespace CategoryTheory.GrothendieckTopology.TopologyComparison.Cohomology

variable {C : Type u} [Category.{v} C]
variable {τ τ' : GrothendieckTopology C}

/-- The universe-heterogeneous free-representable pullback isomorphism for a topology comparison
on a slice. -/
@[stacks 0EZC "universe-heterogeneous topology-comparison representable pullback"]
noncomputable def generatorPullbackIso
    (hle : τ' ≤ τ) (X : C)
    [HasWeakSheafify (τ.over X) AddCommGrpCat.{max u v}]
    [HasWeakSheafify (τ'.over X) AddCommGrpCat.{max u v}] :
    FreeAbelianYoneda.ULift.obj.{u} (τ.over X) (Over.mk (𝟙 X)) ≅
      (comparisonTopologyPullback AddCommGrpCat.{max u v} hle X).obj
        (FreeAbelianYoneda.ULift.obj.{u} (τ'.over X) (Over.mk (𝟙 X))) :=
  -- The identity-slice continuity certificate is indexed by `hle` and is intentionally scoped to
  -- the concrete pullback isomorphism.
  let _ := comparisonOver_id_isContinuous hle X
  let A := AddCommGrpCat.{max u v}
  let G := 𝟭 (Over X)
  let P := CategoryTheory.FreeAbelianYoneda.ULift.obj.{max u v, v, u} (Over.mk (𝟙 X))
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    G A (τ'.over X) (τ.over X)
  (presheafToSheaf (τ.over X) A).mapIso (Functor.identityLanIso A P).symm ≪≫
    (((G.op.lanAdjunction A).comp (sheafificationAdjunction (τ.over X) A)).leftAdjointUniq
      (((sheafificationAdjunction (τ'.over X) A).comp adj).ofNatIsoRight
        (G.sheafPushforwardContinuousCompSheafToPresheafIso A (τ'.over X) (τ.over X)))).app P

/-- The canonical map from cohomology on the coarser topology to cohomology after exact inverse
image to the finer topology.  It is the exact-pullback Ext map with identity coefficient
morphism; coefficient vanishing is needed only to prove that this map is invertible. -/
@[stacks 0EZH "canonical degreewise topology-comparison map"]
noncomputable def pullbackMap
    (hle : τ' ≤ τ) (X : C)
    [HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
    [HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]
    [HasExt.{z} (Sheaf (τ.over X) AddCommGrpCat.{max u v})]
    [HasExt.{z} (Sheaf (τ'.over X) AddCommGrpCat.{max u v})]
    (F : Sheaf (τ'.over X) AddCommGrpCat.{max u v}) (p : ℕ) :
    Sheaf.cohomologyOverObject F (Over.mk (𝟙 X)) p ⟶
      Sheaf.cohomologyOverObject
        ((comparisonTopologyPullback AddCommGrpCat.{max u v} hle X).obj F)
        (Over.mk (𝟙 X)) p :=
  Sheaf.Cohomology.mapOfExactPullback
    (P := comparisonTopologyPullback AddCommGrpCat.{max u v} hle X)
    (e := (generatorPullbackIso hle X).hom)
    ((comparisonTopologyPullback AddCommGrpCat.{max u v} hle X).obj F)
    (𝟙 _) p

/-- The coarse-to-fine topology-comparison map is natural in the coefficient sheaf. -/
@[stacks 0EZH "naturality of the degreewise topology-comparison map"]
theorem pullbackMap_naturality
    (hle : τ' ≤ τ) (X : C)
    [HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
    [HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]
    [HasExt.{max u v} (Sheaf (τ.over X) AddCommGrpCat.{max u v})]
    [HasExt.{max u v} (Sheaf (τ'.over X) AddCommGrpCat.{max u v})]
    {F G : Sheaf (τ'.over X) AddCommGrpCat.{max u v}} (α : F ⟶ G) (p : ℕ) :
    (Sheaf.cohomologyOverObjectFunctor (τ'.over X) (Over.mk (𝟙 X)) p).map α ≫
        pullbackMap hle X G p =
      pullbackMap hle X F p ≫
        (Sheaf.cohomologyOverObjectFunctor (τ.over X) (Over.mk (𝟙 X)) p).map
          ((comparisonTopologyPullback AddCommGrpCat.{max u v} hle X).map α) := by
  exact Sheaf.Cohomology.mapOfExactPullback_naturality
    (comparisonTopologyPullback AddCommGrpCat.{max u v} hle X)
    (generatorPullbackIso hle X).hom α
    ((comparisonTopologyPullback AddCommGrpCat.{max u v} hle X).map α)
    (𝟙 _) (𝟙 _) (by simp) p

/-- The coarse-to-fine topology-comparison maps assembled as a natural transformation in the
coefficient sheaf.  Its components are `pullbackMap`; only naturality is deferred proof data. -/
@[stacks 0EZH "functorial degreewise topology-comparison map"]
noncomputable def pullbackNatTrans
    (hle : τ' ≤ τ) (X : C)
    [HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
    [HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]
    [HasExt.{max u v} (Sheaf (τ.over X) AddCommGrpCat.{max u v})]
    [HasExt.{max u v} (Sheaf (τ'.over X) AddCommGrpCat.{max u v})]
    (p : ℕ) :
    Sheaf.cohomologyOverObjectFunctor (τ'.over X) (Over.mk (𝟙 X)) p ⟶
      comparisonTopologyPullback AddCommGrpCat.{max u v} hle X ⋙
        Sheaf.cohomologyOverObjectFunctor (τ.over X) (Over.mk (𝟙 X)) p where
  app F := pullbackMap hle X F p
  naturality _ _ α := pullbackMap_naturality hle X α p

/-- The universe-heterogeneous objectwise topology-comparison edge map.  Its source is an
arbitrary `τ`-sheaf and its target is the corresponding `τ'` direct image; coefficient membership
is intentionally left to the injectivity and range theorems below. -/
@[stacks 0EZC "universe-heterogeneous topology-comparison edge map"]
noncomputable def edgeMap
    (hle : τ' ≤ τ) (X : C)
    [HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
    [HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]
    [HasExt.{z} (Sheaf (τ.over X) AddCommGrpCat.{max u v})]
    [HasExt.{z} (Sheaf (τ'.over X) AddCommGrpCat.{max u v})]
    (F : Sheaf (τ.over X) AddCommGrpCat.{max u v}) (p : ℕ) :
    Sheaf.cohomologyOverObject
        ((comparisonTopologyPushforward AddCommGrpCat.{max u v} hle X).obj F)
        (Over.mk (𝟙 X)) p ⟶
      Sheaf.cohomologyOverObject F (Over.mk (𝟙 X)) p :=
  Sheaf.Cohomology.mapOfExactPullback
    (P := comparisonTopologyPullback AddCommGrpCat.{max u v} hle X)
    (e := (generatorPullbackIso hle X).hom)
    F
    ((comparisonTopologyAdjunction AddCommGrpCat.{max u v} hle X).counit.app F) p

/-- The topology-comparison edge map is natural in the coefficient sheaf.  This is the
source-facing specification needed to transport classes along a morphism without unfolding the
Ext construction of `edgeMap`. -/
@[stacks 0EZC "edge-map naturality"]
theorem edgeMap_naturality
    (hle : τ' ≤ τ) (X : C)
    [HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
    [HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]
    [HasExt.{max u v} (Sheaf (τ.over X) AddCommGrpCat.{max u v})]
    [HasExt.{max u v} (Sheaf (τ'.over X) AddCommGrpCat.{max u v})]
    {F G : Sheaf (τ.over X) AddCommGrpCat.{max u v}} (α : F ⟶ G) (p : ℕ) :
    (Sheaf.cohomologyOverObjectFunctor (τ'.over X) (Over.mk (𝟙 X)) p).map
          ((comparisonTopologyPushforward AddCommGrpCat.{max u v} hle X).map α) ≫
        edgeMap hle X G p =
      edgeMap hle X F p ≫
        (Sheaf.cohomologyOverObjectFunctor (τ.over X) (Over.mk (𝟙 X)) p).map α := by
  exact Sheaf.Cohomology.mapOfExactPullback_naturality
    (comparisonTopologyPullback AddCommGrpCat.{max u v} hle X)
    (generatorPullbackIso hle X).hom
    ((comparisonTopologyPushforward AddCommGrpCat.{max u v} hle X).map α) α
    ((comparisonTopologyAdjunction AddCommGrpCat.{max u v} hle X).counit.app F)
    ((comparisonTopologyAdjunction AddCommGrpCat.{max u v} hle X).counit.app G)
    ((comparisonTopologyAdjunction AddCommGrpCat.{max u v} hle X).counit.naturality α) p

/-- The topology-comparison edge maps assembled as a natural transformation in the coefficient
sheaf.  Its components are the concrete maps `edgeMap`; only their naturality law is proof data. -/
@[stacks 0EZC "functorial topology-comparison edge map"]
noncomputable def edgeNatTrans
    (hle : τ' ≤ τ) (X : C)
    [HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
    [HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]
    [HasExt.{max u v} (Sheaf (τ.over X) AddCommGrpCat.{max u v})]
    [HasExt.{max u v} (Sheaf (τ'.over X) AddCommGrpCat.{max u v})]
    (p : ℕ) :
    comparisonTopologyPushforward AddCommGrpCat.{max u v} hle X ⋙
        Sheaf.cohomologyOverObjectFunctor (τ'.over X) (Over.mk (𝟙 X)) p ⟶
      Sheaf.cohomologyOverObjectFunctor (τ.over X) (Over.mk (𝟙 X)) p where
  app F := edgeMap hle X F p
  naturality _ _ α := edgeMap_naturality hle X α p

/-- Classes in the target of `edgeMap` that vanish on a covering of the terminal slice
object. -/
@[stacks 0EZC "universe-heterogeneous topology-comparison locally zero class"]
def locallyZero
    (τ' : GrothendieckTopology C) (X : C)
    [HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
    [HasExt.{z} (Sheaf (τ.over X) AddCommGrpCat.{max u v})]
    (F : Sheaf (τ.over X) AddCommGrpCat.{max u v}) (p : ℕ)
    (ξ : Sheaf.cohomologyOverObject F (Over.mk (𝟙 X)) p) : Prop :=
  Presheaf.IsLocallyZero (τ'.over X)
    (Sheaf.uliftCohomologyPresheaf (τ.over X) F p) ξ

/-- Lemma 21.30.5 (0EZC) (1): the universe-heterogeneous edge map is injective on `A_X`. -/
@[stacks 0EZC "(1)"]
theorem edgeMap_injective
    (hle : τ' ≤ τ)
    (P : MorphismProperty C)
    (A' : ∀ X : C,
      ObjectProperty (Sheaf (τ'.over X) AddCommGrpCat.{max u v}))
    [∀ X : C, HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
    [∀ X : C, HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]
    [∀ X : C, HasExt.{max u v} (Sheaf (τ.over X) AddCommGrpCat.{max u v})]
    [∀ X : C, HasExt.{max u v} (Sheaf (τ'.over X) AddCommGrpCat.{max u v})]
    (h : Situation τ τ' P A') (n : ℕ) (hVn : h.LocalVanishing n)
    (X : C) (F : Sheaf (τ.over X) AddCommGrpCat.{max u v})
    (hF : TopologyComparison.objectProperty hle A' X F) :
    Function.Injective (edgeMap hle X F (n + 1)) := sorry

/-- Lemma 21.30.5 (0EZC) (2): the range of the universe-heterogeneous edge map is exactly the
classes which are locally zero on the comparison topology. -/
@[stacks 0EZC "(2)"]
theorem mem_range_edgeMap_iff
    (hle : τ' ≤ τ)
    (P : MorphismProperty C)
    (A' : ∀ X : C,
      ObjectProperty (Sheaf (τ'.over X) AddCommGrpCat.{max u v}))
    [∀ X : C, HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
    [∀ X : C, HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]
    [∀ X : C, HasExt.{max u v} (Sheaf (τ.over X) AddCommGrpCat.{max u v})]
    [∀ X : C, HasExt.{max u v} (Sheaf (τ'.over X) AddCommGrpCat.{max u v})]
    (h : Situation τ τ' P A') (n : ℕ) (hVn : h.LocalVanishing n)
    (X : C) (F : Sheaf (τ.over X) AddCommGrpCat.{max u v})
    (hF : TopologyComparison.objectProperty hle A' X F)
    (ξ : Sheaf.cohomologyOverObject F (Over.mk (𝟙 X)) (n + 1)) :
    ξ ∈ Set.range (edgeMap hle X F (n + 1)) ↔
      locallyZero τ' X F (n + 1) ξ := sorry

end CategoryTheory.GrothendieckTopology.TopologyComparison.Cohomology
