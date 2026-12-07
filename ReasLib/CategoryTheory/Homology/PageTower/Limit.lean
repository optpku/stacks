module

public import ReasLib.CategoryTheory.Homology.PageTower.Quotient
public import ReasLib.CategoryTheory.Homology.PageTower.Hom
public import ReasLib.CategoryTheory.Subobject.Quotient

/-!
# Limit Stages and the Infinity Page of a Homology Page Tower

Limit stages record the supremum of boundaries and the infimum of cycles, when they exist.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory
namespace HomologyPageTower

variable {C : Type u} [Category.{v} C] [Abelian C]

/-! ## Infinity page -/

section Infinity

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
variable (P : HomologyPageTower C)

/-- The eventual cycle subobject `Z_infinity = inf_r Z_r`. -/
@[stacks 011O, stacks 0AMI "eventual cycle subobject"]
noncomputable def cycleInfinity : Subobject (P.page 1) :=
  ⨅ r : ℕ+, P.cycle r

/-- The eventual boundary subobject `B_infinity = sup_r B_r`. -/
@[stacks 011O, stacks 0AMI "eventual boundary subobject"]
noncomputable def boundaryInfinity : Subobject (P.page 1) :=
  ⨆ r : ℕ+, P.boundary r

namespace InfinityPage

/-- Eventual boundaries are contained in eventual cycles. -/
theorem boundary_le_cycle :
    P.boundaryInfinity ≤ P.cycleInfinity := by
  exact iSup_le (fun r => le_iInf (fun s => Boundary.le_cycle P r s))

end InfinityPage

/-- The infinity-page object `Z_infinity / B_infinity`. -/
@[stacks 011O, stacks 0AMI]
noncomputable def infinityPage : C :=
  Subobject.intersectionQuotient P.boundaryInfinity P.cycleInfinity

namespace InfinityPage

/-- The canonical projection from eventual cycles to the proof-free infinity-page
representative. -/
@[stacks 011O, stacks 0AMI]
noncomputable abbrev π :
    (P.cycleInfinity : C) ⟶ P.infinityPage :=
  Subobject.IntersectionQuotient.π P.boundaryInfinity P.cycleInfinity

/-- The proof-free infinity-page representative is isomorphic to the textbook quotient
`Z_infinity / B_infinity` once eventual-boundary containment is available. -/
@[stacks 011O, stacks 0AMI]
theorem isIsomorphic :
    IsIsomorphic P.infinityPage
      (cokernel
        (Subobject.ofLE P.boundaryInfinity P.cycleInfinity
          (boundary_le_cycle P))) := by
  refine ⟨cokernel.mapIso _ _
    (Subobject.isoOfEq _ _ (inf_eq_left.mpr (boundary_le_cycle P)))
    (Iso.refl _) ?_⟩
  apply (cancel_mono P.cycleInfinity.arrow).mp
  simp [Subobject.isoOfEq]

end InfinityPage

end Infinity

/-! ## Explicit limit stages -/

/-- Proof-free eventual boundary and cycle data for one homology page tower.  This data owner is
independent of the existence of arbitrary subobject suprema and infima. -/
@[stacks 011O, stacks 0AMI "explicit homology-page-tower limit-stage data"]
structure LimitStages.Data (P : HomologyPageTower C) where
  /-- The selected eventual boundary in the first page. -/
  boundary : Subobject (P.page 1)
  /-- The selected eventual cycle in the first page. -/
  cycle : Subobject (P.page 1)

/-- Explicit eventual boundary and cycle data together with their universal extremal
properties. -/
@[stacks 011O, stacks 0AMI "homology-page-tower limit stages"]
structure LimitStages (P : HomologyPageTower C) extends LimitStages.Data P where
  /-- The eventual boundary is the least upper bound of finite boundary stages. -/
  boundary_isLUB : IsLUB (Set.range P.boundary) boundary
  /-- The eventual cycle is the greatest lower bound of finite cycle stages. -/
  cycle_isGLB : IsGLB (Set.range P.cycle) cycle

namespace LimitStages.Data

variable {P : HomologyPageTower C}

/-- The proof-free infinity-page representative `Z∞ / (B∞ ⊓ Z∞)` selected by explicit data. -/
@[stacks 011O, stacks 0AMI "infinity page from explicit tower limit-stage data"]
noncomputable abbrev infinityPage (L : LimitStages.Data P) : C :=
  Subobject.intersectionQuotient L.boundary L.cycle

namespace InfinityPage

/-- The canonical projection from an explicitly selected eventual cycle to its proof-free
infinity-page representative. -/
@[stacks 011O, stacks 0AMI "explicit tower infinity-page projection"]
noncomputable abbrev π (L : LimitStages.Data P) :
    (L.cycle : C) ⟶ L.infinityPage :=
  Subobject.IntersectionQuotient.π L.boundary L.cycle

end InfinityPage

end LimitStages.Data

namespace LimitStages

variable {P : HomologyPageTower C}

/-- Every finite boundary stage is contained in the selected eventual boundary. -/
@[stacks 011O, stacks 0AMI "finite boundary stage into tower limit stage"]
theorem boundary_stage_le (L : LimitStages P) (r : ℕ+) :
    P.boundary r ≤ L.boundary := by
  exact L.boundary_isLUB.1 (Set.mem_range_self r)

/-- The selected eventual boundary is below every common upper bound of finite boundary
stages. -/
@[stacks 011O, stacks 0AMI "least tower boundary limit stage"]
theorem boundary_least (L : LimitStages P) (B : Subobject (P.page 1))
    (hB : ∀ r : ℕ+, P.boundary r ≤ B) :
    L.boundary ≤ B := by
  apply L.boundary_isLUB.2
  rintro _ ⟨r, rfl⟩
  exact hB r

/-- The selected eventual cycle is contained in every finite cycle stage. -/
@[stacks 011O, stacks 0AMI "tower limit cycle stage into a finite cycle stage"]
theorem cycle_le_stage (L : LimitStages P) (r : ℕ+) :
    L.cycle ≤ P.cycle r := by
  exact L.cycle_isGLB.1 (Set.mem_range_self r)

/-- Every common lower bound of finite cycle stages is below the selected eventual cycle. -/
@[stacks 011O, stacks 0AMI "greatest tower cycle limit stage"]
theorem cycle_greatest (L : LimitStages P) (Z : Subobject (P.page 1))
    (hZ : ∀ r : ℕ+, Z ≤ P.cycle r) :
    Z ≤ L.cycle := by
  apply L.cycle_isGLB.2
  rintro _ ⟨r, rfl⟩
  exact hZ r

/-- The selected eventual boundary is contained in the selected eventual cycle.  This is
derived from the extremal properties and the finite-stage boundary-to-cycle comparison. -/
@[stacks 011O, stacks 0AMI "tower limit boundary contained in cycle"]
theorem boundary_le_cycle (L : LimitStages P) : L.boundary ≤ L.cycle := by
  apply L.boundary_least
  intro r
  exact L.cycle_greatest _ (fun s => Boundary.le_cycle P r s)

/-- Eventual boundaries are independent of the selected complete limit-stage package. -/
@[stacks 011O, stacks 0AMI "uniqueness of tower eventual boundaries"]
theorem boundary_eq (L L' : LimitStages P) : L.boundary = L'.boundary := by
  exact L.boundary_isLUB.unique L'.boundary_isLUB

/-- Eventual cycles are independent of the selected complete limit-stage package. -/
@[stacks 011O, stacks 0AMI "uniqueness of tower eventual cycles"]
theorem cycle_eq (L L' : LimitStages P) : L.cycle = L'.cycle := by
  exact L.cycle_isGLB.unique L'.cycle_isGLB

/-- Complete limit-stage packages are unique; only proof-free data can carry a genuine choice. -/
@[stacks 011O, stacks 0AMI "uniqueness of tower limit stages"]
theorem eq (L L' : LimitStages P) : L = L' := by
  have hB := boundary_eq L L'
  have hZ := cycle_eq L L'
  rcases L with ⟨⟨B, Z⟩, hB₁, hZ₁⟩
  rcases L' with ⟨⟨B', Z'⟩, hB₂, hZ₂⟩
  change B = B' at hB
  change Z = Z' at hZ
  cases hB
  cases hZ
  rfl

/-- The proof-free infinity-page representative selected by complete tower limit stages. -/
@[stacks 011O, stacks 0AMI "infinity page from complete tower limit stages"]
noncomputable abbrev infinityPage (L : LimitStages P) : C :=
  L.toData.infinityPage

namespace InfinityPage

/-- The canonical projection from a complete tower limit stage to its infinity-page
representative. -/
@[stacks 011O, stacks 0AMI "tower limit-stage infinity-page projection"]
noncomputable abbrev π (L : LimitStages P) :
    (L.cycle : C) ⟶ L.infinityPage :=
  LimitStages.Data.InfinityPage.π L.toData

end InfinityPage

/-- The proof-free infinity-page representative is isomorphic to the textbook quotient
`Z∞ / B∞` once the derived boundary containment is used. -/
@[stacks 011O, stacks 0AMI "tower infinity-page quotient comparison"]
theorem infinityPage_isIsomorphic (L : LimitStages P) :
    IsIsomorphic L.infinityPage
      (cokernel (Subobject.ofLE L.boundary L.cycle L.boundary_le_cycle)) := by
  refine ⟨cokernel.mapIso _ _
    (Subobject.isoOfEq _ _ (inf_eq_left.mpr L.boundary_le_cycle))
    (Iso.refl _) ?_⟩
  apply (cancel_mono L.cycle.arrow).mp
  simp [Subobject.isoOfEq]

/-! ## Maps between specified limit quotients -/

set_option backward.isDefEq.respectTransparency false in
/-- A tower morphism preserves the specified limit cycle, by the greatest-lower-bound
property and its already supplied finite-stage restrictions. -/
theorem cycleMap_factors {Q : HomologyPageTower C} (f : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) :
    M.cycle.Factors (L.cycle.arrow ≫ f.app 1) := by
  let a := L.cycle.arrow ≫ f.app 1
  have ha : imageSubobject a ≤ M.cycle := by
    apply M.cycle_greatest
    intro r
    let i := Subobject.ofLE L.cycle (P.cycle r) (L.cycle_le_stage r)
    let b := (Q.cycle r).factorThru ((P.cycle r).arrow ≫ f.app 1) (f.cycle_factors r)
    exact imageSubobject_le a (i ≫ b) (by
      dsimp only [i, b, a]
      rw [Category.assoc, Subobject.factorThru_arrow,
        ← Category.assoc, Subobject.ofLE_arrow])
  have hfac : (factorThruImageSubobject a ≫ Subobject.ofLE _ _ ha) ≫ M.cycle.arrow = a := by
    rw [Category.assoc, Subobject.ofLE_arrow, imageSubobject_arrow_comp]
  exact (Subobject.factors_iff _ _).mpr
    ⟨factorThruImageSubobject a ≫ Subobject.ofLE _ _ ha, hfac⟩

/-- A tower morphism preserves the specified limit boundary, by leastness of the source
limit boundary and the target finite-stage inclusions. -/
theorem boundaryMap_factors {Q : HomologyPageTower C} (f : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) :
    M.boundary.Factors (L.boundary.arrow ≫ f.app 1) := by
  apply (pullback_factors_iff (f.app 1) _ _).mp
  apply Subobject.factors_of_le _ _ (Subobject.factors_self _)
  apply L.boundary_least
  intro r
  apply Subobject.le_of_factors
  apply pullback_factors
  exact Subobject.factors_of_le _ (M.boundary_stage_le r) (f.boundary_factors r)

/-- Restrict the first-page map to the actual specified eventual cycle objects. -/
def cycleMap {Q : HomologyPageTower C} (f : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) : (L.cycle : C) ⟶ (M.cycle : C) :=
  M.cycle.factorThru _ (cycleMap_factors f L M)

@[reassoc (attr := simp)]
theorem cycleMap_arrow {Q : HomologyPageTower C} (f : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) :
    cycleMap f L M ≫ M.cycle.arrow = L.cycle.arrow ≫ f.app 1 :=
  Subobject.factorThru_arrow _ _ _

/-- The intersection relations are preserved by the same first-page map. -/
theorem relationMap_factors {Q : HomologyPageTower C} (f : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) :
    (M.boundary ⊓ M.cycle).Factors ((L.boundary ⊓ L.cycle).arrow ≫ f.app 1) := by
  apply (Subobject.inf_factors _).mpr
  constructor
  · simpa only [Subobject.ofLE_arrow_assoc] using
      Subobject.factors_of_factors_right
        (Subobject.ofLE (L.boundary ⊓ L.cycle) L.boundary _root_.inf_le_left)
        (boundaryMap_factors f L M)
  · simpa only [Subobject.ofLE_arrow_assoc] using
      Subobject.factors_of_factors_right
        (Subobject.ofLE (L.boundary ⊓ L.cycle) L.cycle _root_.inf_le_right)
        (cycleMap_factors f L M)

/-- The map on relations is the unique restriction of the given first-page map. -/
def relationMap {Q : HomologyPageTower C} (f : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) :
    ((L.boundary ⊓ L.cycle : Subobject _) : C) ⟶ ((M.boundary ⊓ M.cycle : Subobject _) : C) :=
  (M.boundary ⊓ M.cycle).factorThru _ (relationMap_factors f L M)

theorem map_comm {Q : HomologyPageTower C} (f : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) :
    Subobject.ofLE _ L.cycle _root_.inf_le_right ≫ cycleMap f L M =
      relationMap f L M ≫ Subobject.ofLE _ M.cycle _root_.inf_le_right := by
  apply (cancel_mono M.cycle.arrow).1
  simp [relationMap, Category.assoc]

/-- The induced map of the proof-free limit quotients, constructed by the cokernel square.
Its restrictions come from proved preservation theorems; no existence assertion supplies data. -/
def map {Q : HomologyPageTower C} (f : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) : L.infinityPage ⟶ M.infinityPage :=
  cokernel.map _ _ (relationMap f L M) (cycleMap f L M) (map_comm f L M)

/-- The limit-quotient map takes a specified cycle class to its image under the restricted
first-page map. -/
@[reassoc]
theorem π_map {Q : HomologyPageTower C} (f : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) :
    InfinityPage.π L ≫ map f L M = cycleMap f L M ≫ InfinityPage.π M := by
  exact cokernel.π_desc _ _ _

@[simp]
theorem cycleMap_id (L : LimitStages P) : cycleMap (𝟙 P) L L = 𝟙 _ := by
  apply (cancel_mono L.cycle.arrow).1
  simp only [cycleMap_arrow, HomologyPageTower.id_app, Category.comp_id, Category.id_comp]

@[simp]
theorem cycleMap_comp {Q T : HomologyPageTower C} (f : P ⟶ Q) (g : Q ⟶ T)
    (L : LimitStages P) (M : LimitStages Q) (N : LimitStages T) :
    cycleMap (f ≫ g) L N = cycleMap f L M ≫ cycleMap g M N := by
  apply (cancel_mono N.cycle.arrow).1
  simp only [Category.assoc, cycleMap_arrow, cycleMap_arrow_assoc, HomologyPageTower.comp_app]

@[simp]
theorem map_id (L : LimitStages P) : map (𝟙 P) L L = 𝟙 _ := by
  letI : Epi (InfinityPage.π L) := coequalizer.π_epi
  apply (cancel_epi (InfinityPage.π L)).1
  rw [π_map, cycleMap_id, Category.id_comp, Category.comp_id]

theorem map_comp {Q T : HomologyPageTower C} (f : P ⟶ Q) (g : Q ⟶ T)
    (L : LimitStages P) (M : LimitStages Q) (N : LimitStages T) :
    map (f ≫ g) L N = map f L M ≫ map g M N := by
  letI : Epi (InfinityPage.π L) := coequalizer.π_epi
  apply (cancel_epi (InfinityPage.π L)).1
  simp only [π_map, π_map_assoc, cycleMap_comp f g L M N, Category.assoc]

/-- A specified tower isomorphism induces an isomorphism of the specified limit quotients.
Both maps use the cokernel construction, so the inverse is supplied explicitly. -/
def mapIso {Q : HomologyPageTower C} (e : P ≅ Q)
    (L : LimitStages P) (M : LimitStages Q) : L.infinityPage ≅ M.infinityPage where
  hom := map e.hom L M
  inv := map e.inv M L
  hom_inv_id := by rw [← map_comp e.hom e.inv L M L, e.hom_inv_id, map_id]
  inv_hom_id := by rw [← map_comp e.inv e.hom M L M, e.inv_hom_id, map_id]

/-! ## Representatives along a specified epimorphism to the first page -/

/-- The limit quotient expressed in a specified source of first-page representatives. -/
abbrev coverQuotient (L : LimitStages P) {X : C} (q : X ⟶ P.page 1) : C :=
  Subobject.intersectionQuotient ((Subobject.pullback q).obj L.boundary)
    ((Subobject.pullback q).obj L.cycle)

/-- The specified representative cover gives an explicit isomorphism with the limit page.
This construction uses the image restrictions and the two cokernel descents of `isoOfEpiPullback`. -/
def coverIso (L : LimitStages P) {X : C} (q : X ⟶ P.page 1) [Epi q] :
    coverQuotient L q ≅ L.infinityPage :=
  Subobject.Quotient.isoOfEpiPullback q L.boundary L.cycle

/-- The numerator restriction of a representative cover. -/
abbrev coverCycleMap (L : LimitStages P) {X : C} (q : X ⟶ P.page 1) [Epi q] :
    ((Subobject.pullback q).obj L.cycle : C) ⟶ (L.cycle : C) :=
  Subobject.Quotient.pullbackNumeratorMap q L.cycle

@[reassoc (attr := simp)]
theorem coverCycleMap_arrow (L : LimitStages P) {X : C} (q : X ⟶ P.page 1) [Epi q] :
    coverCycleMap L q ≫ L.cycle.arrow = ((Subobject.pullback q).obj L.cycle).arrow ≫ q :=
  Subobject.Quotient.pullbackNumeratorMap_arrow q L.cycle

/-- The comparison to the actual infinity page sends each representative to its fixed
first-page class, followed by the limit quotient projection. -/
@[reassoc]
theorem coverIso_π (L : LimitStages P) {X : C} (q : X ⟶ P.page 1) [Epi q] :
    Subobject.IntersectionQuotient.π ((Subobject.pullback q).obj L.boundary)
        ((Subobject.pullback q).obj L.cycle) ≫ (coverIso L q).hom =
      coverCycleMap L q ≫ InfinityPage.π L :=
  Subobject.Quotient.isoOfEpiPullback_π q L.boundary L.cycle

/-- The limit cycle's inverse image is the greatest lower bound of its finite inverse images. -/
theorem coverCycle_isGLB (L : LimitStages P) {X : C} (q : X ⟶ P.page 1) [Epi q] :
    IsGLB (Set.range fun r : ℕ+ ↦ (Subobject.pullback q).obj (P.cycle r))
      ((Subobject.pullback q).obj L.cycle) :=
  Subobject.isGLB_pullback_of_epi q P.cycle L.cycle L.cycle_isGLB

/-- The limit boundary's inverse image is the least upper bound of its finite inverse images. -/
theorem coverBoundary_isLUB (L : LimitStages P) {X : C} (q : X ⟶ P.page 1) [Epi q] :
    IsLUB (Set.range fun r : ℕ+ ↦ (Subobject.pullback q).obj (P.boundary r))
      ((Subobject.pullback q).obj L.boundary) :=
  Subobject.isLUB_pullback_of_epi q P.boundary L.boundary L.boundary_isLUB

/-- A commuting square over a tower morphism preserves the pulled-back limit cycle. -/
theorem coverCycleRestriction_factors {Q : HomologyPageTower C} (g : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) {X Y : C}
    (q : X ⟶ P.page 1) (q' : Y ⟶ Q.page 1) (f : X ⟶ Y)
    (h : f ≫ q' = q ≫ g.app 1) :
    ((Subobject.pullback q').obj M.cycle).Factors
      (((Subobject.pullback q).obj L.cycle).arrow ≫ f) := by
  apply pullback_factors
  rw [Category.assoc, h, ← Category.assoc, ← (Subobject.isPullback q L.cycle).w,
    Category.assoc]
  exact Subobject.factors_of_factors_right _ (cycleMap_factors g L M)

/-- The corresponding square also preserves the pulled-back limit boundary. -/
theorem coverBoundaryRestriction_factors {Q : HomologyPageTower C} (g : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) {X Y : C}
    (q : X ⟶ P.page 1) (q' : Y ⟶ Q.page 1) (f : X ⟶ Y)
    (h : f ≫ q' = q ≫ g.app 1) :
    ((Subobject.pullback q').obj M.boundary).Factors
      (((Subobject.pullback q).obj L.boundary).arrow ≫ f) := by
  apply pullback_factors
  rw [Category.assoc, h, ← Category.assoc, ← (Subobject.isPullback q L.boundary).w,
    Category.assoc]
  exact Subobject.factors_of_factors_right _ (boundaryMap_factors g L M)

/-- Restrict the given map of representative objects to their pulled-back cycles. -/
def coverCycleRestriction {Q : HomologyPageTower C} (g : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) {X Y : C}
    (q : X ⟶ P.page 1) (q' : Y ⟶ Q.page 1) (f : X ⟶ Y)
    (h : f ≫ q' = q ≫ g.app 1) :
    ((Subobject.pullback q).obj L.cycle : C) ⟶ ((Subobject.pullback q').obj M.cycle : C) :=
  ((Subobject.pullback q').obj M.cycle).factorThru _
    (coverCycleRestriction_factors g L M q q' f h)

@[reassoc (attr := simp)]
theorem coverCycleRestriction_arrow {Q : HomologyPageTower C} (g : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) {X Y : C}
    (q : X ⟶ P.page 1) (q' : Y ⟶ Q.page 1) (f : X ⟶ Y)
    (h : f ≫ q' = q ≫ g.app 1) :
    coverCycleRestriction g L M q q' f h ≫ ((Subobject.pullback q').obj M.cycle).arrow =
      ((Subobject.pullback q).obj L.cycle).arrow ≫ f :=
  Subobject.factorThru_arrow _ _ _

/-- The given representative map preserves the intersection of boundary and cycle relations. -/
theorem coverRelationRestriction_factors {Q : HomologyPageTower C} (g : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) {X Y : C}
    (q : X ⟶ P.page 1) (q' : Y ⟶ Q.page 1) (f : X ⟶ Y)
    (h : f ≫ q' = q ≫ g.app 1) :
    ((Subobject.pullback q').obj M.boundary ⊓ (Subobject.pullback q').obj M.cycle).Factors
      (((Subobject.pullback q).obj L.boundary ⊓ (Subobject.pullback q).obj L.cycle).arrow ≫ f) := by
  apply (Subobject.inf_factors _).mpr
  constructor
  · simpa only [Subobject.ofLE_arrow_assoc] using Subobject.factors_of_factors_right
      (Subobject.ofLE _ ((Subobject.pullback q).obj L.boundary) _root_.inf_le_left)
      (coverBoundaryRestriction_factors g L M q q' f h)
  · simpa only [Subobject.ofLE_arrow_assoc] using Subobject.factors_of_factors_right
      (Subobject.ofLE _ ((Subobject.pullback q).obj L.cycle) _root_.inf_le_right)
      (coverCycleRestriction_factors g L M q q' f h)

/-- The actual restriction to the intersection relations. -/
def coverRelationRestriction {Q : HomologyPageTower C} (g : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) {X Y : C}
    (q : X ⟶ P.page 1) (q' : Y ⟶ Q.page 1) (f : X ⟶ Y)
    (h : f ≫ q' = q ≫ g.app 1) :
    (((Subobject.pullback q).obj L.boundary ⊓ (Subobject.pullback q).obj L.cycle : Subobject X) : C) ⟶
      (((Subobject.pullback q').obj M.boundary ⊓ (Subobject.pullback q').obj M.cycle : Subobject Y) : C) :=
  ((Subobject.pullback q').obj M.boundary ⊓ (Subobject.pullback q').obj M.cycle).factorThru _
    (coverRelationRestriction_factors g L M q q' f h)

theorem coverMap_comm {Q : HomologyPageTower C} (g : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) {X Y : C}
    (q : X ⟶ P.page 1) (q' : Y ⟶ Q.page 1) (f : X ⟶ Y)
    (h : f ≫ q' = q ≫ g.app 1) :
    Subobject.ofLE _ ((Subobject.pullback q).obj L.cycle) _root_.inf_le_right ≫
        coverCycleRestriction g L M q q' f h =
      coverRelationRestriction g L M q q' f h ≫
        Subobject.ofLE _ ((Subobject.pullback q').obj M.cycle) _root_.inf_le_right := by
  apply (cancel_mono ((Subobject.pullback q').obj M.cycle).arrow).1
  simp [coverRelationRestriction, Category.assoc]

/-- The fixed map between representative limit quotients is the cokernel map of the restrictions. -/
def coverMap {Q : HomologyPageTower C} (g : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) {X Y : C}
    (q : X ⟶ P.page 1) (q' : Y ⟶ Q.page 1) (f : X ⟶ Y)
    (h : f ≫ q' = q ≫ g.app 1) : coverQuotient L q ⟶ coverQuotient M q' :=
  cokernel.map _ _ (coverRelationRestriction g L M q q' f h)
    (coverCycleRestriction g L M q q' f h) (coverMap_comm g L M q q' f h)

@[reassoc]
theorem π_coverMap {Q : HomologyPageTower C} (g : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) {X Y : C}
    (q : X ⟶ P.page 1) (q' : Y ⟶ Q.page 1) (f : X ⟶ Y)
    (h : f ≫ q' = q ≫ g.app 1) :
    Subobject.IntersectionQuotient.π ((Subobject.pullback q).obj L.boundary)
        ((Subobject.pullback q).obj L.cycle) ≫ coverMap g L M q q' f h =
      coverCycleRestriction g L M q q' f h ≫
        Subobject.IntersectionQuotient.π ((Subobject.pullback q').obj M.boundary)
          ((Subobject.pullback q').obj M.cycle) := by
  exact cokernel.π_desc _ _ _

/-- Naturality of the same explicit cover comparison for every commuting representative square. -/
theorem coverIso_naturality {Q : HomologyPageTower C} (g : P ⟶ Q)
    (L : LimitStages P) (M : LimitStages Q) {X Y : C}
    (q : X ⟶ P.page 1) [Epi q] (q' : Y ⟶ Q.page 1) [Epi q'] (f : X ⟶ Y)
    (h : f ≫ q' = q ≫ g.app 1) :
    coverMap g L M q q' f h ≫ (coverIso M q').hom =
      (coverIso L q).hom ≫ map g L M := by
  let π := Subobject.IntersectionQuotient.π ((Subobject.pullback q).obj L.boundary)
    ((Subobject.pullback q).obj L.cycle)
  letI : Epi π := coequalizer.π_epi
  apply (cancel_epi π).1
  simp only [← Category.assoc]
  rw [π_coverMap, coverIso_π]
  simp only [Category.assoc, coverIso_π, π_map]
  suffices coverCycleRestriction g L M q q' f h ≫ coverCycleMap M q' =
      coverCycleMap L q ≫ cycleMap g L M by rw [← Category.assoc, this, Category.assoc]
  apply (cancel_mono M.cycle.arrow).1
  simp only [Category.assoc, coverCycleMap_arrow, coverCycleRestriction_arrow_assoc,
    cycleMap_arrow, coverCycleMap_arrow_assoc]
  rw [h]

section Canonical

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

/-- The canonical eventual boundary is the least upper bound of finite boundary stages. -/
@[stacks 011O, stacks 0AMI "canonical tower boundary least upper bound"]
theorem boundaryInfinity_isLUB (P : HomologyPageTower C) :
    IsLUB (Set.range P.boundary) P.boundaryInfinity := by
  exact isLUB_iSup

/-- The canonical eventual cycle is the greatest lower bound of finite cycle stages. -/
@[stacks 011O, stacks 0AMI "canonical tower cycle greatest lower bound"]
theorem cycleInfinity_isGLB (P : HomologyPageTower C) :
    IsGLB (Set.range P.cycle) P.cycleInfinity := by
  exact isGLB_iInf

/-- The canonical complete subobject lattice provides the tower limit stages. -/
@[stacks 011O, stacks 0AMI "canonical homology-page-tower limit stages"]
noncomputable def canonical (P : HomologyPageTower C) : LimitStages P where
  toData :=
    { boundary := P.boundaryInfinity
      cycle := P.cycleInfinity }
  boundary_isLUB := boundaryInfinity_isLUB P
  cycle_isGLB := cycleInfinity_isGLB P

/-- The boundary component of canonical tower limit stages is the existing supremum-defined
eventual boundary. -/
@[simp, stacks 011O, stacks 0AMI "canonical tower limit boundary"]
theorem canonical_boundary (P : HomologyPageTower C) :
    (canonical P).boundary = P.boundaryInfinity := by
  rfl

/-- The cycle component of canonical tower limit stages is the existing infimum-defined
eventual cycle. -/
@[simp, stacks 011O, stacks 0AMI "canonical tower limit cycle"]
theorem canonical_cycle (P : HomologyPageTower C) :
    (canonical P).cycle = P.cycleInfinity := by
  rfl

end Canonical

end LimitStages

end HomologyPageTower

end CategoryTheory
