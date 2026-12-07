module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteLocallyFree
import Mathlib.Tactic.CrossRefAttribute

/-!
# Restriction and Cover API for Fixed-Rank Module Sheaves

The fixed-rank predicate is owned for module sheaves over an arbitrary sheaf of rings. This file
contains its restriction API and its cover-based characterization on commutative ringed sites.
-/

@[expose] public section

open CategoryTheory Limits

universe u v w

namespace SheafOfModules.IsFiniteLocallyFreeOfRank

section Over

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Finite local freeness of a fixed rank is preserved by restriction to a slice site. -/
@[stacks 0409 "restriction stability"]
instance over (r : ℕ) (M : SheafOfModules.{w} R) (U : C)
    [IsFiniteLocallyFreeOfRank r M]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
    [∀ V : Over U,
      ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}] :
    IsFiniteLocallyFreeOfRank r (M.over U) := sorry

section RingedSite

variable {O : Sheaf J CommRingCat.{w}}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- Fixed rank after restriction, specialized to the canonical module category on the localized
commutative ringed site. This bridge fixes the coefficient owner expected by ringed-site APIs. -/
@[stacks 0409 "commutative ringed-site restriction stability"]
instance overRingedSite
    (r : ℕ) (M : SheafOfModules.RingedSite.ringedSiteModuleCategory J O) (U : C)
    [IsFiniteLocallyFreeOfRank r M]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
    [∀ V : Over U,
      ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}] :
    IsFiniteLocallyFreeOfRank r
      (M.over U : SheafOfModules.RingedSite.ringedSiteModuleCategory (J.over U) (O.over U)) :=
  IsFiniteLocallyFreeOfRank.over r M U

end RingedSite

end Over

section Cover

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {𝒪 : Sheaf J CommRingCat.{w}}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ U : C, ∀ V : Over U,
  HasWeakSheafify ((J.over U).over V) AddCommGrpCat.{w}]
variable [∀ U : C, ∀ V : Over U,
  ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ U : C, ∀ V : Over U,
  ((J.over U).over V).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- On a commutative ringed site, fixed-rank local-generator data is equivalent to the textbook
description by rank-`r` free trivializations after a cover of every slice object. -/
@[stacks 0409 "cover characterization", stacks 01C6 "(3), cover characterization"]
theorem iff_existsCover (r : ℕ)
    (M : SheafOfModules.RingedSite.ringedSiteModuleCategory.{u, v, w, w} J 𝒪) :
    IsFiniteLocallyFreeOfRank r M ↔
      ∀ U : C,
        ∃ (I : Type (max u v)) (X : I → Over U), (J.over U).CoversTop X ∧
          ∀ i : I,
            Nonempty
              (((M.over U).over (X i)) ≅
                (SheafOfModules.free (ULift.{w} (Fin r)) :
                  SheafOfModules.RingedSite.ringedSiteModuleCategory.{max u v, v, w, w}
                    ((J.over U).over (X i)) ((𝒪.over U).over (X i)))) := sorry

end Cover

end SheafOfModules.IsFiniteLocallyFreeOfRank

namespace SheafOfModules.GeneratingSections

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPullbacks C]
variable {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ U : C, HasSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

local instance overFunctor_isLeftAdjoint (U : C) : (overFunctor R U).IsLeftAdjoint :=
  inferInstanceAs ((pushforward (𝟙 (R.over U))).IsLeftAdjoint)

/-- Restrict the supplied generating sections, keeping their actual index type.
In particular a supplied `Fin g` family remains a `Fin g` family. -/
noncomputable def restrictToSlice {M : SheafOfModules.{w} R}
    (G : M.GeneratingSections) (U : C) : (M.over U).GeneratingSections :=
  G.map (overFunctor R U) (Iso.refl _)

@[simp] theorem restrictToSlice_index {M : SheafOfModules.{w} R}
    (G : M.GeneratingSections) (U : C) : (G.restrictToSlice U).I = G.I := rfl

/-- The restricted presentation is the image of the supplied presentation under restriction,
with the canonical comparison for the free module. -/
theorem restrictToSlice_π {M : SheafOfModules.{w} R}
    (G : M.GeneratingSections) (U : C) :
    (G.restrictToSlice U).π =
      (mapFreeIso (overFunctor R U) G.I (Iso.refl _)).hom ≫
        (overFunctor R U).map G.π :=
  G.map_π_eq _ _

instance restrictToSlice_isIso {M : SheafOfModules.{w} R}
    (G : M.GeneratingSections) (U : C) [IsIso G.π] :
    IsIso (G.restrictToSlice U).π := by
  dsimp only [restrictToSlice]
  infer_instance

/-- Restrict the given generators on a chart along a specified refinement arrow.
The final coordinate change is the fixed slice-composition comparison. -/
noncomputable def refineAlong {M : SheafOfModules.{w} R} {U V : C}
    (G : (M.over U).GeneratingSections) (f : V ⟶ U) :
    (M.over V).GeneratingSections :=
  (G.map (overMap R f) (overMapUnitIso f).symm).ofEpi
    ((overFunctorMap R f).app M).hom

@[simp] theorem refineAlong_index {M : SheafOfModules.{w} R} {U V : C}
    (G : (M.over U).GeneratingSections) (f : V ⟶ U) :
    (G.refineAlong f).I = G.I := rfl

/-- Refinement retains the actual free presentation, rather than choosing a new basis. -/
theorem refineAlong_π {M : SheafOfModules.{w} R} {U V : C}
    (G : (M.over U).GeneratingSections) (f : V ⟶ U) :
    (G.refineAlong f).π =
      ((mapFreeIso (overMap R f) G.I (overMapUnitIso f).symm).hom ≫
        (overMap R f).map G.π) ≫ ((overFunctorMap R f).app M).hom := by
  simp only [refineAlong, ofEpi_π, map_π_eq]
  rfl

instance refineAlong_isIso {M : SheafOfModules.{w} R} {U V : C}
    (G : (M.over U).GeneratingSections) (f : V ⟶ U) [IsIso G.π] :
    IsIso (G.refineAlong f).π := by
  rw [refineAlong_π]
  exact ((mapFreeIso (overMap R f) G.I (overMapUnitIso f).symm ≪≫
    (overMap R f).mapIso (asIso G.π)) ≪≫ (overFunctorMap R f).app M).isIso_hom

end SheafOfModules.GeneratingSections

namespace SheafOfModules.LocalGeneratorsData

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPullbacks C]
variable {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ U : C, HasSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Refine a supplied local generating datum along a supplied covering family.
The covering proof and the refinement arrows are inputs; the generators are transported
from the original datum, with exactly the original basis indices. -/
noncomputable def refineCover {M : SheafOfModules.{w} R}
    (q : M.LocalGeneratorsData.{u}) (K : q.I → Type u)
    (Y : (i : q.I) → K i → C) (f : ∀ i j, Y i j ⟶ q.X i)
    (hcover : J.CoversTop (fun ij : Sigma K ↦ Y ij.1 ij.2)) :
    M.LocalGeneratorsData.{u} where
  I := Sigma K
  X ij := Y ij.1 ij.2
  coversTop := hcover
  generators ij := (q.generators ij.1).refineAlong (f ij.1 ij.2)

@[simp] theorem refineCover_index {M : SheafOfModules.{w} R}
    (q : M.LocalGeneratorsData.{u}) (K : q.I → Type u)
    (Y : (i : q.I) → K i → C) (f : ∀ i j, Y i j ⟶ q.X i)
    (hcover : J.CoversTop (fun ij : Sigma K ↦ Y ij.1 ij.2)) (ij : Sigma K) :
    ((q.refineCover K Y f hcover).generators ij).I = (q.generators ij.1).I := rfl

@[simp] theorem refineCover_X {M : SheafOfModules.{w} R}
    (q : M.LocalGeneratorsData.{u}) (K : q.I → Type u)
    (Y : (i : q.I) → K i → C) (f : ∀ i j, Y i j ⟶ q.X i)
    (hcover : J.CoversTop (fun ij : Sigma K ↦ Y ij.1 ij.2)) (ij : Sigma K) :
    (q.refineCover K Y f hcover).X ij = Y ij.1 ij.2 := rfl

/-- The covering family stored by `refineCover` is exactly the supplied family.
This projection is useful when a refinement is assembled in several stages. -/
theorem refineCover_coversTop {M : SheafOfModules.{w} R}
    (q : M.LocalGeneratorsData.{u}) (K : q.I → Type u)
    (Y : (i : q.I) → K i → C) (f : ∀ i j, Y i j ⟶ q.X i)
    (hcover : J.CoversTop (fun ij : Sigma K ↦ Y ij.1 ij.2)) :
    (q.refineCover K Y f hcover).coversTop = hcover := rfl

/-- The refined generator map is the canonical map obtained by transporting the
original generator map along the refinement arrow. -/
theorem refineCover_generators_π {M : SheafOfModules.{w} R}
    (q : M.LocalGeneratorsData.{u}) (K : q.I → Type u)
    (Y : (i : q.I) → K i → C) (f : ∀ i j, Y i j ⟶ q.X i)
    (hcover : J.CoversTop (fun ij : Sigma K ↦ Y ij.1 ij.2)) (ij : Sigma K) :
    ((q.refineCover K Y f hcover).generators ij).π =
      ((q.generators ij.1).refineAlong (f ij.1 ij.2)).π := by
  rfl

/-- Refinement along a covering family preserves invertibility of every local
generator map. -/
theorem refineCover_generators_isIso {M : SheafOfModules.{w} R}
    (q : M.LocalGeneratorsData.{u}) (K : q.I → Type u)
    (Y : (i : q.I) → K i → C) (f : ∀ i j, Y i j ⟶ q.X i)
    (hcover : J.CoversTop (fun ij : Sigma K ↦ Y ij.1 ij.2)) (r : ℕ)
    [q.IsFreeOfRank r] (ij : Sigma K) :
    IsIso ((q.refineCover K Y f hcover).generators ij).π := by
  change IsIso ((q.generators ij.1).refineAlong (f ij.1 ij.2)).π
  infer_instance

/-- Cover refinement preserves the actual rank data without selecting new bases. -/
instance refineCover_isFreeOfRank {M : SheafOfModules.{w} R}
    (q : M.LocalGeneratorsData.{u}) (K : q.I → Type u)
    (Y : (i : q.I) → K i → C) (f : ∀ i j, Y i j ⟶ q.X i)
    (hcover : J.CoversTop (fun ij : Sigma K ↦ Y ij.1 ij.2)) (r : ℕ)
    [q.IsFreeOfRank r] : (q.refineCover K Y f hcover).IsFreeOfRank r where
  isIso ij := by
    change IsIso ((q.generators ij.1).refineAlong (f ij.1 ij.2)).π
    infer_instance
  equivFin ij := IsFreeOfRank.equivFin (q := q) ij.1

end SheafOfModules.LocalGeneratorsData
