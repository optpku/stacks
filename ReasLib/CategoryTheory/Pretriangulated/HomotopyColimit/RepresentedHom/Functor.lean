module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.RepresentedHom.ShortComplex
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.RepresentedHom.Tower.Additive
public import ReasLib.CategoryTheory.Preadditive.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of the represented Hom Milnor short complex

@stack 0CQX

The represented Hom short complex is functorial in its target. This leaf imports the additive
tower API and owns the naturality squares, induced short-complex morphism, and resulting additive
functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

noncomputable section

universe u v

namespace CategoryTheory.HomotopyColimit.RepresentedHom

open SequentialInverseSystem.Milnor.ProductCone

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

/-- The shifted-product map is natural in the represented target. -/
@[reassoc]
theorem shiftedProductToHom_naturality {K : ℕ ⥤ D} {X L M : D}
    (P : Presentation K X) (f : L ⟶ M) :
    SequentialInverseSystem.productMap (shiftedTowerMap K f) ≫ shiftedProductToHom P M =
      shiftedProductToHom P L ≫ (preadditiveYoneda.map f).app (op X) := by
  ext x
  have hdesc :
      shiftedProductDesc P M (SequentialInverseSystem.productMap (shiftedTowerMap K f) x) =
        shiftedProductDesc P L x ≫ (shiftFunctor D (-1 : ℤ)).map f := by
    apply P.coproduct.isColimit.hom_ext
    intro n
    obtain ⟨n⟩ := n
    change P.coproductInclusion n ≫ _ = P.coproductInclusion n ≫ _
    rw [coproductInclusion_comp_shiftedProductDesc, ← Category.assoc,
      coproductInclusion_comp_shiftedProductDesc]
    exact ConcreteCategory.congr_hom
      (SequentialInverseSystem.productMap_comp_π (shiftedTowerMap K f) n) x
  change shiftedProductMap P M
      (SequentialInverseSystem.productMap (shiftedTowerMap K f) x) =
    shiftedProductMap P L x ≫ f
  dsimp only [shiftedProductMap]
  rw [hdesc]
  calc
    _ = P.connecting ≫
        (ShiftedHom.sourceShiftEquiv P.coproduct.cocone.pt L (-1 : ℤ)
          (shiftedProductDesc P L x) ≫ f) :=
      congrArg (P.connecting ≫ ·)
        ((shiftEquiv D (-1 : ℤ)).symm.toAdjunction.homEquiv_naturality_right_symm
          (shiftedProductDesc P L x) f)
    _ = _ := (Category.assoc _ _ _).symm

/-- The first-derived-limit inclusion is natural in the represented target. -/
@[reassoc]
theorem r1Inclusion_naturality {K : ℕ ⥤ D} {X L M : D}
    (P : Presentation K X) (f : L ⟶ M) :
    canonicalR1.map (shiftedTowerMap K f) ≫ r1Inclusion P M =
      r1Inclusion P L ≫ (preadditiveYoneda.map f).app (op X) := by
  apply cokernel.map_desc
  exact (shiftedProductToHom_naturality P f).symm

/-- The map from represented Hom to the inverse limit is natural in the represented target. -/
@[reassoc]
theorem homToLimit_naturality {K : ℕ ⥤ D} {X L M : D}
    (P : Presentation K X) (f : L ⟶ M) :
    (preadditiveYoneda.map f).app (op X) ≫ homToLimit P M =
      homToLimit P L ≫ Limits.lim.map (towerMap K f) := by
  apply limit.hom_ext
  intro n
  obtain ⟨n⟩ := n
  change ((preadditiveYoneda.map f).app (op X) ≫ homToLimit P M) ≫
      limit.π (tower K M) (op n) =
    (homToLimit P L ≫ limMap (towerMap K f)) ≫ limit.π (tower K M) (op n)
  rw [Category.assoc, homToLimit_comp_π, Category.assoc, limMap_π,
    homToLimit_comp_π_assoc]
  ext g
  change P.ι n ≫ (g ≫ f) = (P.ι n ≫ g) ≫ f
  exact (Category.assoc _ _ _).symm

/-- Postcomposition with a target morphism gives a morphism between represented Hom short
complexes. -/
@[stacks 0CQX]
def shortComplexMap {K : ℕ ⥤ D} {X L M : D} (P : Presentation K X) (f : L ⟶ M) :
    shortComplex P L ⟶ shortComplex P M where
  τ₁ := canonicalR1.map (shiftedTowerMap K f)
  τ₂ := (preadditiveYoneda.map f).app (op X)
  τ₃ := Limits.lim.map (towerMap K f)
  comm₁₂ := r1Inclusion_naturality P f
  comm₂₃ := homToLimit_naturality P f

/-- The left component of `shortComplexMap` is the canonical map on first derived limits. -/
@[simp]
theorem shortComplexMap_τ₁ {K : ℕ ⥤ D} {X L M : D} (P : Presentation K X)
    (f : L ⟶ M) :
    (shortComplexMap P f).τ₁ = canonicalR1.map (shiftedTowerMap K f) := rfl

/-- The middle component of `shortComplexMap` is postcomposition on represented Hom. -/
@[simp]
theorem shortComplexMap_τ₂ {K : ℕ ⥤ D} {X L M : D} (P : Presentation K X)
    (f : L ⟶ M) :
    (shortComplexMap P f).τ₂ = (preadditiveYoneda.map f).app (op X) := rfl

/-- The right component of `shortComplexMap` is the induced map on inverse limits. -/
@[simp]
theorem shortComplexMap_τ₃ {K : ℕ ⥤ D} {X L M : D} (P : Presentation K X)
    (f : L ⟶ M) :
    (shortComplexMap P f).τ₃ = Limits.lim.map (towerMap K f) := rfl

/-- The represented Hom short-complex map associated to an identity is the identity. -/
@[simp]
theorem shortComplexMap_id {K : ℕ ⥤ D} {X : D} (P : Presentation K X) (L : D) :
    shortComplexMap P (𝟙 L) = 𝟙 (shortComplex P L) := by
  apply ShortComplex.hom_ext
  · change canonicalR1.map (shiftedTowerMap K (𝟙 L)) = 𝟙 _
    rw [shiftedTowerMap_id, canonicalR1.map_id]
  · change (preadditiveYoneda.map (𝟙 L)).app (op X) = 𝟙 _
    simp
  · change Limits.lim.map (towerMap K (𝟙 L)) = 𝟙 _
    rw [towerMap_id, Functor.map_id]

/-- Represented Hom short-complex maps preserve composition. -/
@[simp]
theorem shortComplexMap_comp {K : ℕ ⥤ D} {X L M N : D} (P : Presentation K X)
    (f : L ⟶ M) (g : M ⟶ N) :
    shortComplexMap P (f ≫ g) = shortComplexMap P f ≫ shortComplexMap P g := by
  apply ShortComplex.hom_ext
  · change canonicalR1.map (shiftedTowerMap K (f ≫ g)) =
      canonicalR1.map (shiftedTowerMap K f) ≫ canonicalR1.map (shiftedTowerMap K g)
    rw [shiftedTowerMap_comp, canonicalR1.map_comp]
  · change (preadditiveYoneda.map (f ≫ g)).app (op X) =
      (preadditiveYoneda.map f).app (op X) ≫ (preadditiveYoneda.map g).app (op X)
    rw [Functor.map_comp]
    rfl
  · change Limits.lim.map (towerMap K (f ≫ g)) =
      Limits.lim.map (towerMap K f) ≫ Limits.lim.map (towerMap K g)
    rw [towerMap_comp, Functor.map_comp]

/-- Represented Hom short-complex maps preserve addition in the target morphism. -/
@[simp, stacks 0CQX]
theorem shortComplexMap_add {K : ℕ ⥤ D} {X L M : D} (P : Presentation K X)
    (f g : L ⟶ M) :
    shortComplexMap P (f + g) = shortComplexMap P f + shortComplexMap P g := by
  apply ShortComplex.hom_ext
  · change canonicalR1.map (shiftedTowerMap K (f + g)) =
      canonicalR1.map (shiftedTowerMap K f) + canonicalR1.map (shiftedTowerMap K g)
    rw [shiftedTowerMap_add, canonicalR1.map_add]
  · ext h
    change h ≫ (f + g) = h ≫ f + h ≫ g
    exact Preadditive.comp_add X L M h f g
  · change Limits.lim.map (towerMap K (f + g)) =
      Limits.lim.map (towerMap K f) + Limits.lim.map (towerMap K g)
    rw [towerMap_add, Functor.map_add]

/-- The represented Hom Milnor short complex as a functor of the represented target. -/
@[stacks 0CQX]
def functor {K : ℕ ⥤ D} {X : D} (P : Presentation K X) :
    D ⥤ ShortComplex AddCommGrpCat where
  obj L := shortComplex P L
  map f := shortComplexMap P f
  map_id L := shortComplexMap_id P L
  map_comp f g := shortComplexMap_comp P f g

/-- The represented Hom short-complex functor evaluates to `shortComplex P L`. -/
@[simp]
theorem functor_obj {K : ℕ ⥤ D} {X : D} (P : Presentation K X) (L : D) :
    (functor P).obj L = shortComplex P L := rfl

/-- The represented Hom short-complex functor maps a morphism by `shortComplexMap`. -/
@[simp]
theorem functor_map {K : ℕ ⥤ D} {X L M : D} (P : Presentation K X) (f : L ⟶ M) :
    (functor P).map f = shortComplexMap P f := rfl

/-- The represented Hom Milnor short-complex functor is additive in its target. -/
@[stacks 0CQX]
instance functorAdditive {K : ℕ ⥤ D} {X : D} (P : Presentation K X) :
    (functor P).Additive where
  map_add {L M f g} := shortComplexMap_add P (L := L) (M := M) f g

end CategoryTheory.HomotopyColimit.RepresentedHom

end
