module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Degenerate
public import ReasLib.CategoryTheory.NatTrans.Arrow
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Normalized cochain complexes of cosimplicial objects

`sourceNormalizedCochainComplex` constructs the source normalized quotient from the first
cofaces, together with its signed last-coface differential. The existing
`normalizedCochainComplex` owner is retained as a compatibility model: its quotient uses the
transported degenerate summand. No identification of these two quotients is assumed here.

@stack 019I
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicTopology
open AlgebraicTopology.DoldKan
open Simplicial

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A]

/-! ## The quotient specified by the source

This owner uses the first cofaces themselves.  The pre-existing transported quotient below
is retained for compatibility; no comparison with it is assumed here. -/

namespace sourceNormalizedCochainComplex

set_option backward.isDefEq.respectTransparency false

variable [Preadditive A] [HasFiniteCoproducts A] [HasCokernels A]

/-- Source normalized cochains: degree zero is `U₀`, and positive degrees are the
cokernels of the sum of the first cofaces. -/
def X (U : (SimplexCategory ⥤ A)) : ℕ → A
  | 0 => U.obj ⦋0⦌
  | n + 1 => cokernel (sourceDegenerateCochains.cofaceMap U n)

/-- The degreewise source quotient. -/
def π (U : (SimplexCategory ⥤ A)) : (n : ℕ) → U.obj ⦋n⦌ ⟶ X U n
  | 0 => 𝟙 _
  | n + 1 => cokernel.π (sourceDegenerateCochains.cofaceMap U n)

instance π_epi (U : (SimplexCategory ⥤ A)) (n : ℕ) : Epi (π U n) := by
  cases n <;> dsimp [π] <;> infer_instance

@[simp] theorem X_zero (U : (SimplexCategory ⥤ A)) : X U 0 = U.obj ⦋0⦌ := rfl

@[simp] theorem π_zero (U : (SimplexCategory ⥤ A)) : π U 0 = 𝟙 (U.obj ⦋0⦌) := rfl

/-- All first cofaces vanish in the source quotient. -/
@[reassoc]
theorem δ_comp_π (U : (SimplexCategory ⥤ A)) (n : ℕ) (i : Fin (n + 1)) :
    sourceDegenerateCochains.coface U i.castSucc ≫ π U (n + 1) = 0 := by
  erw [← sourceDegenerateCochains.ι_cofaceMap U n i, Category.assoc]
  simp only [π, cokernel.condition, comp_zero]

/-- The quotient also annihilates the actual source inclusion. -/
theorem inclusion_comp_π [HasImages A] [HasStrongEpiImages A]
    (U : (SimplexCategory ⥤ A)) (n : ℕ) :
    sourceDegenerateCochains.inclusion U n ≫ π U (n + 1) = 0 := by
  apply (cancel_epi (factorThruImage (sourceDegenerateCochains.cofaceMap U n))).1
  simp only [sourceDegenerateCochains.inclusion, ← Category.assoc,
    image.fac, π, cokernel.condition, comp_zero]

/-- The source quotient is an actual cokernel of the inclusion of the sum of first
coface images, not merely a quotient of a transported summand. -/
def inclusionCokernel [HasImages A] [HasStrongEpiImages A]
    (U : (SimplexCategory ⥤ A)) (n : ℕ) :
    IsColimit (CokernelCofork.ofπ (π U (n + 1)) (inclusion_comp_π U n)) :=
  CokernelCofork.IsColimit.ofπ' _ _ (fun f h =>
    ⟨cokernel.desc _ f (by
      erw [← image.fac (sourceDegenerateCochains.cofaceMap U n), Category.assoc]
      change factorThruImage _ ≫ (sourceDegenerateCochains.inclusion U n ≫ f) = 0
      erw [h, comp_zero]), cokernel.π_desc _ _ _⟩)

/-- The signed last coface respects the source relations. -/
theorem cofaceMap_comp_last (U : (SimplexCategory ⥤ A)) (n : ℕ) :
    sourceDegenerateCochains.cofaceMap U n ≫
      (((-1 : ℤ) ^ (n + 2) • sourceDegenerateCochains.coface U (Fin.last (n + 2))) ≫ π U (n + 2)) = 0 := by
  apply Sigma.hom_ext
  intro i
  erw [← Category.assoc, sourceDegenerateCochains.ι_cofaceMap]
  simp only [← Category.assoc, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  erw [sourceDegenerateCochains.coface_comp_coface U (Fin.le_last i.castSucc), Category.assoc,
    δ_comp_π U (n + 1) i.castSucc, comp_zero, smul_zero, comp_zero]

/-- The source differential is induced by the signed last coface. -/
def d (U : (SimplexCategory ⥤ A)) : (n : ℕ) → X U n ⟶ X U (n + 1)
  | 0 => ((-1 : ℤ) • sourceDegenerateCochains.coface U (Fin.last 1)) ≫ π U 1
  | n + 1 => cokernel.desc (sourceDegenerateCochains.cofaceMap U n)
      (((-1 : ℤ) ^ (n + 2) • sourceDegenerateCochains.coface U (Fin.last (n + 2))) ≫ π U (n + 2))
      (cofaceMap_comp_last U n)

/-- The sign in the differential is `(-1)^(n+1)`, including degree zero. -/
@[reassoc]
theorem π_comp_d (U : (SimplexCategory ⥤ A)) (n : ℕ) :
    π U n ≫ d U n =
      ((-1 : ℤ) ^ (n + 1) • sourceDegenerateCochains.coface U (Fin.last (n + 1))) ≫ π U (n + 1) := by
  cases n with
  | zero => simp [π, d]
  | succ n => exact cokernel.π_desc _ _ _

/-- The descended signed last cofaces square to zero. -/
theorem d_squared (U : (SimplexCategory ⥤ A)) (n : ℕ) :
    d U n ≫ d U (n + 1) = 0 := by
  apply (cancel_epi (π U n)).1
  erw [← Category.assoc, π_comp_d, Category.assoc, π_comp_d]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, ← Category.assoc]
  erw [← sourceDegenerateCochains.coface_comp_coface_self U (Fin.last (n + 1)), Category.assoc]
  erw [δ_comp_π U (n + 1) (Fin.last (n + 1))]
  simp

/-- The degree-one comparison to the cokernel of `δ₀`, with explicit maps. -/
def X_one_iso (U : (SimplexCategory ⥤ A)) : X U 1 ≅ cokernel (sourceDegenerateCochains.coface U (0 : Fin 2)) where
  hom := cokernel.desc _ (cokernel.π (sourceDegenerateCochains.coface U (0 : Fin 2))) (by
    apply Sigma.hom_ext
    intro i
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst i
    simp only [← Category.assoc, sourceDegenerateCochains.ι_cofaceMap,
      Fin.castSucc_zero, cokernel.condition, comp_zero])
  inv := cokernel.desc _ (π U 1) (δ_comp_π U 0 0)
  hom_inv_id := by
    apply (cancel_epi (π U 1)).1
    dsimp [π]
    simp only [← Category.assoc, cokernel.π_desc, Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi (cokernel.π (sourceDegenerateCochains.coface U (0 : Fin 2)))).1
    simp only [← Category.assoc, cokernel.π_desc, Category.comp_id]
    exact cokernel.π_desc _ _ _

/-- The degree-one identification preserves the canonical quotient map. -/
@[reassoc]
theorem π_comp_X_one_iso_hom (U : SimplexCategory ⥤ A) :
    π U 1 ≫ (X_one_iso U).hom = cokernel.π (sourceDegenerateCochains.coface U (0 : Fin 2)) :=
  cokernel.π_desc _ _ _

/-- In degree one the source projector kills `δ₀`; its correction term is essential. -/
def degreeOneProjector (U : CosimplicialObject A) : U.obj ⦋1⦌ ⟶ U.obj ⦋1⦌ :=
  𝟙 _ - CosimplicialObject.σ U 0 ≫ CosimplicialObject.δ U 0

omit [HasFiniteCoproducts A] [HasCokernels A] in
@[reassoc] theorem δ_zero_comp_degreeOneProjector (U : CosimplicialObject A) :
    CosimplicialObject.δ U (0 : Fin 2) ≫ degreeOneProjector U = 0 := by
  simp only [degreeOneProjector, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc]
  rw [show CosimplicialObject.δ U (0 : Fin 2) ≫ CosimplicialObject.σ U (0 : Fin 1) = 𝟙 _ from CosimplicialObject.δ_comp_σ_self U (i := (0 : Fin 1))]
  simp

/-- An explicit section of the actual source quotient in degree one. -/
def degreeOneSection (U : CosimplicialObject A) : X U 1 ⟶ U.obj ⦋1⦌ :=
  (X_one_iso U).hom ≫ cokernel.desc (CosimplicialObject.δ U (0 : Fin 2))
    (degreeOneProjector U) (δ_zero_comp_degreeOneProjector U)

@[reassoc] theorem π_comp_degreeOneSection (U : CosimplicialObject A) :
    π U 1 ≫ degreeOneSection U = degreeOneProjector U := by
  erw [degreeOneSection, ← Category.assoc, π_comp_X_one_iso_hom, cokernel.π_desc]

@[reassoc] theorem degreeOneProjector_comp_π (U : CosimplicialObject A) :
    degreeOneProjector U ≫ π U 1 = π U 1 := by
  simp only [degreeOneProjector, Preadditive.sub_comp, Category.id_comp, Category.assoc]
  rw [show CosimplicialObject.δ U (0 : Fin 2) ≫ π U 1 = 0 from δ_comp_π U 0 0]
  simp

@[reassoc] theorem degreeOneSection_comp_π (U : CosimplicialObject A) :
    degreeOneSection U ≫ π U 1 = 𝟙 _ := by
  apply (cancel_epi (π U 1)).1
  rw [← Category.assoc, π_comp_degreeOneSection, degreeOneProjector_comp_π,
    Category.comp_id]

omit [HasFiniteCoproducts A] [HasCokernels A] in
/-- Naturality of the actual degree-one source projector. -/
@[reassoc] theorem degreeOneProjector_naturality {U V : CosimplicialObject A}
    (f : U ⟶ V) :
    degreeOneProjector U ≫ f.app ⦋1⦌ = f.app ⦋1⦌ ≫ degreeOneProjector V := by
  simp only [degreeOneProjector, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, Category.assoc]
  rw [show CosimplicialObject.δ U (0 : Fin 2) ≫ f.app ⦋1⦌ = f.app ⦋0⦌ ≫ CosimplicialObject.δ V 0 from
    f.naturality (SimplexCategory.δ 0)]
  rw [← Category.assoc, show CosimplicialObject.σ U (0 : Fin 1) ≫ f.app ⦋0⦌ = f.app ⦋1⦌ ≫ CosimplicialObject.σ V 0 from
    f.naturality (SimplexCategory.σ 0), Category.assoc]

omit [HasFiniteCoproducts A] [HasCokernels A] in
/-- The other coface survives with its necessary correction term. This formula deliberately
makes no assertion that the bare quotient maps for `δ₀` and `δ₁` agree. -/
@[reassoc] theorem δ_one_comp_degreeOneProjector (U : CosimplicialObject A) :
    CosimplicialObject.δ U (1 : Fin 2) ≫ degreeOneProjector U = CosimplicialObject.δ U 1 - CosimplicialObject.δ U 0 := by
  simp only [degreeOneProjector, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc]
  rw [show CosimplicialObject.δ U (1 : Fin 2) ≫ CosimplicialObject.σ U (0 : Fin 1) = 𝟙 _ from CosimplicialObject.δ_comp_σ_succ U (i := (0 : Fin 1))]
  simp

/-- The actual source normalized cochain complex, without reference to a transported model. -/
def complex (U : (SimplexCategory ⥤ A)) : CochainComplex A ℕ :=
  CochainComplex.of (X U) (d U) (d_squared U)

@[simp] theorem complex_X (U : (SimplexCategory ⥤ A)) (n : ℕ) :
    (complex U).X n = X U n := rfl

@[simp] theorem complex_d (U : (SimplexCategory ⥤ A)) (n : ℕ) :
    (complex U).d n (n + 1) = d U n :=
  CochainComplex.of_d (X U) (d U) n

/-- Cosimplicial morphisms preserve the first-coface relations. -/
theorem cofaceMap_comp_app {U V : (SimplexCategory ⥤ A)} (f : U ⟶ V) (n : ℕ) :
    sourceDegenerateCochains.cofaceMap U n ≫ (f.app ⦋n + 1⦌ ≫ π V (n + 1)) = 0 := by
  apply Sigma.hom_ext
  intro i
  erw [← Category.assoc, sourceDegenerateCochains.ι_cofaceMap, ← Category.assoc,
    sourceDegenerateCochains.coface_naturality, Category.assoc, δ_comp_π, comp_zero, comp_zero]

/-- The explicit degreewise map of source quotients. -/
def mapX {U V : (SimplexCategory ⥤ A)} (f : U ⟶ V) : (n : ℕ) → X U n ⟶ X V n
  | 0 => f.app ⦋0⦌
  | n + 1 => cokernel.desc _ (f.app ⦋n + 1⦌ ≫ π V (n + 1)) (cofaceMap_comp_app f n)

@[reassoc]
theorem π_comp_mapX {U V : (SimplexCategory ⥤ A)} (f : U ⟶ V) (n : ℕ) :
    π U n ≫ mapX f n = f.app ⦋n⦌ ≫ π V n := by
  cases n with
  | zero => simp [π, mapX]
  | succ n => exact cokernel.π_desc _ _ _

/-- Naturality of the degree-one source section. -/
@[reassoc] theorem degreeOneSection_naturality {U V : SimplexCategory ⥤ A}
    (f : U ⟶ V) :
    mapX f 1 ≫ degreeOneSection V = degreeOneSection U ≫ f.app ⦋1⦌ := by
  apply (cancel_epi (π U 1)).1
  rw [← Category.assoc, π_comp_mapX, Category.assoc, π_comp_degreeOneSection,
    ← Category.assoc, π_comp_degreeOneSection]
  exact (degreeOneProjector_naturality f).symm

/-- The induced quotient maps commute with the signed last-coface differential. -/
theorem mapX_comm {U V : (SimplexCategory ⥤ A)} (f : U ⟶ V) (n : ℕ) :
    d U n ≫ mapX f (n + 1) = mapX f n ≫ d V n := by
  apply (cancel_epi (π U n)).1
  erw [← Category.assoc, π_comp_d, Category.assoc, π_comp_mapX]
  conv_rhs => erw [← Category.assoc, π_comp_mapX, Category.assoc, π_comp_d]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, ← Category.assoc]
  erw [sourceDegenerateCochains.coface_naturality]

/-- Source normalized cochains on morphisms. -/
def map {U V : (SimplexCategory ⥤ A)} (f : U ⟶ V) : complex U ⟶ complex V :=
  CochainComplex.ofHom (mapX f) (fun n => by
    simpa only [complex, CochainComplex.of_d] using (mapX_comm f n).symm)

/-- The source quotient functor; the transported owner remains separate below. -/
def functor : (SimplexCategory ⥤ A) ⥤ CochainComplex A ℕ where
  obj := complex
  map := map
  map_id U := by
    ext n
    apply (cancel_epi (π U n)).1
    change π U n ≫ mapX (𝟙 U) n = π U n ≫ 𝟙 _
    erw [π_comp_mapX]
    simp
  map_comp f g := by
    ext n
    apply (cancel_epi (π _ n)).1
    change π _ n ≫ mapX (f ≫ g) n = π _ n ≫ (mapX f n ≫ mapX g n)
    erw [π_comp_mapX]
    conv_rhs => erw [← Category.assoc, π_comp_mapX, Category.assoc, π_comp_mapX]
    simp

/-- In the quotient the alternating coface sum reduces to its last term. -/
theorem alternating_comp_π (U : (SimplexCategory ⥤ A)) (n : ℕ) :
    AlgebraicTopology.AlternatingCofaceMapComplex.objD U n ≫ π U (n + 1) =
      ((-1 : ℤ) ^ (n + 1) • sourceDegenerateCochains.coface U (Fin.last (n + 1))) ≫ π U (n + 1) := by
  change (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • sourceDegenerateCochains.coface U i) ≫
    π U (n + 1) = _
  erw [Preadditive.sum_comp, Fin.sum_univ_castSucc]
  simp only [Preadditive.zsmul_comp, δ_comp_π, smul_zero,
    Finset.sum_const_zero, zero_add, Fin.val_last]

/-- The source degreewise quotient is a morphism of cochain complexes. -/
def quotientMap (U : (SimplexCategory ⥤ A)) :
    (alternatingCofaceMapComplex A).obj U ⟶ complex U :=
  CochainComplex.ofHom (π U) (fun n => by
    simpa only [complex, alternatingCofaceMapComplex,
      AlgebraicTopology.AlternatingCofaceMapComplex.obj, CochainComplex.of_d] using
      (π_comp_d U n).trans (alternating_comp_π U n).symm)

/-- The quotient maps are natural in the cosimplicial object. -/
def quotientNatTrans : alternatingCofaceMapComplex A ⟶ functor where
  app := quotientMap
  naturality U V f := by
    ext n
    exact (π_comp_mapX f n).symm

end sourceNormalizedCochainComplex

section Complement

variable [Preadditive A] [HasZeroObject Aᵒᵖ] [HasBinaryCoproducts Aᵒᵖ] [HasImages Aᵒᵖ]

namespace normalizedCochainComplex

/-- The complementary endomorphism of the alternating coface complex determined by the split
source-facing degenerate summand. -/
@[stacks 019I "normalized quotient complementary projector"]
def complement (U : CosimplicialObject A) :
    (alternatingCofaceMapComplex A).obj U ⟶ (alternatingCofaceMapComplex A).obj U :=
  𝟙 _ - degenerateCochainComplex.ρ U ≫ degenerateCochainComplex.ι U

/-- The complementary endomorphism annihilates the source-facing degenerate inclusion. -/
@[reassoc, stacks 019I "normalized quotient complementary projector annihilates degeneracies"]
theorem degenerate_ι_comp_complement (U : CosimplicialObject A) :
    degenerateCochainComplex.ι U ≫ complement U = 0 := by
  simp only [complement, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, degenerateCochainComplex.ι_comp_ρ, Category.id_comp, sub_self]

/-- The complementary normalized projector is idempotent. -/
@[reassoc, stacks 019I "normalized quotient complementary projector idempotence"]
theorem complement_comp_complement (U : CosimplicialObject A) :
    complement U ≫ complement U = complement U := by
  change (𝟙 _ - degenerateCochainComplex.ρ U ≫ degenerateCochainComplex.ι U) ≫
    complement U = complement U
  simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc,
    degenerate_ι_comp_complement, comp_zero, sub_zero]

end normalizedCochainComplex

end Complement

section Quotient

variable [Preadditive A] [HasZeroObject Aᵒᵖ] [HasBinaryCoproducts Aᵒᵖ] [HasImages Aᵒᵖ]
  [hC : HasCokernels (CochainComplex A ℕ)]

/-- The normalized cochain complex functor, defined as the cokernel of the
degenerate inclusion. -/
@[stacks 019I "normalized cochain complex functor"]
abbrev normalizedCochainComplex.functor : CosimplicialObject A ⥤ CochainComplex A ℕ :=
  (degenerateCochainComplex.ι.natTrans (A := A)).arrowFunctor ⋙
    Limits.coker (CochainComplex A ℕ)

/-- The normalized cochain complex of a cosimplicial object. -/
@[stacks 019I "normalized cochain complex"]
abbrev normalizedCochainComplex (U : CosimplicialObject A) : CochainComplex A ℕ :=
  normalizedCochainComplex.functor.obj U

namespace normalizedCochainComplex

/-- The canonical quotient map from the alternating coface complex to the normalized cochain
complex. -/
@[stacks 019I "normalized cochain quotient map"]
def π (U : CosimplicialObject A) :
    (alternatingCofaceMapComplex A).obj U ⟶ normalizedCochainComplex U :=
  cokernel.π (degenerateCochainComplex.ι U)

/-- The normalized-cochain quotient map is an epimorphism. -/
@[stacks 019I "normalized cochain quotient epimorphism"]
instance π_epi (U : CosimplicialObject A) : Epi (π U) where
  left_cancellation _ _ h := coequalizer.hom_ext h

/-- The degenerate inclusion is annihilated by the normalized-cochain quotient. -/
@[reassoc, stacks 019I "normalized quotient annihilates degenerate cochains"]
theorem degenerate_ι_comp_π (U : CosimplicialObject A) :
    degenerateCochainComplex.ι U ≫ π U = 0 := cokernel.condition _

/-- Descend a morphism out of alternating cochains through the normalized quotient. -/
@[stacks 019I "normalized cochain quotient descent"]
def desc (U : CosimplicialObject A) {K : CochainComplex A ℕ}
    (f : (alternatingCofaceMapComplex A).obj U ⟶ K)
    (h : degenerateCochainComplex.ι U ≫ f = 0) :
    normalizedCochainComplex U ⟶ K :=
  cokernel.desc (degenerateCochainComplex.ι U) f h

/-- A morphism descended through normalized cochains recovers its defining morphism after the
quotient map. -/
@[reassoc, stacks 019I "normalized cochain quotient descent formula"]
theorem π_desc (U : CosimplicialObject A) {K : CochainComplex A ℕ}
    (f : (alternatingCofaceMapComplex A).obj U ⟶ K)
    (h : degenerateCochainComplex.ι U ≫ f = 0) :
    π U ≫ desc U f h = f := cokernel.π_desc _ _ _

/-- Morphisms out of normalized cochains are determined after precomposition with the quotient
map. -/
@[ext, stacks 019I "normalized cochain quotient hom extensionality"]
theorem hom_ext (U : CosimplicialObject A) {K : CochainComplex A ℕ}
    {f g : normalizedCochainComplex U ⟶ K} (h : π U ≫ f = π U ≫ g) : f = g :=
  (cancel_epi (π U)).1 h

/- The inclusion API below belongs to the quotient itself; it does not depend on a Moore model. -/

/-- The canonical inclusion of the source-facing normalized quotient, obtained from its
complementary projector. -/
@[stacks 019I "normalized quotient canonical section"]
noncomputable def ι (U : CosimplicialObject A) :
    normalizedCochainComplex U ⟶ (alternatingCofaceMapComplex A).obj U :=
  desc U (complement U) (degenerate_ι_comp_complement U)

/-- The quotient followed by the canonical inclusion is the complementary projector. -/
@[reassoc, stacks 019I "normalized quotient section projector formula"]
theorem π_comp_ι (U : CosimplicialObject A) :
    π U ≫ ι U = complement U := π_desc U _ _

/-- The complementary normalized projector is unchanged after postcomposition with the quotient.
-/
@[reassoc, stacks 019I "normalized quotient complementary projector quotient formula"]
theorem complement_comp_π (U : CosimplicialObject A) :
    complement U ≫ π U = π U := by
  simp only [complement, Preadditive.sub_comp, Category.id_comp, Category.assoc,
    degenerate_ι_comp_π, comp_zero, sub_zero]

/-- The canonical normalized inclusion is a right inverse of the quotient map. -/
@[reassoc, stacks 019I "normalized quotient section retract law"]
theorem ι_comp_π (U : CosimplicialObject A) :
    ι U ≫ π U = 𝟙 (normalizedCochainComplex U) := by
  apply hom_ext U
  rw [← Category.assoc, π_comp_ι, complement_comp_π, Category.comp_id]

/-- Naturality of the canonical quotient map to normalized cochains. -/
@[reassoc, stacks 019I "normalized cochain quotient naturality"]
theorem π.naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    (alternatingCofaceMapComplex A).map f ≫ π V =
      π U ≫ normalizedCochainComplex.functor.map f := by
  exact (cokernel.π_desc _ _ _).symm

/-- The quotient maps form the canonical natural transformation from alternating to normalized
cochains. -/
@[stacks 019I "normalized cochain quotient"]
def π.natTrans : alternatingCofaceMapComplex A ⟶ normalizedCochainComplex.functor where
  app U := π U
  naturality _ _ f := π.naturality f

/-- The normalized quotient natural transformation has component `π U` at `U`. -/
@[simp, stacks 019I "normalized cochain quotient natural transformation component"]
theorem π.natTrans.app (U : CosimplicialObject A) :
    (π.natTrans (A := A)).app U = π U := rfl

/-- Naturality of the canonical source-facing normalized quotient inclusion. -/
@[reassoc, stacks 019I "normalized quotient section naturality"]
theorem ι.naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    normalizedCochainComplex.functor.map f ≫ ι V =
      ι U ≫ (alternatingCofaceMapComplex A).map f := by
  apply hom_ext U
  rw [← Category.assoc, ← π.naturality, Category.assoc, π_comp_ι,
    ← Category.assoc, π_comp_ι]
  simp only [complement, Preadditive.comp_sub, Preadditive.sub_comp,
    Category.comp_id, Category.id_comp]
  congr 1
  rw [← Category.assoc, degenerateCochainComplex.ρ.naturality, Category.assoc,
    degenerateCochainComplex.ι.naturality, Category.assoc]

/-- The canonical source-facing normalized quotient inclusions form a natural transformation. -/
@[stacks 019I "normalized quotient section natural transformation"]
noncomputable def ι.natTrans :
    normalizedCochainComplex.functor ⟶ alternatingCofaceMapComplex A where
  app U := ι U
  naturality _ _ f := ι.naturality f

/-- The component of the source-facing normalized quotient inclusion natural transformation. -/
@[simp, stacks 019I "normalized quotient section natural transformation component"]
theorem ι.natTrans.app (U : CosimplicialObject A) :
    (ι.natTrans (A := A)).app U = ι U := rfl

/-- The source-facing normalized quotient inclusion and quotient form a natural retract. -/
@[reassoc, stacks 019I "normalized quotient section natural retract law"]
theorem ι.natTrans_comp_π :
    ι.natTrans (A := A) ≫ π.natTrans (A := A) =
      𝟙 (normalizedCochainComplex.functor (A := A)) := by
  apply NatTrans.ext
  funext U
  exact ι_comp_π U

namespace ι

/-- A normalized inclusion component, equipped with its quotient retraction. -/
@[stacks 019I "normalized cochain component split monomorphism"]
noncomputable def appSplitMono (U : CosimplicialObject A) : SplitMono (ι U) where
  retraction := π U
  id := ι_comp_π U

/-- Every normalized inclusion component is canonically split. -/
@[instance, stacks 019I "normalized cochain component split monomorphism instance"]
theorem appIsSplitMono (U : CosimplicialObject A) : IsSplitMono (ι U) :=
  ⟨⟨appSplitMono U⟩⟩

/-- The natural normalized inclusion, equipped with its quotient retraction. -/
@[stacks 019I "normalized cochain natural split monomorphism"]
noncomputable def splitMono : SplitMono (natTrans (A := A)) where
  retraction := π.natTrans (A := A)
  id := normalizedCochainComplex.ι.natTrans_comp_π (A := A)

/-- The natural normalized inclusion is canonically split. -/
@[instance, stacks 019I "normalized cochain natural split monomorphism instance"]
theorem isSplitMono : IsSplitMono (natTrans (A := A)) := ⟨⟨splitMono⟩⟩

end ι

namespace π

/-- A normalized quotient component, equipped with its canonical section. -/
@[stacks 019I "normalized cochain component split epimorphism"]
noncomputable def appSplitEpi (U : CosimplicialObject A) : SplitEpi (π U) where
  section_ := ι U
  id := ι_comp_π U

/-- Every normalized quotient component is canonically split. -/
@[instance, stacks 019I "normalized cochain component split epimorphism instance"]
theorem appIsSplitEpi (U : CosimplicialObject A) : IsSplitEpi (π U) :=
  ⟨⟨appSplitEpi U⟩⟩

/-- The natural normalized quotient, equipped with its canonical section. -/
@[stacks 019I "normalized cochain natural split epimorphism"]
noncomputable def splitEpi : SplitEpi (natTrans (A := A)) where
  section_ := ι.natTrans (A := A)
  id := normalizedCochainComplex.ι.natTrans_comp_π (A := A)

/-- The natural normalized quotient is canonically split. -/
@[instance, stacks 019I "normalized cochain natural split epimorphism instance"]
theorem isSplitEpi : IsSplitEpi (natTrans (A := A)) := ⟨⟨splitEpi⟩⟩

end π

end normalizedCochainComplex

end Quotient

/-!
## The first-coface quotient, degree by degree

These are the terms of the source construction in Stacks, Section 019H.  In positive
degree we quotient by the first cofaces, excluding the last coface.  The differential
will be supplied separately; the historical normalized complex above remains available.
-/

namespace sourceNormalizedCochainComplex

variable [Abelian A]

attribute [local instance] Abelian.hasFiniteBiproducts

open scoped Simplicial

/-- The map whose components are the first `n + 1` cofaces into degree `n + 1`. -/
def frontCofaceMap (U : CosimplicialObject A) (n : ℕ) :
    (⨁ fun _ : Fin (n + 1) => U ^⦋n⦌) ⟶ U ^⦋n + 1⦌ :=
  biproduct.desc (fun i => U.δ i.castSucc)

/-- The component of the relation map at the `i`th summand is the `i`th coface. -/
@[reassoc (attr := simp)]
theorem ι_frontCofaceMap (U : CosimplicialObject A) (n : ℕ) (i : Fin (n + 1)) :
    biproduct.ι (fun _ : Fin (n + 1) => U ^⦋n⦌) i ≫ frontCofaceMap U n =
      U.δ i.castSucc :=
  biproduct.ι_desc _ _

/-- The source normalized quotient terms, with degree zero specified explicitly. -/
def obj (U : CosimplicialObject A) : ℕ → A
  | 0 => U ^⦋0⦌
  | n + 1 => cokernel (frontCofaceMap U n)

/-- The canonical quotient in each degree. -/
def πDegree (U : CosimplicialObject A) : (n : ℕ) → U ^⦋n⦌ ⟶ obj U n
  | 0 => 𝟙 _
  | n + 1 => cokernel.π (frontCofaceMap U n)

@[simp]
theorem obj_zero (U : CosimplicialObject A) : obj U 0 = U ^⦋0⦌ := rfl

@[simp]
theorem obj_succ (U : CosimplicialObject A) (n : ℕ) :
    obj U (n + 1) = cokernel (frontCofaceMap U n) := rfl

@[simp]
theorem πDegree_zero (U : CosimplicialObject A) : πDegree U 0 = 𝟙 _ := rfl

@[simp]
theorem πDegree_succ (U : CosimplicialObject A) (n : ℕ) :
    πDegree U (n + 1) = cokernel.π (frontCofaceMap U n) := rfl

/-- Every first coface vanishes in the source quotient. -/
@[reassoc (attr := simp)]
theorem coface_comp_πDegree (U : CosimplicialObject A) (n : ℕ) (i : Fin (n + 1)) :
    U.δ i.castSucc ≫ πDegree U (n + 1) = 0 := by
  change U.δ i.castSucc ≫ cokernel.π (frontCofaceMap U n) = 0
  have h := congrArg
    (fun f => biproduct.ι (fun _ : Fin (n + 1) => U ^⦋n⦌) i ≫ f)
    (cokernel.condition (frontCofaceMap U n))
  simpa only [← Category.assoc, ι_frontCofaceMap, comp_zero] using h

/-- Each source projection is an epimorphism, including the identity in degree zero. -/
instance πDegree_epi (U : CosimplicialObject A) (n : ℕ) : Epi (πDegree U n) := by
  cases n <;> dsimp [πDegree] <;> infer_instance

/-- The relations a morphism must annihilate to descend through the source quotient.
There are no relations in degree zero. -/
def KillsFrontCofaces (U : CosimplicialObject A) :
    {n : ℕ} → {B : A} → (U ^⦋n⦌ ⟶ B) → Prop
  | 0, _, _ => True
  | n + 1, _, f => ∀ i : Fin (n + 1), U.δ i.castSucc ≫ f = 0

/-- Descent through the actual degreewise cokernel (the identity operation in degree zero). -/
def descDegree (U : CosimplicialObject A) : (n : ℕ) → {B : A} →
    (f : U ^⦋n⦌ ⟶ B) → KillsFrontCofaces U f → (obj U n ⟶ B)
  | 0, _, f, _ => f
  | n + 1, _, f, h => cokernel.desc (frontCofaceMap U n) f (by
      apply biproduct.hom_ext'
      intro i
      simpa only [← Category.assoc, ι_frontCofaceMap, comp_zero] using h i)

/-- Descent recovers the given morphism after the quotient projection. -/
@[reassoc (attr := simp)]
theorem πDegree_descDegree (U : CosimplicialObject A) (n : ℕ) {B : A}
    (f : U ^⦋n⦌ ⟶ B) (h : KillsFrontCofaces U f) :
    πDegree U n ≫ descDegree U n f h = f := by
  cases n
  · exact Category.id_comp f
  · exact cokernel.π_desc _ _ _

/-- Morphisms out of any source quotient are determined by their composites with the projection. -/
@[ext]
theorem hom_ext (U : CosimplicialObject A) (n : ℕ) {B : A} {f g : obj U n ⟶ B}
    (h : πDegree U n ≫ f = πDegree U n ≫ g) : f = g :=
  (cancel_epi (πDegree U n)).1 h

/-- The descended morphism is uniquely characterized by its projection formula. -/
theorem descDegree_unique (U : CosimplicialObject A) (n : ℕ) {B : A}
    (f : U ^⦋n⦌ ⟶ B) (h : KillsFrontCofaces U f) (g : obj U n ⟶ B)
    (hg : πDegree U n ≫ g = f) : g = descDegree U n f h := by
  apply hom_ext U n
  rw [hg, πDegree_descDegree]

/-- Coface naturality ensures that a cosimplicial map respects the quotient relations. -/
theorem map_killsFrontCofaces {U V : CosimplicialObject A} (f : U ⟶ V) (n : ℕ) :
    KillsFrontCofaces U (f.app ⦋n⦌ ≫ πDegree V n) := by
  cases n with
  | zero => trivial
  | succ n =>
    intro i
    rw [← Category.assoc, δ_naturality, Category.assoc,
      coface_comp_πDegree, comp_zero]

/-- Functorial action in each degree, constructed by cokernel descent. -/
def mapDegree {U V : CosimplicialObject A} (f : U ⟶ V) (n : ℕ) :
    obj U n ⟶ obj V n :=
  descDegree U n (f.app ⦋n⦌ ≫ πDegree V n) (map_killsFrontCofaces f n)

/-- Naturality of the source quotient projections. -/
@[reassoc (attr := simp)]
theorem πDegree_mapDegree {U V : CosimplicialObject A} (f : U ⟶ V) (n : ℕ) :
    πDegree U n ≫ mapDegree f n = f.app ⦋n⦌ ≫ πDegree V n :=
  πDegree_descDegree _ _ _ _

@[simp]
theorem mapDegree_id (U : CosimplicialObject A) (n : ℕ) :
    mapDegree (𝟙 U) n = 𝟙 (obj U n) := by
  apply hom_ext U n
  simp

@[simp]
theorem mapDegree_comp {U V W : CosimplicialObject A} (f : U ⟶ V) (g : V ⟶ W)
    (n : ℕ) : mapDegree (f ≫ g) n = mapDegree f n ≫ mapDegree g n := by
  apply hom_ext U n
  simp [Category.assoc]

/-- The first-coface quotient is a functor in each degree. -/
def degreeFunctor (n : ℕ) : CosimplicialObject A ⥤ A where
  obj U := obj U n
  map f := mapDegree f n
  map_id U := mapDegree_id U n
  map_comp f g := mapDegree_comp f g n

/-- The projection as a natural transformation from evaluation in the specified degree. -/
def πDegreeNatTrans (n : ℕ) :
    (evaluation SimplexCategory A).obj ⦋n⦌ ⟶ degreeFunctor (A := A) n where
  app U := πDegree U n
  naturality _ _ f := (πDegree_mapDegree f n).symm

/-- In degree zero the functor acts by the original component. -/
@[simp]
theorem mapDegree_zero {U V : CosimplicialObject A} (f : U ⟶ V) :
    mapDegree f 0 = f.app ⦋0⦌ := by
  change f.app ⦋0⦌ ≫ 𝟙 _ = f.app ⦋0⦌
  exact Category.comp_id _

/-- The canonical map from the first source quotient to the cokernel of the first coface. -/
def toDegreeOneCokernel (U : CosimplicialObject A) :
    obj U 1 ⟶ cokernel (U.δ (0 : Fin 2)) :=
  descDegree U 1 (cokernel.π (U.δ (0 : Fin 2))) (by
    change ∀ i : Fin 1, U.δ i.castSucc ≫ cokernel.π (U.δ (0 : Fin 2)) = 0
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact cokernel.condition _)

/-- The inverse is itself cokernel descent of the source projection. -/
def fromDegreeOneCokernel (U : CosimplicialObject A) :
    cokernel (U.δ (0 : Fin 2)) ⟶ obj U 1 :=
  cokernel.desc (U.δ (0 : Fin 2)) (πDegree U 1)
    (coface_comp_πDegree U 0 (0 : Fin 1))

@[reassoc (attr := simp)]
theorem πDegree_toDegreeOneCokernel (U : CosimplicialObject A) :
    πDegree U 1 ≫ toDegreeOneCokernel U = cokernel.π (U.δ (0 : Fin 2)) :=
  πDegree_descDegree _ _ _ _

@[reassoc (attr := simp)]
theorem π_fromDegreeOneCokernel (U : CosimplicialObject A) :
    cokernel.π (U.δ (0 : Fin 2)) ≫ fromDegreeOneCokernel U = πDegree U 1 :=
  cokernel.π_desc _ _ _

/-- The degree-one quotient is canonically isomorphic to `Coker δ₀`.
Both directions are explicit descents; no choice of an isomorphism is used. -/
def degreeOneIso (U : CosimplicialObject A) :
    obj U 1 ≅ cokernel (U.δ (0 : Fin 2)) where
  hom := toDegreeOneCokernel U
  inv := fromDegreeOneCokernel U
  hom_inv_id := by
    apply hom_ext U 1
    rw [← Category.assoc, πDegree_toDegreeOneCokernel, π_fromDegreeOneCokernel,
      Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi (cokernel.π (U.δ (0 : Fin 2)))).1
    rw [← Category.assoc, π_fromDegreeOneCokernel, πDegree_toDegreeOneCokernel,
      Category.comp_id]

/-- The canonical degree-one isomorphism identifies the two quotient projections. -/
@[reassoc (attr := simp)]
theorem πDegree_degreeOneIso_hom (U : CosimplicialObject A) :
    πDegree U 1 ≫ (degreeOneIso U).hom = cokernel.π (U.δ (0 : Fin 2)) :=
  πDegree_toDegreeOneCokernel U

/-- Each front coface is killed after the signed last coface and the next quotient. -/
@[reassoc]
theorem differential_factors_zero (U : CosimplicialObject A) (n : ℕ)
    (i : Fin (n + 1)) :
    U.δ i.castSucc ≫
      (((-1 : ℤ) ^ (n + 2) • U.δ (Fin.last (n + 2))) ≫ πDegree U (n + 2)) = 0 := by
  simp only [Preadditive.comp_zsmul, ← Category.assoc, Preadditive.zsmul_comp]
  have h := U.δ_comp_δ (i := i.castSucc) (j := Fin.last (n + 1)) (Fin.le_last _)
  rw [show (Fin.last (n + 1)).succ = Fin.last (n + 2) from rfl] at h
  rw [h, Category.assoc, coface_comp_πDegree U (n + 1) i.castSucc,
    comp_zero, smul_zero]

/-- The signed last coface respects precisely the degreewise source relations. -/
theorem lastCoface_killsFrontCofaces (U : CosimplicialObject A) (n : ℕ) :
    KillsFrontCofaces U
      (((-1 : ℤ) ^ (n + 1) • U.δ (Fin.last (n + 1))) ≫ πDegree U (n + 1)) := by
  cases n with
  | zero => trivial
  | succ n => exact differential_factors_zero U n

/-- Differential on the existing first-coface degreewise cokernels. -/
def dDegree (U : CosimplicialObject A) (n : ℕ) : obj U n ⟶ obj U (n + 1) :=
  descDegree U n
    (((-1 : ℤ) ^ (n + 1) • U.δ (Fin.last (n + 1))) ≫ πDegree U (n + 1))
    (lastCoface_killsFrontCofaces U n)

/-- The defining signed last-coface formula on the actual source projections. -/
@[reassoc (attr := simp)]
theorem differential_factors (U : CosimplicialObject A) (n : ℕ) :
    πDegree U n ≫ dDegree U n =
      ((-1 : ℤ) ^ (n + 1) • U.δ (Fin.last (n + 1))) ≫ πDegree U (n + 1) :=
  πDegree_descDegree _ _ _ _

/-- In degree zero there are no relations to descend through. -/
@[simp]
theorem dDegree_zero (U : CosimplicialObject A) :
    dDegree U 0 = ((-1 : ℤ) • U.δ (Fin.last 1)) ≫ πDegree U 1 := by
  change (((-1 : ℤ) ^ 1) • U.δ (Fin.last 1)) ≫ πDegree U 1 = _
  rw [pow_one]

/-- Successive descended differentials vanish by the coface identity and front-coface
annihilation. This argument also applies to degree zero, where the projection is the identity. -/
theorem d_comp_d (U : CosimplicialObject A) (n : ℕ) :
    dDegree U n ≫ dDegree U (n + 1) = 0 := by
  apply hom_ext U n
  rw [← Category.assoc, differential_factors, Category.assoc, differential_factors]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, ← Category.assoc]
  have h : U.δ (Fin.last (n + 1)) ≫ U.δ (Fin.last (n + 2)) =
      U.δ (Fin.last (n + 1)) ≫ U.δ (Fin.last (n + 1)).castSucc :=
    (U.δ_comp_δ_self (i := Fin.last (n + 1))).symm
  rw [h]
  simp only [Category.assoc, coface_comp_πDegree, comp_zero, smul_zero]

/-- The cochain complex built on the degreewise source quotient interface. -/
def degreeComplex (U : CosimplicialObject A) : CochainComplex A ℕ :=
  CochainComplex.of (obj U) (dDegree U) (d_comp_d U)

@[simp] theorem degreeComplex_X (U : CosimplicialObject A) (n : ℕ) :
    (degreeComplex U).X n = obj U n := rfl

@[simp] theorem degreeComplex_d (U : CosimplicialObject A) (n : ℕ) :
    (degreeComplex U).d n (n + 1) = dDegree U n := CochainComplex.of_d _ _ _

/-- Naturality of the descended differential for the existing degreewise functor action. -/
theorem mapDegree_dDegree {U V : CosimplicialObject A} (f : U ⟶ V) (n : ℕ) :
    mapDegree f n ≫ dDegree V n = dDegree U n ≫ mapDegree f (n + 1) := by
  apply hom_ext U n
  rw [← Category.assoc, πDegree_mapDegree, Category.assoc, differential_factors]
  conv_rhs => rw [← Category.assoc, differential_factors, Category.assoc, πDegree_mapDegree]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, ← Category.assoc]
  rw [δ_naturality]

/-- The cochain map induced by the degreewise source quotient functors. -/
def degreeComplexMap {U V : CosimplicialObject A} (f : U ⟶ V) :
    degreeComplex U ⟶ degreeComplex V :=
  CochainComplex.ofHom (mapDegree f) (fun n => by
    simpa only [degreeComplex, CochainComplex.of_d] using mapDegree_dDegree f n)

/-- The source quotient functor using exactly `obj`, `πDegree`, and `mapDegree`.
The earlier coproduct presentation remains available through `functor`. -/
def degreeComplexFunctor : CosimplicialObject A ⥤ CochainComplex A ℕ where
  obj := degreeComplex
  map := degreeComplexMap
  map_id U := by
    ext n
    exact mapDegree_id U n
  map_comp f g := by
    ext n
    exact mapDegree_comp f g n

/-- All front terms of the alternating differential vanish in the next degreewise quotient. -/
theorem alternating_comp_πDegree (U : CosimplicialObject A) (n : ℕ) :
    AlternatingCofaceMapComplex.objD U n ≫ πDegree U (n + 1) =
      ((-1 : ℤ) ^ (n + 1) • U.δ (Fin.last (n + 1))) ≫ πDegree U (n + 1) := by
  change (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • U.δ i) ≫ πDegree U (n + 1) = _
  rw [Preadditive.sum_comp, Fin.sum_univ_castSucc]
  simp only [Preadditive.zsmul_comp, coface_comp_πDegree, smul_zero,
    Finset.sum_const_zero, zero_add, Fin.val_last]

/-- Projection from the alternating coface complex to the degreewise source quotient complex. -/
def πComplex (U : CosimplicialObject A) :
    (alternatingCofaceMapComplex A).obj U ⟶ degreeComplex U :=
  CochainComplex.ofHom (πDegree U) (fun n => by
    simpa only [degreeComplex, alternatingCofaceMapComplex,
      AlternatingCofaceMapComplex.obj, CochainComplex.of_d] using
      (differential_factors U n).trans (alternating_comp_πDegree U n).symm)

@[simp] theorem πComplex_f (U : CosimplicialObject A) (n : ℕ) :
    (πComplex U).f n = πDegree U n := rfl

/-- Naturality of the projection onto the source quotient complex. -/
def πComplexNatTrans : alternatingCofaceMapComplex A ⟶ degreeComplexFunctor where
  app := πComplex
  naturality U V f := by
    ext n
    exact (πDegree_mapDegree f n).symm

end sourceNormalizedCochainComplex

end CategoryTheory.CosimplicialObject

/-! Independent image-inclusion quotient API; existing live owners are preserved. -/
namespace CategoryTheory.CosimplicialObject.DoldKan.sourceNormalized

set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable [HasFiniteCoproducts A] [HasImages A] [HasCokernels A]

/-- The source quotient: degree zero is unchanged, and positive degrees are actual cokernels
of the first-coface image inclusion. -/
def obj (U : CosimplicialObject A) : ℕ → A
  | 0 => U.obj ⦋0⦌
  | n + 1 => cokernel (sourceDegenerate.ι U n)

/-- The source quotient projection in each degree. -/
def π (U : CosimplicialObject A) : (n : ℕ) → U.obj ⦋n⦌ ⟶ obj U n
  | 0 => 𝟙 _
  | n + 1 => cokernel.π (sourceDegenerate.ι U n)

instance π_epi (U : CosimplicialObject A) (n : ℕ) : Epi (π U n) := by
  cases n with
  | zero =>
    refine ⟨fun g h w => ?_⟩
    simpa only [π, Category.id_comp] using w
  | succ n =>
    exact ⟨fun _ _ h => coequalizer.hom_ext h⟩

@[simp] theorem obj_zero (U : CosimplicialObject A) : obj U 0 = U.obj ⦋0⦌ := rfl

@[simp] theorem π_zero (U : CosimplicialObject A) : π U 0 = 𝟙 _ := rfl

/-- Positive-degree source quotients use the image inclusion itself as cokernel owner. -/
theorem obj_succ (U : CosimplicialObject A) (n : ℕ) :
    obj U (n + 1) = cokernel (sourceDegenerate.ι U n) := rfl

@[reassoc (attr := simp)]
theorem ι_comp_π (U : CosimplicialObject A) (n : ℕ) :
    sourceDegenerate.ι U n ≫ π U (n + 1) = 0 := cokernel.condition _

/-- Every first coface vanishes in the source quotient. -/
@[reassoc (attr := simp)]
theorem δ_comp_π (U : CosimplicialObject A) (n : ℕ) (i : Fin (n + 1)) :
    U.δ i.castSucc ≫ π U (n + 1) = 0 := by
  rw [← sourceDegenerate.coface_ι U n i, Category.assoc, ι_comp_π, comp_zero]

/-- The precise degreewise relations imposed by the source quotient. -/
def KillsCofaces (U : CosimplicialObject A) :
    (n : ℕ) → {T : A} → (U.obj ⦋n⦌ ⟶ T) → Prop
  | 0, _, _ => True
  | n + 1, _, f => ∀ i : Fin (n + 1), U.δ i.castSucc ≫ f = 0

@[ext] theorem hom_ext (U : CosimplicialObject A) (n : ℕ) {T : A}
    {f g : obj U n ⟶ T} (h : π U n ≫ f = π U n ≫ g) : f = g :=
  (cancel_epi (π U n)).1 h

variable [HasEqualizers A]

/-- Descent through the source quotient, specified by the first-coface relations. -/
def desc (U : CosimplicialObject A) : (n : ℕ) → {T : A} →
    (f : U.obj ⦋n⦌ ⟶ T) → KillsCofaces U n f → (obj U n ⟶ T)
  | 0, _, f, _ => f
  | n + 1, _, f, h => cokernel.desc (sourceDegenerate.ι U n) f
      ((sourceDegenerate.ι_comp_eq_zero_iff U n f).2 h)

@[reassoc (attr := simp)]
theorem π_desc (U : CosimplicialObject A) (n : ℕ) {T : A}
    (f : U.obj ⦋n⦌ ⟶ T) (h : KillsCofaces U n f) :
    π U n ≫ desc U n f h = f := by
  cases n
  · exact Category.id_comp _
  · exact cokernel.π_desc _ _ _

/-- The signed last coface used by the source differential. -/
def lastCoface (U : CosimplicialObject A) (n : ℕ) : U.obj ⦋n⦌ ⟶ U.obj ⦋n + 1⦌ :=
  (-1 : ℤ) ^ (n + 1) • U.δ (Fin.last (n + 1))

omit [HasEqualizers A] in
/-- The signed last coface respects the first-coface relations. -/
theorem lastCoface_kills (U : CosimplicialObject A) (n : ℕ) :
    KillsCofaces U n (lastCoface U n ≫ π U (n + 1)) := by
  cases n with
  | zero => trivial
  | succ n =>
    intro i
    simp only [lastCoface, Preadditive.comp_zsmul, ← Category.assoc,
      Preadditive.zsmul_comp]
    have h := U.δ_comp_δ (i := i.castSucc) (j := Fin.last (n + 1)) (Fin.le_last _)
    rw [show (Fin.last (n + 1)).succ = Fin.last (n + 2) from rfl] at h
    rw [h, Category.assoc, δ_comp_π U (n + 1) i.castSucc, comp_zero, smul_zero]

/-- The differential is a genuine cokernel descent of the signed last coface. -/
def d (U : CosimplicialObject A) (n : ℕ) : obj U n ⟶ obj U (n + 1) :=
  desc U n (lastCoface U n ≫ π U (n + 1)) (lastCoface_kills U n)

/-- The source differential has exactly the sign prescribed in Stacks 019I. -/
@[reassoc (attr := simp)]
theorem π_d (U : CosimplicialObject A) (n : ℕ) :
    π U n ≫ d U n =
      ((-1 : ℤ) ^ (n + 1) • U.δ (Fin.last (n + 1))) ≫ π U (n + 1) :=
  π_desc U n _ _

/-- Two successive source differentials compose to zero by the coface identity. -/
theorem d_comp_d (U : CosimplicialObject A) (n : ℕ) :
    d U n ≫ d U (n + 1) = 0 := by
  apply hom_ext U n
  rw [← Category.assoc, π_d, Category.assoc, π_d]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, ← Category.assoc]
  have h : U.δ (Fin.last (n + 1)) ≫ U.δ (Fin.last (n + 2)) =
      U.δ (Fin.last (n + 1)) ≫ U.δ (Fin.last (n + 1)).castSucc :=
    (U.δ_comp_δ_self (i := Fin.last (n + 1))).symm
  rw [h]
  simp only [Category.assoc, δ_comp_π, comp_zero, smul_zero]

/-- The source normalized cochain complex, with no transported projector in its data. -/
def complex (U : CosimplicialObject A) : CochainComplex A ℕ :=
  CochainComplex.of (obj U) (d U) (d_comp_d U)

@[simp] theorem complex_X (U : CosimplicialObject A) (n : ℕ) :
    (complex U).X n = obj U n := rfl

@[simp] theorem complex_d (U : CosimplicialObject A) (n : ℕ) :
    (complex U).d n (n + 1) = d U n := CochainComplex.of_d _ _ _

omit [HasEqualizers A] in
/-- The alternating sum reduces to its signed final term after the source quotient. -/
theorem alternating_comp_π (U : CosimplicialObject A) (n : ℕ) :
    AlternatingCofaceMapComplex.objD U n ≫ π U (n + 1) =
      lastCoface U n ≫ π U (n + 1) := by
  simp [AlternatingCofaceMapComplex.objD, Preadditive.sum_comp,
    Fin.sum_univ_castSucc, lastCoface]

/-- The source quotient is a morphism of complexes from the alternating coface complex. -/
def projection (U : CosimplicialObject A) :
    (alternatingCofaceMapComplex A).obj U ⟶ complex U :=
  CochainComplex.ofHom (π U) (fun n => by
    simpa only [alternatingCofaceMapComplex, complex,
      AlternatingCofaceMapComplex.obj, CochainComplex.of_d] using
      (π_d U n).trans (alternating_comp_π U n).symm)

@[simp] theorem projection_f (U : CosimplicialObject A) (n : ℕ) :
    (projection U).f n = π U n := rfl

omit [HasEqualizers A] in
/-- Cosimplicial maps carry the source relations to source relations. -/
theorem map_kills {U V : CosimplicialObject A} (f : U ⟶ V) (n : ℕ) :
    KillsCofaces U n (f.app ⦋n⦌ ≫ π V n) := by
  cases n with
  | zero => trivial
  | succ n =>
    intro i
    rw [← Category.assoc, CosimplicialObject.δ_naturality, Category.assoc, δ_comp_π, comp_zero]

/-- The induced degreewise map of source quotients is a cokernel descent. -/
def map {U V : CosimplicialObject A} (f : U ⟶ V) (n : ℕ) : obj U n ⟶ obj V n :=
  desc U n (f.app ⦋n⦌ ≫ π V n) (map_kills f n)

@[reassoc (attr := simp)]
theorem π_map {U V : CosimplicialObject A} (f : U ⟶ V) (n : ℕ) :
    π U n ≫ map f n = f.app ⦋n⦌ ≫ π V n := π_desc U n _ _

omit [HasFiniteCoproducts A] [HasImages A] [HasEqualizers A] [HasCokernels A] in
/-- The signed final coface is natural in the cosimplicial object. -/
theorem lastCoface_naturality {U V : CosimplicialObject A} (f : U ⟶ V) (n : ℕ) :
    f.app ⦋n⦌ ≫ lastCoface V n = lastCoface U n ≫ f.app ⦋n + 1⦌ := by
  simp only [lastCoface, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  congr 1
  exact (f.naturality (SimplexCategory.δ (Fin.last (n + 1)))).symm

/-- The degreewise source quotient maps commute with the signed final-coface differential. -/
theorem map_d {U V : CosimplicialObject A} (f : U ⟶ V) (n : ℕ) :
    map f n ≫ d V n = d U n ≫ map f (n + 1) := by
  apply hom_ext U n
  calc
    π U n ≫ (map f n ≫ d V n) =
        f.app ⦋n⦌ ≫ (lastCoface V n ≫ π V (n + 1)) := by
      rw [← Category.assoc, π_map, Category.assoc, π_d]
      rfl
    _ = lastCoface U n ≫ (f.app ⦋n + 1⦌ ≫ π V (n + 1)) := by
      rw [← Category.assoc, lastCoface_naturality, Category.assoc]
    _ = π U n ≫ (d U n ≫ map f (n + 1)) := by
      symm
      rw [← Category.assoc, π_d, Category.assoc, π_map]
      rfl

/-- The functorial map between source normalized complexes. -/
def complexMap {U V : CosimplicialObject A} (f : U ⟶ V) : complex U ⟶ complex V :=
  CochainComplex.ofHom (map f) (fun n => by simpa only [complex, CochainComplex.of_d] using map_d f n)

/-- The source normalized quotient functor, independent of the historical transported quotient.
-/
def functor : CosimplicialObject A ⥤ CochainComplex A ℕ where
  obj := complex
  map := complexMap
  map_id U := by
    ext n
    apply hom_ext U n
    change π U n ≫ map (𝟙 U) n = π U n ≫ 𝟙 _
    rw [π_map]
    change (𝟙 _) ≫ π U n = π U n ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  map_comp f g := by
    ext n
    apply hom_ext _ n
    change π _ n ≫ map (f ≫ g) n = π _ n ≫ (map f n ≫ map g n)
    rw [π_map]
    change (f.app ⦋n⦌ ≫ g.app ⦋n⦌) ≫ π _ n = π _ n ≫ (map f n ≫ map g n)
    rw [Category.assoc, ← π_map g n, ← Category.assoc, ← π_map f n, Category.assoc]

/-- The source quotient projections are natural in the cosimplicial object. -/
def projectionNatTrans : alternatingCofaceMapComplex A ⟶ functor where
  app := projection
  naturality U V f := by
    ext n
    exact (π_map f n).symm

/-- In degree one the source quotient is canonically the cokernel of the first coface. Both
maps are explicit cokernel descents; no invertibility assertion supplies data. -/
def degreeOneIso (U : CosimplicialObject A) : obj U 1 ≅ cokernel (U.δ (0 : Fin 2)) where
  hom := desc U 1 (cokernel.π (U.δ (0 : Fin 2))) (by
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact cokernel.condition _)
  inv := cokernel.desc (U.δ (0 : Fin 2)) (π U 1) (δ_comp_π U 0 0)
  hom_inv_id := by
    apply hom_ext U 1
    simp only [← Category.assoc, π_desc, cokernel.π_desc, Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi (cokernel.π (U.δ (0 : Fin 2)))).1
    simp only [← Category.assoc, cokernel.π_desc, π_desc, Category.comp_id]

@[reassoc (attr := simp)]
theorem π_degreeOneIso_hom (U : CosimplicialObject A) :
    π U 1 ≫ (degreeOneIso U).hom = cokernel.π (U.δ (0 : Fin 2)) := by
  dsimp only [degreeOneIso]
  exact π_desc U 1 _ _

/-- Descend a cochain map through the actual source quotient in every degree. -/
def descChain (U : CosimplicialObject A) {K : CochainComplex A ℕ}
    (f : (alternatingCofaceMapComplex A).obj U ⟶ K)
    (h : ∀ n, KillsCofaces U n (f.f n)) : complex U ⟶ K :=
  CochainComplex.ofHom (fun n => desc U n (f.f n) (h n)) (fun n => by
    apply (cancel_epi (π U n)).1
    change π U n ≫ (desc U n (f.f n) (h n) ≫ K.d n (n + 1)) =
      π U n ≫ ((complex U).d n (n + 1) ≫ desc U (n + 1) (f.f (n + 1)) (h (n + 1)))
    rw [← Category.assoc, π_desc, f.comm]
    rw [← Category.assoc, ← projection_f U n, (projection U).comm,
      Category.assoc, projection_f, π_desc])

@[reassoc (attr := simp)]
theorem projection_descChain (U : CosimplicialObject A) {K : CochainComplex A ℕ}
    (f : (alternatingCofaceMapComplex A).obj U ⟶ K)
    (h : ∀ n, KillsCofaces U n (f.f n)) :
    projection U ≫ descChain U f h = f := by
  ext n
  exact π_desc U n _ _

instance projection_epi (U : CosimplicialObject A) : Epi (projection U) where
  left_cancellation f g h := by
    ext n
    exact hom_ext U n (HomologicalComplex.congr_hom h n)

@[ext] theorem chain_hom_ext (U : CosimplicialObject A) {K : CochainComplex A ℕ}
    {f g : complex U ⟶ K} (h : projection U ≫ f = projection U ≫ g) : f = g :=
  (cancel_epi (projection U)).1 h

end CategoryTheory.CosimplicialObject.DoldKan.sourceNormalized

namespace CategoryTheory.CosimplicialObject.DoldKan.sourceNormalized

variable {A : Type u} [Category.{v} A] [Abelian A]

set_option backward.isDefEq.respectTransparency false

/-- The first-coface-map quotient imposes exactly the source relations. -/
theorem cofaceQuotient_kills (U : CosimplicialObject A) (n : ℕ) :
    KillsCofaces U n ((sourceNormalizedCochainComplex.quotientMap U).f n) := by
  cases n with
  | zero => trivial
  | succ n =>
    intro i
    exact sourceNormalizedCochainComplex.δ_comp_π U n i

/-- Compare the image-inclusion quotient with the quotient of the actual coface map. -/
def toCofaceQuotient (U : CosimplicialObject A) :
    complex U ⟶ sourceNormalizedCochainComplex.complex U :=
  descChain U (sourceNormalizedCochainComplex.quotientMap U) (cofaceQuotient_kills U)

@[reassoc (attr := simp)] theorem projection_toCofaceQuotient (U : CosimplicialObject A) :
    projection U ≫ toCofaceQuotient U = sourceNormalizedCochainComplex.quotientMap U :=
  projection_descChain U _ _

/-- The image-inclusion projection annihilates the coface map itself. -/
theorem cofaceMap_comp_projection (U : CosimplicialObject A) (n : ℕ) :
    sourceDegenerateCochains.cofaceMap U n ≫ π U (n + 1) = 0 := by
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc, sourceDegenerateCochains.ι_cofaceMap]
  simpa only [sourceDegenerateCochains.coface_eq_δ, comp_zero] using δ_comp_π U n i

/-- Inverse components, specified directly by the cokernel universal property. -/
def fromCofaceQuotientX (U : CosimplicialObject A) :
    (n : ℕ) → sourceNormalizedCochainComplex.X U n ⟶ obj U n
  | 0 => 𝟙 _
  | n + 1 => cokernel.desc _ (π U (n + 1)) (cofaceMap_comp_projection U n)

@[reassoc (attr := simp)] theorem π_fromCofaceQuotientX (U : CosimplicialObject A) (n : ℕ) :
    sourceNormalizedCochainComplex.π U n ≫ fromCofaceQuotientX U n = π U n := by
  cases n with
  | zero => simp [fromCofaceQuotientX]
  | succ n => exact cokernel.π_desc _ _ _

/-- The inverse comparison respects the differentials because both quotient maps are
cochain maps from the same alternating complex. -/
def fromCofaceQuotient (U : CosimplicialObject A) :
    sourceNormalizedCochainComplex.complex U ⟶ complex U :=
  CochainComplex.ofHom (fromCofaceQuotientX U) (fun n => by
    apply (cancel_epi (sourceNormalizedCochainComplex.π U n)).1
    change sourceNormalizedCochainComplex.π U n ≫
      (fromCofaceQuotientX U n ≫ (complex U).d n (n + 1)) =
      sourceNormalizedCochainComplex.π U n ≫
        ((sourceNormalizedCochainComplex.complex U).d n (n + 1) ≫
          fromCofaceQuotientX U (n + 1))
    rw [← Category.assoc, π_fromCofaceQuotientX, ← projection_f U n, (projection U).comm]
    rw [← Category.assoc,
      show sourceNormalizedCochainComplex.π U n =
        (sourceNormalizedCochainComplex.quotientMap U).f n from rfl,
      (sourceNormalizedCochainComplex.quotientMap U).comm, Category.assoc]
    exact congrArg (_ ≫ ·) (π_fromCofaceQuotientX U (n + 1)).symm)

@[reassoc (attr := simp)] theorem quotientMap_fromCofaceQuotient (U : CosimplicialObject A) :
    sourceNormalizedCochainComplex.quotientMap U ≫ fromCofaceQuotient U = projection U := by
  ext n
  exact π_fromCofaceQuotientX U n

/-- The two actual first-coface cokernels are canonically isomorphic. Neither object is
identified definitionally with the other, and both directions are explicit descents. -/
def cofaceQuotientIso (U : CosimplicialObject A) :
    complex U ≅ sourceNormalizedCochainComplex.complex U where
  hom := toCofaceQuotient U
  inv := fromCofaceQuotient U
  hom_inv_id := by
    apply chain_hom_ext U
    simp only [← Category.assoc, projection_toCofaceQuotient,
      quotientMap_fromCofaceQuotient, Category.comp_id]
  inv_hom_id := by
    ext n
    apply (cancel_epi (sourceNormalizedCochainComplex.π U n)).1
    exact HomologicalComplex.congr_hom (by
      rw [← Category.assoc, quotientMap_fromCofaceQuotient,
        projection_toCofaceQuotient, Category.comp_id] :
      sourceNormalizedCochainComplex.quotientMap U ≫
        (fromCofaceQuotient U ≫ toCofaceQuotient U) =
      sourceNormalizedCochainComplex.quotientMap U ≫ 𝟙 _) n

@[reassoc (attr := simp)] theorem projection_cofaceQuotientIso_hom (U : CosimplicialObject A) :
    projection U ≫ (cofaceQuotientIso U).hom = sourceNormalizedCochainComplex.quotientMap U :=
  projection_toCofaceQuotient U

@[reassoc] theorem cofaceQuotientIso_naturality {U V : CosimplicialObject A} (f : U ⟶ V) :
    functor.map f ≫ (cofaceQuotientIso V).hom =
      (cofaceQuotientIso U).hom ≫ sourceNormalizedCochainComplex.functor.map f := by
  apply chain_hom_ext U
  have hp : (alternatingCofaceMapComplex A).map f ≫ projection V =
      projection U ≫ functor.map f := (projectionNatTrans (A := A)).naturality f
  rw [← Category.assoc, ← hp]
  simp only [Category.assoc, projection_cofaceQuotientIso_hom]
  rw [← Category.assoc, projection_cofaceQuotientIso_hom]
  exact (sourceNormalizedCochainComplex.quotientNatTrans (A := A)).naturality f

/-- The comparison of the two first-coface presentations is natural. -/
def cofaceQuotientNatIso : functor (A := A) ≅ sourceNormalizedCochainComplex.functor :=
  NatIso.ofComponents cofaceQuotientIso (fun f => cofaceQuotientIso_naturality f)

end CategoryTheory.CosimplicialObject.DoldKan.sourceNormalized
