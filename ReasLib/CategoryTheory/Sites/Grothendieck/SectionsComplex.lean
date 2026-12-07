module

public import Mathlib.Algebra.Homology.Embedding.Connect
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import ReasLib.CategoryTheory.Sites.Grothendieck.IntegerResolution

/-!
# Hom cochain complex of `g_{n!} ℤ` on a fiberwise simplicial site

Applying `Hom(-, G)` to the simplicial resolution
`n ↦ g_{n!} ℤ` on the total Grothendieck construction yields a cosimplicial
abelian group, an unaugmented cochain complex, and the extended ℤ-indexed complex with
`Hom(ℤ, G)` in degree `-1`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor AlgebraicTopology
open HomologicalComplex
open scoped Simplicial

noncomputable section

universe u v w

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable [IsFiberwiseSite F J]
variable [∀ n, (ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)]
variable [∀ n, (ι F (op n)).IsCocontinuous (J (op n)).toGrothendieck (topology F J)]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology F J) (Type w)]
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, ∀ P : (F.obj n)ᵒᵖ ⥤ Type w, (ι F n).op.HasPointwiseRightKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]
variable [HasSheafify (topology F J) AddCommGrpCat.{w}]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
    (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]

/-- The cosimplicial abelian group `n ↦ Hom(g_{n!} ℤ, G)` obtained by applying
`Hom(-, G)` to `fiberLowerShriekConstant`. -/
def fiberHomCosimplicial (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    CosimplicialObject AddCommGrpCat.{max u w} :=
  (fiberLowerShriekConstant F J).rightOp ⋙ preadditiveYoneda.obj G

/-- Degree `n` of `fiberHomCosimplicial` is the Hom group `Hom(g_{n!} ℤ, G)`. -/
theorem fiberHomCosimplicial_obj (G : Sheaf (topology F J) AddCommGrpCat.{w})
    (n : SimplexCategory) :
    (fiberHomCosimplicial F J G).obj n =
      (preadditiveYoneda.obj G).obj (op ((fiberLowerShriekConstant F J).obj (op n))) :=
  rfl

/-- Functoriality of `n ↦ Hom(g_{n!} ℤ, G)` in the abelian sheaf `G`. -/
def fiberHomCosimplicialFunctor :
    Sheaf (topology F J) AddCommGrpCat.{w} ⥤
      CosimplicialObject AddCommGrpCat.{max u w} :=
  preadditiveYoneda ⋙
    (Functor.whiskeringLeft _ _ _).obj (fiberLowerShriekConstant F J).rightOp

/-- The unaugmented cochain complex `Hom(g_{0!} ℤ, G) → Hom(g_{1!} ℤ, G) → ⋯`. -/
abbrev fiberSectionsComplex (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    CochainComplex AddCommGrpCat.{max u w} ℕ :=
  (alternatingCofaceMapComplex _).obj (fiberHomCosimplicial F J G)

/-- Degree `n` of `fiberSectionsComplex` is `Hom(g_{n!} ℤ, G)`. -/
theorem fiberSectionsComplex_X (G : Sheaf (topology F J) AddCommGrpCat.{w}) (n : ℕ) :
    (fiberSectionsComplex F J G).X n =
      (preadditiveYoneda.obj G).obj (op ((fiberLowerShriekConstant F J).obj (op ⦋n⦌))) :=
  rfl

/-- Differentials of `fiberSectionsComplex` are alternating sums of cofaces
`Hom(fiberFace i, G)`. -/
theorem fiberSectionsComplex_d_eq (G : Sheaf (topology F J) AddCommGrpCat.{w}) (n : ℕ) :
    (fiberSectionsComplex F J G).d n (n + 1) =
      ∑ i : Fin (n + 2),
        (-1 : ℤ) ^ (i : ℕ) • (preadditiveYoneda.obj G).map (fiberFace F J n i).op :=
  by
    dsimp [fiberSectionsComplex, alternatingCofaceMapComplex,
      AlternatingCofaceMapComplex.obj, CochainComplex.of,
      AlternatingCofaceMapComplex.objD, fiberHomCosimplicial, fiberFace]
    rw [CochainComplex.of_d]
    simp only [AlternatingCofaceMapComplex.objD]
    apply Finset.sum_congr rfl
    intro i hi
    rfl

/-- The Hom group `Hom(ℤ, G)` of morphisms from the constant integer sheaf on
the total fiberwise site. -/
def fiberSectionsTotal (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    AddCommGrpCat.{max u w} :=
  (preadditiveYoneda.obj G).obj (op (constantIntegerSheaf (topology F J)))

/-- `fiberSectionsTotal` is the preadditive Yoneda value at the constant sheaf `ℤ`. -/
theorem fiberSectionsTotal_eq (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    fiberSectionsTotal F J G =
      (preadditiveYoneda.obj G).obj (op (constantIntegerSheaf (topology F J))) :=
  rfl

/-- The Hom group `Hom(g_{n!} ℤ, G)` in degree `n`. -/
def fiberSectionsStage (G : Sheaf (topology F J) AddCommGrpCat.{w})
    (n : SimplexCategory) : AddCommGrpCat.{max u w} :=
  (fiberHomCosimplicial F J G).obj n

/-- `fiberSectionsStage` recovers the corresponding object of `fiberHomCosimplicial`. -/
theorem fiberSectionsStage_eq (G : Sheaf (topology F J) AddCommGrpCat.{w})
    (n : SimplexCategory) :
    fiberSectionsStage F J G n =
      (preadditiveYoneda.obj G).obj (op ((fiberLowerShriekConstant F J).obj (op n))) :=
  rfl

/-- Adjunction identification `Hom(g_{n!} ℤ, G) ≃ Hom(ℤ_n, G_n)`. -/
def fiberSectionsStage_addEquivRestrict (G : Sheaf (topology F J) AddCommGrpCat.{w})
    (n : SimplexCategory) :
    ((fiberLowerShriekConstant F J).obj (op n) ⟶ G) ≃+
      (fiberConstantInteger F J n ⟶ (fiberRestrict F J AddCommGrpCat.{w} n).obj G) where
  toEquiv :=
    (fiberAbelianLowerShriek_adjunction F J n).homEquiv (fiberConstantInteger F J n) G
  map_add' := by
    intro f g
    change
      (fiberAbelianLowerShriek_adjunction F J n).homEquiv
          (fiberConstantInteger F J n) G (f + g) =
        (fiberAbelianLowerShriek_adjunction F J n).homEquiv
            (fiberConstantInteger F J n) G f +
          (fiberAbelianLowerShriek_adjunction F J n).homEquiv
            (fiberConstantInteger F J n) G g
    exact Adjunction.homAddEquiv_add (fiberAbelianLowerShriek_adjunction F J n)
      (fiberConstantInteger F J n) G f g

/-- The coaugmentation `Hom(ℤ, G) ⟶ Hom(g_{0!} ℤ, G)`, dual to the degree-zero
component of `fiberAugmentation`. -/
def fiberSectionsCoaugmentation (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    fiberSectionsTotal F J G ⟶ (fiberSectionsComplex F J G).X 0 :=
  (preadditiveYoneda.obj G).map ((fiberAugmentation F J).f 0).op

/-- The coaugmentation is Hom of the simplicial augmentation at `⦋0⦌`. -/
theorem fiberSectionsCoaugmentation_eq (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    fiberSectionsCoaugmentation F J G =
      (preadditiveYoneda.obj G).map ((fiberAugmented F J).hom.app (op ⦋0⦌)).op :=
  by
    unfold fiberSectionsCoaugmentation
    rw [fiberAugmentation_f_zero]
    rfl

/-- The coaugmentation equalizes the first coface differential. -/
theorem fiberSectionsCoaugmentation_comp_d
    (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    fiberSectionsCoaugmentation F J G ≫ (fiberSectionsComplex F J G).d 0 1 = 0 :=
  by
    rw [fiberSectionsCoaugmentation_eq, fiberSectionsComplex_d_eq]
    change
      (preadditiveYoneda.obj G).map (fiberAugmented_hom_app F J (op ⦋0⦌)).op ≫
          (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
            (preadditiveYoneda.obj G).map (fiberFace F J 0 i).op) = 0
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    rw [Preadditive.comp_add]
    have hface :
        (preadditiveYoneda.obj G).map (fiberAugmented_hom_app F J (op ⦋0⦌)).op ≫
            (preadditiveYoneda.obj G).map (fiberFace F J 0 (1 : Fin 2)).op =
          (preadditiveYoneda.obj G).map (fiberAugmented_hom_app F J (op ⦋0⦌)).op ≫
            (preadditiveYoneda.obj G).map (fiberFace F J 0 (0 : Fin 2)).op := by
      rw [← (preadditiveYoneda.obj G).map_comp, ← (preadditiveYoneda.obj G).map_comp]
      change
        (preadditiveYoneda.obj G).map
            ((fiberLowerShriekConstant F J).map (SimplexCategory.δ (1 : Fin 2)).op ≫
              fiberAugmented_hom_app F J (op ⦋0⦌)).op =
          (preadditiveYoneda.obj G).map
            ((fiberLowerShriekConstant F J).map (SimplexCategory.δ (0 : Fin 2)).op ≫
              fiberAugmented_hom_app F J (op ⦋0⦌)).op
      have hnat := fiberAugmented_hom_naturality F J
        (f := (SimplexCategory.δ (1 : Fin 2)).op)
      have hnat0 := fiberAugmented_hom_naturality F J
        (f := (SimplexCategory.δ (0 : Fin 2)).op)
      change
        (fiberLowerShriekConstant F J).map (SimplexCategory.δ (1 : Fin 2)).op ≫
            fiberAugmented_hom_app F J (op ⦋0⦌) =
          fiberAugmented_hom_app F J (op ⦋1⦌) ≫
            ((SimplicialObject.const _).obj
              (constantIntegerSheaf (topology F J))).map (SimplexCategory.δ (1 : Fin 2)).op at hnat
      change
        (fiberLowerShriekConstant F J).map (SimplexCategory.δ (0 : Fin 2)).op ≫
            fiberAugmented_hom_app F J (op ⦋0⦌) =
          fiberAugmented_hom_app F J (op ⦋1⦌) ≫
            ((SimplicialObject.const _).obj
              (constantIntegerSheaf (topology F J))).map (SimplexCategory.δ (0 : Fin 2)).op at hnat0
      rw [hnat, hnat0]
      simp
    rw [Preadditive.comp_neg, hface]
    simp

/-- The connecting differential `Hom(ℤ, G) ⟶ Hom(g_{0!} ℤ, G)` from
`single₀ Hom(ℤ, G)` into the unaugmented Hom cochain. -/
def fiberSectionsConnect_d₀ (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    ((ChainComplex.single₀ _).obj (fiberSectionsTotal F J G)).X 0 ⟶
      (fiberSectionsComplex F J G).X 0 :=
  fiberSectionsCoaugmentation F J G

/-- The connecting differential is the coaugmentation `Hom(ℤ, G) ⟶ Hom(g_{0!} ℤ, G)`. -/
theorem fiberSectionsConnect_d₀_eq (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    fiberSectionsConnect_d₀ F J G = fiberSectionsCoaugmentation F J G :=
  rfl

/-- The connecting differential annihilates the outgoing differential of
`single₀ Hom(ℤ, G)`. -/
theorem fiberSectionsConnect_comp_d₀ (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    ((ChainComplex.single₀ _).obj (fiberSectionsTotal F J G)).d 1 0 ≫
      fiberSectionsConnect_d₀ F J G = 0 :=
  by
    change 0 ≫ fiberSectionsCoaugmentation F J G = 0
    rw [zero_comp]

/-- The connecting differential equalizes the first coface of the unaugmented Hom cochain. -/
theorem fiberSectionsConnect_d₀_comp (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    fiberSectionsConnect_d₀ F J G ≫ (fiberSectionsComplex F J G).d 0 1 = 0 :=
  by
    unfold fiberSectionsConnect_d₀
    exact fiberSectionsCoaugmentation_comp_d F J G

/-- Connecting data for the ℤ-indexed Hom cochain, with `Hom(ℤ, G)` in degree `-1`. -/
def fiberSectionsConnect (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    CochainComplex.ConnectData
      ((ChainComplex.single₀ _).obj (fiberSectionsTotal F J G))
      (fiberSectionsComplex F J G) where
  d₀ := fiberSectionsConnect_d₀ F J G
  comp_d₀ := fiberSectionsConnect_comp_d₀ F J G
  d₀_comp := fiberSectionsConnect_d₀_comp F J G

/-- The extended cochain complex with `Hom(ℤ, G)` in degree `-1` and
`Hom(g_{n!} ℤ, G)` in degree `n`. -/
def fiberSectionsExtended (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    CochainComplex AddCommGrpCat.{max u w} ℤ :=
  (fiberSectionsConnect F J G).cochainComplex

/-- Degree `-1` of the extended complex is `Hom(ℤ, G)`, equivalently `Γ(C_total, G)`. -/
theorem fiberSectionsExtended_X_negOne (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    (fiberSectionsExtended F J G).X (-1) = fiberSectionsTotal F J G :=
  rfl

/-- Nonnegative degrees of the extended complex recover the unaugmented Hom complex. -/
theorem fiberSectionsExtended_X_ofNat (G : Sheaf (topology F J) AddCommGrpCat.{w})
    (n : ℕ) :
    (fiberSectionsExtended F J G).X n = (fiberSectionsComplex F J G).X n :=
  rfl

/-- The differential out of degree `-1` is the coaugmentation. -/
theorem fiberSectionsExtended_d_negOne_zero
    (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    (fiberSectionsExtended F J G).d (-1) 0 = fiberSectionsConnect_d₀ F J G :=
  rfl

/-- The coaugmentation as a morphism from `Hom(ℤ, G)` concentrated in degree 0
to the unaugmented Hom complex. -/
def fiberSectionsAugmentation (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    (CochainComplex.single₀ _).obj (fiberSectionsTotal F J G) ⟶
      fiberSectionsComplex F J G :=
  (CochainComplex.fromSingle₀Equiv (fiberSectionsComplex F J G)
      (fiberSectionsTotal F J G)).symm
    ⟨fiberSectionsCoaugmentation F J G, fiberSectionsCoaugmentation_comp_d F J G⟩

/-- Functoriality of the unaugmented Hom cochain complex in the sheaf variable. -/
def fiberSectionsComplexFunctor :
    Sheaf (topology F J) AddCommGrpCat.{w} ⥤
      CochainComplex AddCommGrpCat.{max u w} ℕ :=
  fiberHomCosimplicialFunctor F J ⋙ alternatingCofaceMapComplex _

variable [HasSheafify (topology F J) (Type w)]

/-- The augmented section complex on the total fiberwise site is exact in degrees `-1` and `0`. -/
theorem fiberSectionsExtended_exactAt_negOne_zero
    (G : Sheaf (topology F J) AddCommGrpCat.{w})
    (n : ℤ) (hn : n = (-1 : ℤ) ∨ n = (0 : ℤ)) :
    (fiberSectionsExtended F J G).ExactAt n :=
  sorry

/-- The augmented section complex on the total fiberwise site is acyclic for injective coefficients. -/
theorem fiberSectionsExtended_acyclic_of_injective
    (G : Sheaf (topology F J) AddCommGrpCat.{w}) [Injective G] :
    (fiberSectionsExtended F J G).Acyclic :=
  sorry

end CategoryTheory.Grothendieck
