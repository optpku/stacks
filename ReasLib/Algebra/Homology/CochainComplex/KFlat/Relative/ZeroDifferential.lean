module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Relative.Isomorphism
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim

/-!
# Zero differentials and relative K-flatness

In degree `n` the total complex is the coproduct, indexed by `j : ℤ`, of
`F (M.X (n - j)) (K.X j)`. When `K.d = 0`, its differential preserves this
index. Exactness therefore follows from exactness in the first variable and
exactness of these coproducts; no boundedness hypothesis is needed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u₁ v₁ u₂ v₂ u₃ v₃

namespace CochainComplex.RelativeZeroDifferential

variable {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} D]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Abelian D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms]
  [∀ X : C₁, (F.obj X).PreservesZeroMorphisms]
  (M : CochainComplex C₁ ℤ) (K : CochainComplex C₂ ℤ)
  [HasMapBifunctor M K F (ComplexShape.up ℤ)]

/-- The diagonal summands in total degree `n`, indexed by the second degree. -/
def diagonal (n : ℤ) : Discrete ℤ ⥤ D :=
  Discrete.functor (fun j => (F.obj (M.X (n - j))).obj (K.X j))

/-- The canonical inclusions of the diagonal summands into total degree `n`. -/
def diagonalCocone (n : ℤ) : Cocone (diagonal F M K n) where
  pt := (mapBifunctor M K F (ComplexShape.up ℤ)).X n
  ι := Discrete.natTrans (fun j =>
    ιMapBifunctor M K F (ComplexShape.up ℤ) (n - j.as) j.as n (by
      change n - j.as + j.as = n
      omega))

/-- The totalization's component is the coproduct of its diagonal summands.
This is proved using the universal property, rather than choosing a comparison iso. -/
def diagonalIsColimit (n : ℤ) : IsColimit (diagonalCocone F M K n) where
  desc s := mapBifunctorDesc (fun i j h => by
    have hi : i = n - j := by change i + j = n at h; omega
    subst i
    exact s.ι.app ⟨j⟩)
  fac s j := by
    dsimp [diagonalCocone, Discrete.natTrans]
    rw [ι_mapBifunctorDesc]
  uniq s f hf := by
    apply mapBifunctor.hom_ext
    intro i j h
    have hi : i = n - j := by change i + j = n at h; omega
    subst i
    simpa [diagonalCocone, diagonal, Discrete.natTrans] using hf ⟨j⟩

/-- With zero second differential, each diagonal summand maps to the summand
with the same second degree. This is the differential compatibility for the
componentwise coproduct comparison. -/
theorem diagonal_d (hK : ∀ i j, K.d i j = 0) (n j : ℤ) :
    (diagonalCocone F M K n).ι.app ⟨j⟩ ≫
        (mapBifunctor M K F (ComplexShape.up ℤ)).d n (n + 1) =
      (F.map (M.d (n - j) (n + 1 - j))).app (K.X j) ≫
        (diagonalCocone F M K (n + 1)).ι.app ⟨j⟩ := by
  dsimp [diagonalCocone, Discrete.natTrans]
  rw [mapBifunctor.d_eq, Preadditive.comp_add,
    mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq M K F (ComplexShape.up ℤ) (by change n - j + 1 = n + 1 - j; omega) j (n + 1)
      (by change n + 1 - j + j = n + 1; omega),
    mapBifunctor.d₂_eq' M K F (ComplexShape.up ℤ) (n - j) (i₂' := j + 1) (by rfl) (n + 1)]
  simp [hK, ComplexShape.ε₁]

/-- The short complex of diagonal summands at total degree `n`. -/
def diagonalShortComplex (n : ℤ) : ShortComplex (Discrete ℤ ⥤ D) :=
  ShortComplex.mk (X₁ := diagonal F M K (n - 1))
    (X₂ := diagonal F M K n) (X₃ := diagonal F M K (n + 1))
    (Discrete.natTrans (fun j => (F.map (M.d (n - 1 - j.as) (n - j.as))).app (K.X j.as)))
    (Discrete.natTrans (fun j => (F.map (M.d (n - j.as) (n + 1 - j.as))).app (K.X j.as)))
    (by
      ext j
      change (F.map (M.d (n - 1 - j.as) (n - j.as))).app (K.X j.as) ≫
        (F.map (M.d (n - j.as) (n + 1 - j.as))).app (K.X j.as) = 0
      rw [← NatTrans.comp_app, ← F.map_comp, M.d_comp_d, F.map_zero, zero_app])

/-- Exactness in the first variable and exact integer-indexed coproducts imply
acyclicity of the direct-sum totalization against a zero-differential complex. -/
theorem acyclic_mapBifunctor
    [HasCoproductsOfShape ℤ D] [HasExactColimitsOfShape (Discrete ℤ) D]
    (hF : ∀ j (S : ShortComplex C₁), S.Exact →
      (S.map (F.flip.obj (K.X j))).Exact)
    (hK : ∀ i j, K.d i j = 0) (hM : M.Acyclic) :
    (mapBifunctor M K F (ComplexShape.up ℤ)).Acyclic := by
  intro n
  let S := diagonalShortComplex F M K n
  have hS : S.Exact := by
    rw [S.exact_iff_isZero_homology]
    apply Functor.isZero
    intro j
    have hj : ((M.sc' (n - 1 - j.as) (n - j.as) (n + 1 - j.as)).map
        (F.flip.obj (K.X j.as))).Exact :=
      hF j.as _ ((M.exactAt_iff' (n - 1 - j.as) (n - j.as) (n + 1 - j.as) (by
        rw [CochainComplex.prev]; omega) (by
        rw [CochainComplex.next]; omega)).mp (hM (n - j.as)))
    have he : (S.map ((evaluation (Discrete ℤ) D).obj j)).Exact := by
      exact hj
    have hz := (ShortComplex.exact_iff_isZero_homology _).mp he
    exact IsZero.of_iso hz ((ShortComplex.homologyFunctorIso
      ((evaluation (Discrete ℤ) D).obj j)).app S).symm
  have hf (j : Discrete ℤ) :
      (diagonalCocone F M K (n - 1)).ι.app j ≫
        (mapBifunctor M K F (ComplexShape.up ℤ)).d (n - 1) n =
      S.f.app j ≫ (diagonalCocone F M K n).ι.app j := by
    have h := diagonal_d F M K hK (n - 1) j.as
    have hn : n - 1 + 1 = n := by omega
    rw [hn] at h
    exact h
  have hg (j : Discrete ℤ) :
      (diagonalCocone F M K n).ι.app j ≫
        (mapBifunctor M K F (ComplexShape.up ℤ)).d n (n + 1) =
      S.g.app j ≫ (diagonalCocone F M K (n + 1)).ι.app j :=
    diagonal_d F M K hK n j.as
  have ht := colim.exact_mapShortComplex hS
    (diagonalIsColimit F M K (n - 1)) (diagonalIsColimit F M K n)
    (diagonalIsColimit F M K (n + 1))
    ((mapBifunctor M K F (ComplexShape.up ℤ)).d (n - 1) n)
    ((mapBifunctor M K F (ComplexShape.up ℤ)).d n (n + 1)) hf hg
  exact ((mapBifunctor M K F (ComplexShape.up ℤ)).exactAt_iff' (n - 1) n (n + 1)
    (by simp only [CochainComplex.prev]) (by simp only [CochainComplex.next])).mpr ht

end CochainComplex.RelativeZeroDifferential

namespace CochainComplex.IsKFlatFor

open RelativeZeroDifferential

/-- A zero-differential complex is relatively K-flat if its terms give exact
first-variable functors and the target has exact integer-indexed coproducts. -/
theorem of_zeroDifferential
    {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃}
    [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} D]
    [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Abelian D]
    (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms]
    [∀ X : C₁, (F.obj X).PreservesZeroMorphisms]
    [HasCoproductsOfShape ℤ D] [HasExactColimitsOfShape (Discrete ℤ) D]
    (K : CochainComplex C₂ ℤ) (hK : ∀ i j, K.d i j = 0)
    (hF : ∀ j (S : ShortComplex C₁), S.Exact →
      (S.map (F.flip.obj (K.X j))).Exact) : K.IsKFlatFor F := by
  intro M inst hM
  exact RelativeZeroDifferential.acyclic_mapBifunctor F M K hF hK hM

end CochainComplex.IsKFlatFor
