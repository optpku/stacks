module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommLocalHomComplex

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace LocalHomTargetComparison
variable {A R : Type (u + 1)} [CommRing A] [Ring R]
variable (h : A →+* R) (hc : ∀ (a : A) (r : R), h a * r = r * h a)
variable (Y : Scheme.{u})
variable [Y.smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable (L : ChainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R)) ℕ)
variable {J K : CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)) ℕ}
variable (g : J ⟶ K)

/-- Postcompose each actual finite-diagonal local Hom with the specified
target-complex component. This reuses Kuhn's objects, maps and differential. -/
def degreeMap (n : ℕ) : NoncommLocalHomComplex.degree h hc Y L J n ⟶
    NoncommLocalHomComplex.degree h hc Y L K n :=
  NoncommLocalHomComplex.lift h hc Y L K n (fun i ↦
    NoncommLocalHomComplex.projection h hc Y L J n i ≫
      NoncommLocalHom.postcomp h hc Y (g.f (n - i.val)))

/-- Read one coordinate of the specified degree map. -/
@[simp, reassoc] theorem degreeMap_projection (n : ℕ) (i : Fin (n + 1)) :
    degreeMap h hc Y L g n ≫ NoncommLocalHomComplex.projection h hc Y L K n i =
      NoncommLocalHomComplex.projection h hc Y L J n i ≫
        NoncommLocalHom.postcomp h hc Y (g.f (n - i.val)) := by
  simp [degreeMap]

/-- The map on each ordinary target-Hom column is literal postcomposition. -/
def columnMap (i : ℕ) : NoncommLocalHomComplex.column h hc Y L J i ⟶
    NoncommLocalHomComplex.column h hc Y L K i where
  f j := NoncommLocalHom.postcomp h hc Y (g.f j)
  comm' j j' hj := by
    change j + 1 = j' at hj
    subst j'
    simp only [NoncommLocalHomComplex.column, CochainComplex.of_d]
    change (NoncommLocalHom.targetFunctor h hc Y (L.X i)).map _ ≫
      (NoncommLocalHom.targetFunctor h hc Y (L.X i)).map _ =
      (NoncommLocalHom.targetFunctor h hc Y (L.X i)).map _ ≫
        (NoncommLocalHom.targetFunctor h hc Y (L.X i)).map _
    rw [← Functor.map_comp, ← Functor.map_comp, g.comm]

set_option backward.isDefEq.respectTransparency false in
/-- The induced first-quadrant double-complex map. -/
def bicomplexNatMap : NoncommLocalHomComplex.bicomplexNat h hc Y L J ⟶
    NoncommLocalHomComplex.bicomplexNat h hc Y L K where
  f := columnMap h hc Y L g
  comm' i i' hi := by
    change i + 1 = i' at hi
    subst i'
    ext j : 1
    simp only [NoncommLocalHomComplex.bicomplexNat, CochainComplex.of_d,
      HomologicalComplex.comp_f, columnMap, NoncommLocalHomComplex.columnStep,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      NoncommLocalHomComplex.precomp_postcomp]

/-- Extend the same double-complex map by zero along both axes. -/
def bicomplexMap : NoncommLocalHomComplex.bicomplex h hc Y L J ⟶
    NoncommLocalHomComplex.bicomplex h hc Y L K :=
  HomologicalComplex.extendMap
    (((ComplexShape.embeddingUpNat.extendFunctor
      (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ))).mapHomologicalComplex
        (ComplexShape.up ℕ)).map (bicomplexNatMap h hc Y L g))
    ComplexShape.embeddingUpNat

/-- Postcomposition respects the explicit zero-filled coordinate insertions. -/
@[simp, reassoc] theorem inclusion_degreeMap (n : ℕ) (i : Fin (n + 1)) :
    NoncommLocalHomComplex.inclusion h hc Y L J n i ≫ degreeMap h hc Y L g n =
      NoncommLocalHom.postcomp h hc Y (g.f (n - i.val)) ≫
        NoncommLocalHomComplex.inclusion h hc Y L K n i := by
  apply NoncommLocalHomComplex.degree_hom_ext h hc Y L K
  intro j
  rw [Category.assoc, degreeMap_projection]
  by_cases hij : i = j
  · subst j
    rw [← Category.assoc, NoncommLocalHomComplex.inclusion_projection_self,
      Category.id_comp, Category.assoc,
      NoncommLocalHomComplex.inclusion_projection_self, Category.comp_id]
  · rw [← Category.assoc, NoncommLocalHomComplex.inclusion_projection_ne h hc Y L J n i j hij,
      zero_comp, Category.assoc,
      NoncommLocalHomComplex.inclusion_projection_ne h hc Y L K n i j hij, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- On a retained integer column, the double map is exactly the extended column map. -/
theorem integerColumnIso_naturality (i : ℕ) :
    (bicomplexMap h hc Y L g).f (i : ℤ) ≫
      (NoncommLocalHomComplex.integerColumnIso h hc Y L K i).hom =
    (NoncommLocalHomComplex.integerColumnIso h hc Y L J i).hom ≫
      HomologicalComplex.extendMap (columnMap h hc Y L g i) ComplexShape.embeddingUpNat := by
  dsimp only [bicomplexMap]
  erw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat (i := i) (i' := (i : ℤ)) rfl]
  simp [NoncommLocalHomComplex.integerColumnIso, bicomplexNatMap, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The specified bidegree identifications carry the standard double map to g. -/
theorem bidegreeIso_naturality (i j : ℕ) :
    ((bicomplexMap h hc Y L g).f (i : ℤ)).f (j : ℤ) ≫
      (NoncommLocalHomComplex.bidegreeIso h hc Y L K i j).hom =
    (NoncommLocalHomComplex.bidegreeIso h hc Y L J i j).hom ≫
      NoncommLocalHom.postcomp h hc Y (g.f j) := by
  have hh := congrArg (fun f ↦ f.f (j : ℤ))
    (integerColumnIso_naturality h hc Y L g i)
  simp only [HomologicalComplex.comp_f] at hh
  simp only [NoncommLocalHomComplex.bidegreeIso, Iso.trans_hom, Functor.mapIso_hom,
    HomologicalComplex.eval_map]
  rw [← Category.assoc, hh, Category.assoc,
    HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat (i := j) (i' := (j : ℤ)) rfl]
  simp [columnMap, Category.assoc]

/-- Standard total.map on each retained diagonal summand. -/
@[simp, reassoc] theorem totalInsertion_map (n : ℕ) (i : Fin (n + 1)) :
    NoncommLocalHomComplex.totalInsertion h hc Y L J n i ≫
      (HomologicalComplex₂.total.map (bicomplexMap h hc Y L g) (ComplexShape.up ℤ)).f (n : ℤ) =
    NoncommLocalHom.postcomp h hc Y (g.f (n - i.val)) ≫
      NoncommLocalHomComplex.totalInsertion h hc Y L K n i := by
  unfold NoncommLocalHomComplex.totalInsertion
  rw [Category.assoc, HomologicalComplex₂.ιTotal_map]
  have he := bidegreeIso_naturality h hc Y L g i.val (n - i.val)
  have he' :
      (NoncommLocalHomComplex.bidegreeIso h hc Y L J i.val (n - i.val)).inv ≫
        ((bicomplexMap h hc Y L g).f (i.val : ℤ)).f ((n - i.val : ℕ) : ℤ) =
      NoncommLocalHom.postcomp h hc Y (g.f (n - i.val)) ≫
        (NoncommLocalHomComplex.bidegreeIso h hc Y L K i.val (n - i.val)).inv := by
    apply (cancel_mono (NoncommLocalHomComplex.bidegreeIso h hc Y L K
      i.val (n - i.val)).hom).1
    simp only [Category.assoc, he, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, he', Category.assoc]

/-- The actual degreeMap is conjugate to standard total.map by the explicit comparisons. -/
theorem totalToDegree_naturality (n : ℕ) :
    (HomologicalComplex₂.total.map (bicomplexMap h hc Y L g) (ComplexShape.up ℤ)).f (n : ℤ) ≫
      NoncommLocalHomComplex.totalToDegree h hc Y L K n =
    NoncommLocalHomComplex.totalToDegree h hc Y L J n ≫ degreeMap h hc Y L g n := by
  apply NoncommLocalHomComplex.total_source_ext h hc Y L J
  intro i
  simp only [← Category.assoc, totalInsertion_map,
    NoncommLocalHomComplex.totalInsertion_totalToDegree,
    Preadditive.zsmul_comp, inclusion_degreeMap]
  simp only [Category.assoc, NoncommLocalHomComplex.totalInsertion_totalToDegree,
    Preadditive.comp_zsmul]

/-- Postcomposition commutes with the finite Hom differential, by the explicit
comparison with the standard total map. -/
theorem degreeMap_d (n : ℕ) :
    degreeMap h hc Y L g n ≫ NoncommLocalHomComplex.differential h hc Y L K n =
      NoncommLocalHomComplex.differential h hc Y L J n ≫ degreeMap h hc Y L g (n + 1) := by
  apply (cancel_epi (NoncommLocalHomComplex.totalDegreeIso h hc Y L J n).hom).1
  change NoncommLocalHomComplex.totalToDegree h hc Y L J n ≫
      (degreeMap h hc Y L g n ≫ NoncommLocalHomComplex.differential h hc Y L K n) =
    NoncommLocalHomComplex.totalToDegree h hc Y L J n ≫
      (NoncommLocalHomComplex.differential h hc Y L J n ≫ degreeMap h hc Y L g (n + 1))
  rw [← Category.assoc, ← totalToDegree_naturality, Category.assoc,
    ← NoncommLocalHomComplex.totalToDegree_d, ← Category.assoc,
    HomologicalComplex.Hom.comm, Category.assoc, totalToDegree_naturality,
    ← Category.assoc, NoncommLocalHomComplex.totalToDegree_d, Category.assoc]

def map : NoncommLocalHomComplex.complex h hc Y L J ⟶
    NoncommLocalHomComplex.complex h hc Y L K where
  f := degreeMap h hc Y L g
  comm' n n' hn := by
    change n + 1 = n' at hn
    subst n'
    simpa only [NoncommLocalHomComplex.complex, CochainComplex.of_d] using
      degreeMap_d h hc Y L g n

def integerMap : NoncommLocalHomComplex.integerComplex h hc Y L J ⟶
    NoncommLocalHomComplex.integerComplex h hc Y L K :=
  HomologicalComplex.extendMap (map h hc Y L g) ComplexShape.embeddingUpNat

/-- Target postcomposition for the curve-degree source uses the actual even shift. -/
def shiftedMap : NoncommLocalHomComplex.shiftedComplex h hc Y L J ⟶
    NoncommLocalHomComplex.shiftedComplex h hc Y L K :=
  (shiftFunctor (CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ)) ℤ) (2 : ℤ)).map
    (integerMap h hc Y L g)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the fixed standard-total comparison at the level of integer complexes. -/
theorem totalIso_naturality :
    HomologicalComplex₂.total.map (bicomplexMap h hc Y L g) (ComplexShape.up ℤ) ≫
      (NoncommLocalHomComplex.totalIso h hc Y L K).hom =
    (NoncommLocalHomComplex.totalIso h hc Y L J).hom ≫ integerMap h hc Y L g := by
  ext p : 1
  change (HomologicalComplex₂.total.map (bicomplexMap h hc Y L g)
      (ComplexShape.up ℤ)).f p ≫
      (NoncommLocalHomComplex.integerTotalComponentIso h hc Y L K p).hom =
    (NoncommLocalHomComplex.integerTotalComponentIso h hc Y L J p).hom ≫
      (integerMap h hc Y L g).f p
  by_cases hp : 0 ≤ p
  · rcases (show ∃ n : ℕ, (n : ℤ) = p from ⟨p.toNat, by omega⟩) with ⟨n, rfl⟩
    simp only [NoncommLocalHomComplex.integerTotalComponentIso,
      show 0 ≤ (n : ℤ) by omega, dif_pos, Int.toNat_natCast,
      HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom,
      NoncommLocalHomComplex.totalDegreeIso, Category.id_comp]
    dsimp only [integerMap]
    erw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat
      (i := n) (i' := (n : ℤ)) rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, map]
    simpa only [NoncommLocalHomComplex.complex, Category.assoc] using
      congrArg (fun f ↦ f ≫ ((NoncommLocalHomComplex.complex h hc Y L K).extendXIso
        ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv)
        (totalToDegree_naturality h hc Y L g n)
  · exact (NoncommLocalHomComplex.total_negative h hc Y L J p (by omega)).eq_of_src _ _

end LocalHomTargetComparison
