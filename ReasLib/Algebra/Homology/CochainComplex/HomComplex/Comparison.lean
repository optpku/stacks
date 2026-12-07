module

public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Cohomology
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Module
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology
public import ReasLib.CategoryTheory.Preadditive.HomCongr
public import ReasLib.CategoryTheory.Shift.ShiftedHom.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison of module-valued and standard Hom complexes

For an `R`-linear category, the enriched Hom complex is naturally `ModuleCat R`-valued.
Forgetting its scalar action gives Mathlib's standard `AddCommGrpCat`-valued `HomComplex`.
This file owns that chain-level identification, its induced homology comparison, and the
canonical linear equivalence with shifted morphisms in the homotopy category.
@stack 0GWQ
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory ComplexShape HomotopyCategory
open CategoryTheory.CochainComplex

namespace CochainComplex.HomComplex.Module

variable (R : Type w) [CommRing R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

/-- The module-valued Hom complex after forgetting its `R`-module structure degreewise. -/
@[stacks 0A8H "forgotten module-valued Hom complex"]
abbrev forgetComplex (M N : CochainComplex C ℤ) :
    CochainComplex AddCommGrpCat ℤ :=
  ((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapHomologicalComplex (up ℤ)).obj
    (moduleComplex R M N)

/-- The map of enriched Hom complexes after forgetting the scalar action. -/
@[stacks 0GWQ "functoriality of the forgotten module-valued Hom complex"]
def forgetMap {M₁ M₂ N₁ N₂ : CochainComplex C ℤ}
    (f : M₂ ⟶ M₁) (g : N₁ ⟶ N₂) :
    forgetComplex R M₁ N₁ ⟶ forgetComplex R M₂ N₂ :=
  ((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapHomologicalComplex (up ℤ)).map
    (map R f g)

/-- The forgotten enriched Hom-complex map preserves identities. -/
@[simp]
theorem forgetMap_id (M N : CochainComplex C ℤ) :
    forgetMap R (𝟙 M) (𝟙 N) = 𝟙 (forgetComplex R M N) := by
  unfold forgetMap
  rw [map_id]
  exact ((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapHomologicalComplex (up ℤ)).map_id _

/-- The forgotten enriched Hom-complex map preserves composition with the source variance
reversed. -/
theorem forgetMap_comp
    {M₁ M₂ M₃ N₁ N₂ N₃ : CochainComplex C ℤ}
    (f : M₂ ⟶ M₁) (f' : M₃ ⟶ M₂) (g : N₁ ⟶ N₂) (g' : N₂ ⟶ N₃) :
    forgetMap R (f' ≫ f) (g ≫ g') =
      forgetMap R f g ≫ forgetMap R f' g' := by
  simp only [forgetMap, map_comp, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Identity components commute with the differentials of the forgotten enriched Hom complex
and Mathlib's standard Hom complex. -/
theorem complexIso_comm (M N : CochainComplex C ℤ) :
    ∀ i j, (up ℤ).Rel i j →
      (𝟙 ((forgetComplex R M N).X i)) ≫ (HomComplex M N).d i j =
        (forgetComplex R M N).d i j ≫ 𝟙 ((HomComplex M N).X j) := by
  intro i j hij
  obtain rfl : i + 1 = j := hij
  simp only [Category.id_comp, Functor.mapHomologicalComplex_obj_d,
    DifferentialGradedCategory.homComplex_X, moduleComplex_d, ModuleCat.forget₂_map,
    ConcreteCategory.hom_ofHom]
  ext z
  rfl

/-- Forgetting the scalar action on the module-valued Hom complex canonically recovers
Mathlib's standard Hom complex. -/
@[stacks 0A8H "module-valued Hom complex agrees with Mathlib HomComplex"]
noncomputable def complexIso (M N : CochainComplex C ℤ) :
    forgetComplex R M N ≅ HomComplex M N :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (complexIso_comm R M N)

/-- The forward chain-level comparison is the identity in every degree. -/
@[simp]
theorem complexIso_hom_f (M N : CochainComplex C ℤ) (n : ℤ) :
    (complexIso R M N).hom.f n = 𝟙 _ := rfl

/-- The inverse chain-level comparison is the identity in every degree. -/
@[simp]
theorem complexIso_inv_f (M N : CochainComplex C ℤ) (n : ℤ) :
    (complexIso R M N).inv.f n = 𝟙 _ := rfl

/-- The chain-level comparison is contravariantly natural in the source and covariantly
natural in the target. -/
@[stacks 0A8H "naturality of the module-valued Hom-complex comparison"]
theorem complexIso_naturality
    {M₁ M₂ N₁ N₂ : CochainComplex C ℤ} (f : M₂ ⟶ M₁) (g : N₁ ⟶ N₂) :
    forgetMap R f g ≫ (complexIso R M₂ N₂).hom =
      (complexIso R M₁ N₁).hom ≫ homComplexPrecomp f ≫ homComplexPostcomp g := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro z
  change ((map R f g).f n).hom z =
    ((Cochain.ofHom f).comp z (zero_add n)).comp (Cochain.ofHom g) (add_zero n)
  exact map_f_apply R f g n z

/-- The canonical comparison from enriched Hom-complex homology to Mathlib Hom-complex
homology. -/
@[stacks 0A8L "module-valued and standard Hom-complex cohomology comparison"]
noncomputable def homologyIso (M N : CochainComplex C ℤ) (n : ℤ) :
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).obj
        ((moduleComplex R M N).homology n) ≅
      (HomComplex M N).homology n :=
  ((moduleComplex R M N).mapHomologyIso
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) n).symm ≪≫
    HomologicalComplex.homologyMapIso (complexIso R M N) n

/-- The additive equivalence underlying the comparison of the two Hom-complex homology
objects. -/
@[stacks 0A8L "module-valued and standard Hom-complex cohomology equivalence"]
noncomputable def homologyAddEquiv (M N : CochainComplex C ℤ) (n : ℤ) :
    (moduleComplex R M N).homology n ≃+
      (HomComplex M N).homology n :=
  (homologyIso R M N n).addCommGroupIsoToAddEquiv

/-- Module-valued Hom-complex cohomology is canonically additively equivalent to morphisms
into a shifted complex in the homotopy category. -/
@[stacks 0A8L "module-valued Hom-complex cohomology as homotopy Hom"]
noncomputable def homologyHomAddEquiv (M N : CochainComplex C ℤ) (n : ℤ) :
    (moduleComplex R M N).homology n ≃+
      ((HomotopyCategory.quotient C (up ℤ)).obj M ⟶
        (HomotopyCategory.quotient C (up ℤ)).obj (N⟦n⟧)) :=
  (homologyAddEquiv R M N n).trans
    (CochainComplex.HomComplex.homologyHomAddEquiv M N n)

section

variable {R}

/- Compute the existing comparison on cocycle representatives, using the actual module
kernel and homology projections. These maps retain the existing homology owner. -/

private def cyclesLift (M N : CochainComplex C ℤ) (n : ℤ) :
    Cocycle M N n →ₗ[R] ((moduleComplex R M N).sc n).moduleCatLeftHomologyData.K where
  toFun z := ⟨(z : Cochain M N n), by
    change ((moduleComplex R M N).d n ((ComplexShape.up ℤ).next n)).hom
      (z : Cochain M N n) = 0
    rw [(ComplexShape.up ℤ).next_eq'
      (show (ComplexShape.up ℤ).Rel n (n + 1) by simp), moduleComplex_d]
    exact Cocycle.δ_eq_zero z _⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private def cycleClass (M N : CochainComplex C ℤ) (n : ℤ) :
    Cocycle M N n →ₗ[R] (moduleComplex R M N).homology n :=
  (((moduleComplex R M N).sc n).homologyπ).hom.comp
    ((((moduleComplex R M N).sc n).moduleCatCyclesIso.inv).hom.comp (cyclesLift M N n))

set_option backward.isDefEq.respectTransparency false in
private theorem homologyHomAddEquiv_cycleClass
    (M N : CochainComplex C ℤ) (n : ℤ) (z : Cocycle M N n) :
    homologyHomAddEquiv R M N n (cycleClass M N n z) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (Cocycle.equivHomShift.symm z) := by
  let F := forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}
  let S := (moduleComplex R M N).sc n
  let h := S.moduleCatLeftHomologyData
  let h' := leftHomologyData M N n
  let φ := (HomologicalComplex.shortComplexFunctor AddCommGrpCat (ComplexShape.up ℤ) n).map
    (complexIso R M N).hom
  let γ := ShortComplex.cyclesMap' φ (h.map F) h'
  let α : F.obj h.K ⟶ h'.H :=
    F.map (S.moduleCatCyclesIso.inv ≫ S.homologyπ) ≫
      (S.mapHomologyIso F).inv ≫ ShortComplex.homologyMap φ ≫ h'.homologyIso.hom
  have hcancel : F.map h.homologyIso.inv ≫ F.map h.homologyIso.hom = 𝟙 _ := by
    rw [← F.map_comp, h.homologyIso.inv_hom_id, F.map_id]
  have ha : α = γ ≫ h'.π := by
    dsimp only [α]
    rw [ShortComplex.moduleCatCyclesIso_inv_π, F.map_comp, h.mapHomologyIso_eq F]
    simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Category.assoc]
    erw [← Category.assoc (F.map h.homologyIso.inv) (F.map h.homologyIso.hom),
      hcancel, Category.id_comp]
    rw [ShortComplex.LeftHomologyData.leftHomologyIso_inv_naturality_assoc φ (h.map F) h']
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact ShortComplex.leftHomologyπ_naturality' φ (h.map F) h'
  let z' : F.obj h.K := ⟨(z : Cochain M N n), by
    change ((moduleComplex R M N).d n ((ComplexShape.up ℤ).next n)).hom
      (z : Cochain M N n) = 0
    rw [(ComplexShape.up ℤ).next_eq'
      (show (ComplexShape.up ℤ).Rel n (n + 1) by simp), moduleComplex_d]
    exact Cocycle.δ_eq_zero z _⟩
  let zγ : Cocycle M N n := γ z'
  have hz : γ z' = z := by
    change zγ = z
    apply Cocycle.ext
    have hc := ConcreteCategory.congr_hom (ShortComplex.cyclesMap'_i φ (h.map F) h') z'
    change (zγ : Cochain M N n) = (z : Cochain M N n) at hc
    exact hc
  change CohomologyClass.homAddEquiv (α z') = _
  rw [ha]
  change CohomologyClass.homAddEquiv (CohomologyClass.mk (γ z')) = _
  rw [hz]
  rfl

private theorem cycleClass_surjective (M N : CochainComplex C ℤ) (n : ℤ) :
    Function.Surjective (cycleClass (R := R) M N n) := by
  intro x
  let S := (moduleComplex R M N).sc n
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).1 inferInstance x
  let k := S.moduleCatCyclesIso.hom y
  let z : Cocycle M N n := ⟨k.val, by
    have hk := k.property
    change ((moduleComplex R M N).d n ((ComplexShape.up ℤ).next n)).hom k.val = 0 at hk
    rw [(ComplexShape.up ℤ).next_eq'
      (show (ComplexShape.up ℤ).Rel n (n + 1) by simp), moduleComplex_d] at hk
    exact hk⟩
  refine ⟨z, ?_⟩
  have hz : cyclesLift (R := R) M N n z = k := Subtype.ext rfl
  change S.homologyπ (S.moduleCatCyclesIso.inv (cyclesLift M N n z)) = S.homologyπ y
  rw [hz]
  have hi : S.moduleCatCyclesIso.inv (S.moduleCatCyclesIso.hom y) = y :=
    ConcreteCategory.congr_hom S.moduleCatCyclesIso.hom_inv_id y
  exact congrArg S.homologyπ hi

private theorem equivHomShift_symm_smul
    (M N : CochainComplex C ℤ) (n : ℤ) (r : R) (z : Cocycle M N n) :
    Cocycle.equivHomShift.symm (r • z) = r • Cocycle.equivHomShift.symm z := by
  simp only [Cocycle.equivHomShift_symm_apply]
  ext p
  simp [Cocycle.homOf, Cocycle.rightShift_coe, Cocycle.coe_smul, Cochain.rightShift_smul]

/-- The canonical additive Hom-cohomology comparison respects the chosen scalars. -/
theorem homologyHomAddEquiv_smul (M N : CochainComplex C ℤ) (n : ℤ) (r : R)
    (x : (moduleComplex R M N).homology n) :
    homologyHomAddEquiv R M N n (r • x) =
      r • homologyHomAddEquiv R M N n x := by
  obtain ⟨z, rfl⟩ := cycleClass_surjective (R := R) M N n x
  rw [← (cycleClass (R := R) M N n).map_smul r z,
    homologyHomAddEquiv_cycleClass, homologyHomAddEquiv_cycleClass,
    equivHomShift_symm_smul, Functor.map_smul]

private theorem cyclesLift_inv_i (M N : CochainComplex C ℤ) (n : ℤ) (z : Cocycle M N n) :
    ((moduleComplex R M N).sc n).iCycles
        (((moduleComplex R M N).sc n).moduleCatCyclesIso.inv (cyclesLift M N n z)) =
      (z : Cochain M N n) :=
  ConcreteCategory.congr_hom ((moduleComplex R M N).sc n).moduleCatCyclesIso_inv_iCycles
    (cyclesLift M N n z)

private theorem cycleClass_map
    {M₁ M₂ N₁ N₂ : CochainComplex C ℤ} (f : M₂ ⟶ M₁) (g : N₁ ⟶ N₂)
    (n : ℤ) (z : Cocycle M₁ N₁ n) :
    HomologicalComplex.homologyMap (map R f g) n (cycleClass M₁ N₁ n z) =
      cycleClass M₂ N₂ n ((z.precomp f).postcomp g) := by
  let S₁ := (moduleComplex R M₁ N₁).sc n
  let S₂ := (moduleComplex R M₂ N₂).sc n
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.up ℤ) n).map
    (map R f g)
  let a := S₁.moduleCatCyclesIso.inv (cyclesLift M₁ N₁ n z)
  have hc : ShortComplex.cyclesMap φ a =
      S₂.moduleCatCyclesIso.inv (cyclesLift M₂ N₂ n ((z.precomp f).postcomp g)) := by
    apply (ModuleCat.mono_iff_injective S₂.iCycles).1 inferInstance
    have hi := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φ) a
    change S₂.iCycles (ShortComplex.cyclesMap φ a) =
      ((map R f g).f n).hom (S₁.iCycles a) at hi
    change S₂.iCycles (ShortComplex.cyclesMap φ a) = _
    erw [cyclesLift_inv_i] at hi ⊢
    rw [map_f_apply] at hi
    exact hi
  have hn := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality φ) a
  change HomologicalComplex.homologyMap (map R f g) n (cycleClass M₁ N₁ n z) =
    S₂.homologyπ (ShortComplex.cyclesMap φ a) at hn
  rw [hc] at hn
  exact hn

/-- The canonical additive Hom-cohomology comparison is natural in both complexes. -/
theorem homologyHomAddEquiv_naturality {M₁ M₂ N₁ N₂ : CochainComplex C ℤ} (f : M₂ ⟶ M₁) (g : N₁ ⟶ N₂)
    (n : ℤ) (x : (moduleComplex R M₁ N₁).homology n) :
    homologyHomAddEquiv R M₂ N₂ n
        (HomologicalComplex.homologyMap (map R f g) n x) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f ≫
        homologyHomAddEquiv R M₁ N₁ n x ≫
          (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (g⟦n⟧') := by
  obtain ⟨z, rfl⟩ := cycleClass_surjective (R := R) M₁ N₁ n x
  rw [cycleClass_map, homologyHomAddEquiv_cycleClass, homologyHomAddEquiv_cycleClass]
  simp only [Cocycle.equivHomShift_symm_postcomp, Cocycle.equivHomShift_symm_precomp,
    Functor.map_comp, Category.assoc]

end

/-- Module-valued Hom-complex cohomology is canonically linearly equivalent to shifted
morphisms in the homotopy category. -/
@[stacks 0A8L "module-valued Hom-complex cohomology as shifted homotopy Hom"]
noncomputable def homologyHomLinearEquiv (M N : CochainComplex C ℤ) (n : ℤ) :
    (moduleComplex R M N).homology n ≃ₗ[R]
      ((HomotopyCategory.quotient C (up ℤ)).obj M ⟶
        (HomotopyCategory.quotient C (up ℤ)).obj (N⟦n⟧)) where
  toAddEquiv := homologyHomAddEquiv R M N n
  map_smul' r x := homologyHomAddEquiv_smul (R := R) M N n r x

/-- The canonical linear equivalence factors through the comparison with Mathlib Hom-complex
homology. -/
@[simp]
theorem homologyHomLinearEquiv_apply (M N : CochainComplex C ℤ) (n : ℤ)
    (x : (moduleComplex R M N).homology n) :
    homologyHomLinearEquiv R M N n x =
      CochainComplex.HomComplex.homologyHomAddEquiv M N n
        (homologyAddEquiv R M N n x) := rfl

/-- The homology comparison is natural in both variables of the enriched Hom complex. -/
@[stacks 0A8L "naturality of the module-valued Hom-complex cohomology comparison"]
theorem homologyAddEquiv_naturality
    {M₁ M₂ N₁ N₂ : CochainComplex C ℤ} (f : M₂ ⟶ M₁) (g : N₁ ⟶ N₂)
    (n : ℤ) (x : (moduleComplex R M₁ N₁).homology n) :
    homologyAddEquiv R M₂ N₂ n
        (HomologicalComplex.homologyMap (map R f g) n x) =
      HomologicalComplex.homologyMap
        (homComplexPrecomp f ≫ homComplexPostcomp g) n
        (homologyAddEquiv R M₁ N₁ n x) := by
  let F := forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}
  have hn := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat R) (up ℤ) n).map (map R f g)) F
  change F.map (HomologicalComplex.homologyMap (map R f g) n) ≫
      ((moduleComplex R M₂ N₂).mapHomologyIso F n).inv =
    ((moduleComplex R M₁ N₁).mapHomologyIso F n).inv ≫
      HomologicalComplex.homologyMap (forgetMap R f g) n at hn
  change (F.map (HomologicalComplex.homologyMap (map R f g) n) ≫
      (homologyIso R M₂ N₂ n).hom) x =
    ((homologyIso R M₁ N₁ n).hom ≫
      HomologicalComplex.homologyMap (homComplexPrecomp f ≫ homComplexPostcomp g) n) x
  apply congrArg (fun k : F.obj ((moduleComplex R M₁ N₁).homology n) ⟶
    (HomComplex M₂ N₂).homology n => k x)
  change F.map (HomologicalComplex.homologyMap (map R f g) n) ≫
      (((moduleComplex R M₂ N₂).mapHomologyIso F n).inv ≫
        HomologicalComplex.homologyMap (complexIso R M₂ N₂).hom n) =
    (((moduleComplex R M₁ N₁).mapHomologyIso F n).inv ≫
      HomologicalComplex.homologyMap (complexIso R M₁ N₁).hom n) ≫
        HomologicalComplex.homologyMap (homComplexPrecomp f ≫ homComplexPostcomp g) n
  rw [← Category.assoc, hn, Category.assoc,
    ← HomologicalComplex.homologyMap_comp, complexIso_naturality]
  simp only [HomologicalComplex.homologyMap_comp, Category.assoc]

/-- The shifted-Hom equivalence is contravariantly natural in the source complex. -/
@[stacks 0A8L "source naturality of enriched Hom-complex cohomology"]
theorem homologyHomLinearEquiv_naturality_source
    {M₁ M₂ N : CochainComplex C ℤ} (f : M₂ ⟶ M₁) (n : ℤ)
    (x : (moduleComplex R M₁ N).homology n) :
    homologyHomLinearEquiv R M₂ N n
        (HomologicalComplex.homologyMap (map R f (𝟙 N)) n x) =
      (HomotopyCategory.quotient C (up ℤ)).map f ≫
        homologyHomLinearEquiv R M₁ N n x := by
  simpa [homologyHomAddEquiv] using
    homologyHomAddEquiv_naturality (R := R) f (𝟙 N) n x

/-- The shifted-Hom equivalence is covariantly natural in the target complex. -/
@[stacks 0A8L "target naturality of enriched Hom-complex cohomology"]
theorem homologyHomLinearEquiv_naturality_target
    {M N₁ N₂ : CochainComplex C ℤ} (g : N₁ ⟶ N₂) (n : ℤ)
    (x : (moduleComplex R M N₁).homology n) :
    homologyHomLinearEquiv R M N₂ n
        (HomologicalComplex.homologyMap (map R (𝟙 M) g) n x) =
      homologyHomLinearEquiv R M N₁ n x ≫
        (HomotopyCategory.quotient C (up ℤ)).map (g⟦n⟧') := by
  simpa [homologyHomAddEquiv] using
    homologyHomAddEquiv_naturality (R := R) (𝟙 M) g n x

/-- The shifted-Hom equivalence intertwines the full two-variable Hom-complex map with
precomposition and shifted postcomposition. -/
theorem homologyHomLinearEquiv_naturality
    {M₁ M₂ N₁ N₂ : CochainComplex C ℤ} (f : M₂ ⟶ M₁) (g : N₁ ⟶ N₂)
    (n : ℤ) (x : (moduleComplex R M₁ N₁).homology n) :
    homologyHomLinearEquiv R M₂ N₂ n
        (HomologicalComplex.homologyMap (map R f g) n x) =
      (HomotopyCategory.quotient C (up ℤ)).map f ≫
        homologyHomLinearEquiv R M₁ N₁ n x ≫
          (HomotopyCategory.quotient C (up ℤ)).map (g⟦n⟧') :=
  homologyHomAddEquiv_naturality (R := R) f g n x

namespace HomologyHom

/-- Degree-`n` cohomology of the module-valued Hom complex as a bifunctor. -/
@[stacks 0A8L "module-valued Hom-complex cohomology bifunctor"]
noncomputable def bifunctor (n : ℤ) :
    (CochainComplex C ℤ)ᵒᵖ × CochainComplex C ℤ ⥤ ModuleCat.{v} R :=
  CochainComplex.HomComplex.bifunctor R ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (up ℤ) n

/-- The cohomology bifunctor evaluates to the expected enriched Hom-complex cohomology. -/
@[simp]
theorem bifunctor_obj (n : ℤ)
    (X : (CochainComplex C ℤ)ᵒᵖ × CochainComplex C ℤ) :
    (bifunctor R n).obj X = (moduleComplex R X.1.unop X.2).homology n := rfl

/-- The cohomology bifunctor acts by the map on homology induced by the two-variable
Hom-complex map. -/
@[simp]
theorem bifunctor_map (n : ℤ)
    {X Y : (CochainComplex C ℤ)ᵒᵖ × CochainComplex C ℤ} (f : X ⟶ Y) :
    (bifunctor R n).map f =
      HomologicalComplex.homologyMap
        (CochainComplex.HomComplex.map R f.1.unop f.2) n := rfl

/-- The quotient functor's shift comparison identifies morphisms into the quotient of a shifted
complex with shifted morphisms between the quotient objects, additively. -/
@[stacks 0A8L "additive quotient-shift comparison"]
noncomputable def quotientShiftAddEquiv
    (M N : CochainComplex C ℤ) (n : ℤ) :
    ((HomotopyCategory.quotient C (up ℤ)).obj M ⟶
        (HomotopyCategory.quotient C (up ℤ)).obj (N⟦n⟧)) ≃+
      ShiftedHom ((HomotopyCategory.quotient C (up ℤ)).obj M)
        ((HomotopyCategory.quotient C (up ℤ)).obj N) n :=
  Iso.homCongrAddEquiv (Iso.refl _)
    (((HomotopyCategory.quotient C (up ℤ)).commShiftIso n).app N)

/-- The additive quotient-shift comparison sends a morphism by postcomposition with the forward
shift comparison. -/
@[simp]
theorem quotientShiftAddEquiv_apply (M N : CochainComplex C ℤ) (n : ℤ)
    (f : (HomotopyCategory.quotient C (up ℤ)).obj M ⟶
      (HomotopyCategory.quotient C (up ℤ)).obj (N⟦n⟧)) :
    quotientShiftAddEquiv M N n f =
      f ≫ ((HomotopyCategory.quotient C (up ℤ)).commShiftIso n).hom.app N := by
  change (CategoryTheory.Linear.homCongr ℤ (Iso.refl _) _ ) f = _
  rw [CategoryTheory.Linear.homCongr_apply]
  simp only [Iso.refl_inv, Category.id_comp, Iso.app_hom]
  rfl

/-- The quotient functor's shift comparison as the canonical linear congruence on Hom modules. -/
@[stacks 0A8L "linear quotient-shift comparison"]
noncomputable def quotientShiftLinearEquiv
    (M N : CochainComplex C ℤ) (n : ℤ) :
    ((HomotopyCategory.quotient C (up ℤ)).obj M ⟶
        (HomotopyCategory.quotient C (up ℤ)).obj (N⟦n⟧)) ≃ₗ[R]
      ShiftedHom ((HomotopyCategory.quotient C (up ℤ)).obj M)
        ((HomotopyCategory.quotient C (up ℤ)).obj N) n :=
  CategoryTheory.Linear.homCongr R (Iso.refl _)
    (((HomotopyCategory.quotient C (up ℤ)).commShiftIso n).app N)

/-- The linear quotient-shift comparison has the same forward map as its additive form. -/
@[simp]
theorem quotientShiftLinearEquiv_apply (M N : CochainComplex C ℤ) (n : ℤ)
    (f : (HomotopyCategory.quotient C (up ℤ)).obj M ⟶
      (HomotopyCategory.quotient C (up ℤ)).obj (N⟦n⟧)) :
    quotientShiftLinearEquiv R M N n f = quotientShiftAddEquiv M N n f := by
  change (CategoryTheory.Linear.homCongr R (Iso.refl _) _) f =
    (CategoryTheory.Linear.homCongr ℤ (Iso.refl _) _) f
  rw [CategoryTheory.Linear.homCongr_apply, CategoryTheory.Linear.homCongr_apply]

/-- The inverse linear quotient-shift comparison postcomposes with the inverse shift
comparison. -/
@[simp]
theorem quotientShiftLinearEquiv_symm_apply (M N : CochainComplex C ℤ) (n : ℤ)
    (f : ShiftedHom ((HomotopyCategory.quotient C (up ℤ)).obj M)
      ((HomotopyCategory.quotient C (up ℤ)).obj N) n) :
    (quotientShiftLinearEquiv R M N n).symm f =
      f ≫ ((HomotopyCategory.quotient C (up ℤ)).commShiftIso n).inv.app N := by
  change (CategoryTheory.Linear.homCongr R (Iso.refl _) _).symm f = _
  rw [CategoryTheory.Linear.homCongr_symm_apply]
  simp only [Iso.refl_hom, Category.id_comp, Iso.app_inv]
  rfl

/-- Shifted morphisms between the homotopy images of two strict complexes, as a bifunctor. -/
@[stacks 0A8L "shifted homotopy Hom bifunctor on strict complexes"]
noncomputable def shiftedBifunctor (n : ℤ) :
    (CochainComplex C ℤ)ᵒᵖ × CochainComplex C ℤ ⥤ ModuleCat.{v} R :=
  ((HomotopyCategory.quotient C (up ℤ)).op.prod
      (HomotopyCategory.quotient C (up ℤ))) ⋙
    Functor.uncurry.obj
      (ShiftedHom.linearCoyoneda R (HomotopyCategory C (up ℤ)) n)

/-- The shifted-Hom bifunctor evaluates to the expected shifted morphism module. -/
@[simp]
theorem shiftedBifunctor_obj (n : ℤ)
    (X : (CochainComplex C ℤ)ᵒᵖ × CochainComplex C ℤ) :
    (shiftedBifunctor R n).obj X =
      ModuleCat.of R
        (ShiftedHom ((HomotopyCategory.quotient C (up ℤ)).obj X.1.unop)
          ((HomotopyCategory.quotient C (up ℤ)).obj X.2) n) := rfl

/-- The objectwise linear representation of enriched Hom-complex cohomology by shifted
homotopy morphisms. -/
@[stacks 0A8L "enriched Hom-cohomology linear representation"]
noncomputable def linearEquiv (M N : CochainComplex C ℤ) (n : ℤ) :
    (moduleComplex R M N).homology n ≃ₗ[R]
      ShiftedHom ((HomotopyCategory.quotient C (up ℤ)).obj M)
        ((HomotopyCategory.quotient C (up ℤ)).obj N) n :=
  (homologyHomLinearEquiv R M N n).trans
    (quotientShiftLinearEquiv R M N n)

/-- The enriched Hom-cohomology representation first uses the unshifted Hom comparison and then
the quotient functor's shift comparison. -/
@[simp]
theorem linearEquiv_apply (M N : CochainComplex C ℤ) (n : ℤ)
    (x : (moduleComplex R M N).homology n) :
    linearEquiv R M N n x =
      quotientShiftLinearEquiv R M N n (homologyHomLinearEquiv R M N n x) := rfl

/-- The objectwise Hom-cohomology equivalences commute with the full two-variable functorial
action. -/
theorem naturality (n : ℤ)
    {X Y : (CochainComplex C ℤ)ᵒᵖ × CochainComplex C ℤ} (f : X ⟶ Y) :
    (bifunctor R n).map f ≫
        (linearEquiv R Y.1.unop Y.2 n).toModuleIso.hom =
      (linearEquiv R X.1.unop X.2 n).toModuleIso.hom ≫
        (shiftedBifunctor R n).map f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change linearEquiv R Y.1.unop Y.2 n
      (HomologicalComplex.homologyMap (map R f.1.unop f.2) n x) =
    ((HomotopyCategory.quotient C (up ℤ)).map f.1.unop ≫
      linearEquiv R X.1.unop X.2 n x) ≫
        ((HomotopyCategory.quotient C (up ℤ)).map f.2)⟦n⟧'
  simp only [linearEquiv, LinearEquiv.trans_apply, quotientShiftLinearEquiv,
    CategoryTheory.Linear.homCongr_apply, Iso.refl_inv, Category.id_comp]
  rw [homologyHomLinearEquiv_naturality]
  simp only [Category.assoc, Iso.app_hom, Functor.commShiftIso_hom_naturality]

/-- Module-valued Hom-complex cohomology is naturally isomorphic, in both variables, to
shifted morphisms in the homotopy category. -/
@[stacks 0A8L "natural enriched Hom-cohomology representation"]
noncomputable def iso (n : ℤ) :
    bifunctor (C := C) R n ≅ shiftedBifunctor (C := C) R n :=
  NatIso.ofComponents
    (fun (X : (CochainComplex C ℤ)ᵒᵖ × CochainComplex C ℤ) ↦
      (linearEquiv R X.1.unop X.2 n).toModuleIso)
    (fun {_ _} f ↦ naturality R n f)

/-- The natural Hom-cohomology comparison has the canonical linear equivalence as each
component. -/
@[simp]
theorem iso_app (n : ℤ)
    (X : (CochainComplex C ℤ)ᵒᵖ × CochainComplex C ℤ) :
    (iso (C := C) R n).app X =
      (linearEquiv R X.1.unop X.2 n).toModuleIso := rfl

end HomologyHom

end CochainComplex.HomComplex.Module
