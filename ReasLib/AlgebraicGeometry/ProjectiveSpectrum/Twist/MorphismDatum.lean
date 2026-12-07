module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.DegreeOpen
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.FromSections

/-!
# Morphism data for projective spectra

A positive-degree Veronese section map to the section ring of an invertible module determines
a morphism to a projective spectrum. This file packages such data and compares presentations
after passage to common multiples of their degrees.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u v

namespace AlgebraicGeometry.Proj

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- A positive-degree Veronese section map into the tensor-power section ring of an invertible
module, together with its grading and generation properties. -/
structure MorphismDatum (T : Scheme.{u}) where
  /-- The positive degree indexing the Veronese ring. -/
  degree : ℕ
  /-- Positivity of the Veronese degree. -/
  positive : 1 ≤ degree
  /-- The invertible module on the source scheme. -/
  lineBundle : T.Modules
  /-- Invertibility of the chosen module. -/
  lineBundle_invertible : Scheme.Modules.Invertible lineBundle
  /-- The homomorphism from the Veronese ring to the tensor-power section ring. -/
  sectionMap :
    GradedRing.Veronese 𝒜 degree →+* RingedSpace.GradedSections.ring lineBundle
  /-- The section map preserves the Veronese grading. -/
  preservesDegree :
    veroneseSectionMapPreservesDegree 𝒜 degree lineBundle sectionMap
  /-- The degree-one image of the section map generates the invertible module. -/
  generates :
    @veroneseDegreeOneImageGenerates A σ _ _ _ 𝒜 _ T degree lineBundle
      lineBundle_invertible sectionMap

namespace MorphismDatum

variable {T : Scheme.{u}}

/-- Construct a projective-spectrum morphism datum from a positive Veronese degree, an
invertible module, and a grading-preserving section map whose degree-one image generates. -/
def ofVeroneseSectionMap
    (degree : ℕ) (positive : 1 ≤ degree) (lineBundle : T.Modules)
    (lineBundle_invertible : Scheme.Modules.Invertible lineBundle)
    (sectionMap :
      GradedRing.Veronese 𝒜 degree →+* RingedSpace.GradedSections.ring lineBundle)
    (preservesDegree :
      veroneseSectionMapPreservesDegree 𝒜 degree lineBundle sectionMap)
    (generates :
      @veroneseDegreeOneImageGenerates A σ _ _ _ 𝒜 _ T degree lineBundle
        lineBundle_invertible sectionMap) :
    MorphismDatum 𝒜 T where
  degree := degree
  positive := positive
  lineBundle := lineBundle
  lineBundle_invertible := lineBundle_invertible
  sectionMap := sectionMap
  preservesDegree := preservesDegree
  generates := generates

/-- The positivity, invertibility, grading, and generation conditions carried by a
projective-spectrum morphism datum hold simultaneously. -/
theorem conditions_spec (tau : MorphismDatum 𝒜 T) :
    1 ≤ tau.degree ∧
      Scheme.Modules.Invertible tau.lineBundle ∧
      veroneseSectionMapPreservesDegree 𝒜 tau.degree tau.lineBundle tau.sectionMap ∧
      @veroneseDegreeOneImageGenerates A σ _ _ _ 𝒜 _ T tau.degree tau.lineBundle
        tau.lineBundle_invertible tau.sectionMap :=
  ⟨tau.positive, tau.lineBundle_invertible, tau.preservesDegree, tau.generates⟩

/-- Include a homogeneous piece of degree `m * n` into the Veronese ring at the component
`m * a`, where `n = a * tau.degree`. -/
noncomputable def commonMultipleInputMap
    (tau : MorphismDatum 𝒜 T) (n a : ℕ) (hn : n = a * tau.degree) (m : ℕ) :
    AddCommGrpCat.of (𝒜 (m * n)) ⟶ AddCommGrpCat.of (GradedRing.Veronese 𝒜 tau.degree) :=
  AddCommGrpCat.ofHom <|
    (DirectSum.of (fun k : ℕ ↦ (𝒜 (k * tau.degree) : Type u)) (m * a)).comp
      (AddEquiv.toAddMonoidHom <| AddEquiv.cast (M := fun i : ℕ ↦ (𝒜 i : Type u)) <|
        (congrArg (fun t : ℕ ↦ m * t) hn).trans (Nat.mul_assoc m a tau.degree).symm)

/-- Restrict a Veronese section map to one homogeneous degree at a common multiple and
transport its value to the corresponding tensor power of the powered line bundle. -/
noncomputable def commonMultipleDegreeMap
    (tau : MorphismDatum 𝒜 T) (n a : ℕ) (hn : n = a * tau.degree) (m : ℕ) :
    AddCommGrpCat.of (𝒜 (m * n)) ⟶
      AddCommGrpCat.of
        (RingedSpace.GradedSections.degree
          (RingedSpace.TensorPower.sheaf tau.lineBundle a) m) :=
  commonMultipleInputMap 𝒜 tau n a hn m ≫
    AddCommGrpCat.ofHom tau.sectionMap.toAddMonoidHom ≫
      AddCommGrpCat.ofHom
        (DirectSum.component ℤ ℕ
          (fun k : ℕ ↦ RingedSpace.GradedSections.degree tau.lineBundle k)
          (m * a)).toAddMonoidHom ≫
        Scheme.Modules.globalSectionsMap
          (RingedSpace.TensorPower.mulIso tau.lineBundle a m).inv

/-- A morphism to a projective spectrum is associated to a datum when it factors through the
datum's positive-degree open and the factorization is compatible with its section map. -/
def AssociatedTo (tau : MorphismDatum 𝒜 T) (phi : T ⟶ Proj 𝒜) : Prop :=
  ∃ phiDegree : T ⟶ (Proj.degreeOpen 𝒜 tau.degree).toScheme,
    phiDegree ≫ (Proj.degreeOpen 𝒜 tau.degree).ι = phi ∧
      @degreeOpenTwistCompatibility A σ _ _ _ 𝒜 _ T tau.degree tau.lineBundle
        tau.lineBundle_invertible tau.sectionMap phiDegree

/-- Association with a projective-spectrum morphism is characterized by a compatible
factorization through the datum's positive-degree open. -/
theorem associatedTo_iff (tau : MorphismDatum 𝒜 T) (phi : T ⟶ Proj 𝒜) :
    AssociatedTo 𝒜 tau phi ↔
      ∃ phiDegree : T ⟶ (Proj.degreeOpen 𝒜 tau.degree).toScheme,
        phiDegree ≫ (Proj.degreeOpen 𝒜 tau.degree).ι = phi ∧
          @degreeOpenTwistCompatibility A σ _ _ _ 𝒜 _ T tau.degree tau.lineBundle
            tau.lineBundle_invertible tau.sectionMap phiDegree :=
  Iff.rfl

/-- Two morphism data are compatible at a specified common multiple when an isomorphism of
the corresponding tensor powers identifies every restricted homogeneous degree map. -/
def CompatibleAt (tau tau' : MorphismDatum 𝒜 T) (n a a' : ℕ)
    (hn : n = a * tau.degree) (hn' : n = a' * tau'.degree) : Prop :=
  ∃ beta : RingedSpace.TensorPower.sheaf tau.lineBundle a ≅
      RingedSpace.TensorPower.sheaf tau'.lineBundle a',
    ∀ m,
      commonMultipleDegreeMap 𝒜 tau n a hn m ≫
          Scheme.Modules.globalSectionsMap (RingedSpace.TensorPower.mapIso beta m).hom =
        commonMultipleDegreeMap 𝒜 tau' n a' hn' m

/-- Compatibility at a specified common multiple is characterized by an isomorphism of the
corresponding tensor powers that identifies all restricted homogeneous maps. -/
theorem compatibleAt_iff (tau tau' : MorphismDatum 𝒜 T) (n a a' : ℕ)
    (hn : n = a * tau.degree) (hn' : n = a' * tau'.degree) :
    CompatibleAt 𝒜 tau tau' n a a' hn hn' ↔
      ∃ beta : RingedSpace.TensorPower.sheaf tau.lineBundle a ≅
          RingedSpace.TensorPower.sheaf tau'.lineBundle a',
        ∀ m,
          commonMultipleDegreeMap 𝒜 tau n a hn m ≫
              Scheme.Modules.globalSectionsMap (RingedSpace.TensorPower.mapIso beta m).hom =
            commonMultipleDegreeMap 𝒜 tau' n a' hn' m :=
  Iff.rfl

/-- Two morphism data are compatible at the least common multiple of their degrees. -/
def CompatibleAtLcm (tau tau' : MorphismDatum 𝒜 T) : Prop :=
  ∃ a a',
    ∃ hn : Nat.lcm tau.degree tau'.degree = a * tau.degree,
      ∃ hn' : Nat.lcm tau.degree tau'.degree = a' * tau'.degree,
        CompatibleAt 𝒜 tau tau' (Nat.lcm tau.degree tau'.degree) a a' hn hn'

/-- Two morphism data are equivalent when they are compatible at the product of their degrees,
using the opposite degree as the tensor exponent on each line bundle. -/
def Equivalent (tau tau' : MorphismDatum 𝒜 T) : Prop :=
  CompatibleAt 𝒜 tau tau' (tau.degree * tau'.degree) tau'.degree tau.degree
    (Nat.mul_comm tau.degree tau'.degree) rfl

/-- Two morphism data are compatible at some common multiple when there is a positive degree
that is a multiple of both degrees and at which their restricted maps are compatible. -/
def SomeCommonMultipleCompatible (tau tau' : MorphismDatum 𝒜 T) : Prop :=
  ∃ n a a', 0 < n ∧
    ∃ hn : n = a * tau.degree,
      ∃ hn' : n = a' * tau'.degree,
        CompatibleAt 𝒜 tau tau' n a a' hn hn'

/-- The existence of a unique section-compatible isomorphism is independent of the supplied
Serre presentation, since its actual algebra and homogeneous sections are fixed. -/
theorem existsUnique_sectionMapCompatible_iff
    (x : DegreeOpenFactorization 𝒜 T) (ℒ : T.Modules)
    (ψ : GradedRing.Veronese 𝒜 x.degree →+* RingedSpace.GradedSections.ring ℒ)
    (P Q : ProjTwistPresentation 𝒜) :
    (∃! α : DegreeOpenFactorization.lineBundle 𝒜 P x ≅ ℒ,
      DegreeOpenFactorization.SectionMapCompatible 𝒜 P x ℒ ψ α) ↔
    (∃! α : DegreeOpenFactorization.lineBundle 𝒜 Q x ≅ ℒ,
      DegreeOpenFactorization.SectionMapCompatible 𝒜 Q x ℒ ψ α) := by
  rcases P with ⟨P⟩
  rcases Q with ⟨Q⟩
  rcases P with ⟨algP, qcP, zP, zoP, sP, aeP, seP, soP, szP, smP, slP, paP, pdP, pcP⟩
  rcases Q with ⟨algQ, qcQ, zQ, zoQ, sQ, aeQ, seQ, soQ, szQ, smQ, slQ, paQ, pdQ, pcQ⟩
  subst algP
  subst algQ
  have hs : sP = sQ := funext fun n ↦ eq_of_heq ((seP n).trans (seQ n).symm)
  subst sQ
  apply existsUnique_congr
  intro α
  constructor <;> rintro ⟨comparison, h1, hdeg⟩ <;>
    exact ⟨{ iso := comparison.iso
             map_one := comparison.map_one
             map_mul := comparison.map_mul }, h1, hdeg⟩

/-- A projective-spectrum morphism datum has a unique associated morphism. -/
theorem existsUniqueAssociatedMorphism (tau : MorphismDatum 𝒜 T) :
    ∃! phi : T ⟶ Proj 𝒜, AssociatedTo 𝒜 tau phi := by
  letI := tau.lineBundle_invertible
  let P := ProjTwistPresentation.serre 𝒜
  obtain ⟨phiDegree, hphiDegree, huniq⟩ :=
    existsUnique_degreeOpenMorphismAndTwistIso_of_veroneseSectionMap 𝒜 P tau.degree
      tau.positive tau.lineBundle tau.sectionMap tau.preservesDegree tau.generates
  have hcompat : degreeOpenTwistCompatibility 𝒜 tau.degree tau.lineBundle
      tau.sectionMap phiDegree := by
    intro hd Q
    exact (existsUnique_sectionMapCompatible_iff 𝒜
      { degree := tau.degree, positive := hd, map := phiDegree }
      tau.lineBundle tau.sectionMap P Q).mp hphiDegree
  refine ⟨phiDegree ≫ (Proj.degreeOpen 𝒜 tau.degree).ι,
    ⟨phiDegree, rfl, hcompat⟩, ?_⟩
  rintro phi ⟨phiDegree', rfl, hcompat'⟩
  exact congrArg (fun f ↦ f ≫ (Proj.degreeOpen 𝒜 tau.degree).ι)
    (huniq phiDegree' (hcompat' tau.positive P))

/-- Compatibility at the least common multiple is equivalent to compatibility at the fixed
product of the two degrees. -/
theorem compatibleAtLcm_iff_equivalent (tau tau' : MorphismDatum 𝒜 T) :
    CompatibleAtLcm 𝒜 tau tau' ↔ Equivalent 𝒜 tau tau' := sorry

/-- Compatibility at the fixed product of two positive degrees is equivalent to compatibility
at some positive common multiple. -/
theorem equivalent_iff_someCommonMultipleCompatible (tau tau' : MorphismDatum 𝒜 T) :
    Equivalent 𝒜 tau tau' ↔ SomeCommonMultipleCompatible 𝒜 tau tau' := sorry

/-- Two morphism data are equivalent exactly when associated morphisms arising from them are
equal. -/
theorem equivalent_iff_eq_associatedMorphism
    (tau tau' : MorphismDatum 𝒜 T) {phi phi' : T ⟶ Proj 𝒜}
    (hphi : AssociatedTo 𝒜 tau phi) (hphi' : AssociatedTo 𝒜 tau' phi') :
    Equivalent 𝒜 tau tau' ↔ phi = phi' := sorry

/-- Least-common-multiple compatibility, fixed-product equivalence, compatibility at some
positive common multiple, and equality of associated morphisms are equivalent. -/
theorem equivalent_tfae
    (tau tau' : MorphismDatum 𝒜 T) {phi phi' : T ⟶ Proj 𝒜}
    (hphi : AssociatedTo 𝒜 tau phi) (hphi' : AssociatedTo 𝒜 tau' phi') :
    List.TFAE [
      CompatibleAtLcm 𝒜 tau tau',
      Equivalent 𝒜 tau tau',
      SomeCommonMultipleCompatible 𝒜 tau tau',
      phi = phi'
    ] := by
  simp only [List.tfae_cons_cons, List.tfae_singleton, and_true]
  exact ⟨compatibleAtLcm_iff_equivalent 𝒜 tau tau',
    equivalent_iff_someCommonMultipleCompatible 𝒜 tau tau',
    (equivalent_iff_someCommonMultipleCompatible 𝒜 tau tau').symm.trans
      (equivalent_iff_eq_associatedMorphism 𝒜 tau tau' hphi hphi')⟩

end MorphismDatum

/-- An invertible module equipped with a degree-preserving homomorphism from the degree-one
Veronese ring whose degree-one image generates the module. -/
structure DegreeOneMorphismDatum (T : Scheme.{u}) where
  /-- The invertible module on the source scheme. -/
  lineBundle : T.Modules
  /-- Invertibility of the chosen module. -/
  lineBundle_invertible : Scheme.Modules.Invertible lineBundle
  /-- The homomorphism from the degree-one Veronese ring to the tensor-power section ring. -/
  sectionMap :
    GradedRing.Veronese 𝒜 1 →+* RingedSpace.GradedSections.ring lineBundle
  /-- The section map preserves the grading. -/
  preservesDegree : veroneseSectionMapPreservesDegree 𝒜 1 lineBundle sectionMap
  /-- The degree-one image of the section map generates the invertible module. -/
  generates :
    @veroneseDegreeOneImageGenerates A σ _ _ _ 𝒜 _ T 1 lineBundle
      lineBundle_invertible sectionMap

namespace DegreeOneMorphismDatum

variable {T : Scheme.{u}}

/-- Construct degree-one morphism data from an invertible module and a degree-preserving section
map whose degree-one image generates. -/
def ofVeroneseSectionMap
    (lineBundle : T.Modules)
    (lineBundle_invertible : Scheme.Modules.Invertible lineBundle)
    (sectionMap :
      GradedRing.Veronese 𝒜 1 →+* RingedSpace.GradedSections.ring lineBundle)
    (preservesDegree : veroneseSectionMapPreservesDegree 𝒜 1 lineBundle sectionMap)
    (generates :
      @veroneseDegreeOneImageGenerates A σ _ _ _ 𝒜 _ T 1 lineBundle
        lineBundle_invertible sectionMap) :
    DegreeOneMorphismDatum 𝒜 T where
  lineBundle := lineBundle
  lineBundle_invertible := lineBundle_invertible
  sectionMap := sectionMap
  preservesDegree := preservesDegree
  generates := generates

/-- The invertibility, grading, and generation conditions of degree-one morphism data hold
simultaneously. -/
theorem conditions_spec (tau : DegreeOneMorphismDatum 𝒜 T) :
    Scheme.Modules.Invertible tau.lineBundle ∧
      veroneseSectionMapPreservesDegree 𝒜 1 tau.lineBundle tau.sectionMap ∧
      @veroneseDegreeOneImageGenerates A σ _ _ _ 𝒜 _ T 1 tau.lineBundle
        tau.lineBundle_invertible tau.sectionMap :=
  ⟨tau.lineBundle_invertible, tau.preservesDegree, tau.generates⟩

/-- Regard degree-one morphism data as positive-degree morphism data of degree one. -/
def toMorphismDatum (tau : DegreeOneMorphismDatum 𝒜 T) : MorphismDatum 𝒜 T :=
  MorphismDatum.ofVeroneseSectionMap 𝒜 1 (Nat.le_refl 1) tau.lineBundle
    tau.lineBundle_invertible tau.sectionMap tau.preservesDegree tau.generates

/-- The map induced by the section-ring homomorphism on one homogeneous degree. -/
noncomputable def degreeMap (tau : DegreeOneMorphismDatum 𝒜 T) (n : ℕ) :
    AddCommGrpCat.of (𝒜 n) ⟶
      AddCommGrpCat.of (RingedSpace.GradedSections.degree tau.lineBundle n) :=
  AddCommGrpCat.ofHom <|
    (DirectSum.component ℤ ℕ
      (fun k : ℕ ↦ RingedSpace.GradedSections.degree tau.lineBundle k)
      n).toAddMonoidHom.comp <|
      tau.sectionMap.toAddMonoidHom.comp <|
        (DirectSum.of (fun k : ℕ ↦ (𝒜 (k * 1) : Type u)) n).comp
          (AddEquiv.toAddMonoidHom <| AddEquiv.cast
            (M := fun k : ℕ ↦ (𝒜 k : Type u)) (Nat.mul_one n).symm)

/-- Two degree-one data are strictly equivalent when an isomorphism of their invertible modules
identifies their maps on every homogeneous degree. -/
def Equivalent (tau tau' : DegreeOneMorphismDatum 𝒜 T) : Prop :=
  ∃ beta : tau.lineBundle ≅ tau'.lineBundle,
    ∀ n,
      degreeMap 𝒜 tau n ≫
          Scheme.Modules.globalSectionsMap (RingedSpace.TensorPower.mapIso beta n).hom =
        degreeMap 𝒜 tau' n

open CategoryTheory.MonoidalCategory

set_option backward.isDefEq.respectTransparency false in
/-- Concatenation with the first tensor power is the degree-one identification tensored
with the identity, after the explicit degree transport. -/
theorem tensorPowerWithDegreeZeroAddIso_one_hom
    {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C} (e : U ≅ 𝟙_ C) (L : C) (n : ℕ) :
    (tensorPowerWithDegreeZeroAddIso e L 1 n).hom ≫
      eqToHom (congrArg (tensorPowerWithDegreeZero U L) (Nat.one_add n)) =
    (((Iso.refl L ⊗ᵢ e) ≪≫ ρ_ L).hom ▷ tensorPowerWithDegreeZero U L n) := by
  simp only [tensorPowerWithDegreeZeroAddIso, Iso.trans_hom, tensorIso_hom,
    Iso.refl_hom, eqToIso.hom, whiskerRightIso_hom, id_tensorHom,
    whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp, Category.comp_id]
  change (α_ L U (tensorPowerWithDegreeZero U L n)).hom ≫
      (L ◁ (e.hom ▷ tensorPowerWithDegreeZero U L n)) ≫
      (L ◁ (λ_ (tensorPowerWithDegreeZero U L n)).hom) =
    ((L ◁ e.hom) ≫ (ρ_ L).hom) ▷ tensorPowerWithDegreeZero U L n
  rw [← associator_naturality_middle_assoc, triangle, comp_whiskerRight]

set_option backward.isDefEq.respectTransparency false in
/-- Iterating the first tensor power agrees with applying tensor powers to its canonical
identification with the original module. -/
theorem tensorPower_mulIso_one_hom {X : RingedSpace.{u}} (L : X.Modules) (n : ℕ) :
    (RingedSpace.TensorPower.mulIso L 1 n).hom ≫
      eqToHom (congrArg (RingedSpace.TensorPower.sheaf L) (Nat.mul_one n)) =
    (RingedSpace.TensorPower.mapIso (RingedSpace.TensorPower.oneIso L) n).hom := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [RingedSpace.TensorPower.mulIso, Iso.trans_hom, tensorIso_hom,
      Iso.refl_hom, eqToIso.hom, Category.assoc, eqToHom_trans]
    calc
      _ = (𝟙 _ ⊗ₘ (RingedSpace.TensorPower.mulIso L 1 n).hom) ≫
          (RingedSpace.TensorPower.addIso L 1 (n * 1)).hom ≫
          eqToHom (congrArg (RingedSpace.TensorPower.sheaf L) (Nat.one_add (n * 1))) ≫
          (L ◁ eqToHom (congrArg (RingedSpace.TensorPower.sheaf L) (Nat.mul_one n))) := by
        simp only [whiskerLeft_eqToHom, eqToHom_trans]
        rfl
      _ = (𝟙 _ ⊗ₘ (RingedSpace.TensorPower.mulIso L 1 n).hom) ≫
          ((RingedSpace.TensorPower.oneIso L).hom ▷ RingedSpace.TensorPower.sheaf L (n * 1)) ≫
          (L ◁ eqToHom (congrArg (RingedSpace.TensorPower.sheaf L) (Nat.mul_one n))) := by
        rw [← Category.assoc (RingedSpace.TensorPower.addIso L 1 (n * 1)).hom]
        rw [show (RingedSpace.TensorPower.addIso L 1 (n * 1)).hom ≫
              eqToHom (congrArg (RingedSpace.TensorPower.sheaf L) (Nat.one_add (n * 1))) =
            ((RingedSpace.TensorPower.oneIso L).hom ▷ RingedSpace.TensorPower.sheaf L (n * 1)) from
          tensorPowerWithDegreeZeroAddIso_one_hom _ L (n * 1)]
      _ = (RingedSpace.TensorPower.oneIso L).hom ⊗ₘ
          ((RingedSpace.TensorPower.mulIso L 1 n).hom ≫
            eqToHom (congrArg (RingedSpace.TensorPower.sheaf L) (Nat.mul_one n))) := by
        simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
          Category.id_comp, Category.comp_id]
      _ = _ := by rw [ih]; rfl

set_option backward.isDefEq.respectTransparency false in
/-- The homogeneous degree map is unchanged by simultaneously transporting its input index
and its tensor-power output index along an equality of degrees. -/
theorem degreeMap_transport (tau : DegreeOneMorphismDatum 𝒜 T) (n k : ℕ) (hk : k = n) :
    eqToHom (congrArg (fun j ↦ AddCommGrpCat.of (𝒜 j)) hk.symm) ≫
      AddCommGrpCat.ofHom ((DirectSum.of (fun j : ℕ ↦ (𝒜 (j * 1) : Type u)) k).comp
        (AddEquiv.toAddMonoidHom (AddEquiv.cast (M := fun j : ℕ ↦ (𝒜 j : Type u))
          (Nat.mul_one k).symm))) ≫
      AddCommGrpCat.ofHom tau.sectionMap.toAddMonoidHom ≫
      AddCommGrpCat.ofHom (DirectSum.component ℤ ℕ
        (fun j : ℕ ↦ RingedSpace.GradedSections.degree tau.lineBundle j) k).toAddMonoidHom ≫
      (RingedSpace.moduleSectionsAsAbelianFunctor T.toRingedSpace ⊤).map
        (eqToHom (congrArg (RingedSpace.TensorPower.sheaf tau.lineBundle) hk)) =
      degreeMap 𝒜 tau n := by
  subst k
  simp only [eqToHom_refl, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- At degree one, the common-multiple map identifies with the original degree map via the
canonical tensor-power isomorphism, including the transport from `n` to `n * 1`. -/
theorem commonMultipleDegreeMap_one (tau : DegreeOneMorphismDatum 𝒜 T) (n : ℕ) :
    eqToHom (congrArg (fun k ↦ AddCommGrpCat.of (𝒜 k)) (Nat.mul_one n).symm) ≫
    MorphismDatum.commonMultipleDegreeMap 𝒜 tau.toMorphismDatum 1 1 rfl n ≫
      Scheme.Modules.globalSectionsMap
        (RingedSpace.TensorPower.mapIso (RingedSpace.TensorPower.oneIso tau.lineBundle) n).hom =
      degreeMap 𝒜 tau n := by
  let F := RingedSpace.moduleSectionsAsAbelianFunctor T.toRingedSpace ⊤
  have h := tensorPower_mulIso_one_hom tau.lineBundle n
  change _ ≫ _ ≫ F.map _ = _
  rw [← h, F.map_comp]
  simp only [MorphismDatum.commonMultipleDegreeMap, Category.assoc]
  change eqToHom _ ≫ _ ≫ _ ≫ _ ≫ F.map
    (RingedSpace.TensorPower.mulIso tau.lineBundle 1 n).inv ≫
      F.map (RingedSpace.TensorPower.mulIso tau.lineBundle 1 n).hom ≫ F.map _ = _
  rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
  exact degreeMap_transport 𝒜 tau n (n * 1) (Nat.mul_one n)

set_option backward.isDefEq.respectTransparency false in
/-- Strict equivalence of degree-one data agrees with equivalence of the corresponding general
morphism data. -/
theorem equivalent_iff_toMorphismDatum_equivalent
    (tau tau' : DegreeOneMorphismDatum 𝒜 T) :
    Equivalent 𝒜 tau tau' ↔
      MorphismDatum.Equivalent 𝒜 tau.toMorphismDatum tau'.toMorphismDatum := by
  let e := RingedSpace.TensorPower.oneIso tau.lineBundle
  let e' := RingedSpace.TensorPower.oneIso tau'.lineBundle
  change Equivalent 𝒜 tau tau' ↔
    ∃ beta : RingedSpace.TensorPower.sheaf tau.lineBundle 1 ≅
        RingedSpace.TensorPower.sheaf tau'.lineBundle 1,
      ∀ n, MorphismDatum.commonMultipleDegreeMap 𝒜 tau.toMorphismDatum 1 1 rfl n ≫
          Scheme.Modules.globalSectionsMap (RingedSpace.TensorPower.mapIso beta n).hom =
        MorphismDatum.commonMultipleDegreeMap 𝒜 tau'.toMorphismDatum 1 1 rfl n
  constructor
  · rintro ⟨beta, hbeta⟩
    refine ⟨e ≪≫ beta ≪≫ e'.symm, fun n ↦ ?_⟩
    let F := RingedSpace.TensorPower.functor T.toRingedSpace n ⋙
      RingedSpace.moduleSectionsAsAbelianFunctor T.toRingedSpace ⊤
    let c := eqToHom (congrArg (fun k ↦ AddCommGrpCat.of (𝒜 k)) (Nat.mul_one n).symm)
    let g := MorphismDatum.commonMultipleDegreeMap 𝒜 tau.toMorphismDatum 1 1 rfl n
    let g' := MorphismDatum.commonMultipleDegreeMap 𝒜 tau'.toMorphismDatum 1 1 rfl n
    have h := commonMultipleDegreeMap_one 𝒜 tau n
    have h' := commonMultipleDegreeMap_one 𝒜 tau' n
    change c ≫ g ≫ F.map e.hom = degreeMap 𝒜 tau n at h
    change c ≫ g' ≫ F.map e'.hom = degreeMap 𝒜 tau' n at h'
    change g ≫ F.map (e.hom ≫ beta.hom ≫ e'.inv) = g'
    apply (cancel_epi c).mp
    apply (cancel_mono (F.map e'.hom)).mp
    have hc : F.map (e.hom ≫ beta.hom ≫ e'.inv) ≫ F.map e'.hom =
        F.map e.hom ≫ F.map beta.hom := by
      simp only [← F.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    calc
      _ = (c ≫ g ≫ F.map e.hom) ≫ F.map beta.hom := by
        simp only [Category.assoc, hc]
      _ = degreeMap 𝒜 tau' n := by rw [h]; exact hbeta n
      _ = _ := by rw [← h']; simp only [Category.assoc]
  · rintro ⟨beta, hbeta⟩
    refine ⟨e.symm ≪≫ beta ≪≫ e', fun n ↦ ?_⟩
    let F := RingedSpace.TensorPower.functor T.toRingedSpace n ⋙
      RingedSpace.moduleSectionsAsAbelianFunctor T.toRingedSpace ⊤
    let c := eqToHom (congrArg (fun k ↦ AddCommGrpCat.of (𝒜 k)) (Nat.mul_one n).symm)
    let g := MorphismDatum.commonMultipleDegreeMap 𝒜 tau.toMorphismDatum 1 1 rfl n
    let g' := MorphismDatum.commonMultipleDegreeMap 𝒜 tau'.toMorphismDatum 1 1 rfl n
    have h := commonMultipleDegreeMap_one 𝒜 tau n
    have h' := commonMultipleDegreeMap_one 𝒜 tau' n
    change c ≫ g ≫ F.map e.hom = degreeMap 𝒜 tau n at h
    change c ≫ g' ≫ F.map e'.hom = degreeMap 𝒜 tau' n at h'
    change degreeMap 𝒜 tau n ≫ F.map (e.inv ≫ beta.hom ≫ e'.hom) = degreeMap 𝒜 tau' n
    have hc : F.map e.hom ≫ F.map (e.inv ≫ beta.hom ≫ e'.hom) =
        F.map beta.hom ≫ F.map e'.hom := by
      simp only [← F.map_comp, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    calc
      _ = (c ≫ g ≫ F.map e.hom) ≫ F.map (e.inv ≫ beta.hom ≫ e'.hom) := by rw [h]
      _ = c ≫ g ≫ F.map beta.hom ≫ F.map e'.hom := by
        simp only [Category.assoc, hc]
      _ = c ≫ g' ≫ F.map e'.hom := by
        have hb := hbeta n
        change g ≫ F.map beta.hom = g' at hb
        simpa only [Category.assoc] using
          congrArg (fun f ↦ c ≫ f ≫ F.map e'.hom) hb
      _ = _ := h'

set_option backward.isDefEq.respectTransparency false in
/-- Strict equivalence of degree-one morphism data is reflexive. -/
theorem equivalent_refl (tau : DegreeOneMorphismDatum 𝒜 T) :
    Equivalent 𝒜 tau tau := by
  refine ⟨Iso.refl _, fun n ↦ ?_⟩
  change degreeMap 𝒜 tau n ≫
    (RingedSpace.moduleSectionsAsAbelianFunctor T.toRingedSpace ⊤).map
      ((RingedSpace.TensorPower.functor T.toRingedSpace n).map (𝟙 _)) = _
  rw [(RingedSpace.TensorPower.functor T.toRingedSpace n).map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Strict equivalence of degree-one morphism data is symmetric. -/
theorem equivalent_symm {tau tau' : DegreeOneMorphismDatum 𝒜 T} :
    Equivalent 𝒜 tau tau' → Equivalent 𝒜 tau' tau := by
  rintro ⟨beta, hbeta⟩
  refine ⟨beta.symm, fun n ↦ ?_⟩
  let F := RingedSpace.TensorPower.functor T.toRingedSpace n ⋙
    RingedSpace.moduleSectionsAsAbelianFunctor T.toRingedSpace ⊤
  change degreeMap 𝒜 tau' n ≫ F.map beta.inv = degreeMap 𝒜 tau n
  have h := hbeta n
  change degreeMap 𝒜 tau n ≫ F.map beta.hom = degreeMap 𝒜 tau' n at h
  rw [← h, Category.assoc, ← F.map_comp, beta.hom_inv_id, F.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Strict equivalence of degree-one morphism data is transitive. -/
theorem equivalent_trans {tau tau' tau'' : DegreeOneMorphismDatum 𝒜 T} :
    Equivalent 𝒜 tau tau' → Equivalent 𝒜 tau' tau'' → Equivalent 𝒜 tau tau'' := by
  rintro ⟨beta, hbeta⟩ ⟨gamma, hgamma⟩
  refine ⟨beta ≪≫ gamma, fun n ↦ ?_⟩
  let F := RingedSpace.TensorPower.functor T.toRingedSpace n ⋙
    RingedSpace.moduleSectionsAsAbelianFunctor T.toRingedSpace ⊤
  change degreeMap 𝒜 tau n ≫ F.map (beta.hom ≫ gamma.hom) = degreeMap 𝒜 tau'' n
  have h := hbeta n
  change degreeMap 𝒜 tau n ≫ F.map beta.hom = degreeMap 𝒜 tau' n at h
  rw [F.map_comp, ← Category.assoc, h]
  exact hgamma n

/-- The canonical setoid of degree-one morphism data under strict equivalence. -/
def setoid (T : Scheme.{u}) : Setoid (DegreeOneMorphismDatum 𝒜 T) where
  r := Equivalent 𝒜
  iseqv := ⟨equivalent_refl 𝒜, equivalent_symm 𝒜, equivalent_trans 𝒜⟩

/-- A projective-spectrum morphism is associated to degree-one data when it is associated to the
corresponding general morphism data. -/
def AssociatedTo (tau : DegreeOneMorphismDatum 𝒜 T) (phi : T ⟶ Proj 𝒜) : Prop :=
  MorphismDatum.AssociatedTo 𝒜 tau.toMorphismDatum phi

/-- Association of degree-one data unfolds to association of the corresponding general morphism
data. -/
theorem associatedTo_iff (tau : DegreeOneMorphismDatum 𝒜 T) (phi : T ⟶ Proj 𝒜) :
    AssociatedTo 𝒜 tau phi ↔ MorphismDatum.AssociatedTo 𝒜 tau.toMorphismDatum phi :=
  Iff.rfl

/-- Strictly equivalent degree-one data have the same associated projective-spectrum morphisms. -/
theorem equivalent_iff_associatedTo_iff
    {tau tau' : DegreeOneMorphismDatum 𝒜 T} (htau : Equivalent 𝒜 tau tau')
    (phi : T ⟶ Proj 𝒜) :
    AssociatedTo 𝒜 tau phi ↔ AssociatedTo 𝒜 tau' phi := by
  have hequiv := (equivalent_iff_toMorphismDatum_equivalent 𝒜 tau tau').mp htau
  obtain ⟨psi, hpsi, huniq⟩ :=
    MorphismDatum.existsUniqueAssociatedMorphism 𝒜 tau.toMorphismDatum
  obtain ⟨psi', hpsi', huniq'⟩ :=
    MorphismDatum.existsUniqueAssociatedMorphism 𝒜 tau'.toMorphismDatum
  have heq :=
    (MorphismDatum.equivalent_iff_eq_associatedMorphism 𝒜 _ _ hpsi hpsi').mp hequiv
  constructor
  · intro hphi
    rw [huniq phi hphi, heq]
    exact hpsi'
  · intro hphi'
    rw [huniq' phi hphi', ← heq]
    exact hpsi

/-- Strict equivalence of degree-one data is equivalent to equality of associated morphisms. -/
theorem equivalent_iff_eq_associatedMorphism
    (tau tau' : DegreeOneMorphismDatum 𝒜 T) {phi phi' : T ⟶ Proj 𝒜}
    (hphi : AssociatedTo 𝒜 tau phi) (hphi' : AssociatedTo 𝒜 tau' phi') :
    Equivalent 𝒜 tau tau' ↔ phi = phi' := by
  exact (equivalent_iff_toMorphismDatum_equivalent 𝒜 tau tau').trans
    (MorphismDatum.equivalent_iff_eq_associatedMorphism 𝒜 _ _ hphi hphi')

end DegreeOneMorphismDatum

/-- Strict-equivalence classes of degree-one morphism data. -/
abbrev DegreeOneMorphismDatumClass (T : Scheme.{u}) : Type (u + 1) :=
  _root_.Quotient (DegreeOneMorphismDatum.setoid 𝒜 T)

namespace DegreeOneMorphismDatumClass

variable {T : Scheme.{u}}

/-- Association of a strict-equivalence class with a projective-spectrum morphism. -/
def AssociatedTo (tau : DegreeOneMorphismDatumClass 𝒜 T) (phi : T ⟶ Proj 𝒜) : Prop :=
  Quotient.liftOn tau (fun tau' ↦ DegreeOneMorphismDatum.AssociatedTo 𝒜 tau' phi)
    fun _ _ htau ↦ propext
      (DegreeOneMorphismDatum.equivalent_iff_associatedTo_iff 𝒜 htau phi)

/-- Association of a quotient class represented by degree-one data is association of that
representative. -/
theorem associatedTo_mk_iff (tau : DegreeOneMorphismDatum 𝒜 T) (phi : T ⟶ Proj 𝒜) :
    AssociatedTo 𝒜 (⟦tau⟧ : DegreeOneMorphismDatumClass 𝒜 T) phi ↔
      DegreeOneMorphismDatum.AssociatedTo 𝒜 tau phi := Iff.rfl

/-- Every strict-equivalence class of degree-one data has a unique associated morphism to the
projective spectrum. -/
theorem existsUniqueAssociatedMorphism (tau : DegreeOneMorphismDatumClass 𝒜 T) :
    ∃! phi : T ⟶ Proj 𝒜, AssociatedTo 𝒜 tau phi := by
  refine Quotient.inductionOn tau fun tau ↦ ?_
  change ∃! phi : T ⟶ Proj 𝒜,
    MorphismDatum.AssociatedTo 𝒜 tau.toMorphismDatum phi
  exact MorphismDatum.existsUniqueAssociatedMorphism 𝒜 tau.toMorphismDatum

/-- If the graded ring is generated in degree one, every morphism to its projective spectrum has
a unique associated strict-equivalence class of degree-one data. -/
theorem existsUniqueOfMorphism (hgenerated : GradedAlgebra.GeneratedBy 𝒜 1)
    (phi : T ⟶ Proj 𝒜) :
    ∃! tau : DegreeOneMorphismDatumClass 𝒜 T, AssociatedTo 𝒜 tau phi := sorry

/-- Under degree-one generation, strict-equivalence classes of degree-one data and morphisms to
the projective spectrum determine one another uniquely through association. -/
theorem associatedTo_bijective (hgenerated : GradedAlgebra.GeneratedBy 𝒜 1) :
    (∀ tau : DegreeOneMorphismDatumClass 𝒜 T,
      ∃! phi : T ⟶ Proj 𝒜, AssociatedTo 𝒜 tau phi) ∧
    (∀ phi : T ⟶ Proj 𝒜,
      ∃! tau : DegreeOneMorphismDatumClass 𝒜 T, AssociatedTo 𝒜 tau phi) := by
  exact ⟨existsUniqueAssociatedMorphism 𝒜, existsUniqueOfMorphism 𝒜 hgenerated⟩

end DegreeOneMorphismDatumClass

end AlgebraicGeometry.Proj
