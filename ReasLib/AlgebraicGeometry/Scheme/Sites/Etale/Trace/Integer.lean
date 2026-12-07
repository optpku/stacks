module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Topology.LocallyConstant.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Weighting
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer

-- Local declaration justification (metaprogramming implementation): Exposed constructors
-- require private proof laws to remain accessible under Lean module visibility checks.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology.Point
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Etale.FiniteSupport
open scoped BigOperators AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.WeightingTrace

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f] [LocallyOfFiniteType f]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]

/-- The coefficient object of the constant integer sheaf. -/
abbrev integerCoeff : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (ULift.{u} ℤ)

/-- The sheafification unit of the constant integer presheaf at an étale object. -/
def constantIntegerToSheafify {S : Scheme.{u}}
    [HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}] (U : S.Etale) :
    integerCoeff ⟶ (constantIntegerSheaf S.smallEtaleTopology).obj.obj (op U) :=
  (toSheafify S.smallEtaleTopology
      ((Functor.const S.Etaleᵒᵖ).obj integerCoeff)).app (op U)

/-- The canonical geometric point over a scheme point, with source field the
algebraic closure of the residue field. -/
def residueGeometricPoint {S : Scheme.{u}} (x : S) : GeometricPoint S :=
  GeometricPoint.of (AlgebraicClosure (S.residueField x))
    (Spec.map (CommRingCat.ofHom
        (algebraMap (S.residueField x)
          (AlgebraicClosure (S.residueField x)))) ≫
      S.fromSpecResidueField x)

/-- The residue-field geometric point lies over the original point. -/
@[simp]
theorem residueGeometricPoint_image {S : Scheme.{u}} (x : S) :
    (residueGeometricPoint x).image = x := by
  change S.fromSpecResidueField x _ = x
  exact Scheme.fromSpecResidueField_apply _ _

/-- The comparison from the stalk of a constant integer presheaf to `integerCoeff`. -/
def constantPresheafFiberToCoeff (S : Scheme.{u})
    (Φ : GrothendieckTopology.Point.{u} S.smallEtaleTopology) :
    Φ.presheafFiber.obj ((Functor.const S.Etaleᵒᵖ).obj integerCoeff) ⟶
      integerCoeff :=
  Φ.presheafFiberDesc (fun _ _ ↦ 𝟙 integerCoeff)

/-- The geometric point of `S` obtained by composing a geometric point of an
étale `S`-scheme with its structure morphism. -/
def etaleGeometricPoint {S : Scheme.{u}} (U : S.Etale)
    (ū : GeometricPoint U.left) : GeometricPoint S where
  toFieldValuedPoint := FieldValuedPoint.of ū.K (ū.hom ≫ U.hom)
  isAlgClosed := ū.isAlgClosed

/-- Evaluating a section of `underline ℤ` at a geometric point of `U`, via the
geometric germ and the stalk comparison of sheafification. -/
def integerGermValue {S : Scheme.{u}}
    [HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    (U : S.Etale) (σ : (constantIntegerSheaf S.smallEtaleTopology).obj.obj (op U))
    (ū : GeometricPoint U.left) : ℤ :=
  (((constantPresheafFiberToCoeff S
        (toSmallEtalePoint (etaleGeometricPoint U ū))).hom
      ((((toSmallEtalePoint (etaleGeometricPoint U ū)).presheafToSheafCompSheafFiberIso
            AddCommGrpCat.{u}).hom.app
          ((Functor.const S.Etaleᵒᵖ).obj integerCoeff)).hom
        (((toSmallEtalePoint (etaleGeometricPoint U ū)).toPresheafFiber U
            (Over.homMk ū.hom) (constantIntegerSheaf S.smallEtaleTopology).obj).hom σ)))).down

/-- Evaluating a section of `underline ℤ` at a point, via the residue-field
geometric point. -/
def integerSectionValue {S : Scheme.{u}}
    [HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    (U : S.Etale) (σ : (constantIntegerSheaf S.smallEtaleTopology).obj.obj (op U))
    (x : U.left) : ℤ :=
  integerGermValue U σ (residueGeometricPoint x)

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero integer value can only occur in the support of the section. -/
theorem integerSectionValue_ne_zero_mem_support {S : Scheme.{u}}
    [HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    (U : S.Etale) (σ : (constantIntegerSheaf S.smallEtaleTopology).obj.obj (op U))
    (x : U.left) (hx : integerSectionValue U σ x ≠ 0) :
    x ∈ abelianSheafSectionSupport (constantIntegerSheaf S.smallEtaleTopology) U σ := by
  have hn : geometricGerm U (constantIntegerSheaf S.smallEtaleTopology) σ
      (residueGeometricPoint x) ≠ 0 := by
    intro hz
    apply hx
    unfold integerSectionValue integerGermValue
    change (((toSmallEtalePoint (etaleGeometricPoint U (residueGeometricPoint x))).toPresheafFiber
      U (Over.homMk (residueGeometricPoint x).hom)
      (constantIntegerSheaf S.smallEtaleTopology).obj).hom σ) = 0 at hz
    rw [hz, map_zero, map_zero]
    rfl
  simpa only [residueGeometricPoint_image] using
    (mem_abelianSheafSectionSupport_iff
      (constantIntegerSheaf S.smallEtaleTopology) U σ (residueGeometricPoint x)).mpr hn

/-- The clopen level set of a locally constant integer-valued function on an
étale `Y`-scheme. -/
def locallyConstantLevelOpen (V : Y.Etale) (φ : V.left → ℤ)
    (hφ : IsLocallyConstant φ) (n : ℤ) : V.left.Opens :=
  ⟨{v | φ v = n}, hφ.isOpen_fiber n⟩

/-- The étale `Y`-scheme associated to a level set of a locally constant
function on `V`. -/
def locallyConstantLevelEtale (V : Y.Etale) (φ : V.left → ℤ)
    (hφ : IsLocallyConstant φ) (n : ℤ) : Y.Etale :=
  mk ((locallyConstantLevelOpen V φ hφ n).ι ≫ V.hom)

/-- The open immersion of a level set as a morphism of étale `Y`-schemes. -/
def locallyConstantLevelHom (V : Y.Etale) (φ : V.left → ℤ)
    (hφ : IsLocallyConstant φ) (n : ℤ) :
    locallyConstantLevelEtale V φ hφ n ⟶ V :=
  MorphismProperty.Over.homMk (locallyConstantLevelOpen V φ hφ n).ι (by rfl)

/-- The family of level-set morphisms covers `V` in the small étale topology. -/
private theorem locallyConstantLevel_covers (V : Y.Etale) (φ : V.left → ℤ)
    (hφ : IsLocallyConstant φ) :
    Sieve.ofArrows _ (locallyConstantLevelHom V φ hφ) ∈ Y.smallEtaleTopology V := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
  intro x
  exact Set.mem_iUnion.mpr ⟨φ x, ⟨x, rfl⟩, rfl⟩

/-- Constant integer sections on the level sets of `φ`, as a compatible family
out of `integerCoeff`. -/
def locallyConstantLevelFamily (V : Y.Etale) (φ : V.left → ℤ)
    (hφ : IsLocallyConstant φ) (n : ℤ) :
    integerCoeff ⟶
      (constantIntegerSheaf Y.smallEtaleTopology).obj.obj
        (op (locallyConstantLevelEtale V φ hφ n)) :=
  (n • 𝟙 integerCoeff) ≫
    constantIntegerToSheafify (locallyConstantLevelEtale V φ hφ n)

/-- Compatibility of the constant integer family on overlapping level sets. -/
private theorem locallyConstantLevelFamily_compatible (V : Y.Etale) (φ : V.left → ℤ)
    (hφ : IsLocallyConstant φ) ⦃W : Y.Etale⦄ ⦃i j : ℤ⦄
    (a : W ⟶ locallyConstantLevelEtale V φ hφ i)
    (b : W ⟶ locallyConstantLevelEtale V φ hφ j)
    (hab : a ≫ locallyConstantLevelHom V φ hφ i =
      b ≫ locallyConstantLevelHom V φ hφ j) :
    locallyConstantLevelFamily V φ hφ i ≫
        (constantIntegerSheaf Y.smallEtaleTopology).obj.map a.op =
      locallyConstantLevelFamily V φ hφ j ≫
        (constantIntegerSheaf Y.smallEtaleTopology).obj.map b.op := by
  have restrict (n : ℤ) (c : W ⟶ locallyConstantLevelEtale V φ hφ n) :
      constantIntegerToSheafify (locallyConstantLevelEtale V φ hφ n) ≫
          (constantIntegerSheaf Y.smallEtaleTopology).obj.map c.op =
        constantIntegerToSheafify W := by
    have hc := (toSheafify Y.smallEtaleTopology
      ((Functor.const Y.Etaleᵒᵖ).obj integerCoeff)).naturality c.op
    change 𝟙 integerCoeff ≫ constantIntegerToSheafify W =
      constantIntegerToSheafify (locallyConstantLevelEtale V φ hφ n) ≫
        (constantIntegerSheaf Y.smallEtaleTopology).obj.map c.op at hc
    rw [Category.id_comp] at hc
    exact hc.symm
  by_cases hij : i = j
  · subst j
    simp only [locallyConstantLevelFamily, Category.assoc, restrict]
  · have empty (x : W.left) : False := by
      have heq := congrArg (fun g : W ⟶ V ↦ g.left x) hab
      change (locallyConstantLevelOpen V φ hφ i).ι (a.left x) =
        (locallyConstantLevelOpen V φ hφ j).ι (b.left x) at heq
      exact hij ((a.left x).property.symm.trans
        ((congrArg φ heq).trans (b.left x).property))
    apply (constantIntegerSheaf Y.smallEtaleTopology).property.hom_ext_ofArrows
      (fun _ : Fin 0 ↦ 𝟙 W)
    · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
      intro x
      exact (empty x).elim
    · intro k
      exact Fin.elim0 k

/-- The section of `underline ℤ` on `V` associated to a locally constant
integer-valued function, obtained by amalgamating constant sections on the
clopen level sets. -/
def locallyConstantIntegerSection (V : Y.Etale) (φ : V.left → ℤ)
    (hφ : IsLocallyConstant φ) :
    (constantIntegerSheaf Y.smallEtaleTopology).obj.obj (op V) :=
  ((constantIntegerSheaf Y.smallEtaleTopology).property.amalgamateOfArrows
        (locallyConstantLevelHom V φ hφ) (locallyConstantLevel_covers V φ hφ)
        (locallyConstantLevelFamily V φ hφ) (locallyConstantLevelFamily_compatible V φ hφ)).hom
    (ULift.up (1 : ℤ))

/-- The open of `X_V` corresponding to an admissible support, transported along
`pullbackSymmetry` to the weighting convention `pullback f V.hom`. -/
def supportOpen {V : Y.Etale} (A : Admissible f V) :
    (pullback f V.hom).Opens :=
  (pullbackSymmetry V.hom f).hom ''ᵁ A.ambient

/-- Restriction of a weighting to the transported ambient open of an admissible
support. -/
def supportRestriction {V : Y.Etale} (A : Admissible f V)
    (w : X → ℤ) (u : supportOpen f A) : ℤ :=
  w (((supportOpen f A).ι ≫ pullback.fst f V.hom) u)

/-- The point of the ambient étale object corresponding to a transported
support point. -/
def supportAmbientPoint {V : Y.Etale} (A : Admissible f V)
    (u : supportOpen f A) :
    (mk (A.ambient.ι ≫ baseChangeToSource f V)).left :=
  ⟨(pullbackSymmetry V.hom f).inv ((supportOpen f A).ι u), by
    rcases u.property with ⟨x, hx, hxu⟩
    change (pullbackSymmetry V.hom f).inv u.val ∈ A.ambient
    have heq : (pullbackSymmetry V.hom f).inv u.val = x :=
      (congrArg (fun z ↦ (pullbackSymmetry V.hom f).inv z) hxu).symm.trans
        (Scheme.hom_inv_apply (pullbackSymmetry V.hom f) x)
    exact heq.symm ▸ hx⟩

/-- Pointwise product of the integer values of a supported section of
`underline ℤ` with a weighting, on a transported admissible support. -/
def integerWeightedRestriction {V : Y.Etale} (A : Admissible f V)
    (σ : sections f (constantIntegerSheaf X.smallEtaleTopology) A) (w : X → ℤ)
    (u : supportOpen f A) : ℤ :=
  integerSectionValue (mk (A.ambient.ι ≫ baseChangeToSource f V)) σ.1
      (supportAmbientPoint f A u) *
    supportRestriction f A w u

/-- The nonzero support of the integer section in a single fibre. The ambient
open itself may have infinitely many points over the base point. -/
def integerFiberSupport {V : Y.Etale} (A : Admissible f V)
    (σ : sections f (constantIntegerSheaf X.smallEtaleTopology) A) (y : V.left) :
    Set (supportOpen f A) :=
  {u | ((supportOpen f A).ι ≫ pullback.snd f V.hom) u = y ∧
    integerSectionValue (mk (A.ambient.ι ≫ baseChangeToSource f V)) σ.1
      (supportAmbientPoint f A u) ≠ 0}

set_option backward.isDefEq.respectTransparency false in
/-- A supported section vanishes outside the admissible closed subset, whose
map to `V` is finite. Thus its nonzero support in each fibre is finite. -/
theorem integerFiberSupport_finite {V : Y.Etale} (A : Admissible f V)
    (σ : sections f (constantIntegerSheaf X.smallEtaleTopology) A) (y : V.left) :
    (integerFiberSupport f A σ y).Finite := by
  let g : supportOpen f A → baseChangeScheme f V :=
    fun u ↦ (pullbackSymmetry V.hom f).inv u.val
  have hg : Function.Injective g := by
    intro u v huv
    apply Subtype.ext
    have h := congrArg (fun z ↦ (pullbackSymmetry V.hom f).hom z) huv
    simpa only [g, Scheme.inv_hom_apply] using h
  let q := LocallyClosedReduction.ι A.subset ≫ baseChangeToBase f V
  letI : IsFinite q := A.toBase_isFinite
  have hfinite := (q.finite_preimage_singleton y).image
    (LocallyClosedReduction.ι A.subset)
  refine (hfinite.preimage hg.injOn).subset ?_
  intro u hu
  have hsupport : supportAmbientPoint f A u ∈
      abelianSheafSectionSupport (constantIntegerSheaf X.smallEtaleTopology)
        (mk (A.ambient.ι ≫ baseChangeToSource f V)) σ.val :=
    integerSectionValue_ne_zero_mem_support _ σ.val (supportAmbientPoint f A u) hu.2
  have hsubset : g u ∈ (A.subset : Set (baseChangeScheme f V)) :=
    (mem_abelianSheafSectionsSupportedIn_iff
      (constantIntegerSheaf X.smallEtaleTopology)
      (mk (A.ambient.ι ≫ baseChangeToSource f V))
      (A.ambient.ι ⁻¹' (A.subset : Set (baseChangeScheme f V))) σ.val).mp σ.property hsupport
  rw [← LocallyClosedReduction.range_ι A.subset] at hsubset
  obtain ⟨z, hz⟩ := hsubset
  refine ⟨z, ?_, hz⟩
  change baseChangeToBase f V ((LocallyClosedReduction.ι A.subset) z) = y
  rw [hz]
  change ((pullbackSymmetry V.hom f).inv ≫ pullback.fst V.hom f) u.val = y
  rw [pullbackSymmetry_inv_comp_fst]
  exact hu.1

/-- Sum a contribution over a section's finite nonzero fibre support. Neither
the ambient fibres nor the global range of the section need be finite. -/
def supportedFiberSum {ι κ : Type u} (p : ι → κ) (s a : ι → ℤ)
    (hf : ∀ y, {i | p i = y ∧ s i ≠ 0}.Finite) (y : κ) : ℤ :=
  (hf y).toFinset.sum a

/-- The separable-degree weighted contribution of an ambient point. -/
def integerFiberContribution {V : Y.Etale} (A : Admissible f V)
    (σ : sections f (constantIntegerSheaf X.smallEtaleTopology) A) (w : X → ℤ)
    (u : supportOpen f A) : ℤ :=
  integerWeightedRestriction f A σ w u *
    (@Field.finSepDegree
      (V.left.residueField (((supportOpen f A).ι ≫ pullback.snd f V.hom) u))
      ((supportOpen f A).toScheme.residueField u) _ _
      (Scheme.Hom.residueFieldAlgebra
        ((supportOpen f A).ι ≫ pullback.snd f V.hom) u) : ℤ)

/-- Integral over the finite nonzero support in each fibre, not over the
possibly infinite fibre of the ambient open. -/
def integerFiberIntegral {V : Y.Etale} (A : Admissible f V)
    (σ : sections f (constantIntegerSheaf X.smallEtaleTopology) A) (w : X → ℤ) :
    V.left → ℤ :=
  supportedFiberSum
    (fun u ↦ ((supportOpen f A).ι ≫ pullback.snd f V.hom) u)
    (fun u ↦ integerSectionValue (mk (A.ambient.ι ≫ baseChangeToSource f V)) σ.1
      (supportAmbientPoint f A u))
    (integerFiberContribution f A σ w) (integerFiberSupport_finite f A σ)

/-- The integral uses exactly the nonzero support in the specified fibre. -/
theorem integerFiberIntegral_eq {V : Y.Etale} (A : Admissible f V)
    (σ : sections f (constantIntegerSheaf X.smallEtaleTopology) A) (w : X → ℤ) (y : V.left) :
    integerFiberIntegral f A σ w y =
      (integerFiberSupport_finite f A σ y).toFinset.sum
        (integerFiberContribution f A σ w) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Fibre integration is additive, even when the nonzero supports differ. -/
theorem integerFiberIntegral_add {V : Y.Etale} (A : Admissible f V)
    (σ τ : sections f (constantIntegerSheaf X.smallEtaleTopology) A) (w : X → ℤ) :
    integerFiberIntegral f A (σ + τ) w =
      fun y ↦ integerFiberIntegral f A σ w y + integerFiberIntegral f A τ w y := by
  classical
  funext y
  let S (ρ : sections f (constantIntegerSheaf X.smallEtaleTopology) A) :=
    (integerFiberSupport_finite f A ρ y).toFinset
  let T := (S (σ + τ) ∪ S σ) ∪ S τ
  have hfiber (u : supportOpen f A) (hu : u ∈ T) :
      ((supportOpen f A).ι ≫ pullback.snd f V.hom) u = y := by
    simp only [T, Finset.mem_union, S, Set.Finite.mem_toFinset] at hu
    rcases hu with ((h | h) | h) <;> exact h.1
  have sum_eq (ρ : sections f (constantIntegerSheaf X.smallEtaleTopology) A)
      (hρ : S ρ ⊆ T) :
      integerFiberIntegral f A ρ w y = T.sum (integerFiberContribution f A ρ w) := by
    apply Finset.sum_subset hρ
    intro u hu hn
    have hz : integerSectionValue (mk (A.ambient.ι ≫ baseChangeToSource f V)) ρ.val
        (supportAmbientPoint f A u) = 0 := by
      by_contra hz
      exact hn ((Set.Finite.mem_toFinset _).mpr ⟨hfiber u hu, hz⟩)
    simp [integerFiberContribution, integerWeightedRestriction, hz]
  have hsum : S (σ + τ) ⊆ T :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hσ : S σ ⊆ T :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  rw [sum_eq (σ + τ) hsum, sum_eq σ hσ, sum_eq τ Finset.subset_union_right]
  trans T.sum (fun u ↦ integerFiberContribution f A σ w u + integerFiberContribution f A τ w u)
  · apply Finset.sum_congr rfl
    intro u hu
    have hval : integerSectionValue (mk (A.ambient.ι ≫ baseChangeToSource f V))
          (σ + τ).val (supportAmbientPoint f A u) =
        integerSectionValue (mk (A.ambient.ι ≫ baseChangeToSource f V))
          σ.val (supportAmbientPoint f A u) +
        integerSectionValue (mk (A.ambient.ι ≫ baseChangeToSource f V))
          τ.val (supportAmbientPoint f A u) := by
      change integerSectionValue _ (σ.val + τ.val) _ = _
      simp only [integerSectionValue, integerGermValue, map_add]
      rfl
    simp only [integerFiberContribution, integerWeightedRestriction, hval, add_mul]
  · exact Finset.sum_add_distrib

/-- The fibre integral of a supported integer section against a weighting is
locally constant. -/
theorem integerFiberIntegral_isLocallyConstant {V : Y.Etale}
    (A : Admissible f V) (σ : sections f (constantIntegerSheaf X.smallEtaleTopology) A)
    {w : X → ℤ} (hw : f.IsWeighting w) :
    IsLocallyConstant (integerFiberIntegral f A σ w) :=
  sorry

/-- Gluing the constant zero function gives the zero section. -/
private theorem locallyConstantIntegerSection_zero (V : Y.Etale)
    (hφ : IsLocallyConstant (fun _ : V.left ↦ (0 : ℤ))) :
    locallyConstantIntegerSection V (fun _ ↦ 0) hφ = 0 := by
  have hcover : Sieve.ofArrows _
      (fun _ : Unit ↦ locallyConstantLevelHom V (fun _ ↦ 0) hφ 0) ∈
        Y.smallEtaleTopology V := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
    intro x
    exact Set.mem_iUnion.mpr ⟨(), ⟨x, rfl⟩, rfl⟩
  have hzero : (constantIntegerSheaf Y.smallEtaleTopology).property.amalgamateOfArrows
      (locallyConstantLevelHom V (fun _ ↦ 0) hφ)
      (locallyConstantLevel_covers V (fun _ ↦ 0) hφ)
      (locallyConstantLevelFamily V (fun _ ↦ 0) hφ)
      (locallyConstantLevelFamily_compatible V (fun _ ↦ 0) hφ) = 0 := by
    apply (constantIntegerSheaf Y.smallEtaleTopology).property.hom_ext_ofArrows
      (fun _ : Unit ↦ locallyConstantLevelHom V (fun _ ↦ 0) hφ 0) hcover
    intro k
    rw [Presheaf.IsSheaf.amalgamateOfArrows_map]
    simp [locallyConstantLevelFamily]
  unfold locallyConstantIntegerSection
  rw [hzero]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Gluing locally constant integer functions preserves addition. -/
theorem locallyConstantIntegerSection_add (V : Y.Etale) (φ ψ : V.left → ℤ) (hφ : IsLocallyConstant φ)
    (hψ : IsLocallyConstant ψ) (hs : IsLocallyConstant (fun x ↦ φ x + ψ x)) :
    locallyConstantIntegerSection V (fun x ↦ φ x + ψ x) hs =
      locallyConstantIntegerSection V φ hφ + locallyConstantIntegerSection V ψ hψ := by
  let F := constantIntegerSheaf Y.smallEtaleTopology
  let glue (θ : V.left → ℤ) (hθ : IsLocallyConstant θ) : integerCoeff ⟶ F.obj.obj (op V) :=
    F.property.amalgamateOfArrows (locallyConstantLevelHom V θ hθ)
      (locallyConstantLevel_covers V θ hθ) (locallyConstantLevelFamily V θ hθ)
      (locallyConstantLevelFamily_compatible V θ hθ)
  have restrict (θ : V.left → ℤ) (hθ : IsLocallyConstant θ)
      (U : V.left.Opens) (n : ℤ) (hn : U ≤ locallyConstantLevelOpen V θ hθ n) :
      glue θ hθ ≫ F.obj.map
          (MorphismProperty.Over.homMk U.ι : mk (U.ι ≫ V.hom) ⟶ V).op =
        n • constantIntegerToSheafify (mk (U.ι ≫ V.hom)) := by
    let r := homOfLE V.hom hn
    have hr : r ≫ locallyConstantLevelHom V θ hθ n =
        (MorphismProperty.Over.homMk U.ι : mk (U.ι ≫ V.hom) ⟶ V) := by
      apply MorphismProperty.Over.Hom.ext
      exact Scheme.homOfLE_ι V.left hn
    have hc : constantIntegerToSheafify (locallyConstantLevelEtale V θ hθ n) ≫
        F.obj.map r.op = constantIntegerToSheafify (mk (U.ι ≫ V.hom)) := by
      have h := (toSheafify Y.smallEtaleTopology
        ((Functor.const Y.Etaleᵒᵖ).obj integerCoeff)).naturality r.op
      change 𝟙 integerCoeff ≫ constantIntegerToSheafify (mk (U.ι ≫ V.hom)) =
        constantIntegerToSheafify (locallyConstantLevelEtale V θ hθ n) ≫ F.obj.map r.op at h
      rw [Category.id_comp] at h
      exact h.symm
    calc
      _ = (glue θ hθ ≫ F.obj.map (locallyConstantLevelHom V θ hθ n).op) ≫
          F.obj.map r.op := by
        rw [Category.assoc, ← Functor.map_comp, ← op_comp, hr]
      _ = locallyConstantLevelFamily V θ hθ n ≫ F.obj.map r.op := by
        rw [show glue θ hθ ≫ F.obj.map (locallyConstantLevelHom V θ hθ n).op =
          locallyConstantLevelFamily V θ hθ n from
          F.property.amalgamateOfArrows_map _ _ _ _ n]
      _ = _ := by
        rw [locallyConstantLevelFamily, Category.assoc, hc,
          Preadditive.zsmul_comp, Category.id_comp]
  let U (a : ℤ × ℤ) := locallyConstantLevelOpen V φ hφ a.1 ⊓
    locallyConstantLevelOpen V ψ hψ a.2
  let i (a : ℤ × ℤ) : mk ((U a).ι ≫ V.hom) ⟶ V :=
    MorphismProperty.Over.homMk (U a).ι
  have hcover : Sieve.ofArrows _ i ∈ Y.smallEtaleTopology V := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
    intro x
    exact Set.mem_iUnion.mpr ⟨(φ x, ψ x), ⟨x, ⟨rfl, rfl⟩⟩, rfl⟩
  have heq : glue (fun x ↦ φ x + ψ x) hs = glue φ hφ + glue ψ hψ := by
    apply F.property.hom_ext_ofArrows i hcover
    intro a
    have ha : U a ≤ locallyConstantLevelOpen V (fun x ↦ φ x + ψ x) hs (a.1 + a.2) := by
      intro x hx
      exact congrArg₂ (· + ·) hx.1 hx.2
    rw [Preadditive.add_comp, restrict _ _ _ _ ha,
      restrict φ hφ (U a) a.1 inf_le_left,
      restrict ψ hψ (U a) a.2 inf_le_right, add_zsmul]
  exact ConcreteCategory.congr_hom heq (ULift.up (1 : ℤ))

set_option backward.isDefEq.respectTransparency false in
/-- Integrating the zero supported section gives the zero integer section. -/
private theorem integerSectionsHom_map_zero {V : Y.Etale} (A : Admissible f V)
    {w : X → ℤ} (hw : f.IsWeighting w) :
    locallyConstantIntegerSection V (integerFiberIntegral f A 0 w)
        (integerFiberIntegral_isLocallyConstant f A 0 hw) = 0 := by
  have hz : (0 : sections f (constantIntegerSheaf X.smallEtaleTopology) A).val = 0 := rfl
  have hIntegral : integerFiberIntegral f A 0 w = fun _ ↦ 0 := by
    funext y
    apply Finset.sum_eq_zero
    intro u hu
    simp [integerFiberContribution, integerWeightedRestriction, hz,
      integerSectionValue, integerGermValue]
  have zero_of_eq (φ : V.left → ℤ) (hφ : IsLocallyConstant φ)
      (hzero : φ = fun _ ↦ 0) : locallyConstantIntegerSection V φ hφ = 0 := by
    subst φ
    exact locallyConstantIntegerSection_zero V hφ
  exact zero_of_eq _ _ hIntegral

/-- Integration of supported integer sections is additive. -/
private theorem integerSectionsHom_map_add {V : Y.Etale} (A : Admissible f V)
    {w : X → ℤ} (hw : f.IsWeighting w)
    (σ τ : sections f (constantIntegerSheaf X.smallEtaleTopology) A) :
    locallyConstantIntegerSection V (integerFiberIntegral f A (σ + τ) w)
        (integerFiberIntegral_isLocallyConstant f A (σ + τ) hw) =
      locallyConstantIntegerSection V (integerFiberIntegral f A σ w)
        (integerFiberIntegral_isLocallyConstant f A σ hw) +
      locallyConstantIntegerSection V (integerFiberIntegral f A τ w)
        (integerFiberIntegral_isLocallyConstant f A τ hw) := by
  have add_of_eq (θ : V.left → ℤ) (hθ : IsLocallyConstant θ)
      (h : θ = fun y ↦ integerFiberIntegral f A σ w y + integerFiberIntegral f A τ w y) :
      locallyConstantIntegerSection V θ hθ =
        locallyConstantIntegerSection V (integerFiberIntegral f A σ w)
          (integerFiberIntegral_isLocallyConstant f A σ hw) +
        locallyConstantIntegerSection V (integerFiberIntegral f A τ w)
          (integerFiberIntegral_isLocallyConstant f A τ hw) := by
    subst θ
    exact locallyConstantIntegerSection_add V _ _ _ _ hθ
  exact add_of_eq _ _ (integerFiberIntegral_add f A σ τ w)

/-- The map `H_Z(underline ℤ) ⟶ underline ℤ(V)` sending a supported section `s`
to the fibre-integral section of the product of the values of `s` with `w`,
recovering `∑_{n ≠ 0} n • ∫_{U_n → V} w|U_n`. -/
def integerSectionsHom {V : Y.Etale} (A : Admissible f V)
    {w : X → ℤ} (hw : f.IsWeighting w) :
    sections f (constantIntegerSheaf X.smallEtaleTopology) A ⟶
      (constantIntegerSheaf Y.smallEtaleTopology).obj.obj (op V) :=
  AddCommGrpCat.ofHom
    { toFun := fun σ ↦
        locallyConstantIntegerSection V (integerFiberIntegral f A σ w)
          (integerFiberIntegral_isLocallyConstant f A σ hw)
      map_zero' := integerSectionsHom_map_zero f A hw
      map_add' := integerSectionsHom_map_add f A hw }

/-- Evaluating the integer support map returns the fibre-integral section of
the product of the section values with `w`. -/
theorem integerSectionsHom_apply {V : Y.Etale} (A : Admissible f V)
    {w : X → ℤ} (hw : f.IsWeighting w)
    (σ : sections f (constantIntegerSheaf X.smallEtaleTopology) A) :
    (integerSectionsHom f A hw).hom σ =
      locallyConstantIntegerSection V (integerFiberIntegral f A σ w)
        (integerFiberIntegral_isLocallyConstant f A σ hw) :=
  rfl

/-- Cocone of fibre-integral maps out of the finite-support diagram of
`underline ℤ` on `X_V`. -/
def integerCocone (V : Y.Etale) {w : X → ℤ} (hw : f.IsWeighting w) :
    Cocone (diagram f (constantIntegerSheaf X.smallEtaleTopology) V) :=
  Cocone.mk ((constantIntegerSheaf Y.smallEtaleTopology).obj.obj (op V))
    { app := fun A ↦ integerSectionsHom f A hw
      naturality := sorry }

/-- The component at `V` of the integer trace on `f_{p!} underline ℤ`. -/
def integerTraceApp (V : Y.Etale) {w : X → ℤ}
    (hw : f.IsWeighting w) :
    ((lowerShriekPresheaf f).obj (constantIntegerSheaf X.smallEtaleTopology)).obj (op V) ⟶
      (constantIntegerSheaf Y.smallEtaleTopology).obj.obj (op V) :=
  colimit.desc (diagram f (constantIntegerSheaf X.smallEtaleTopology) V)
    (integerCocone f V hw)

/-- The presheaf-level integer trace `f_{p!} underline ℤ ⟶ underline ℤ`. -/
def integerTracePresheaf {w : X → ℤ} (hw : f.IsWeighting w) :
    (lowerShriekPresheaf f).obj (constantIntegerSheaf X.smallEtaleTopology) ⟶
      (constantIntegerSheaf Y.smallEtaleTopology).obj where
  app V := integerTraceApp f V.unop hw
  naturality := sorry

/-- Evaluating the integer presheaf trace at `V` is `integerTraceApp`. -/
theorem integerTracePresheaf_app (V : Y.Etale) {w : X → ℤ}
    (hw : f.IsWeighting w) :
    (integerTracePresheaf f hw).app (op V) =
      integerTraceApp f V hw :=
  rfl

/-- The sheaf-level integer trace `Tr_{f, w, underline ℤ} : f_! underline ℤ ⟶ underline ℤ`. -/
def integerTrace {w : X → ℤ} (hw : f.IsWeighting w) :
    (lowerShriek f).obj (constantIntegerSheaf X.smallEtaleTopology) ⟶
      constantIntegerSheaf Y.smallEtaleTopology :=
  ((sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}).homEquiv
      ((lowerShriekPresheaf f).obj (constantIntegerSheaf X.smallEtaleTopology))
      (constantIntegerSheaf Y.smallEtaleTopology)).symm
    (integerTracePresheaf f hw)

end AlgebraicGeometry.Scheme.Etale.WeightingTrace

end
