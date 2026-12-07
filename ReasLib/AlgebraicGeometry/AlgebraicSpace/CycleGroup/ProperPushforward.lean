module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.IntegralImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidueField.Degree
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Transfer
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyCatenary
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper.Composition
public import ReasLib.Topology.Specialization.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.QuasiCompact.LocallyFinite

/-!
# Proper pushforward of cycles on algebraic spaces

The proper pushforward of a cycle along a morphism of good algebraic spaces
weights fibres of `Points.map` by residue degree when relative dimension is
preserved, and otherwise by zero. This realises `f_*` on cycle groups of a
fixed relative dimension.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Function Set

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Hom

/-- Residue degree of a morphism of good algebraic spaces, using decency of the
source and target induced by the good structure morphisms. -/
noncomputable def residueDegreeAlong {S : Scheme.{u}} {B X Y : AlgebraicSpace S}
    [IsQuasiSeparated B]
    (pX : X ⟶ B) [QuasiSeparated pX] (pY : Y ⟶ B) [QuasiSeparated pY]
    (h : X ⟶ Y) (x : Points X) : ℕ :=
  @residueDegree S X Y
    (@instIsDecent_of_isQuasiSeparated S X
      (IsQuasiSeparated.of_quasiSeparated pX))
    (@instIsDecent_of_isQuasiSeparated S Y
      (IsQuasiSeparated.of_quasiSeparated pY))
    h x

/-- Pushforward weight of a point: residue degree when `δ`-dimension is
preserved, and `0` otherwise. -/
noncomputable def mapCoeff {S : Scheme.{u}} {B X Y : AlgebraicSpace S}
    [IsQuasiSeparated B]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX] (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (δ : Points B → ℤ) (f : X ⟶ Y) (x : Points X) : ℕ :=
  if (relativeDimensionFunction pX) δ x =
      (relativeDimensionFunction pY) δ (Points.map f x) then
    residueDegreeAlong pX pY f x
  else 0

/-- The pushforward weight is residue degree on dimension-preserving points and
zero otherwise. -/
theorem mapCoeff_eq {S : Scheme.{u}} {B X Y : AlgebraicSpace S}
    [IsQuasiSeparated B]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX] (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (δ : Points B → ℤ) (f : X ⟶ Y) (x : Points X) :
    mapCoeff pX pY δ f x =
      if (relativeDimensionFunction pX) δ x =
          (relativeDimensionFunction pY) δ (Points.map f x) then
        residueDegreeAlong pX pY f x
      else 0 :=
  rfl

/-- The images of support points form a locally finite family under a
quasi-compact morphism. -/
private theorem locallyFinite_map_support {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [QuasiCompact f] (α : Function.locallyFinsupp (Points X) ℤ) :
    LocallyFinite fun x : α.support ↦ ({Points.map f x.val} : Set (Points Y)) := by
  apply (locallyFinite_closure_image f
    (fun x : α.support ↦ ⟨closure {x.val}, isClosed_closure⟩)
    (locallyFinite_support_closures α)).subset
  intro x y hy
  rcases Set.mem_singleton_iff.mp hy with rfl
  exact subset_closure ⟨x.val, subset_closure (by simp), rfl⟩

/-- Only finitely many support points of a locally finite cycle lie in a fibre
of a quasi-compact morphism. -/
private theorem finite_fiber_inter_support {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [QuasiCompact f] (α : Function.locallyFinsupp (Points X) ℤ)
    (y : Points Y) : (Points.map f ⁻¹' {y} ∩ α.support).Finite := by
  have h := (locallyFinite_map_support f α).point_finite y
  refine (h.image Subtype.val).subset ?_
  intro x hx
  exact ⟨⟨x, hx.2⟩, Set.mem_singleton_iff.mpr hx.1.symm, rfl⟩

/-- Fibrewise residue-weighted sums along a proper morphism have locally finite
support. -/
theorem properPushforward_locallyFiniteSupport {S : Scheme.{u}}
    {B X Y : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (f : X ⟶ Y) [Proper f] (hf : f ≫ pY = pX)
    (α : Function.locallyFinsupp (Points X) ℤ) :
    LocallyFiniteSupport fun y : Points Y ↦
      ∑ᶠ x ∈ Points.map f ⁻¹' {y}, (mapCoeff pX pY δ f x : ℤ) * α x := by
  intro y
  obtain ⟨t, ht, hfin⟩ := locallyFinite_map_support f α y
  refine ⟨t, ht, (hfin.image (fun x : α.support ↦ Points.map f x.val)).subset ?_⟩
  intro z hz
  obtain ⟨x, hx, hα⟩ := exists_ne_zero_of_finsum_mem_ne_zero hz.2
  have hfx : Points.map f x = z := hx
  have hxα : x ∈ α.support := by
    intro ha
    exact hα (by simp [ha])
  exact ⟨⟨x, hxα⟩, ⟨z, Set.mem_singleton_iff.mpr hfx.symm, hz.1⟩, hfx⟩

/-- Proper pushforward of a cycle, summing residue-weighted fibres of
`Points.map f`. -/
def properPushforwardCycle {S : Scheme.{u}} {B X Y : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (f : X ⟶ Y) [Proper f] (hf : f ≫ pY = pX)
    (α : Function.locallyFinsupp (Points X) ℤ) :
    Function.locallyFinsupp (Points Y) ℤ where
  toFun y :=
    ∑ᶠ x ∈ Points.map f ⁻¹' {y}, (mapCoeff pX pY δ f x : ℤ) * α x
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' y _ :=
    properPushforward_locallyFiniteSupport pX pY δ f hf α y

/-- Proper pushforward of cycles evaluates as the residue-weighted fibre sum. -/
theorem properPushforwardCycle_apply {S : Scheme.{u}}
    {B X Y : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (f : X ⟶ Y) [Proper f] (hf : f ≫ pY = pX)
    (α : Function.locallyFinsupp (Points X) ℤ) (y : Points Y) :
    properPushforwardCycle pX pY δ f hf α y =
      ∑ᶠ x ∈ Points.map f ⁻¹' {y}, (mapCoeff pX pY δ f x : ℤ) * α x :=
  rfl

/-- Proper pushforward preserves relative degree `k`. -/
theorem properPushforward_mem_cycleGroup {S : Scheme.{u}}
    {B X Y : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (f : X ⟶ Y) [Proper f] (hf : f ≫ pY = pX) (k : ℤ)
    {α : Function.locallyFinsupp (Points X) ℤ}
    (hα : α ∈ (cycleGroup pX) δ k) :
    properPushforwardCycle pX pY δ f hf α ∈ (cycleGroup pY) δ k := by
  classical
  intro y hy
  by_contra hdim
  apply hy
  rw [properPushforwardCycle_apply]
  apply finsum_eq_zero_of_forall_eq_zero
  intro x
  by_cases hx : x ∈ Points.map f ⁻¹' {y}
  · rw [finsum_eq_if, if_pos hx]
    have hxy : Points.map f x = y := hx
    by_cases hxα : α x = 0
    · simp [hxα]
    · have hdimx := (mem_cycleGroup pX δ k α).mp hα x hxα
      have hne : relativeDimensionFunction pX δ x ≠
          relativeDimensionFunction pY δ (Points.map f x) := by
        rw [hdimx, hxy]
        exact Ne.symm hdim
      simp [mapCoeff, hne]
  · simp [hx]

/-- Proper pushforward sends the zero locally finite cycle to zero. -/
theorem properPushforwardCycle_zero {S : Scheme.{u}} {B X Y : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (f : X ⟶ Y) [Proper f] (hf : f ≫ pY = pX) :
    properPushforwardCycle pX pY δ f hf 0 = 0 := by
  ext y
  simp [properPushforwardCycle_apply]

/-- Proper pushforward preserves addition of locally finite cycles. -/
theorem properPushforwardCycle_add {S : Scheme.{u}} {B X Y : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (f : X ⟶ Y) [Proper f] (hf : f ≫ pY = pX)
    (α β : Function.locallyFinsupp (Points X) ℤ) :
    properPushforwardCycle pX pY δ f hf (α + β) =
      properPushforwardCycle pX pY δ f hf α +
        properPushforwardCycle pX pY δ f hf β := by
  classical
  ext y
  change properPushforwardCycle pX pY δ f hf (α + β) y =
    properPushforwardCycle pX pY δ f hf α y + properPushforwardCycle pX pY δ f hf β y
  simp only [properPushforwardCycle_apply]
  change (∑ᶠ x ∈ Points.map f ⁻¹' {y}, (mapCoeff pX pY δ f x : ℤ) * (α x + β x)) = _
  simp only [mul_add]
  apply finsum_mem_add_distrib'
  · exact (finite_fiber_inter_support f α y).subset fun x hx ↦
      ⟨hx.1, fun ha ↦ hx.2 (by simp [ha])⟩
  · exact (finite_fiber_inter_support f β y).subset fun x hx ↦
      ⟨hx.1, fun hb ↦ hx.2 (by simp [hb])⟩

/-- Proper pushforward as an additive map `Z_k(X) → Z_k(Y)`. -/
def properPushforwardHom {S : Scheme.{u}} {B X Y : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (f : X ⟶ Y) [Proper f] (hf : f ≫ pY = pX) (k : ℤ) :
    (cycleGroup pX) δ k →+ (cycleGroup pY) δ k where
  toFun α :=
    ⟨properPushforwardCycle pX pY δ f hf α,
      properPushforward_mem_cycleGroup pX pY δ f hf k α.property⟩
  map_zero' := by
    apply Subtype.ext
    exact properPushforwardCycle_zero pX pY δ f hf
  map_add' α β := by
    apply Subtype.ext
    exact properPushforwardCycle_add pX pY δ f hf α β

/-- The underlying cycle of the additive proper pushforward is the
residue-weighted pushforward of the underlying cycle. -/
theorem properPushforwardHom_apply {S : Scheme.{u}} {B X Y : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (f : X ⟶ Y) [Proper f] (hf : f ≫ pY = pX) (k : ℤ)
    (α : (cycleGroup pX) δ k) :
    (properPushforwardHom pX pY δ f hf k α).val =
      properPushforwardCycle pX pY δ f hf α :=
  rfl

private theorem finsum_fiberwise_of_finite_support
    {A B : Type*} (f : A → B) (w : A → ℤ) (hw : (support w).Finite) :
    (∑ᶠ b, ∑ᶠ x ∈ f ⁻¹' {b}, w x) = ∑ᶠ x, w x := by
  classical
  have hfiber (b : B) : (∑ᶠ x ∈ f ⁻¹' {b}, w x) =
      ∑ x ∈ hw.toFinset with f x = b, w x := by
    apply finsum_cond_eq_sum_of_cond_iff
    intro x hx
    simp [hw.mem_toFinset.mpr hx]
  simp_rw [hfiber]
  exact (finsum_sum_filter f hw.toFinset w).trans (finsum_eq_sum w hw).symm
private theorem finsum_weighted_comp
    {A B C : Type*} (f : A → B) (g : B → C)
    (a : A → ℤ) (b : B → ℤ) (α : A → ℤ) (z : C)
    (h : ((g ∘ f) ⁻¹' {z} ∩ support α).Finite) :
    (∑ᶠ y ∈ g ⁻¹' {z}, b y * ∑ᶠ x ∈ f ⁻¹' {y}, a x * α x) =
      ∑ᶠ x ∈ (g ∘ f) ⁻¹' {z}, (b (f x) * a x) * α x := by
  classical
  let w : A → ℤ := fun x ↦ if g (f x) = z then (b (f x) * a x) * α x else 0
  have hw : (support w).Finite := by
    refine h.subset ?_
    intro x hx
    by_cases hg : g (f x) = z
    · exact ⟨hg, fun hα ↦ hx (by simp [w, hα])⟩
    · exact False.elim (hx (by simp [w, hg]))
  have hfiber (y : B) :
      (∑ᶠ _ : y ∈ g ⁻¹' {z}, b y * ∑ᶠ x ∈ f ⁻¹' {y}, a x * α x) =
        ∑ᶠ x ∈ f ⁻¹' {y}, w x := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, finsum_eq_if]
    by_cases hy : g y = z
    · rw [if_pos hy, mul_finsum]
      apply finsum_congr
      intro x
      by_cases hx : f x = y <;> simp [w, hx, hy, mul_assoc]
    · rw [if_neg hy]
      symm
      apply finsum_eq_zero_of_forall_eq_zero
      intro x
      by_cases hx : f x = y <;> simp [w, hx, hy]
  simp_rw [hfiber]
  rw [finsum_fiberwise_of_finite_support f w hw]
  simp [w, finsum_eq_if, Function.comp_def]

private theorem mapCoeff_comp {S : Scheme.{u}} {B X Y Z : AlgebraicSpace S}
    [IsQuasiSeparated B]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (pZ : Z ⟶ B) [QuasiSeparated pZ] [LocallyOfFiniteType pZ]
    (δ : Points B → ℤ)
    (f : X ⟶ Y) [LocallyOfFiniteType f] (g : Y ⟶ Z) [LocallyOfFiniteType g]
    (hf : f ≫ pY = pX) (hg : g ≫ pZ = pY) (x : Points X) :
    mapCoeff pX pZ δ (f ≫ g) x =
      mapCoeff pX pY δ f x * mapCoeff pY pZ δ g (Points.map f x) := by
  have hXY : relativeDimensionFunction pX δ x =
      relativeDimensionFunction f (relativeDimensionFunction pY δ) x := by
    simpa only [hf] using congrFun (relativeDimensionFunction_comp f pY δ) x
  change relativeDimensionFunction pX δ x =
    relativeDimensionFunction pY δ (Points.map f x) + (residueFieldTrdegAt f x : ℤ) at hXY
  have hYZ : relativeDimensionFunction pY δ (Points.map f x) =
      relativeDimensionFunction g (relativeDimensionFunction pZ δ) (Points.map f x) := by
    simpa only [hg] using congrFun (relativeDimensionFunction_comp g pZ δ) (Points.map f x)
  change relativeDimensionFunction pY δ (Points.map f x) =
    relativeDimensionFunction pZ δ (Points.map g (Points.map f x)) +
      (residueFieldTrdegAt g (Points.map f x) : ℤ) at hYZ
  by_cases hXZ : relativeDimensionFunction pX δ x =
      relativeDimensionFunction pZ δ (Points.map g (Points.map f x))
  · have hxy : relativeDimensionFunction pX δ x =
        relativeDimensionFunction pY δ (Points.map f x) := by omega
    have hyz : relativeDimensionFunction pY δ (Points.map f x) =
        relativeDimensionFunction pZ δ (Points.map g (Points.map f x)) := by omega
    simp only [mapCoeff, Points.map_comp, hXZ, hxy, hyz, if_true, residueDegreeAlong]
    exact @residueDegree_comp S X Y Z
      (@instIsDecent_of_isQuasiSeparated S X (IsQuasiSeparated.of_quasiSeparated pX))
      (@instIsDecent_of_isQuasiSeparated S Y (IsQuasiSeparated.of_quasiSeparated pY))
      (@instIsDecent_of_isQuasiSeparated S Z (IsQuasiSeparated.of_quasiSeparated pZ)) f g x
  · by_cases hxy : relativeDimensionFunction pX δ x =
        relativeDimensionFunction pY δ (Points.map f x)
    · have hyz : relativeDimensionFunction pY δ (Points.map f x) ≠
          relativeDimensionFunction pZ δ (Points.map g (Points.map f x)) := by omega
      simp [mapCoeff, Points.map_comp, hXZ, hxy, hyz]
    · simp [mapCoeff, Points.map_comp, hXZ, hxy]

/-- Proper pushforward of raw locally finite cycles is functorial in the
morphism. -/
theorem properPushforwardCycle_comp {S : Scheme.{u}}
    {B X Y Z : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (pZ : Z ⟶ B) [QuasiSeparated pZ] [LocallyOfFiniteType pZ]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (f : X ⟶ Y) [Proper f] (g : Y ⟶ Z) [Proper g]
    (hf : f ≫ pY = pX) (hg : g ≫ pZ = pY)
    (α : Function.locallyFinsupp (Points X) ℤ) :
    properPushforwardCycle pY pZ δ g hg
        (properPushforwardCycle pX pY δ f hf α) =
      properPushforwardCycle pX pZ δ (f ≫ g) (by rw [Category.assoc, hg, hf])
        α := by
  classical
  ext z
  simp only [properPushforwardCycle_apply]
  have hmap : Points.map (f ≫ g) = Points.map g ∘ Points.map f := by
    funext x
    exact Points.map_comp f g x
  have hfin := finite_fiber_inter_support (f ≫ g) α z
  rw [hmap] at hfin
  rw [finsum_weighted_comp (Points.map f) (Points.map g)
    (fun x ↦ (mapCoeff pX pY δ f x : ℤ))
    (fun y ↦ (mapCoeff pY pZ δ g y : ℤ)) (α : Points X → ℤ) z hfin, hmap]
  apply finsum_congr
  intro x
  apply finsum_congr
  intro hx
  rw [mapCoeff_comp pX pY pZ δ f g hf hg x]
  simp only [Nat.cast_mul, mul_comm]

/-- Successive proper pushforwards of cycles of relative dimension `k` equal
proper pushforward along the composite morphism. -/
theorem properPushforward_comp {S : Scheme.{u}} {B X Y Z : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (pZ : Z ⟶ B) [QuasiSeparated pZ] [LocallyOfFiniteType pZ]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (f : X ⟶ Y) [Proper f] (g : Y ⟶ Z) [Proper g]
    (hf : f ≫ pY = pX) (hg : g ≫ pZ = pY) (k : ℤ) :
    (properPushforwardHom pY pZ δ g hg k).comp
        (properPushforwardHom pX pY δ f hf k) =
      properPushforwardHom pX pZ δ (f ≫ g) (by rw [Category.assoc, hg, hf])
        k := by
  ext α : 1
  apply Subtype.ext
  exact properPushforwardCycle_comp pX pY pZ δ f g hf hg α

private theorem closedSubspaceDeltaDimension_eq_at_genericPoint
    {S : Scheme.{u}} {B X : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (Z : ClosedSubspace X) (ξ : Points X) (hξ : IsGenericPoint ξ Z.pointsSet) :
    closedSubspaceDeltaDimension pX δ Z = (relativeDimensionFunction pX δ ξ : EInt) := by
  let T : TopologicalSpace.IrreducibleCloseds (Points X) :=
    ⟨Z.pointsSet, hξ.isIrreducible, Z.isClosed_pointsSet⟩
  exact (closedSetDeltaDimension_irreducibleCloseds pX δ T).trans
    (congrArg (fun n : ℤ ↦ (n : EInt))
      (deltaDimension_eq_of_isGenericPoint pX δ T ξ hξ))

open scoped Classical in
private theorem properPushforwardCycle_single {S : Scheme.{u}} {B X Y : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (f : X ⟶ Y) [Proper f] (hf : f ≫ pY = pX) (x : Points X) :
    properPushforwardCycle pX pY δ f hf (locallyFinsuppWithin.single x 1) =
      (mapCoeff pX pY δ f x : ℤ) • locallyFinsuppWithin.single (Points.map f x) 1 := by
  classical
  ext y
  change properPushforwardCycle pX pY δ f hf (locallyFinsuppWithin.single x 1) y =
    (mapCoeff pX pY δ f x : ℤ) * locallyFinsuppWithin.single (Points.map f x) (1 : ℤ) y
  simp only [properPushforwardCycle_apply, locallyFinsuppWithin.single_apply]
  rw [finsum_eq_single _ x]
  · by_cases h : Points.map f x = y
    · simp [h]
    · simp [h, Ne.symm h]
  · intro z hz
    simp [hz]

private theorem mapCoeff_integralClosedSubspace {S : Scheme.{u}} {B X Y : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (f : X ⟶ Y) [Proper f] (hf : f ≫ pY = pX) (k : ℤ) [IsDecent Y]
    (Z : ClosedSubspace X) [IsIntegral Z.X]
    (hZ : closedSubspaceDeltaDimension pX δ Z = (k : EInt)) :
    let ξ := Points.map Z.ι (ClosedSubspace.integralGenericPoint Z)
    mapCoeff pX pY δ f ξ =
      if closedSubspaceDeltaDimension pY δ (Z.integralImage f) < (k : EInt) then
        0 else residueDegreeAlong pX pY f ξ := by
  classical
  dsimp only
  let ξ := Points.map Z.ι (ClosedSubspace.integralGenericPoint Z)
  change mapCoeff pX pY δ f ξ =
    if closedSubspaceDeltaDimension pY δ (Z.integralImage f) < (k : EInt) then
      0 else residueDegreeAlong pX pY f ξ
  have hξ : IsGenericPoint ξ Z.pointsSet := by
    have h := (ClosedSubspace.isGenericPoint_integralGenericPoint Z).image
      (Points.continuous_map Z.ι)
    rw [Set.image_univ] at h
    change IsGenericPoint ξ (closure Z.pointsSet) at h
    rwa [Z.isClosed_pointsSet.closure_eq] at h
  have hdimX : relativeDimensionFunction pX δ ξ = k := by
    exact WithBotTop.coe_injective ((closedSubspaceDeltaDimension_eq_at_genericPoint pX δ Z ξ hξ).symm.trans hZ)
  have hdimY : closedSubspaceDeltaDimension pY δ (Z.integralImage f) =
      (relativeDimensionFunction pY δ (Points.map f ξ) : EInt) := by
    apply closedSubspaceDeltaDimension_eq_at_genericPoint
    simpa only [Points.map_comp] using ClosedSubspace.isGenericPoint_integralImage Z f
  have hdimle : relativeDimensionFunction pY δ (Points.map f ξ) ≤ k := by
    have h : relativeDimensionFunction pX δ ξ =
        relativeDimensionFunction f (relativeDimensionFunction pY δ) ξ := by
      simpa only [hf] using congrFun (relativeDimensionFunction_comp f pY δ) ξ
    change relativeDimensionFunction pX δ ξ =
      relativeDimensionFunction pY δ (Points.map f ξ) + (residueFieldTrdegAt f ξ : ℤ) at h
    omega
  have hle : closedSubspaceDeltaDimension pY δ (Z.integralImage f) ≤ (k : EInt) := by
    rw [hdimY]
    exact WithBotTop.coe_le_coe.mpr hdimle
  have heq : closedSubspaceDeltaDimension pY δ (Z.integralImage f) = (k : EInt) ↔
      relativeDimensionFunction pX δ ξ = relativeDimensionFunction pY δ (Points.map f ξ) := by
    rw [hdimY, hdimX]
    exact ⟨fun h ↦ (WithBotTop.coe_injective h).symm,
      fun h ↦ congrArg (fun n : ℤ ↦ (n : EInt)) h.symm⟩
  by_cases hlt : closedSubspaceDeltaDimension pY δ (Z.integralImage f) < (k : EInt)
  · have hne := mt heq.mpr (ne_of_lt hlt)
    simp [mapCoeff, hlt, hne]
  · have he := heq.mp (le_antisymm hle (le_of_not_gt hlt))
    simp [mapCoeff, hlt, he]

open scoped Classical in
/-- The proper pushforward of the singleton cycle of an integral closed subspace
of relative dimension `k` is zero if its integral image has dimension less than
`k`, and otherwise is the residue degree at its generic point times the singleton
cycle of the image generic point. -/
theorem properPushforwardCycle_integralClosedSubspace
    {S : Scheme.{u}} {B X Y : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (f : X ⟶ Y) [Proper f] (hf : f ≫ pY = pX) (k : ℤ) [IsDecent Y]
    (Z : ClosedSubspace X) [IsIntegral Z.X]
    (hZ : AlgebraicGeometry.AlgebraicSpace.Hom.closedSubspaceDeltaDimension pX δ Z = (k : EInt)) :
    let ξ := Points.map Z.ι (ClosedSubspace.integralGenericPoint Z)
    properPushforwardCycle pX pY δ f hf
        (locallyFinsuppWithin.single ξ 1) =
      if AlgebraicGeometry.AlgebraicSpace.Hom.closedSubspaceDeltaDimension pY δ (Z.integralImage f) < (k : EInt) then
        0
      else
        (residueDegreeAlong pX pY f ξ : ℤ) •
          locallyFinsuppWithin.single
            (Points.map (Z.ι ≫ f) (ClosedSubspace.integralGenericPoint Z)) 1 := by
  classical
  dsimp only
  rw [properPushforwardCycle_single,
    mapCoeff_integralClosedSubspace pX pY δ f hf k Z hZ]
  split_ifs
  · simp
  · simp only [Points.map_comp]

end Hom

end AlgebraicGeometry.AlgebraicSpace
