module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.OpenPullback
public import ReasLib.AlgebraicGeometry.CycleGroup
public import ReasLib.AlgebraicGeometry.CycleGroup.FlatPullback
public import ReasLib.AlgebraicGeometry.CycleGroup.Reindex
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.Operations
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction

/-!
# Localization of cycle groups at an open subscheme

This file defines the fixed-degree cycle-group maps associated to an open subscheme and its
reduced closed complement, packages them as a short complex, and states its exactness.
-/

@[expose] public section

open CategoryTheory Function Set Topology

noncomputable section


universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- A closed-subscheme component multiplicity can be computed intrinsically on its
stalk: restriction of scalars along the surjective immersion stalk map preserves length. -/
theorem componentMultiplicity_eq_intrinsicLength
    {X : Scheme.{u}} [IsLocallyNoetherian X] (Z : X.IdealSheafData)
    (ξ : genericPoints Z.subscheme) :
    componentMultiplicity Z ξ =
      (Module.length (Z.subscheme.presheaf.stalk ξ.1)
        (Z.subscheme.presheaf.stalk ξ.1)).toNat := by
  let K := Z.subscheme.presheaf.stalk ξ.1
  let R := X.presheaf.stalk (Z.subschemeι ξ.1)
  let φ : R →+* K := (Z.subschemeι.stalkMap ξ.1).hom
  let M := (ModuleCat.restrictScalars φ).obj (ModuleCat.of K K)
  letI : RingHomSurjective φ := ⟨Z.subschemeι.stalkMap_surjective ξ.1⟩
  let l : M →ₛₗ[φ] K :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change (Module.length R M).toNat = (Module.length K K).toNat
  congr 1
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso
      (Submodule.orderIsoMapComapOfBijective l Function.bijective_id)]

/-- The length of a ring as a module over itself is invariant under a specified ring
isomorphism. This uses the actual semilinear map underlying that isomorphism. -/
theorem selfLength_eq_of_ringEquiv {R T : Type u} [CommRing R] [CommRing T]
    (e : R ≃+* T) : Module.length R R = Module.length T T := by
  let φ : R →+* T := e.toRingHom
  letI : RingHomSurjective φ := ⟨e.surjective⟩
  let l : R →ₛₗ[φ] T :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := e.map_mul }
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso
      (Submodule.orderIsoMapComapOfBijective l e.bijective)]

/-- Open base change of a closed subscheme preserves each associated-cycle coefficient.
The comparison uses the canonical pullback and its actual open-immersion stalk maps. -/
theorem associatedCycle_comap_open_apply
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [IsOpenImmersion f] (Z : Y.IdealSheafData)
    (dX : X → ℤ) (dY : Y → ℤ) (hd : ∀ x, dX x = dY (f x)) (k : ℤ) (x : X) :
    (associatedCycle (Z.comap f) dX k).1 x = (associatedCycle Z dY k).1 (f x) := by
  classical
  let g : (Z.comap f).subscheme ⟶ Z.subscheme :=
    (Z.comapIso f).hom ≫ CategoryTheory.Limits.pullback.snd f Z.subschemeι
  haveI : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion
    ((Z.comapIso f).hom ≫ CategoryTheory.Limits.pullback.snd f Z.subschemeι))
  have hg : g ≫ Z.subschemeι = (Z.comap f).subschemeι ≫ f := by
    dsimp [g]
    rw [Category.assoc, ← CategoryTheory.Limits.pullback.condition,
      Z.comapIso_hom_fst_assoc]
  have hgeneric (z : (Z.comap f).subscheme) :
      z ∈ genericPoints (Z.comap f).subscheme ↔ g z ∈ genericPoints Z.subscheme := by
    rw [Scheme.PointClosure.mem_genericPoints_iff_forall_specializes,
      Scheme.PointClosure.mem_genericPoints_iff_forall_specializes]
    constructor
    · intro hz y hy
      have hyRange : y ∈ Set.range g :=
        hy.mem_open g.isOpenEmbedding.isOpen_range ⟨z, rfl⟩
      obtain ⟨z', rfl⟩ := hyRange
      exact congrArg g (hz z' (g.isEmbedding.isInducing.specializes_iff.mp hy))
    · intro hz z' hy
      apply g.isEmbedding.injective
      exact hz (g z') (hy.map g.continuous)
  have hmult (ξ : genericPoints (Z.comap f).subscheme) :
      componentMultiplicity (Z.comap f) ξ =
        componentMultiplicity Z ⟨g ξ.1, (hgeneric ξ.1).mp ξ.2⟩ := by
    rw [componentMultiplicity_eq_intrinsicLength, componentMultiplicity_eq_intrinsicLength]
    exact congrArg ENat.toNat (selfLength_eq_of_ringEquiv
      (asIso (g.stalkMap ξ.1)).commRingCatIsoToRingEquiv).symm
  by_cases hx : ∃ ξ : genericPoints (Z.comap f).subscheme,
      (Z.comap f).subschemeι ξ.1 = x
  · obtain ⟨ξ, rfl⟩ := hx
    have he : Z.subschemeι (g ξ.1) = f ((Z.comap f).subschemeι ξ.1) :=
      congrArg (fun a : (Z.comap f).subscheme ⟶ Y ↦ a ξ.1) hg
    rw [associatedCycle_apply_genericPoint, ← he,
      associatedCycle_apply_genericPoint Z dY k ⟨g ξ.1, (hgeneric ξ.1).mp ξ.2⟩,
      hmult, hd]
    rw [he]
  · rw [associatedCycle_apply_eq_zero_of_not_genericPoint _ _ _ _ hx]
    symm
    apply associatedCycle_apply_eq_zero_of_not_genericPoint
    rintro ⟨η, hη⟩
    obtain ⟨z, hzx, hzη⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := f) (g := Z.subschemeι) x η.1 hη.symm
    let z' := (Z.comapIso f).inv z
    have hz'x : (Z.comap f).subschemeι z' = x := by
      change ((Z.comapIso f).inv ≫ (Z.comap f).subschemeι) z = x
      rw [Z.comapIso_inv_subschemeι]
      exact hzx
    have hz'η : g z' = η.1 := by
      change ((Z.comapIso f).inv ≫
        ((Z.comapIso f).hom ≫ CategoryTheory.Limits.pullback.snd f Z.subschemeι)) z = _
      rw [Iso.inv_hom_id_assoc]
      exact hzη
    apply hx
    exact ⟨⟨z', (hgeneric z').mpr (hz'η.symm ▸ η.2)⟩, hz'x⟩

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.PointClosure

/-- Restricting a reduced point closure to an open containing its point gives the
reduced closure of that same point in the open subscheme. -/
theorem ideal_comap_open {X : Scheme.{u}} (U : X.Opens) (x : U.toScheme) :
    (reducedStructure (U.ι x)).ideal.comap U.ι = (reducedStructure x).ideal := by
  let Z := (reducedStructure (U.ι x)).ideal
  let g : (Z.comap U.ι).subscheme ⟶ Z.subscheme :=
    (Z.comapIso U.ι).hom ≫ CategoryTheory.Limits.pullback.snd U.ι Z.subschemeι
  haveI : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion
    ((Z.comapIso U.ι).hom ≫ CategoryTheory.Limits.pullback.snd U.ι Z.subschemeι))
  haveI : IsReduced Z.subscheme :=
    inferInstanceAs (IsReduced (Scheme.IdealSheafData.vanishingIdeal
      (closedSubset (U.ι x))).subscheme)
  haveI : IsReduced (Z.comap U.ι).subscheme := isReduced_of_isOpenImmersion g
  change Z.comap U.ι = Scheme.IdealSheafData.vanishingIdeal (closedSubset x)
  have hrad : (Z.comap U.ι).radical = Z.comap U.ι :=
    (Scheme.IdealSheafData.subscheme_isReduced_iff_radical_eq (Z.comap U.ι)).mp inferInstance
  rw [← hrad, ← Scheme.IdealSheafData.vanishingIdeal_support]
  congr 1
  rw [Scheme.IdealSheafData.support_comap]
  change (reducedStructure (U.ι x)).ideal.support.preimage U.ι.continuous = closedSubset x
  rw [(reducedStructure (U.ι x)).support_eq]
  apply TopologicalSpace.Closeds.ext
  change U.ι ⁻¹' closure ({U.ι x} : Set X) = closure ({x} : Set U.toScheme)
  rw [U.ι.isEmbedding.closure_eq_preimage_closure_image, Set.image_singleton]

end AlgebraicGeometry.Scheme.PointClosure

namespace AlgebraicGeometry.CycleGroup.Localization

variable {S X : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]

/-- Restriction to an open subscheme preserves the relative degree of cycles. -/
theorem openPullback_mem_dimensionSubgroup (U : X.Opens) (k : ℤ)
    (α : CycleGroup X (p.relativeDimensionFunction δ) k) :
    AlgebraicCycle.openPullback U
        (CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) k α) ∈
      AlgebraicCycle.dimensionSubgroup ((U.ι ≫ p).relativeDimensionFunction δ) k := sorry

/-- The value of coefficientwise restriction on a cycle of fixed relative degree. -/
noncomputable def openPullbackValue (U : X.Opens) (k : ℤ)
    (α : CycleGroup X (p.relativeDimensionFunction δ) k) :
    CycleGroup U.toScheme ((U.ι ≫ p).relativeDimensionFunction δ) k :=
  ⟨AlgebraicCycle.openPullback U
      (CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) k α),
    openPullback_mem_dimensionSubgroup p δ U k α⟩

/-- Coefficientwise restriction sends the zero cycle to zero. -/
theorem openPullbackValue_zero (U : X.Opens) (k : ℤ) :
    openPullbackValue p δ U k 0 = 0 := by
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro x
  rfl

/-- Coefficientwise restriction preserves addition of cycles. -/
theorem openPullbackValue_add (U : X.Opens) (k : ℤ)
    (α β : CycleGroup X (p.relativeDimensionFunction δ) k) :
    openPullbackValue p δ U k (α + β) =
      openPullbackValue p δ U k α + openPullbackValue p δ U k β := by
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro x
  rfl

/-- Pullback of cycles of fixed relative degree to an open subscheme. -/
noncomputable def openPullback (U : X.Opens) (k : ℤ) :
    CycleGroup X (p.relativeDimensionFunction δ) k →+
      CycleGroup U.toScheme ((U.ι ≫ p).relativeDimensionFunction δ) k where
  toFun := openPullbackValue p δ U k
  map_zero' := openPullbackValue_zero p δ U k
  map_add' := openPullbackValue_add p δ U k

/-- Open pullback restricts the coefficient function along the canonical open immersion. -/
theorem openPullback_apply (U : X.Opens) (k : ℤ)
    (α : CycleGroup X (p.relativeDimensionFunction δ) k) (u : U.toScheme) :
    CycleGroup.toAlgebraicCycle ((U.ι ≫ p).relativeDimensionFunction δ) k
        (openPullback p δ U k α) u =
      CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) k α (U.ι u) := rfl

/-- Degree transport commutes with coefficientwise open restriction. -/
theorem openPullback_reindex (U : X.Opens) {a b : ℤ} (h : a = b)
    (α : CycleGroup X (p.relativeDimensionFunction δ) a) :
    openPullback p δ U b (CycleGroup.reindex (p.relativeDimensionFunction δ) h α) =
      CycleGroup.reindex ((U.ι ≫ p).relativeDimensionFunction δ) h
        (openPullback p δ U a α) := by
  subst b
  rfl

open Classical in
/-- Extending the coefficients by zero takes the closure of each integral component.
Local Noetherianity ensures that this family of closures remains locally finite. -/
theorem closureCoefficients_locallyFiniteSupport (U : X.Opens) (k : ℤ)
    (α : CycleGroup U.toScheme ((U.ι ≫ p).relativeDimensionFunction δ) k) :
    LocallyFiniteSupport (fun x : X ↦
      if hx : x ∈ U then α.1 ⟨x, hx⟩ else 0) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian p
  intro x
  obtain ⟨V, hV, hxV, _⟩ :=
    (PrespectralSpace.isTopologicalBasis (X := X)).exists_subset_of_mem_open
      (mem_univ x) isOpen_univ
  have hcompact : IsCompact (U.ι.base ⁻¹' V) :=
    U.ι.isSpectralMap.isCompact_preimage_of_isOpen hV.1 hV.2
  have hfinite := α.1.locallyFiniteSupport.finite_inter_support_of_isCompact hcompact
  refine ⟨V, hV.1.mem_nhds hxV, (hfinite.image U.ι).subset ?_⟩
  rintro y ⟨hyV, hy⟩
  by_cases hyU : y ∈ U
  · refine ⟨⟨y, hyU⟩, ⟨hyV, ?_⟩, rfl⟩
    change α.1 ⟨y, hyU⟩ ≠ 0
    simpa only [mem_support, dif_pos hyU] using hy
  · simp only [mem_support, dif_neg hyU, ne_eq, not_true_eq_false] at hy

open Classical in
/-- The cycle obtained by closing the components of an open cycle in the ambient scheme. -/
noncomputable def closureCycle (U : X.Opens) (k : ℤ)
    (α : CycleGroup U.toScheme ((U.ι ≫ p).relativeDimensionFunction δ) k) :
    AlgebraicCycle X ℤ where
  toFun := fun x ↦ if hx : x ∈ U then α.1 ⟨x, hx⟩ else 0
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' := fun x _ ↦
    closureCoefficients_locallyFiniteSupport p δ U k α x

/-- The relative dimension function is unchanged along an open immersion. -/
theorem relativeDimensionFunction_openInclusion (U : X.Opens) (x : U.toScheme) :
    p.relativeDimensionFunction δ (U.ι x) =
      (U.ι ≫ p).relativeDimensionFunction δ x := by
  letI : Algebra (S.residueField (p (U.ι x))) (U.toScheme.residueField x) :=
    Scheme.Hom.residueFieldAlgebra (U.ι ≫ p) x
  letI : Algebra (S.residueField (p (U.ι x))) (X.residueField (U.ι x)) :=
    Scheme.Hom.residueFieldAlgebra p (U.ι x)
  let f : X.residueField (U.ι x) →ₐ[S.residueField (p (U.ι x))]
      U.toScheme.residueField x :=
    { (U.ι.residueFieldMap x).hom with
      commutes' := by
        intro r
        change (U.ι.residueFieldMap x).hom ((p.residueFieldMap (U.ι x)).hom r) =
          ((U.ι ≫ p).residueFieldMap x).hom r
        rw [Scheme.residueFieldMap_comp] <;> rfl }
  have hf : Function.Bijective f := by
    change Function.Bijective (U.ι.residueFieldMap x).hom
    exact ConcreteCategory.bijective_of_isIso (U.ι.residueFieldMap x)
  have htrdeg := (trdeg_le_of_injective f hf.1).antisymm
    (trdeg_le_of_surjective f hf.2)
  change δ (p (U.ι x)) + _ = δ (p (U.ι x)) + _
  exact congrArg (fun c ↦ δ (p (U.ι x)) + ((Cardinal.toENat c).toNat : ℤ)) htrdeg

/-- Restriction of a point generator inside the open is the same point generator. -/
theorem openPullback_single (U : X.Opens) (k : ℤ) (x : U.toScheme)
    (hx : p.relativeDimensionFunction δ (U.ι x) = k) (n : ℤ) :
    openPullback p δ U k
        (CycleGroup.single (p.relativeDimensionFunction δ) k (U.ι x) hx n) =
      CycleGroup.single ((U.ι ≫ p).relativeDimensionFunction δ) k x
        ((relativeDimensionFunction_openInclusion p δ U x).symm.trans hx) n := by
  classical
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro y
  change (CycleGroup.single (p.relativeDimensionFunction δ) k (U.ι x) hx n).1 (U.ι y) = _
  simp only [← CycleGroup.toAlgebraicCycle_apply, CycleGroup.single_apply,
    Scheme.Opens.ι_apply, Subtype.val_inj]
  split_ifs <;> simp_all

/-- Closing an open cycle preserves its relative degree. -/
theorem closureCycle_mem_dimensionSubgroup (U : X.Opens) (k : ℤ)
    (α : CycleGroup U.toScheme ((U.ι ≫ p).relativeDimensionFunction δ) k) :
    closureCycle p δ U k α ∈
      AlgebraicCycle.dimensionSubgroup (p.relativeDimensionFunction δ) k := by
  classical
  apply (AlgebraicCycle.mem_dimensionSubgroup _ _ _).mpr
  intro x hx
  change (if hx : x ∈ U then α.1 ⟨x, hx⟩ else 0) ≠ 0 at hx
  by_cases hxU : x ∈ U
  · have hα : α.1 ⟨x, hxU⟩ ≠ 0 := by
      simpa only [dif_pos hxU] using hx
    exact (relativeDimensionFunction_openInclusion p δ U ⟨x, hxU⟩).trans
      ((AlgebraicCycle.mem_dimensionSubgroup _ _ _).mp α.2 ⟨x, hxU⟩ hα)
  · simp only [dif_neg hxU, ne_eq, not_true_eq_false] at hx

/-- A specified extension of an open cycle, with unchanged coefficients on the open and zero
coefficients at generic points outside it. This is a section on cycles, not on Chow groups. -/
noncomputable def closureLift (U : X.Opens) (k : ℤ) :
    CycleGroup U.toScheme ((U.ι ≫ p).relativeDimensionFunction δ) k →+
      CycleGroup X (p.relativeDimensionFunction δ) k where
  toFun := fun α ↦ ⟨closureCycle p δ U k α,
    closureCycle_mem_dimensionSubgroup p δ U k α⟩
  map_zero' := by
    classical
    apply Subtype.ext
    apply Function.locallyFinsuppWithin.ext
    intro x
    change (if hx : x ∈ U then (0 : AlgebraicCycle U.toScheme ℤ) ⟨x, hx⟩ else 0) = 0
    split_ifs <;> rfl
  map_add' := by
    classical
    intro α β
    apply Subtype.ext
    apply Function.locallyFinsuppWithin.ext
    intro x
    change (if hx : x ∈ U then (α.1 + β.1) ⟨x, hx⟩ else 0) =
      (if hx : x ∈ U then α.1 ⟨x, hx⟩ else 0) +
        (if hx : x ∈ U then β.1 ⟨x, hx⟩ else 0)
    split_ifs <;> simp

/-- Restricting the closure lift recovers the given open cycle. -/
theorem openPullback_closureLift (U : X.Opens) (k : ℤ)
    (α : CycleGroup U.toScheme ((U.ι ≫ p).relativeDimensionFunction δ) k) :
    openPullback p δ U k (closureLift p δ U k α) = α := by
  classical
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro x
  change (if hx : (U.ι x) ∈ U then α.1 ⟨U.ι x, hx⟩ else 0) = α.1 x
  simp [Scheme.Opens.ι_apply]

/-- Open pullback on cycles of fixed relative degree is surjective. -/
theorem openPullback_surjective (U : X.Opens) (k : ℤ) :
    Function.Surjective (openPullback p δ U k) := by
  intro α
  exact ⟨closureLift p δ U k α, openPullback_closureLift p δ U k α⟩

/-- Open pullback is canonically an epimorphism of abelian groups. -/
instance openPullback_epi (U : X.Opens) (k : ℤ) :
    Epi (AddCommGrpCat.ofHom (openPullback p δ U k)) :=
  (AddCommGrpCat.epi_iff_surjective _).2 (openPullback_surjective p δ U k)

/-- Pushforward of cycles of fixed relative degree from the reduced closed complement of an open
subscheme. -/
noncomputable def closedPushforward (U : X.Opens) (k : ℤ) :
    CycleGroup (Scheme.ClosedSubschemeStructure.reduced U.compl).subscheme
        (((Scheme.ClosedSubschemeStructure.reduced U.compl).ι ≫ p).relativeDimensionFunction δ)
        k →+
      CycleGroup X (p.relativeDimensionFunction δ) k :=
  CycleGroup.mapHom (Scheme.ClosedSubschemeStructure.reduced U.compl).ι
    (((Scheme.ClosedSubschemeStructure.reduced U.compl).ι ≫ p).relativeDimensionFunction δ)
    (p.relativeDimensionFunction δ) k

/-- Closed-complement pushforward is the usual pushforward of algebraic cycles. -/
theorem closedPushforward_apply (U : X.Opens) (k : ℤ)
    (α : CycleGroup (Scheme.ClosedSubschemeStructure.reduced U.compl).subscheme
      (((Scheme.ClosedSubschemeStructure.reduced U.compl).ι ≫ p).relativeDimensionFunction δ) k)
    (x : X) :
    CycleGroup.toAlgebraicCycle (p.relativeDimensionFunction δ) k
        (closedPushforward p δ U k α) x =
      AlgebraicCycle.map (Scheme.ClosedSubschemeStructure.reduced U.compl).ι
        (((Scheme.ClosedSubschemeStructure.reduced U.compl).ι ≫ p).relativeDimensionFunction δ)
        (p.relativeDimensionFunction δ)
        (CycleGroup.toAlgebraicCycle
          (((Scheme.ClosedSubschemeStructure.reduced U.compl).ι ≫ p).relativeDimensionFunction δ)
          k α) x := sorry

/-- Pushforward from the reduced closed complement followed by restriction to the open subscheme
is zero. -/
theorem closedPushforward_comp_openPullback (U : X.Opens) (k : ℤ) :
    AddCommGrpCat.ofHom (closedPushforward p δ U k) ≫
      AddCommGrpCat.ofHom (openPullback p δ U k) = 0 := sorry

/-- The localization short complex of cycle groups of fixed relative degree associated to an open
subscheme. -/
noncomputable def complex (U : X.Opens) (k : ℤ) : ShortComplex Ab :=
  ShortComplex.mk (AddCommGrpCat.ofHom (closedPushforward p δ U k))
    (AddCommGrpCat.ofHom (openPullback p δ U k))
    (closedPushforward_comp_openPullback p δ U k)

/-- The first arrow in the localization complex is reduced closed-complement pushforward. -/
theorem complex_f (U : X.Opens) (k : ℤ) :
    (complex p δ U k).f = AddCommGrpCat.ofHom (closedPushforward p δ U k) := rfl

/-- The second arrow in the localization complex is open pullback. -/
theorem complex_g (U : X.Opens) (k : ℤ) :
    (complex p δ U k).g = AddCommGrpCat.ofHom (openPullback p δ U k) := rfl

/-- The localization complex for an open subscheme and its reduced closed complement is exact at
the ambient cycle group, and its open-pullback arrow is an epimorphism. -/
theorem exact {S X : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S]
    [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]
    (U : X.Opens) (k : ℤ) :
    (complex p δ U k).Exact ∧ Epi (complex p δ U k).g := sorry

end AlgebraicGeometry.CycleGroup.Localization

namespace AlgebraicGeometry.CycleGroup.Localization

/-- Equality of structural morphisms transports relative cycle groups without changing
the underlying algebraic cycle. -/
def structuralReindex
    {S T : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (f g : T ⟶ S) [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    (h : f = g) (k : ℤ) :
    CycleGroup T (f.relativeDimensionFunction δ) k ≃+
      CycleGroup T (g.relativeDimensionFunction δ) k := by
  subst g
  exact AddEquiv.refl _

/-- Structural transport leaves all coefficients unchanged. -/
theorem toAlgebraicCycle_structuralReindex
    {S T : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (f g : T ⟶ S) [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    (h : f = g) (k : ℤ) (α : CycleGroup T (f.relativeDimensionFunction δ) k) :
    CycleGroup.toAlgebraicCycle (g.relativeDimensionFunction δ) k
        (structuralReindex δ f g h k α) =
      CycleGroup.toAlgebraicCycle (f.relativeDimensionFunction δ) k α := by
  subst g
  rfl

/-- Changing a displayed structural morphism by equality commutes with actual flat
pullback. The scheme morphism and its inverse-image cycles are unchanged. -/
theorem structuralReindex_flatPullback
    {S T Y : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (f g : T ⟶ S) [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    (h : f = g) (pY : Y ⟶ S) [LocallyOfFiniteType pY]
    (φ : T ⟶ Y) (hφ : φ ≫ pY = f) (r : ℕ)
    [Flat φ] [Scheme.Hom.RelativeDimension φ r] (k : ℤ)
    (α : CycleGroup Y (pY.relativeDimensionFunction δ) k) :
    structuralReindex δ f g h (k + (r : ℤ))
        (@CycleGroup.flatPullback S inferInstance δ inferInstance
          (Over.mk f) (Over.mk pY)
          (inferInstanceAs (LocallyOfFiniteType f))
          (inferInstanceAs (LocallyOfFiniteType pY))
          (Over.homMk φ hφ) r (inferInstanceAs (Flat φ))
          (inferInstanceAs (Scheme.Hom.RelativeDimension φ r)) k α) =
      @CycleGroup.flatPullback S inferInstance δ inferInstance
        (Over.mk g) (Over.mk pY)
        (inferInstanceAs (LocallyOfFiniteType g))
        (inferInstanceAs (LocallyOfFiniteType pY))
        (Over.homMk φ (hφ.trans h)) r (inferInstanceAs (Flat φ))
        (inferInstanceAs (Scheme.Hom.RelativeDimension φ r)) k α := by
  subst g
  rfl

/-- Restrict a morphism over `S` to an open of its target and the actual inverse-image
open of its source. Its structural triangle is the restriction triangle of scheme morphisms. -/
def openRestriction {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) (U : Y.left.Opens) :
    Over.mk ((f.left ⁻¹ᵁ U).ι ≫ X.hom) ⟶ Over.mk (U.ι ≫ Y.hom) :=
  Over.homMk (f.left.resLE U (f.left ⁻¹ᵁ U) le_rfl) (by
    change f.left.resLE U (f.left ⁻¹ᵁ U) le_rfl ≫ (U.ι ≫ Y.hom) =
      (f.left ⁻¹ᵁ U).ι ≫ X.hom
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, f.w])

/-- The actual restriction square is cartesian. -/
theorem openRestriction_isPullback {S : Scheme.{u}} {X Y : Over S}
    (f : X ⟶ Y) (U : Y.left.Opens) :
    IsPullback (f.left ⁻¹ᵁ U).ι (openRestriction f U).left f.left U.ι := by
  change IsPullback (f.left ⁻¹ᵁ U).ι
    (f.left.resLE U (f.left ⁻¹ᵁ U) le_rfl) f.left U.ι
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  exact (AlgebraicGeometry.isPullback_morphismRestrict f.left U).flip

/-- Flatness of the actual restricted morphism follows from its cartesian square. -/
theorem openRestriction_flat {S : Scheme.{u}} {X Y : Over S}
    (f : X ⟶ Y) [Flat f.left] (U : Y.left.Opens) :
    Flat (openRestriction f U).left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (openRestriction_isPullback f U) inferInstance

/-- The actual restricted morphism has the original relative dimension. -/
theorem openRestriction_relativeDimension {S : Scheme.{u}} {X Y : Over S}
    (f : X ⟶ Y) (r : ℕ) [Scheme.Hom.RelativeDimension f.left r] (U : Y.left.Opens) :
    Scheme.Hom.RelativeDimension (openRestriction f U).left r :=
  (Scheme.Hom.instRelativeDimensionIsStableUnderBaseChange r).of_isPullback
    (openRestriction_isPullback f U) inferInstance

/-- Flat pullback commutes with open restriction on the actual inverse-image square.
Each summand is the associated cycle of the inverse image of a reduced point closure;
open base change preserves its coefficient and the summands outside the open vanish. -/
theorem openPullback_flatPullback
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X Y : Over S) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (r : ℕ) [Flat f.left] [Scheme.Hom.RelativeDimension f.left r]
    (U : Y.left.Opens) (k : ℤ)
    (α : CycleGroup Y.left (Y.hom.relativeDimensionFunction δ) k) :
    letI : Flat (openRestriction f U).left := openRestriction_flat f U
    letI : Scheme.Hom.RelativeDimension (openRestriction f U).left r :=
      openRestriction_relativeDimension f r U
    openPullback X.hom δ (f.left ⁻¹ᵁ U) (k + (r : ℤ))
        (CycleGroup.flatPullback δ X Y f r k α) =
      @CycleGroup.flatPullback S inferInstance δ inferInstance
        (Over.mk ((f.left ⁻¹ᵁ U).ι ≫ X.hom)) (Over.mk (U.ι ≫ Y.hom))
        (inferInstanceAs (LocallyOfFiniteType ((f.left ⁻¹ᵁ U).ι ≫ X.hom)))
        (inferInstanceAs (LocallyOfFiniteType (U.ι ≫ Y.hom)))
        (openRestriction f U) r inferInstance inferInstance k
        (openPullback Y.hom δ U k α) := by
  classical
  letI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  letI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  letI : Flat (openRestriction f U).left := openRestriction_flat f U
  letI : Scheme.Hom.RelativeDimension (openRestriction f U).left r :=
    openRestriction_relativeDimension f r U
  let V := f.left ⁻¹ᵁ U
  let dX := X.hom.relativeDimensionFunction δ
  let dV := (V.ι ≫ X.hom).relativeDimensionFunction δ
  let n := k + (r : ℤ)
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro x
  let A : Y.left → ℤ := fun y ↦
    (@Scheme.IdealSheafData.associatedCycle X.left inferInstance
      ((Scheme.PointClosure.reducedStructure y).ideal.comap f.left) dX n).1 (V.ι x)
  have hA (y : U.toScheme) :
      A (U.ι y) =
        (@Scheme.IdealSheafData.associatedCycle V.toScheme inferInstance
          ((Scheme.PointClosure.reducedStructure y).ideal.comap
            (openRestriction f U).left) dV n).1 x := by
    have hI :
        ((Scheme.PointClosure.reducedStructure (U.ι y)).ideal.comap f.left).comap V.ι =
          (Scheme.PointClosure.reducedStructure y).ideal.comap
            (openRestriction f U).left := by
      change ((Scheme.PointClosure.reducedStructure (U.ι y)).ideal.comap f.left).comap
        (f.left ⁻¹ᵁ U).ι =
          (Scheme.PointClosure.reducedStructure y).ideal.comap
            (f.left.resLE U (f.left ⁻¹ᵁ U) le_rfl)
      rw [← Scheme.IdealSheafData.comap_comp,
        ← Scheme.Hom.resLE_comp_ι f.left le_rfl, Scheme.IdealSheafData.comap_comp,
        Scheme.PointClosure.ideal_comap_open]
    have h := Scheme.IdealSheafData.associatedCycle_comap_open_apply V.ι
      ((Scheme.PointClosure.reducedStructure (U.ι y)).ideal.comap f.left) dV dX
      (fun z ↦ (relativeDimensionFunction_openInclusion X.hom δ V z).symm) n x
    rw [hI] at h
    exact h.symm
  have hzero (y : Y.left) (hy : y ∉ U) : A y = 0 := by
    apply Scheme.IdealSheafData.associatedCycle_apply_eq_zero_of_not_mem_support
    intro h
    have hsp := (Scheme.PointClosure.mem_comap_support_iff f.left y (V.ι x)).mp h
    apply hy
    exact hsp.mem_open U.isOpen x.2
  change (∑ᶠ y : Y.left, α.1 y * A y) =
    ∑ᶠ y : U.toScheme, α.1 (U.ι y) *
      (@Scheme.IdealSheafData.associatedCycle V.toScheme inferInstance
        ((Scheme.PointClosure.reducedStructure y).ideal.comap
          (openRestriction f U).left) dV n).1 x
  calc
    (∑ᶠ y : Y.left, α.1 y * A y) =
        ∑ᶠ y ∈ (U : Set Y.left), α.1 y * A y := by
      rw [finsum_mem_def]
      apply finsum_congr
      intro y
      by_cases hy : y ∈ U
      · simp [hy]
      · simp [hy, hzero y hy]
    _ = ∑ᶠ y : U.toScheme, α.1 (U.ι y) * A (U.ι y) := by
      exact (finsum_set_coe_eq_finsum_mem (f := fun y ↦ α.1 y * A y)
        (U : Set Y.left)).symm
    _ = _ := by
      apply finsum_congr
      intro y
      rw [hA y]

end AlgebraicGeometry.CycleGroup.Localization
