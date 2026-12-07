module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.Cartesian
public import ReasLib.AlgebraicGeometry.ChowGroup.FieldFundamental
public import ReasLib.AlgebraicGeometry.BivariantClass.Additive
public import ReasLib.AlgebraicGeometry.ChowGroup.ExteriorProduct
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Reindex
import ReasLib.AlgebraicGeometry.AlgebraicCycle.Pushforward
import ReasLib.AlgebraicGeometry.BivariantClass.Vanishing
import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Cycle
import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.Operations
import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction.Jacobson
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

namespace BivariantClass

/-- Equality of cap families determines the class, independently of its compatibility proofs. -/
private theorem capFamily_ext {X Y : SchemeOverField k}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {f : X ⟶ Y} {p : ℤ} {c d : BivariantClass (fun _ ↦ 0) f p}
    (h : @c.cap = @d.cap) : c = d := by
  cases c
  cases d
  cases h
  rfl

/-- Relative grading transport is the absolute Chow reindexing for the induced
relative dimension function; local Noetherian certificates are proof irrelevant. -/
theorem reindex_eq_castDegree (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    {m n : ℤ} (h : m = n) :
    (@ChowGroup.reindex X.left
      (LocallyOfFiniteType.isLocallyNoetherian X.hom)
      (X.hom.relativeDimensionFunction (fun _ ↦ 0)) inferInstance m n h).toAddMonoidHom =
      RelativeChow.castDegree (fun _ ↦ 0) (X := X) h := rfl

/-- The cap family determined by a Chow class: take exterior product and transport from
`X ⨯ Y'` to the displayed cartesian representative. -/
noncomputable def ofChowCap (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X (-p)) :
    CapFamily (fun _ ↦ 0) (terminal.from X) p :=
  fun {X' Y'} _ _ i f' g _ square n ↦
    (ChowGroup.map (fun _ ↦ 0) (X ⨯ Y') X'
      (SchemeOverField.productIsoOfIsPullback X i f' g square).inv (n - p)).comp
      ((RelativeChow.castDegree (fun _ ↦ 0) (neg_add_eq_sub p n)).comp
        (ChowGroup.exteriorProductPairing X Y' (-p) n alpha))

/-- Evaluation of the cap family attached to `alpha` is exterior product followed by
degree transport and pushforward along the inverse product comparison. -/
theorem ofChowCap_apply (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X (-p))
    {X' Y' : SchemeOverField k} [LocallyOfFiniteType X'.hom]
    [LocallyOfFiniteType Y'.hom]
    (i : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ ⊤_ (SchemeOverField k))
    [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left (terminal.from X).left g.left)
    (n : ℤ) (beta : RelativeChow (fun _ ↦ 0) Y' n) :
    ofChowCap X p alpha i f' g square n beta =
      ChowGroup.map (fun _ ↦ 0) (X ⨯ Y') X'
        (SchemeOverField.productIsoOfIsPullback X i f' g square).inv (n - p)
        (@ChowGroup.reindex (X ⨯ Y').left
          (@LocallyOfFiniteType.isLocallyNoetherian _ _ (X ⨯ Y').hom inferInstance
            (@instIsLocallyNoetherianSpecOfIsNoetherianRingCarrier
              (CommRingCat.of k) PrincipalIdealRing.isNoetherianRing))
          ((X ⨯ Y').hom.relativeDimensionFunction (fun _ ↦ 0)) inferInstance
          _ _ (neg_add_eq_sub p n)
          (ChowGroup.exteriorProductPairing X Y' (-p) n alpha beta)) := rfl

/-- Exterior-product cap families commute with proper pushforward. -/
theorem ofChowCap_mapProper (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X (-p)) :
    CompatibleWithProperPushforward (fun _ ↦ 0) (ofChowCap X p alpha) := sorry

/-- Exterior-product cap families commute with flat pullback. -/
theorem ofChowCap_pullbackFlat (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X (-p)) :
    CompatibleWithFlatPullback (fun _ ↦ 0) (ofChowCap X p alpha) := sorry

/-- Exterior-product cap families commute with effective-Cartier Gysin pullback. -/
theorem ofChowCap_gysinCartier (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X (-p)) :
    CompatibleWithCartierGysin (fun _ ↦ 0) (ofChowCap X p alpha) := sorry

/-- The bivariant class whose action is exterior product with `alpha`. -/
noncomputable def ofChowClass (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X (-p)) :
    BivariantClass (fun _ ↦ 0) (terminal.from X) p where
  cap := ofChowCap X p alpha
  map_proper := ofChowCap_mapProper X p alpha
  pullback_flat := ofChowCap_pullbackFlat X p alpha
  gysin_cartier := ofChowCap_gysinCartier X p alpha

/-- The cap field of `ofChowClass` is the exterior-product cap family. -/
theorem ofChowClass_cap (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X (-p))
    {X' Y' : SchemeOverField k} [LocallyOfFiniteType X'.hom]
    [LocallyOfFiniteType Y'.hom]
    (i : X' ⟶ X) (f' : X' ⟶ Y') (g : Y' ⟶ ⊤_ (SchemeOverField k))
    [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left (terminal.from X).left g.left)
    (n : ℤ) (beta : RelativeChow (fun _ ↦ 0) Y' n) :
    (ofChowClass X p alpha).cap i f' g square n beta =
      ofChowCap X p alpha i f' g square n beta := rfl

/-- The bivariant class associated to the zero Chow class is zero. -/
theorem ofChowClass_zero (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) :
    ofChowClass X p 0 = pointwiseZero (fun _ ↦ 0) (terminal.from X) p := by
  apply capFamily_ext
  funext X' Y' _ _ i f' g _ square n
  apply AddMonoidHom.ext
  intro beta
  simp [ofChowClass, ofChowCap, pointwiseZero]

/-- The bivariant class construction preserves addition of Chow classes. -/
theorem ofChowClass_add (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha beta : RelativeChow (fun _ ↦ 0) X (-p)) :
    ofChowClass X p (alpha + beta) =
      pointwiseAdd (fun _ ↦ 0) (terminal.from X) p
        (ofChowClass X p alpha) (ofChowClass X p beta) := by
  apply capFamily_ext
  funext X' Y' _ _ i f' g _ square n
  apply AddMonoidHom.ext
  intro gamma
  simp [ofChowClass, ofChowCap, pointwiseAdd]

/-- Exterior product defines an additive map from Chow classes to bivariant classes. -/
noncomputable def ofChow (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) :
    RelativeChow (fun _ ↦ 0) X (-p) →+
      BivariantClass (fun _ ↦ 0) (terminal.from X) p where
  toFun := ofChowClass X p
  map_zero' := ofChowClass_zero X p
  map_add' := ofChowClass_add X p

/-- The additive map `ofChow` sends `alpha` to its exterior-product bivariant class. -/
theorem ofChow_apply (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X (-p)) :
    ofChow X p alpha = ofChowClass X p alpha := rfl

/-- Evaluation of a bivariant class on the fundamental class of `Spec k`. -/
noncomputable def toChowValue (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (c : BivariantClass (fun _ ↦ 0) (terminal.from X) p) :
    RelativeChow (fun _ ↦ 0) X (-p) :=
  RelativeChow.castDegree (fun _ ↦ 0) (zero_sub p)
    (c.cap (𝟙 X) (terminal.from X) (𝟙 (⊤_ (SchemeOverField k)))
      IsPullback.of_id_fst 0 (ChowGroup.specFundamentalClass k))

/-- The value `toChowValue c` is the formal cap product `c ∩ [Spec k]`. -/
theorem toChowValue_def (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (c : BivariantClass (fun _ ↦ 0) (terminal.from X) p) :
    toChowValue X p c =
      @ChowGroup.reindex X.left
        (@LocallyOfFiniteType.isLocallyNoetherian _ _ X.hom inferInstance
          (@instIsLocallyNoetherianSpecOfIsNoetherianRingCarrier
            (CommRingCat.of k) PrincipalIdealRing.isNoetherianRing))
        (X.hom.relativeDimensionFunction (fun _ ↦ 0)) inferInstance _ _ (zero_sub p)
        (c.cap (𝟙 X) (terminal.from X) (𝟙 (⊤_ (SchemeOverField k)))
          IsPullback.of_id_fst 0 (ChowGroup.specFundamentalClass k)) := rfl

/-- Evaluation on `[Spec k]` sends the zero bivariant class to zero. -/
theorem toChowValue_zero (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) :
    toChowValue X p (pointwiseZero (fun _ ↦ 0) (terminal.from X) p) = 0 := by
  simp [toChowValue, pointwiseZero]

/-- Evaluation on `[Spec k]` preserves addition of bivariant classes. -/
theorem toChowValue_add (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (c d : BivariantClass (fun _ ↦ 0) (terminal.from X) p) :
    toChowValue X p (pointwiseAdd (fun _ ↦ 0) (terminal.from X) p c d) =
      toChowValue X p c + toChowValue X p d := by
  simp [toChowValue, pointwiseAdd]

/-- Capping with `[Spec k]` as an additive map from bivariant classes to Chow classes. -/
noncomputable def toChow (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) :
    BivariantClass (fun _ ↦ 0) (terminal.from X) p →+
      RelativeChow (fun _ ↦ 0) X (-p) where
  toFun := toChowValue X p
  map_zero' := toChowValue_zero X p
  map_add' := toChowValue_add X p

/-- The additive map `toChow` is evaluation on the fundamental class of `Spec k`. -/
theorem toChow_apply (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (c : BivariantClass (fun _ ↦ 0) (terminal.from X) p) :
    toChow X p c = toChowValue X p c := rfl

/- The unit calculation is made on cycle representatives: the product with the
field point has the same reduced point closures and coefficients. -/
private theorem terminal_hom_isIso (k : Type u) [Field k] :
    IsIso (⊤_ (SchemeOverField k)).hom := by
  let e : (⊤_ (SchemeOverField k)) ≅ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
    terminalIsTerminal.uniqueUpToIso Over.mkIdTerminal
  have h : e.hom.left = (⊤_ (SchemeOverField k)).hom := by
    simpa only [Category.comp_id] using! e.hom.w
  haveI : IsIso e.hom.left := by
    change IsIso ((Over.forget _).map e.hom)
    infer_instance
  simpa only [h] using! (inferInstance : IsIso e.hom.left)

private theorem terminal_degree (k : Type u) [Field k]
    (x : (⊤_ (SchemeOverField k)).left) :
    (⊤_ (SchemeOverField k)).hom.relativeDimensionFunction (fun _ ↦ 0) x = 0 := by
  let f := (⊤_ (SchemeOverField k)).hom
  letI : IsIso f := terminal_hom_isIso k
  have hs : Function.Surjective (f.residueFieldMap x).hom :=
    (ConcreteCategory.bijective_of_isIso (f.residueFieldMap x)).2
  letI : Algebra.IsAlgebraic ((Spec (CommRingCat.of k)).residueField (f x))
      ((⊤_ (SchemeOverField k)).left.residueField x) := ⟨by
    intro a
    obtain ⟨b, rfl⟩ := hs a
    exact isAlgebraic_algebraMap b⟩
  change (0 : ℤ) + (Cardinal.toENat (Algebra.trdeg
    ((Spec (CommRingCat.of k)).residueField (f x))
    ((⊤_ (SchemeOverField k)).left.residueField x))).toNat = 0
  simp [trdeg_eq_zero]

private theorem terminal_fundamental_coeff (k : Type u) [Field k]
    (x : (⊤_ (SchemeOverField k)).left) :
    (@CycleGroup.fundamental (⊤_ (SchemeOverField k)).left
      (LocallyOfFiniteType.isLocallyNoetherian (⊤_ (SchemeOverField k)).hom)
      ((⊤_ (SchemeOverField k)).hom.relativeDimensionFunction (fun _ ↦ 0)) 0).1 x = 1 := by
  let T := ⊤_ (SchemeOverField k)
  letI : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian T.hom
  letI : IsIso T.hom := terminal_hom_isIso k
  letI : Subsingleton T.left := T.hom.homeomorph.injective.subsingleton
  letI : IsReduced T.left := isReduced_of_isOpenImmersion T.hom
  have hcl : closure ({x} : Set T.left) = Set.univ := by
    have h : ({x} : Set T.left) = Set.univ := by
      ext y
      simp [Subsingleton.elim y x]
    rw [h, closure_univ]
  have hx : x ∈ genericPoints T.left := by
    refine ⟨isIrreducible_singleton.closure, ?_⟩
    intro Z _ _
    rw [hcl]
    exact Set.subset_univ _
  have hf := isField_stalk_of_closure_mem_irreducibleComponents T.left x hx
  letI := hf.toField
  change AlgebraicCycle.fundamental _ 0 x = 1
  rw [AlgebraicCycle.fundamental_apply_generic _ 0 ⟨x, hx⟩ (terminal_degree k x)]
  simp [AlgebraicCycle.genericMultiplicity, Module.length_eq_one]

private theorem iso_map_apply {X Y : Scheme.{u}} (e : X ≅ Y)
    {R : Type*} [Semiring R] (dX : X → ℤ) (dY : Y → ℤ)
    (c : AlgebraicCycle X R) (y : Y) :
    AlgebraicCycle.map e.hom dX dY c y =
      c (e.inv y) * (AlgebraicCycle.mapCoeff e.hom dX dY (e.inv y) : R) := by
  classical
  have hpoint : e.hom (e.inv y) = y := by
    exact (Scheme.homeoOfIso e).apply_symm_apply y
  have hfiber : e.hom.base ⁻¹' {y} = {e.inv y} := by
    ext x
    change e.hom x = y ↔ x = e.inv y
    constructor
    · intro hx
      exact e.hom.homeomorph.injective (hx.trans hpoint.symm)
    · rintro rfl
      exact hpoint
  change (∑ᶠ x ∈ e.hom.base ⁻¹' {y}, c x *
    (AlgebraicCycle.mapCoeff e.hom dX dY x : R)) = _
  rw [hfiber]
  simp

private theorem iso_mapCoeff
    {k : Type u} [Field k] (X Y : SchemeOverField k)
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (e : X ≅ Y) (x : X.left) :
    AlgebraicCycle.mapCoeff e.hom.left
      (X.hom.relativeDimensionFunction (fun _ ↦ 0))
      (Y.hom.relativeDimensionFunction (fun _ ↦ 0)) x = 1 := by
  classical
  let a : AlgebraicCycle X.left ℕ := Function.locallyFinsuppWithin.single x 1
  have h := congrArg (fun c : AlgebraicCycle X.left ℕ ↦ c x)
    (AlgebraicCycle.map_comp_of_proper (fun _ ↦ 0) X Y X e.hom e.inv a)
  have he : e.hom.left ≫ e.inv.left = 𝟙 X.left := by
    simpa only [Over.comp_left, Over.id_left] using
      congrArg (fun f : X ⟶ X ↦ f.left) e.hom_inv_id
  simp only [he, AlgebraicCycle.map_id] at h
  change AlgebraicCycle.map ((Over.forget _).mapIso e).symm.hom _ _
    (AlgebraicCycle.map ((Over.forget _).mapIso e).hom _ _ a) x = a x at h
  rw [iso_map_apply, iso_map_apply] at h
  have hpoint : e.inv.left (e.hom.left x) = x := by
    exact (Scheme.homeoOfIso ((Over.forget _).mapIso e)).symm_apply_apply x
  change (a (e.inv.left (e.hom.left x)) *
    AlgebraicCycle.mapCoeff e.hom.left
      (X.hom.relativeDimensionFunction (fun _ ↦ 0))
      (Y.hom.relativeDimensionFunction (fun _ ↦ 0)) (e.inv.left (e.hom.left x))) *
    AlgebraicCycle.mapCoeff e.inv.left
      (Y.hom.relativeDimensionFunction (fun _ ↦ 0))
      (X.hom.relativeDimensionFunction (fun _ ↦ 0)) (e.hom.left x) = a x at h
  rw [hpoint] at h
  have ha : a x = 1 := by simp [a]
  rw [ha, one_mul] at h
  suffices AlgebraicCycle.mapCoeff e.hom.left
      (X.hom.relativeDimensionFunction (fun _ ↦ 0))
      (Y.hom.relativeDimensionFunction (fun _ ↦ 0)) x ∣ 1 by
    simpa using this
  exact ⟨_, h.symm⟩

private theorem pointClosure_comap_iso {X Y : Scheme.{u}} (e : X ≅ Y) (y : Y) :
    (Scheme.PointClosure.reducedStructure y).ideal.comap e.hom =
      (Scheme.PointClosure.reducedStructure (e.inv y)).ideal := by
  have hI (I : Y.IdealSheafData) : I.comap e.hom = I.map e.inv := by
    apply le_antisymm
    · simpa only [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id,
        Scheme.IdealSheafData.comap_id] using
        (I.comap e.hom).le_map_comap e.inv
    · have h := Scheme.IdealSheafData.comap_mono e.hom (I.comap_map_le e.inv)
      simpa only [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id,
        Scheme.IdealSheafData.comap_id] using h
  rw [hI]
  change (Scheme.IdealSheafData.vanishingIdeal (Scheme.PointClosure.closedSubset y)).map
    e.inv = Scheme.IdealSheafData.vanishingIdeal _
  rw [Scheme.IdealSheafData.map_vanishingIdeal]
  congr 1
  apply TopologicalSpace.Closeds.ext
  change closure (e.inv '' closure ({y} : Set Y)) = closure {e.inv y}
  change closure (⇑(Scheme.homeoOfIso e.symm) '' closure ({y} : Set Y)) = _
  rw [(Scheme.homeoOfIso e.symm).image_closure, Set.image_singleton, closure_closure]
  rfl

private theorem pointProductIdeal_terminal
    {k : Type u} [Field k] (X : SchemeOverField k)
    (x : X.left) (y : (⊤_ (SchemeOverField k)).left) :
    SchemeOverField.pointProductIdeal X (⊤_ (SchemeOverField k)) x y =
      (Scheme.PointClosure.reducedStructure ((prod.rightUnitor X).inv.left x)).ideal := by
  let T := ⊤_ (SchemeOverField k)
  letI : IsIso T.hom := terminal_hom_isIso k
  letI : Subsingleton T.left := T.hom.homeomorph.injective.subsingleton
  letI : IsReduced T.left := isReduced_of_isOpenImmersion T.hom
  have hy : (Scheme.PointClosure.reducedStructure y).ideal = ⊥ := by
    change Scheme.IdealSheafData.vanishingIdeal (Scheme.PointClosure.closedSubset y) = ⊥
    have h : Scheme.PointClosure.closedSubset y = ⊤ := by
      apply TopologicalSpace.Closeds.ext
      change closure ({y} : Set T.left) = Set.univ
      have he : ({y} : Set T.left) = Set.univ := by
        ext z
        simp [Subsingleton.elim z y]
      rw [he, closure_univ]
    rw [h, Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot]
  rw [SchemeOverField.pointProductIdeal, hy, Scheme.IdealSheafData.comap_bot, sup_bot_eq]
  exact pointClosure_comap_iso ((Over.forget _).mapIso (prod.rightUnitor X)) x

private theorem exterior_terminal_coeff
    {k : Type u} [Field k] (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (n : ℤ) (a : CycleGroup X.left (X.hom.relativeDimensionFunction (fun _ ↦ 0)) n)
    (z : (X ⨯ ⊤_ (SchemeOverField k)).left) :
    (CycleGroup.exteriorProductPairing X (⊤_ (SchemeOverField k)) n 0 a
      (@CycleGroup.fundamental (⊤_ (SchemeOverField k)).left
        (LocallyOfFiniteType.isLocallyNoetherian (⊤_ (SchemeOverField k)).hom)
        ((⊤_ (SchemeOverField k)).hom.relativeDimensionFunction (fun _ ↦ 0)) 0)).1 z =
      a.1 ((prod.fst : X ⨯ ⊤_ (SchemeOverField k) ⟶ X).left z) := by
  classical
  let T := ⊤_ (SchemeOverField k)
  let P := X ⨯ T
  let e : P ≅ X := prod.rightUnitor X
  letI : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian T.hom
  letI : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
  letI : IsIso T.hom := terminal_hom_isIso k
  letI : Subsingleton T.left := T.hom.homeomorph.injective.subsingleton
  let q : X.left × T.left := (e.hom.left z, (prod.snd : P ⟶ T).left z)
  have he (w : P.left) : e.inv.left (e.hom.left w) = w := by
    exact (Scheme.homeoOfIso ((Over.forget _).mapIso e)).symm_apply_apply w
  change CycleGroup.toAlgebraicCycle _ _ (CycleGroup.exteriorProductPairing _ _ _ _ _ _) z = _
  rw [CycleGroup.exteriorProductPairing_apply]
  rw [finsum_eq_single _ q]
  · by_cases hx : X.hom.relativeDimensionFunction (fun _ ↦ 0) q.1 = n
    · rw [CycleGroup.exteriorProductTerm, dif_pos hx, dif_pos (terminal_degree k q.2)]
      change (a.1 q.1 * (CycleGroup.fundamental _ 0).1 q.2) *
        (CycleGroup.pointProductCycle X T n 0 q.1 q.2 hx _).1 z = _
      rw [terminal_fundamental_coeff]
      simp only [mul_one]
      have hd : P.hom.relativeDimensionFunction (fun _ ↦ 0) z = n + 0 := by
        have hc := iso_mapCoeff P X e z
        have hdim : P.hom.relativeDimensionFunction (fun _ ↦ 0) z =
            X.hom.relativeDimensionFunction (fun _ ↦ 0) (e.hom.left z) := by
          by_contra hne
          change (if P.hom.relativeDimensionFunction (fun _ ↦ 0) z =
            X.hom.relativeDimensionFunction (fun _ ↦ 0) (e.hom.left z) then
              e.hom.left.residueDegree z else 0) = 1 at hc
          rw [if_neg hne] at hc
          exact Nat.zero_ne_one hc
        simpa only [add_zero] using hdim.trans hx
      change a.1 q.1 *
        (Scheme.IdealSheafData.associatedCycle
          (SchemeOverField.pointProductIdeal X T q.1 q.2) _ (n + 0)).1 z = _
      rw [pointProductIdeal_terminal, Scheme.IdealSheafData.associatedCycle_pointClosure_apply]
      have hz : (prod.rightUnitor X).inv.left q.1 = z := he z
      rw [hz, if_pos ⟨rfl, hd⟩, mul_one]
      rfl
    · have ha := CycleGroup.apply_eq_zero_of_dimension_ne _ n a hx
      rw [CycleGroup.exteriorProductTerm, dif_neg hx]
      change 0 = a.1 q.1
      exact ha.symm
  · intro r hr
    by_cases hx : X.hom.relativeDimensionFunction (fun _ ↦ 0) r.1 = n
    · rw [CycleGroup.exteriorProductTerm, dif_pos hx, dif_pos (terminal_degree k r.2)]
      change (a.1 r.1 * (CycleGroup.fundamental _ 0).1 r.2) *
        (CycleGroup.pointProductCycle X T n 0 r.1 r.2 hx _).1 z = 0
      have hne : z ≠ e.inv.left r.1 := by
        intro hz
        apply hr
        apply Prod.ext
        · change r.1 = e.hom.left z
          rw [hz]
          exact ((Scheme.homeoOfIso ((Over.forget _).mapIso e)).apply_symm_apply r.1).symm
        · exact Subsingleton.elim _ _
      change _ * (Scheme.IdealSheafData.associatedCycle
        (SchemeOverField.pointProductIdeal X T r.1 r.2) _ (n + 0)).1 z = 0
      rw [pointProductIdeal_terminal, Scheme.IdealSheafData.associatedCycle_pointClosure_apply]
      have hzero : ¬ (z = (prod.rightUnitor X).inv.left r.1 ∧
          P.hom.relativeDimensionFunction (fun _ ↦ 0)
            ((prod.rightUnitor X).inv.left r.1) = n + 0) := fun h ↦ hne h.1
      rw [if_neg hzero, mul_zero]
    · rw [CycleGroup.exteriorProductTerm, dif_neg hx]
      rfl

private theorem chowClass_castDegree
    {k : Type u} [Field k] (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    {m n : ℤ} (h : m = n)
    (a : CycleGroup X.left (X.hom.relativeDimensionFunction (fun _ ↦ 0)) m) :
    RelativeChow.castDegree (fun _ ↦ 0) h
        (@chowClass X.left (LocallyOfFiniteType.isLocallyNoetherian X.hom)
          (X.hom.relativeDimensionFunction (fun _ ↦ 0)) inferInstance m a) =
      @chowClass X.left (LocallyOfFiniteType.isLocallyNoetherian X.hom)
        (X.hom.relativeDimensionFunction (fun _ ↦ 0)) inferInstance n (h ▸ a) := by
  subst n
  rfl

private theorem exterior_terminal_unit
    {k : Type u} [Field k] (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (n : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X n) :
    ChowGroup.map (fun _ ↦ 0) (X ⨯ ⊤_ (SchemeOverField k)) X
      (prod.rightUnitor X).hom n
      (RelativeChow.castDegree (fun _ ↦ 0) (add_zero n)
        (ChowGroup.exteriorProductPairing X (⊤_ (SchemeOverField k)) n 0 alpha
          (ChowGroup.specFundamentalClass k))) = alpha := by
  let T := ⊤_ (SchemeOverField k)
  let P := X ⨯ T
  let e : P ≅ X := prod.rightUnitor X
  letI : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian T.hom
  letI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  letI : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
  obtain ⟨a, rfl⟩ := chowClass_surjective
    (X.hom.relativeDimensionFunction (fun _ ↦ 0)) n alpha
  change ChowGroup.map (fun _ ↦ 0) P X e.hom n
    (RelativeChow.castDegree (fun _ ↦ 0) (add_zero n)
      (ChowGroup.exteriorProductPairing X T n 0 (chowClass _ n a)
        (chowClass _ 0 (CycleGroup.fundamental _ 0)))) = chowClass _ n a
  rw [ChowGroup.exteriorProductPairing_chowClass, chowClass_castDegree,
    ChowGroup.map_chowClass]
  apply congrArg (chowClass _ n)
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro x
  have hcast {m l : ℤ} (h : m = l)
      (c : CycleGroup P.left (P.hom.relativeDimensionFunction (fun _ ↦ 0)) m) :
      (h ▸ c : CycleGroup P.left
        (P.hom.relativeDimensionFunction (fun _ ↦ 0)) l).1 = c.1 := by
    subst l
    rfl
  change AlgebraicCycle.map ((Over.forget _).mapIso e).hom _ _ _ x = a.1 x
  rw [iso_map_apply]
  change (add_zero n ▸ CycleGroup.exteriorProductPairing X T n 0 a
      (CycleGroup.fundamental _ 0) :
        CycleGroup P.left (P.hom.relativeDimensionFunction (fun _ ↦ 0)) n).1
      (e.inv.left x) *
    (AlgebraicCycle.mapCoeff e.hom.left
      (P.hom.relativeDimensionFunction (fun _ ↦ 0))
      (X.hom.relativeDimensionFunction (fun _ ↦ 0)) (e.inv.left x) : ℤ) = a.1 x
  rw [iso_mapCoeff P X e]
  simp only [Nat.cast_one, mul_one]
  rw [hcast, exterior_terminal_coeff]
  congr 1
  exact (Scheme.homeoOfIso ((Over.forget _).mapIso e)).apply_symm_apply x

/-- Evaluation on `[Spec k]` recovers the Chow class used to define an exterior-product
bivariant class. -/
theorem toChow_ofChow (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X (-p)) :
    toChow X p (ofChow X p alpha) = alpha := by
  have he : (SchemeOverField.productIsoOfIsPullback X (𝟙 X) (terminal.from X)
      (𝟙 (⊤_ (SchemeOverField k))) IsPullback.of_id_fst).inv =
      (prod.rightUnitor X).hom := by
    apply (cancel_epi (SchemeOverField.productIsoOfIsPullback X (𝟙 X) (terminal.from X)
      (𝟙 (⊤_ (SchemeOverField k))) IsPullback.of_id_fst).hom).mp
    rw [Iso.hom_inv_id]
    exact (SchemeOverField.productIsoOfIsPullback_hom_fst X (𝟙 X) (terminal.from X)
      (𝟙 (⊤_ (SchemeOverField k))) IsPullback.of_id_fst).symm
  change RelativeChow.castDegree (fun _ ↦ 0) (zero_sub p)
    (ChowGroup.map (fun _ ↦ 0) (X ⨯ ⊤_ (SchemeOverField k)) X _ (0 - p)
      (RelativeChow.castDegree (fun _ ↦ 0) (neg_add_eq_sub p 0)
        (ChowGroup.exteriorProductPairing X (⊤_ (SchemeOverField k)) (-p) 0 alpha
          (ChowGroup.specFundamentalClass k)))) = alpha
  simp only [he]
  have hmap {m n : ℤ} (h : m = n)
      (a : RelativeChow (fun _ ↦ 0) (X ⨯ ⊤_ (SchemeOverField k)) m) :
      RelativeChow.castDegree (fun _ ↦ 0) h
        (ChowGroup.map (fun _ ↦ 0) _ X (prod.rightUnitor X).hom m a) =
      ChowGroup.map (fun _ ↦ 0) _ X (prod.rightUnitor X).hom n
        (RelativeChow.castDegree (fun _ ↦ 0) h a) := by
    subst n
    rfl
  rw [hmap]
  have hcast {m n l : ℤ} (h : m = n) (h' : n = l)
      (a : RelativeChow (fun _ ↦ 0) (X ⨯ ⊤_ (SchemeOverField k)) m) :
      RelativeChow.castDegree (fun _ ↦ 0) h'
        (RelativeChow.castDegree (fun _ ↦ 0) h a) =
      RelativeChow.castDegree (fun _ ↦ 0) (h.trans h') a := by
    subst n
    subst l
    rfl
  rw [hcast]
  exact exterior_terminal_unit X (-p) alpha

/- Integral fundamental classes are flat pullbacks of the field-point class.
This proves the other inverse identity without a separate exterior-product
naturality calculation. -/
private theorem pointClosure_generic_ideal (Y : SchemeOverField k)
    [IsIntegral Y.left] :
    (Scheme.PointClosure.reducedStructure (genericPoint Y.left)).ideal = ⊥ := by
  change Scheme.IdealSheafData.vanishingIdeal
    (Scheme.PointClosure.closedSubset (genericPoint Y.left)) = ⊥
  have h : Scheme.PointClosure.closedSubset (genericPoint Y.left) = ⊤ := by
    apply TopologicalSpace.Closeds.ext
    exact genericPoint_spec Y.left
  rw [h, Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot]

private theorem integral_fundamental_eq_pointClosure (Y : SchemeOverField k)
    [LocallyOfFiniteType Y.hom] [IsIntegral Y.left] (n : ℤ) :
    @CycleGroup.fundamental Y.left (LocallyOfFiniteType.isLocallyNoetherian Y.hom)
      (Y.hom.relativeDimensionFunction (fun _ ↦ 0)) n =
    @Scheme.IdealSheafData.associatedCycle Y.left
      (LocallyOfFiniteType.isLocallyNoetherian Y.hom)
      (Scheme.PointClosure.reducedStructure (genericPoint Y.left)).ideal
      (Y.hom.relativeDimensionFunction (fun _ ↦ 0)) n := by
  classical
  letI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro y
  rw [Scheme.IdealSheafData.associatedCycle_pointClosure_apply]
  by_cases hy : y = genericPoint Y.left
  · subst y
    by_cases hd : Y.hom.relativeDimensionFunction (fun _ ↦ 0) (genericPoint Y.left) = n
    · rw [if_pos ⟨rfl, hd⟩]
      have hη : genericPoint Y.left ∈ genericPoints Y.left := by
        simp [genericPoints_eq_singleton]
      have hf := isField_stalk_of_closure_mem_irreducibleComponents Y.left
        (genericPoint Y.left) hη
      letI := hf.toField
      change AlgebraicCycle.fundamental _ n _ = 1
      rw [AlgebraicCycle.fundamental_apply_generic _ n ⟨_, hη⟩ hd]
      simp [AlgebraicCycle.genericMultiplicity, Module.length_eq_one]
    · rw [if_neg (fun h ↦ hd h.2)]
      exact CycleGroup.apply_eq_zero_of_dimension_ne _ n _ hd
  · rw [if_neg (fun h ↦ hy h.1)]
    apply AlgebraicCycle.fundamental_eq_zero_of_not_generic
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using hy

private theorem integral_terminal_relativeDimension (Y : SchemeOverField k)
    [LocallyOfFiniteType Y.hom] [IsIntegral Y.left]
    (h : Y ⟶ ⊤_ (SchemeOverField k)) :
    Scheme.Hom.RelativeDimension h.left
      (Int.toNat (Y.hom.relativeDimensionFunction (fun _ ↦ 0) (genericPoint Y.left))) := by
  let T := ⊤_ (SchemeOverField k)
  letI : IsIso T.hom := terminal_hom_isIso k
  letI : Subsingleton T.left := T.hom.homeomorph.injective.subsingleton
  haveI : LocallyOfFiniteType h.left := by
    haveI : LocallyOfFiniteType (h.left ≫ T.hom) := by
      rw [h.w]
      infer_instance
    exact locallyOfFiniteType_of_comp h.left T.hom
  let Z : Y.left.IdealSheafData := ⊥
  letI : IsIntegral Z.subscheme := IsIntegral.of_isIso (inv Z.subschemeι)
  have hη : Z.subschemeι (genericPoint Z.subscheme) = genericPoint Y.left :=
    Z.subschemeι.map_genericPoint_eq_of_isDominant
  have hd := Y.hom.topologicalKrullDim_eq_relativeDimensionFunction_generic
    (fun _ ↦ 0) (fun _ _ ↦ rfl) Z
    ⟨genericPoint Z.subscheme, by simp [genericPoints_eq_singleton]⟩
  have he : topologicalKrullDim Z.subscheme = topologicalKrullDim Y.left :=
    IsHomeomorph.topologicalKrullDim_eq _ Z.subschemeι.homeomorph.isHomeomorph
  rw [hη, he] at hd
  have e (s : T.left) : h.left.fiber s ≃ₜ Y.left :=
    (h.left.fiberHomeo s).trans
      ((Homeomorph.setCongr (by ext x; simp [Subsingleton.elim (h.left x) s])).trans
        (Homeomorph.Set.univ Y.left))
  refine { equidimensionalSpace_fiber := ?_, topologicalKrullDim_fiber := ?_ }
  · intro s hs
    exact (e s).equidimensionalSpace_iff.mpr inferInstance
  · intro s hs
    exact (IsHomeomorph.topologicalKrullDim_eq _ (e s).isHomeomorph).trans hd

private theorem integral_flatPullback_specFundamental (Y : SchemeOverField k)
    [LocallyOfFiniteType Y.hom] [IsIntegral Y.left]
    (h : Y ⟶ ⊤_ (SchemeOverField k)) (r : ℕ)
    [Flat h.left] [Scheme.Hom.RelativeDimension h.left r] :
    ChowGroup.flatPullback (fun _ ↦ 0) Y (⊤_ (SchemeOverField k)) h r 0
      (ChowGroup.specFundamentalClass k) =
      RelativeChow.fundamentalClass (fun _ ↦ 0) Y (0 + (r : ℤ)) := by
  let T := ⊤_ (SchemeOverField k)
  letI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  letI : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian T.hom
  letI : IsIso T.hom := terminal_hom_isIso k
  letI : Subsingleton T.left := T.hom.homeomorph.injective.subsingleton
  letI : IsIntegral T.left := IsIntegral.of_isIso (inv T.hom)
  change ChowGroup.flatPullback (fun _ ↦ 0) Y T h r 0
    (chowClass _ 0 (CycleGroup.fundamental _ 0)) =
    chowClass _ (0 + (r : ℤ)) (CycleGroup.fundamental _ (0 + (r : ℤ)))
  rw [ChowGroup.flatPullback_chowClass]
  apply congrArg (chowClass _ (0 + (r : ℤ)))
  rw [integral_fundamental_eq_pointClosure Y]
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro x
  change CycleGroup.toAlgebraicCycle _ _
    (CycleGroup.flatPullback (fun _ ↦ 0) Y T h r 0 (CycleGroup.fundamental _ 0)) x = _
  rw [CycleGroup.flatPullback_apply]
  let y : T.left := h.left (genericPoint Y.left)
  rw [finsum_eq_single _ y (fun z hz ↦ (hz (Subsingleton.elim _ _)).elim)]
  have hcoeff : CycleGroup.toAlgebraicCycle
      (T.hom.relativeDimensionFunction (fun _ ↦ 0)) 0 (CycleGroup.fundamental _ 0) y = 1 :=
    terminal_fundamental_coeff k y
  rw [hcoeff, one_mul]
  have hy : (Scheme.PointClosure.reducedStructure y).ideal = ⊥ := by
    have he : y = genericPoint T.left := Subsingleton.elim _ _
    rw [he, pointClosure_generic_ideal T]
  rw [hy, Scheme.IdealSheafData.comap_bot, pointClosure_generic_ideal Y]

set_option maxHeartbeats 800000 in
private theorem eq_zero_of_toChow_eq_zero (X : SchemeOverField k)
    [LocallyOfFiniteType X.hom] (p : ℤ)
    (c : BivariantClass (fun _ ↦ 0) (terminal.from X) p)
    (hc : toChow X p c = 0) : c = 0 := by
  have hpoint : c.cap (𝟙 X) (terminal.from X) (𝟙 (⊤_ (SchemeOverField k)))
      IsPullback.of_id_fst 0 (ChowGroup.specFundamentalClass k) = 0 := by
    have hinj {m n : ℤ} (h : m = n) (a : RelativeChow (fun _ ↦ 0) X m) :
        RelativeChow.castDegree (fun _ ↦ 0) h a = 0 → a = 0 := by
      subst n
      exact fun h ↦ h
    exact hinj (zero_sub p) _ hc
  have hv : Vanishes (fun _ ↦ 0) c :=
    (vanishes_iff_integralFundamentalClasses (fun _ ↦ 0) X _ (terminal.from X) p c).mpr (by
      intro V hVft hVint
      let T := ⊤_ (SchemeOverField k)
      letI : IsIso T.hom := terminal_hom_isIso k
      letI : Subsingleton T.left := T.hom.homeomorph.injective.subsingleton
      letI : IsIntegral T.left := IsIntegral.of_isIso (inv T.hom)
      let Y : SchemeOverField k := Over.mk (V.hom ≫ T.hom)
      letI : IsIntegral Y.left := hVint
      let P : SchemeOverField k :=
        Over.mk (pullback.snd V.hom (terminal.from X).left ≫ X.hom)
      letI : LocallyOfFiniteType Y.hom := locallyOfFiniteType_comp V.hom T.hom
      letI : LocallyOfFiniteType P.hom :=
        locallyOfFiniteType_comp (pullback.snd V.hom (terminal.from X).left) X.hom
      let h : Y ⟶ T := testSchemeMorphism V
      let j : P ⟶ X := Over.homMk (pullback.snd V.hom (terminal.from X).left)
      let f' : P ⟶ Y := Over.homMk (pullback.fst V.hom (terminal.from X).left)
        (pullback_fst_comp_testScheme (terminal.from X) V)
      let square : IsPullback j.left f'.left (terminal.from X).left h.left :=
        (IsPullback.of_hasPullback V.hom (terminal.from X).left).flip
      let r : ℕ := Int.toNat (Y.hom.relativeDimensionFunction (fun _ ↦ 0) (genericPoint Y.left))
      letI : Scheme.Hom.RelativeDimension V.hom r := integral_terminal_relativeDimension Y h
      letI : Flat V.hom := inferInstance
      letI : Scheme.Hom.RelativeDimension h.left r :=
        inferInstanceAs (Scheme.Hom.RelativeDimension V.hom r)
      letI : Flat h.left := inferInstanceAs (Flat V.hom)
      letI : Flat j.left := MorphismProperty.pullback_snd _ _ (inferInstance : Flat V.hom)
      letI : Scheme.Hom.RelativeDimension j.left r :=
        Scheme.Hom.relativeDimension_baseChange V.hom (terminal.from X).left
      have he := c.pullback_flat (𝟙 X) (terminal.from X) (𝟙 T)
        IsPullback.of_id_fst j f' h square r 0 (ChowGroup.specFundamentalClass k)
      rw [hpoint, map_zero, integral_flatPullback_specFundamental Y h r] at he
      simp only [Category.comp_id] at he
      have hzero {m n : ℤ} (hmn : m = n) (a : RelativeChow (fun _ ↦ 0) P m)
          (ha : HEq a (0 : RelativeChow (fun _ ↦ 0) P n)) : a = 0 := by
        subst n
        exact eq_of_heq ha
      have hz := hzero (m := (0 + (r : ℤ)) - p) (n := (0 - p) + (r : ℤ)) (by omega) _ he
      have hr : (0 : ℤ) + (r : ℤ) =
          Y.hom.relativeDimensionFunction (fun _ ↦ 0) (genericPoint Y.left) := by
        simp [r, Scheme.Hom.relativeDimensionFunction]
      change c.cap j f' h square _ (RelativeChow.fundamentalClass (fun _ ↦ 0) Y _) = 0
      have square' : IsPullback j.left f'.left (terminal.from X).left
          (h ≫ 𝟙 T).left := by
        simpa only [Over.comp_left, Over.id_left, Category.comp_id] using square
      have transport {g₁ g₂ : Y ⟶ T}
          [LocallyOfFiniteType g₁.left] [LocallyOfFiniteType g₂.left]
          (hg : g₁ = g₂)
          (s₁ : IsPullback j.left f'.left (terminal.from X).left g₁.left)
          (s₂ : IsPullback j.left f'.left (terminal.from X).left g₂.left)
          {m n : ℤ} (hmn : m = n)
          (ha : c.cap j f' g₁ s₁ m (RelativeChow.fundamentalClass (fun _ ↦ 0) Y m) = 0) :
          c.cap j f' g₂ s₂ n (RelativeChow.fundamentalClass (fun _ ↦ 0) Y n) = 0 := by
        subst g₂
        subst n
        exact ha
      exact transport (Category.comp_id h) square' square hr hz)
  apply capFamily_ext
  funext X' Y' _ _ i f' g _ square n
  exact hv i f' g square n

/-- A bivariant class over `Spec k` is recovered from its value on `[Spec k]`. -/
theorem ofChow_toChow (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (c : BivariantClass (fun _ ↦ 0) (terminal.from X) p) :
    ofChow X p (toChow X p c) = c := by
  apply sub_eq_zero.mp
  apply eq_zero_of_toChow_eq_zero X p
  rw [map_sub, toChow_ofChow, sub_self]

/-- The canonical additive identification of degree-`p` bivariant classes over a field
with degree-`-p` Chow classes. -/
noncomputable def chowEquiv (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) :
    BivariantClass (fun _ ↦ 0) (terminal.from X) p ≃+
      RelativeChow (fun _ ↦ 0) X (-p) where
  toFun := toChow X p
  invFun := ofChow X p
  left_inv := ofChow_toChow X p
  right_inv := toChow_ofChow X p
  map_add' := toChowValue_add X p

/-- The forward map of `chowEquiv` is capping with `[Spec k]`. -/
theorem chowEquiv_apply (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (c : BivariantClass (fun _ ↦ 0) (terminal.from X) p) :
    chowEquiv X p c = toChow X p c := rfl

/-- The inverse map of `chowEquiv` sends a Chow class to its exterior-product class. -/
theorem chowEquiv_symm_apply (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (p : ℤ) (alpha : RelativeChow (fun _ ↦ 0) X (-p)) :
    EquivLike.inv (chowEquiv X p) alpha = ofChow X p alpha := rfl

end BivariantClass

end AlgebraicGeometry
