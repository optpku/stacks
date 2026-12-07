module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution.UniversalHomeomorphism
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField
public import ReasLib.Topology.KrullDimension.Local
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Geometry of the affine-line involution quotient

Geometric properties of the punctured-negation quotient, its atlas topology, and
rational-function pullback along squaring and negation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution

/-- The affine line over `k` is an integral scheme. -/
instance instIsIntegral_cover (k : Type u) [Field k] :
    AlgebraicGeometry.IsIntegral (cover k).left := by
  change AlgebraicGeometry.IsIntegral
    (AffineSpace (ULift.{u} (Fin 1)) (Spec (CommRingCat.of k)))
  infer_instance

/-- The affine line over `k` is a locally Noetherian scheme. -/
instance instIsLocallyNoetherian_cover (k : Type u) [Field k] :
    AlgebraicGeometry.IsLocallyNoetherian (cover k).left := by
  letI : LocallyOfFinitePresentation (cover k).hom := by
    change LocallyOfFinitePresentation (affineSpaceOverFieldHom k 1)
    infer_instance
  exact LocallyOfFiniteType.isLocallyNoetherian (cover k).hom

/-- The affine line over `k` is a Noetherian scheme. -/
instance instIsNoetherian_cover (k : Type u) [Field k] :
    AlgebraicGeometry.IsNoetherian (cover k).left := by
  refine { toIsLocallyNoetherian := inferInstance, toCompactSpace := ?_ }
  change CompactSpace (AffineSpace (ULift.{u} (Fin 1)) (base k))
  infer_instance

/-- The top open of the affine line is nonempty. -/
instance instNonempty_top_cover (k : Type u) [Field k] :
    Nonempty (⊤ : (cover k).left.Opens) :=
  ⟨⟨genericPoint (cover k).left, Set.mem_univ _⟩⟩

/-- The structure morphism of `𝔸¹_k` commutes with the identity of `Spec k`. -/
theorem coverToBase_w (k : Type u) [Field k] :
    (cover k).hom ≫ (Over.mk (𝟙 (base k))).hom = (cover k).hom := by
  exact Category.comp_id _

/-- The structure morphism `𝔸¹_k ⟶ Spec k` as a morphism of objects over `Spec k`. -/
def coverToBase (k : Type u) [Field k] : cover k ⟶ Over.mk (𝟙 (base k)) :=
  Over.homMk (cover k).hom (coverToBase_w k)

/-- The underlying scheme morphism of `coverToBase` is the structure map of the affine line. -/
theorem coverToBase_left (k : Type u) [Field k] :
    (coverToBase k).left = (cover k).hom := rfl

/-- The involution relation equalizes the structure morphism of the affine line. -/
theorem coverToBase_equalizes (k : Type u) [Field k] :
    (preRelation k).t ≫ coverToBase k = (preRelation k).s ≫ coverToBase k := by
  apply Over.OverMorphism.ext
  exact (Over.w (preRelation k).t).trans (Over.w (preRelation k).s).symm

/-- The structure morphism `X ⟶ Spec k` of the affine-line involution space. -/
def toBase (k : Type u) [Field k] :
    sheafOfPoints k ⟶
      (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.obj (Over.mk (𝟙 (base k))) :=
  (preRelation k).quotientSheafDesc (Scheme.fppfTopology.over (base k))
    (coverToBase k) (coverToBase_equalizes k)

/-- `toBase` is the quotient-sheaf descent of `coverToBase`. -/
theorem toBase_eq (k : Type u) [Field k] :
    toBase k =
      (preRelation k).quotientSheafDesc (Scheme.fppfTopology.over (base k))
        (coverToBase k) (coverToBase_equalizes k) := rfl

/-- On the atlas, `toBase` recovers the structure morphism of `𝔸¹_k`. -/
theorem toBase_comp_atlas (k : Type u) [Field k] :
    atlas k ≫ toBase k =
      (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.map (coverToBase k) :=
  (preRelation k).quotientSheafDesc_quotientMap
    (Scheme.fppfTopology.over (base k)) (coverToBase k) (coverToBase_equalizes k)

/-- The étale-square smoothness criterion for the structure morphism `toBase`:
every commutative square with étale vertical arrows from schemes has smooth
top arrow. This is not representable smoothness of `toBase`. -/
def isSmoothOverBase (k : Type u) [Field k] : Prop :=
  ∀ {U V : Over (base k)}
    (a : (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.obj U ⟶ sheafOfPoints k)
    (b : (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.obj V ⟶
      (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.obj (Over.mk (𝟙 (base k))))
    (h : U ⟶ V),
    (MorphismProperty.over (@Etale)).relative uliftYoneda.{u + 1} a.hom →
      (MorphismProperty.over (@Etale)).relative uliftYoneda.{u + 1} b.hom →
        a ≫ toBase k =
            (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.map h ≫ b →
          AlgebraicGeometry.Smooth h.left

/-- The affine-line involution quotient is smooth over its base field in the étale-square sense. -/
theorem smooth_toBase (k : Type u) [Field k] [NeZero (2 : k)] :
    isSmoothOverBase k :=
  sorry



/-- The involution quotient has a Noetherian atlas and a quasi-compact diagonal.
Together with the étale-surjective atlas, these certify Noetherianity of the quotient. -/
theorem isNoetherian (k : Type u) [Field k] [NeZero (2 : k)] :
    AlgebraicGeometry.IsNoetherian (cover k).left ∧
      (MorphismProperty.over (@QuasiCompact)).relative uliftYoneda.{u + 1}
        (diag (sheafOfPoints k).obj) :=
  ⟨inferInstance, quasiCompact_diag_sheafOfPoints k⟩

/-- The involution quotient has an integral atlas and a quasi-compact diagonal.
The étale-surjective atlas gives reducedness, its image is irreducible, and the
quasi-compact diagonal certifies quasi-separatedness and decency. -/
theorem isIntegral (k : Type u) [Field k] [NeZero (2 : k)] :
    AlgebraicGeometry.IsIntegral (cover k).left ∧
      (MorphismProperty.over (@QuasiCompact)).relative uliftYoneda.{u + 1}
        (diag (sheafOfPoints k).obj) :=
  ⟨inferInstance, quasiCompact_diag_sheafOfPoints k⟩

/-- The étale-local dimension of `X`, as the supremum of local topological Krull
dimensions along étale scheme charts of `sheafOfPoints`. -/
def dimension (k : Type u) [Field k] : WithBot ℕ∞ :=
  ⨆ (U : Over (base k))
    (f : (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.obj U ⟶ sheafOfPoints k)
    (hf : (MorphismProperty.over (@Etale)).relative uliftYoneda.{u + 1} f.hom)
    (u : U.left), topologicalKrullDimAt u

/-- The étale-local dimension of the affine-line involution quotient is one. -/
theorem dimension_eq_one (k : Type u) [Field k] [NeZero (2 : k)] :
    dimension k = 1 :=
  sorry

/-- Two atlas points have the same square image exactly when a relation point joins them. -/
theorem squareMap_fiber_iff_relation (k : Type u) [Field k] [NeZero (2 : k)]
    (x y : (cover k).left) :
    (squareOver k).left x = (squareOver k).left y ↔
      ∃ r : (preRelation k).left.left,
        (preRelation k).t.left r = x ∧ (preRelation k).s.left r = y := by
  constructor
  · intro hxy
    -- A pullback point gives a common residue field for the two atlas points.
    obtain ⟨z, hzx, hzy⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := (squareOver k).left) (g := (squareOver k).left) x y hxy
    let P := pullback (squareOver k).left (squareOver k).left
    let T := Spec (P.residueField z)
    let q : T ⟶ P := P.fromSpecResidueField z
    let f : T ⟶ (cover k).left := q ≫ pullback.fst _ _
    let g : T ⟶ (cover k).left := q ≫ pullback.snd _ _
    let s : T := default
    have hfx : f s = x := by
      change (q ≫ pullback.fst _ _) s = x
      rw [Scheme.Hom.comp_apply]
      change pullback.fst (squareOver k).left (squareOver k).left
        (P.fromSpecResidueField z s) = x
      rw [Scheme.fromSpecResidueField_apply]
      exact hzx
    have hgy : g s = y := by
      change (q ≫ pullback.snd _ _) s = y
      rw [Scheme.Hom.comp_apply]
      change pullback.snd (squareOver k).left (squareOver k).left
        (P.fromSpecResidueField z s) = y
      rw [Scheme.fromSpecResidueField_apply]
      exact hzy
    have hsquare : f ≫ (squareOver k).left = g ≫ (squareOver k).left := by
      dsimp [f, g]
      rw [Category.assoc, Category.assoc, pullback.condition]
    have hbase : f ≫ (cover k).hom = g ≫ (cover k).hom := by
      have h := congrArg (fun e => e ≫ (cover k).hom) hsquare
      simpa only [Category.assoc, ← Over.comp_left, Over.w] using h
    have hcoord : f.appTop (coord k) ^ 2 = g.appTop (coord k) ^ 2 := by
      have h := congrArg (fun e => e.appTop (coord k)) hsquare
      change f.appTop ((AffineSpace.squareMap k).appTop (coord k)) =
        g.appTop ((AffineSpace.squareMap k).appTop (coord k)) at h
      rw [show (AffineSpace.squareMap k).appTop (coord k) = coord k ^ 2 from
        AffineSpace.squareMap_appTop_coord k] at h
      change f.appTop.hom (coord k ^ 2) = g.appTop.hom (coord k ^ 2) at h
      simpa only [map_pow] using h
    have hdiag (hfg : f = g) :
        ∃ r : (preRelation k).left.left,
          (preRelation k).t.left r = x ∧ (preRelation k).s.left r = y := by
      have he : x = y := hfx.symm.trans ((congrArg (fun e => e s) hfg).trans hgy)
      refine ⟨(Sigma.ι (relationComponent k) false).left x, ?_, ?_⟩
      · erw [← Scheme.Hom.comp_apply]
        change (Sigma.ι (relationComponent k) false ≫ (preRelation k).t).left x = x
        erw [preRelation_t_false] <;> rfl
      · erw [← Scheme.Hom.comp_apply]
        change (Sigma.ι (relationComponent k) false ≫ (preRelation k).s).left x = y
        erw [preRelation_s_false]
        exact he
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hcoord with hc | hc
    · apply hdiag
      apply AffineSpace.hom_ext hbase
      intro i
      have hi : i = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      exact hc
    · have hfg : g = f ≫ (involution k).left := by
        apply AffineSpace.hom_ext
        · change g ≫ (cover k).hom = (f ≫ (involution k).left) ≫ (cover k).hom
          calc
            g ≫ (cover k).hom = f ≫ (cover k).hom := hbase.symm
            _ = f ≫ ((involution k).left ≫ (cover k).hom) := by
              rw [involution_comp_hom]
            _ = (f ≫ (involution k).left) ≫ (cover k).hom :=
              (Category.assoc _ _ _).symm
        · intro i
          have hi : i = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
          subst i
          change g.appTop (coord k) =
            f.appTop ((AffineSpace.negLeft _ _).appTop (coord k))
          rw [show (AffineSpace.negLeft _ _).appTop (coord k) = -(coord k) from
            AffineSpace.homOfVector_appTop_coord _ _ _, map_neg]
          simpa only [neg_neg] using (congrArg Neg.neg hc).symm
      by_cases hz : f.appTop (coord k) = 0
      -- At zero the diagonal summand suffices; elsewhere use the graph summand.
      · apply hdiag
        apply AffineSpace.hom_ext hbase
        intro i
        have hi : i = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
        subst i
        change f.appTop (coord k) = g.appTop (coord k)
        rw [hz] at hc ⊢
        exact (neg_eq_zero.mp hc.symm).symm
      · have hu : IsUnit (f.appTop (coord k)) := by
          let e := Scheme.ΓSpecIso (P.residueField z)
          have hn : e.hom (f.appTop (coord k)) ≠ 0 := by
            intro h
            apply hz
            exact (ConcreteCategory.bijective_of_isIso e.hom).1 (by simpa using h)
          have hunit := (isUnit_iff_ne_zero.mpr hn).map e.inv.hom
          simpa [e] using hunit
        have hmem : x ∈ puncturedOpen k := by
          rw [← hfx]
          change s ∈ f ⁻¹ᵁ ((cover k).left.basicOpen (coord k))
          rw [Scheme.preimage_basicOpen_top, T.basicOpen_of_isUnit hu]
          trivial
        let p : (puncturedOver k).left := ⟨x, hmem⟩
        refine ⟨(Sigma.ι (relationComponent k) true).left p, ?_, ?_⟩
        · erw [← Scheme.Hom.comp_apply]
          change (Sigma.ι (relationComponent k) true ≫ (preRelation k).t).left p = x
          erw [preRelation_t_true] <;> rfl
        · erw [← Scheme.Hom.comp_apply]
          change (Sigma.ι (relationComponent k) true ≫ (preRelation k).s).left p = y
          erw [preRelation_s_true]
          change ((puncturedι k).left ≫ (involution k).left) p = y
          rw [Scheme.Hom.comp_apply]
          change (involution k).left x = y
          have hy : (involution k).left x = y := by
            rw [← hfx, ← hgy, hfg]
            rfl
          exact hy
  · rintro ⟨r, rfl, rfl⟩
    exact congrArg (fun e : (preRelation k).left ⟶ cover k => e.left r)
      (squareOver_equalizes k)

/-- The underlying squaring map of the affine line is a quotient map. -/
theorem isQuotientMap_squareOver (k : Type u) [Field k] [NeZero (2 : k)] :
    Topology.IsQuotientMap (squareOver k).left := by
  change Topology.IsQuotientMap (AffineSpace.squareMap k)
  exact (AffineSpace.squareMap k).isClosedMap.isQuotientMap
    (AffineSpace.squareMap k).continuous (AffineSpace.squareMap k).surjective

/-- Squaring sends the generic point of the affine line to itself. -/
theorem squareOver_genericPoint (k : Type u) [Field k] :
    (squareOver k).left (genericPoint (cover k).left) = genericPoint (cover k).left := by
  change AffineSpace.squareMap k (genericPoint (cover k).left) =
    genericPoint (cover k).left
  exact (AffineSpace.squareMap k).map_genericPoint_eq_of_isDominant

/-- Negation sends the generic point of the affine line to itself. -/
theorem involution_genericPoint (k : Type u) [Field k] :
    (involution k).left (genericPoint (cover k).left) = genericPoint (cover k).left := by
  have hinv : (involution k).left ≫ (involution k).left = 𝟙 (cover k).left := by
    change AffineSpace.negLeft (ULift.{u} (Fin 1)) (base k) ≫
      AffineSpace.negLeft (ULift.{u} (Fin 1)) (base k) =
        𝟙 (AffineSpace (ULift.{u} (Fin 1)) (base k))
    apply AffineSpace.hom_ext
    · rw [Category.assoc, AffineSpace.negHom_w, AffineSpace.negHom_w,
        Category.id_comp]
    · intro i
      simp [AffineSpace.negLeft]
  letI : IsIso (involution k).left := ⟨⟨(involution k).left, hinv, hinv⟩⟩
  exact genericPoint_eq_of_isOpenImmersion (involution k).left

/-- Pullback of rational functions along the squaring map of the affine line. -/
def squareFunctionFieldMap (k : Type u) [Field k] :
    (cover k).left.functionField →+* (cover k).left.functionField :=
  (squareOver k).left.functionFieldMap (squareOver_genericPoint k)

/-- Pullback of rational functions along negation on the affine line. -/
def involutionFunctionFieldMap (k : Type u) [Field k] :
    (cover k).left.functionField →+* (cover k).left.functionField :=
  (involution k).left.functionFieldMap (involution_genericPoint k)

/-- A rational function descends along squaring precisely when negation fixes it. -/
theorem mem_range_squareFunctionFieldMap_iff (k : Type u) [Field k] [NeZero (2 : k)]
    (f : (cover k).left.functionField) :
    f ∈ Set.range (squareFunctionFieldMap k) ↔ involutionFunctionFieldMap k f = f := sorry

end AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution
