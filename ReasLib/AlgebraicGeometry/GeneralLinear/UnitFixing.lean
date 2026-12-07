module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import ReasLib.AlgebraicGeometry.GeneralLinear.GroupScheme
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.RingTheory.Algebra.FreeDimensional.UnitFixing

/-!
# The unit-fixing closed subgroup of GL_d over Spec(Z)

The closed subgroup G of GL_d cut out by g(e_1) = e_1, equivalently the equations
x_11 = 1 and x_i1 = 0 for i > 1, as a group algebraic space over Spec(Z).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite CartesianMonoidalCategory MonoidalCategory
open scoped AlgebraicGeometry CategoryTheory.MonObj MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.GLFixOne

/-- The base scheme `Spec(Z)` in universe `u`. -/
abbrev specZ : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} ℤ))

/-- `specZ` is the spectrum of the universe-lifted integers. -/
theorem specZ_eq : specZ = Spec (CommRingCat.of (ULift.{u} ℤ)) :=
  rfl

/-- The terminal algebraic space over `specZ`. -/
abbrev base : AlgebraicSpace specZ :=
  AlgebraicSpace.ofOver (Over.mk (𝟙 specZ))

/-- `base` is `specZ` viewed as an algebraic space over itself. -/
theorem base_eq : base = AlgebraicSpace.ofOver (Over.mk (𝟙 specZ)) :=
  rfl

/-- The ideal of matrix coordinates cutting out the first-column conditions
`x_11 = 1` and `x_i1 = 0` for `i ≠ 0`. -/
def fixOneIdeal (d : ℕ) [NeZero d] :
    Ideal (GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d))) :=
  Ideal.span
    (Set.range fun i : Fin d ↦
      GeneralLinear.localizedCoordinate (ULift.{u} ℤ) (ULift.{u} (Fin d))
          (ULift.up i) (ULift.up 0) -
        algebraMap (ULift.{u} ℤ)
          (GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d)))
          (if i = 0 then 1 else 0))

/-- The coordinate ring of the unit-fixing closed subscheme of `GL_d`. -/
abbrev coordinateRing (d : ℕ) [NeZero d] : Type u :=
  GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d)) ⧸ fixOneIdeal d

/-- The structure map `Z → coordinateRing d`. -/
def algebraMapHom (d : ℕ) [NeZero d] :
    CommRingCat.of (ULift.{u} ℤ) ⟶ CommRingCat.of (coordinateRing d) :=
  CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) (coordinateRing d))

/-- The unit-fixing closed subscheme of `GL_d` over `specZ`. -/
def groupOver (d : ℕ) [NeZero d] : Over specZ :=
  Scheme.OverSpec.affine (algebraMapHom d)

/-- The underlying scheme of `groupOver d` is the spectrum of `coordinateRing d`. -/
theorem groupOver_left (d : ℕ) [NeZero d] :
    (groupOver d).left = Spec (CommRingCat.of (coordinateRing d)) :=
  rfl

/-- The closed immersion of coordinate rings from `GL_d` onto the unit-fixing locus. -/
def inclusionRingHom (d : ℕ) [NeZero d] :
    GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d)) →+* coordinateRing d :=
  Ideal.Quotient.mk (fixOneIdeal d)

/-- The closed immersion of the unit-fixing locus into `GL_d` over `specZ`. -/
def inclusionOver (d : ℕ) [NeZero d] :
    groupOver d ⟶ GeneralLinear.schemeOver (ULift.{u} ℤ) (ULift.{u} (Fin d)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (inclusionRingHom d))) (by
    change Spec.map (CommRingCat.ofHom (inclusionRingHom d)) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap (ULift.{u} ℤ)
          (GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d))))) =
      Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) (coordinateRing d)))
    rw [← Spec.map_comp]
    congr 1
  )

/-- The underlying scheme morphism of `inclusionOver` is `Spec` of the quotient map. -/
theorem inclusionOver_left (d : ℕ) [NeZero d] :
    (inclusionOver d).left = Spec.map (CommRingCat.ofHom (inclusionRingHom d)) :=
  rfl

/-- Reindex an invertible matrix on `ULift (Fin d)` to one on `Fin d`. -/
def reindexFin {R : Type u} [CommRing R] {d : ℕ} [NeZero d]
    (M : Matrix.GeneralLinearGroup (ULift.{u} (Fin d)) R) :
    Matrix.GeneralLinearGroup (Fin d) R where
  val := Matrix.reindex Equiv.ulift Equiv.ulift M.val
  inv := Matrix.reindex Equiv.ulift Equiv.ulift M.inv
  val_inv := by
    change Matrix.reindex Equiv.ulift Equiv.ulift M.val *
      Matrix.reindex Equiv.ulift Equiv.ulift M.inv = 1
    calc
      _ = Matrix.reindex Equiv.ulift Equiv.ulift (M.val * M.inv) := by
        simpa only [Matrix.coe_reindexRingEquiv] using
          ((Matrix.reindexRingEquiv R Equiv.ulift).map_mul M.val M.inv).symm
      _ = 1 := by
        rw [M.val_inv]
        ext i j
        simp [Matrix.one_apply]
  inv_val := by
    change Matrix.reindex Equiv.ulift Equiv.ulift M.inv *
      Matrix.reindex Equiv.ulift Equiv.ulift M.val = 1
    calc
      _ = Matrix.reindex Equiv.ulift Equiv.ulift (M.inv * M.val) := by
        simpa only [Matrix.coe_reindexRingEquiv] using
          ((Matrix.reindexRingEquiv R Equiv.ulift).map_mul M.inv M.val).symm
      _ = 1 := by
        rw [M.inv_val]
        ext i j
        simp [Matrix.one_apply]

/-- Reindex an invertible matrix on `Fin d` to one on `ULift (Fin d)`. -/
def reindexULift {R : Type u} [CommRing R] {d : ℕ} [NeZero d]
    (M : Matrix.GeneralLinearGroup (Fin d) R) :
    Matrix.GeneralLinearGroup (ULift.{u} (Fin d)) R where
  val := Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm M.val
  inv := Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm M.inv
  val_inv := by
    change Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm M.val *
      Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm M.inv = 1
    calc
      _ = Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm (M.val * M.inv) := by
        simpa only [Matrix.coe_reindexRingEquiv] using
          ((Matrix.reindexRingEquiv R Equiv.ulift.symm).map_mul M.val M.inv).symm
      _ = 1 := by
        rw [M.val_inv]
        ext i j
        simp [Matrix.one_apply]
  inv_val := by
    change Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm M.inv *
      Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm M.val = 1
    calc
      _ = Matrix.reindex Equiv.ulift.symm Equiv.ulift.symm (M.inv * M.val) := by
        simpa only [Matrix.coe_reindexRingEquiv] using
          ((Matrix.reindexRingEquiv R Equiv.ulift.symm).map_mul M.inv M.val).symm
      _ = 1 := by
        rw [M.inv_val]
        ext i j
        simp [Matrix.one_apply]

/-- Convert a `ULift (Fin d)` matrix to a linear automorphism of `Fin d → R`. -/
def toLinFin {R : Type u} [CommRing R] {d : ℕ} [NeZero d]
    (M : Matrix.GeneralLinearGroup (ULift.{u} (Fin d)) R) :
    LinearMap.GeneralLinearGroup R (Fin d → R) :=
  Matrix.GeneralLinearGroup.toLin (reindexFin M)

/-- Convert a linear automorphism of `Fin d → R` to a `ULift (Fin d)` matrix. -/
def ofLinFin {R : Type u} [CommRing R] {d : ℕ} [NeZero d]
    (g : LinearMap.GeneralLinearGroup R (Fin d → R)) :
    Matrix.GeneralLinearGroup (ULift.{u} (Fin d)) R :=
  reindexULift (Matrix.GeneralLinearGroup.toLin.symm g)

/-- Converting a linear automorphism to a lifted matrix and back is the identity. -/
@[simp]
theorem toLinFin_ofLinFin {R : Type u} [CommRing R] {d : ℕ} [NeZero d]
    (g : LinearMap.GeneralLinearGroup R (Fin d → R)) : toLinFin (ofLinFin g) = g := by
  change Matrix.GeneralLinearGroup.toLin (reindexFin (reindexULift _)) = g
  have h (M : Matrix.GeneralLinearGroup (Fin d) R) : reindexFin (reindexULift M) = M := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rfl
  rw [h, MulEquiv.apply_symm_apply]

/-- Converting a lifted matrix to a linear automorphism and back is the identity. -/
@[simp]
theorem ofLinFin_toLinFin {R : Type u} [CommRing R] {d : ℕ} [NeZero d]
    (M : Matrix.GeneralLinearGroup (ULift.{u} (Fin d)) R) : ofLinFin (toLinFin M) = M := by
  change reindexULift (Matrix.GeneralLinearGroup.toLin.symm
    (Matrix.GeneralLinearGroup.toLin (reindexFin M))) = M
  rw [MulEquiv.symm_apply_apply]
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rfl

/-- Fixing the unit vector is equivalent to the first-column coordinate equations. -/
theorem toLinFin_mem_iff {R : Type u} [CommRing R] {d : ℕ} [NeZero d]
    (M : Matrix.GeneralLinearGroup (ULift.{u} (Fin d)) R) :
    toLinFin M ∈ glFixOne R d ↔
      ∀ i : Fin d, M (ULift.up i) (ULift.up 0) = if i = 0 then 1 else 0 := by
  rw [mem_iff]
  change (Matrix.GeneralLinearGroup.toLin (reindexFin M) :
    (Fin d → R) → (Fin d → R)) (Pi.single 0 1) = Pi.single 0 1 ↔ _
  simp only [Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_single, funext_iff]
  simp [reindexFin, Matrix.reindex_apply, Pi.single_apply, eq_comm]

/-- Pulling back through the inclusion composes the coordinate map with the quotient map. -/
theorem ringHomOfHom_inclusion (d : ℕ) [NeZero d] (T : Over specZ)
    (f : T ⟶ groupOver d) :
    (Scheme.OverSpec.ringHomOfHom
      (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ)
        (GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d)))))
      (f ≫ inclusionOver d)).right =
      CommRingCat.ofHom (inclusionRingHom d) ≫
        (Scheme.OverSpec.ringHomOfHom (algebraMapHom d) f).right := by
  change (Scheme.ΓSpecIso _).inv ≫ (f.left ≫ (inclusionOver d).left).appTop =
    CommRingCat.ofHom (inclusionRingHom d) ≫ (Scheme.ΓSpecIso _).inv ≫ f.left.appTop
  rw [Scheme.Hom.comp_appTop, inclusionOver_left]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ f.left.appTop)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (inclusionRingHom d))).symm).trans
        (Category.assoc _ _ _))

set_option backward.isDefEq.respectTransparency false in
/-- Morphisms over `specZ` into `groupOver d` correspond to unit-fixing automorphisms of
`Fin d → Γ(T, ⊤)`. -/
def homEquiv (d : ℕ) [NeZero d] (T : Over specZ) :
    (T ⟶ groupOver d) ≃ glFixOne Γ(T.left, ⊤) d where
  toFun f :=
    ⟨toLinFin (GeneralLinear.HomOver.equiv (ULift.{u} (Fin d)) T (f ≫ inclusionOver d)),
      by
        apply (toLinFin_mem_iff _).mpr
        intro i
        rw [GeneralLinear.HomOver.matrixOfHom_apply, ringHomOfHom_inclusion]
        have hi : inclusionRingHom d
            (GeneralLinear.localizedCoordinate (ULift.{u} ℤ) (ULift.{u} (Fin d))
              (ULift.up i) (ULift.up 0)) = if i = 0 then 1 else 0 := by
          have h := (Ideal.Quotient.eq_zero_iff_mem).mpr
            (Ideal.subset_span (Set.mem_range_self i) :
              GeneralLinear.localizedCoordinate (ULift.{u} ℤ) (ULift.{u} (Fin d))
                (ULift.up i) (ULift.up 0) -
                algebraMap (ULift.{u} ℤ)
                  (GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d)))
                  (if i = 0 then 1 else 0) ∈ fixOneIdeal d)
          change inclusionRingHom d (_ - _) = 0 at h
          rw [map_sub, sub_eq_zero] at h
          rw [h]
          split_ifs <;> simp
        change (Scheme.OverSpec.ringHomOfHom (algebraMapHom d) f).right.hom
          (inclusionRingHom d _) = _
        rw [hi]
        split_ifs
        · exact (Scheme.OverSpec.ringHomOfHom (algebraMapHom d) f).right.hom.map_one
        · exact (Scheme.OverSpec.ringHomOfHom (algebraMapHom d) f).right.hom.map_zero⟩
  invFun g :=
    Scheme.OverSpec.homOfRingHom (algebraMapHom d)
      (Under.homMk
        (CommRingCat.ofHom
          (Ideal.Quotient.lift (fixOneIdeal d)
            (Scheme.OverSpec.ringHomOfHom
                (CommRingCat.ofHom
                  (algebraMap (ULift.{u} ℤ)
                    (GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d)))))
                ((GeneralLinear.HomOver.equiv (ULift.{u} (Fin d)) T).symm
                  (ofLinFin g.val))).right.hom
            (by
              let M := ofLinFin g.val
              have hψ :
                  (Scheme.OverSpec.ringHomOfHom
                    (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ)
                      (GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d)))))
                    ((GeneralLinear.HomOver.equiv (ULift.{u} (Fin d)) T).symm M)).right =
                    (GeneralLinear.HomOver.Compatible.homOfMatrix (ULift.{u} (Fin d)) M).right := by
                change (Scheme.homToSpecGlobalSectionsEquiv T.left _)
                  ((Scheme.homToSpecGlobalSectionsEquiv T.left _).symm _) = _
                exact Equiv.apply_symm_apply _ _
              change fixOneIdeal d ≤ RingHom.ker _
              rw [hψ, fixOneIdeal, Ideal.span_le]
              rintro _ ⟨i, rfl⟩
              change GeneralLinear.CoordinateRing.homOfMatrix _ _ M (_ - _) = 0
              rw [map_sub, GeneralLinear.CoordinateRing.homOfMatrix_localizedCoordinate]
              have hcol := (toLinFin_mem_iff M).mp (by
                simpa only [M, toLinFin_ofLinFin] using g.property) i
              rw [hcol]
              split_ifs <;> simp)))
        (by
          ext r
          change (Scheme.OverSpec.ringHomOfHom
            (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ)
              (GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d)))))
            ((GeneralLinear.HomOver.equiv (ULift.{u} (Fin d)) T).symm
              (ofLinFin g.val))).right.hom
            (algebraMap (ULift.{u} ℤ)
              (GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d))) r) = _
          exact congrArg (fun f : CommRingCat.of (ULift.{u} ℤ) ⟶ Γ(T.left, ⊤) => f r)
            (Scheme.OverSpec.ringHomOfHom
              (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ)
                (GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d)))))
              ((GeneralLinear.HomOver.equiv (ULift.{u} (Fin d)) T).symm
                (ofLinFin g.val))).w))
  left_inv := by
    intro f
    apply Over.OverMorphism.ext
    apply (Scheme.homToSpecGlobalSectionsEquiv T.left
      (CommRingCat.of (coordinateRing d))).injective
    change (Scheme.homToSpecGlobalSectionsEquiv T.left _)
      ((Scheme.homToSpecGlobalSectionsEquiv T.left _).symm _) = _
    rw [Equiv.apply_symm_apply]
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [ofLinFin_toLinFin, Equiv.symm_apply_apply]
    exact congrArg (fun k : CommRingCat.of
      (GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d))) ⟶ Γ(T.left, ⊤) => k.hom a)
      (ringHomOfHom_inclusion d T f)
  right_inv := by
    intro g
    apply Subtype.ext
    change toLinFin (GeneralLinear.HomOver.equiv (ULift.{u} (Fin d)) T
      (Scheme.OverSpec.homOfRingHom (algebraMapHom d) _ ≫ inclusionOver d)) = g.val
    generalize hf : Scheme.OverSpec.homOfRingHom (algebraMapHom d) _ = f
    let ψ := Scheme.OverSpec.ringHomOfHom
      (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ)
        (GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d)))))
      ((GeneralLinear.HomOver.equiv (ULift.{u} (Fin d)) T).symm (ofLinFin g.val))
    have hψ :
        (Scheme.OverSpec.ringHomOfHom
          (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ)
            (GeneralLinear.coordinateRing (ULift.{u} ℤ) (ULift.{u} (Fin d)))))
          (f ≫ inclusionOver d)).right = ψ.right := by
      rw [ringHomOfHom_inclusion, ← hf]
      change CommRingCat.ofHom (inclusionRingHom d) ≫
        (Scheme.homToSpecGlobalSectionsEquiv T.left _)
          ((Scheme.homToSpecGlobalSectionsEquiv T.left _).symm _) = _
      rw [Equiv.apply_symm_apply]
      rfl
    change toLinFin (GeneralLinear.CoordinateRing.matrixOfHom _
      (Scheme.OverSpec.ringHomOfHom _ (f ≫ inclusionOver d)).right.hom) = _
    rw [hψ]
    change toLinFin ((GeneralLinear.HomOver.equiv (ULift.{u} (Fin d)) T)
      ((GeneralLinear.HomOver.equiv (ULift.{u} (Fin d)) T).symm (ofLinFin g.val))) = _
    rw [Equiv.apply_symm_apply, toLinFin_ofLinFin]

/-- The group-valued functor of unit-fixing automorphisms on free `d`-dimensional modules. -/
def functorOfPointsGrp (d : ℕ) [NeZero d] : (Over specZ)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (glFixOne Γ(T.unop.left, ⊤) d)
  map f := GrpCat.ofHom (GLFixOne.map (Scheme.Γ.map f.unop.left.op).hom)
  map_id := by
    intro X
    ext g x
    simp [GLFixOne.map, Matrix.GeneralLinearGroup.map]
  map_comp := by
    intro X Y Z f g
    ext x y
    simp [GLFixOne.map]

set_option backward.isDefEq.respectTransparency false in
/-- `functorOfPointsGrp` is represented by `groupOver d`. -/
def representableBy (d : ℕ) [NeZero d] :
    (functorOfPointsGrp d ⋙ forget GrpCat).RepresentableBy (groupOver d) where
  homEquiv {T} := homEquiv d T
  homEquiv_comp := by
    intro T T' f g
    apply Subtype.ext
    change toLinFin (GeneralLinear.HomOver.equiv (ULift.{u} (Fin d)) T
      ((f ≫ g) ≫ inclusionOver d)) =
      Matrix.GeneralLinearGroup.toLin
        (Matrix.GeneralLinearGroup.map (Scheme.Γ.map f.left.op).hom
          (Matrix.GeneralLinearGroup.toLin.symm
            (toLinFin (GeneralLinear.HomOver.equiv (ULift.{u} (Fin d)) T'
              (g ≫ inclusionOver d)))))
    rw [Category.assoc]
    have hm : GeneralLinear.HomOver.equiv (ULift.{u} (Fin d)) T
        (f ≫ g ≫ inclusionOver d) =
        Matrix.GeneralLinearGroup.map (Scheme.Γ.map f.left.op).hom
          (GeneralLinear.HomOver.equiv (ULift.{u} (Fin d)) T' (g ≫ inclusionOver d)) :=
      GeneralLinear.HomOver.matrixOfHom_comp (R := ULift.{u} ℤ)
        (ULift.{u} (Fin d)) f (g ≫ inclusionOver d)
    rw [hm]
    change Matrix.GeneralLinearGroup.toLin (reindexFin
      (Matrix.GeneralLinearGroup.map _ _)) =
      Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map _
        (Matrix.GeneralLinearGroup.toLin.symm (Matrix.GeneralLinearGroup.toLin _)))
    rw [MulEquiv.symm_apply_apply]
    congr 1

/-- The canonical group-object structure on `groupOver d`. -/
instance instGrpObj_groupOver (d : ℕ) [NeZero d] : GrpObj (groupOver d) :=
  GrpObj.ofRepresentableBy (groupOver d) (functorOfPointsGrp d) (representableBy d)

/-- The unit-fixing closed subgroup as an algebraic space over `specZ`. -/
def space (d : ℕ) [NeZero d] : AlgebraicSpace specZ :=
  AlgebraicSpace.ofOver (groupOver d)

/-- `space d` is `ofOver` of `groupOver d`. -/
theorem space_eq (d : ℕ) [NeZero d] : space d = AlgebraicSpace.ofOver (groupOver d) :=
  rfl

/-- Multiplication of `space d`-valued points, using the group law on `groupOver d`. -/
def spaceMul {d : ℕ} [NeZero d] {E : AlgebraicSpace specZ}
    (f g : E ⟶ space d) : E ⟶ space d where
  app T := ↾fun x ↦ lift (f.app T x) (g.app T x) ≫ μ[groupOver d]
  naturality := by
    intro T T' h
    apply ConcreteCategory.hom_ext
    intro point
    change lift (f.app T' (E.functorOfPoints.map h point))
        (g.app T' (E.functorOfPoints.map h point)) ≫ _ =
      h.unop ≫ (lift (f.app T point) (g.app T point) ≫ _)
    have hf := f.naturality_apply h point
    have hg := g.naturality_apply h point
    change f.app T' (E.functorOfPoints.map h point) =
      h.unop ≫ f.app T point at hf
    change g.app T' (E.functorOfPoints.map h point) =
      h.unop ≫ g.app T point at hg
    rw [hf, hg, ← CartesianMonoidalCategory.comp_lift, Category.assoc]

/-- The component of `spaceMul f g` multiplies the two `T`-points. -/
theorem spaceMul_app {d : ℕ} [NeZero d] {E : AlgebraicSpace specZ}
    (f g : E ⟶ space d) (T : (Over specZ)ᵒᵖ) (x : E.functorOfPoints.obj T) :
    (spaceMul f g).app T x = lift (f.app T x) (g.app T x) ≫ μ[groupOver d] :=
  rfl

/-- The structure morphism of `space d` is smooth. -/
instance instSmooth_toBase (d : ℕ) [NeZero d] :
    AlgebraicSpace.Smooth (AlgebraicSpace.SchemeRealization.toBase (space d)) :=
  sorry

end AlgebraicGeometry.GLFixOne
