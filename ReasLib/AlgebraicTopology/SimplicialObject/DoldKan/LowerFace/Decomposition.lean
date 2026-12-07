module

public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.LowerFace.Signed
public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.Splitting.LowerFace
public import ReasLib.AlgebraicTopology.DoldKan.DegenerateComplex.Map
public import ReasLib.Algebra.Homology.HomologicalComplex.Biproduct
public import ReasLib.CategoryTheory.Limits.BinaryBiproduct.Functor
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Source-signed normalized--degenerate decomposition

This leaf owns the Stacks convention for the normalized Moore summand: the intersection of the
lower-face kernels with differential `(-1)^n d_n`.  The alternating-face complex is the ambient
complex, and the degreewise degenerate complex is its complementary summand.  The older Mathlib
`d₀` decomposition remains in `DoldKan.DegenerateDecomposition` as a convention-specific companion.

@stack 019A
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology
open scoped Simplicial DoldKan

noncomputable section

universe v u

namespace AlgebraicTopology.normalizedMooreComplex.lowerFace

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace projection

/-- The degree-`n` projection from the ambient simplicial object to the source-signed normalized
subobject. -/
@[stacks 019A "source-signed normalized projection component"]
noncomputable def app (U : SimplicialObject A) (n : ℕ) :
    U.obj (op ⦋n⦌) ⟶
      (normalizedMooreComplex.lowerFace.obj U).X n :=
  SimplicialObject.normalizedMoore.lowerFace.splitting.projection U n

/-- The normalized inclusion followed by the source-signed projection is the identity. -/
@[reassoc, stacks 019A "source-signed normalized inclusion projection identity"]
theorem inclusion_comp_app (U : SimplicialObject A) (n : ℕ) :
    (SimplicialObject.normalizedMoore.lowerFace.subobject U n).arrow ≫
        app U n = 𝟙 _ :=
  SimplicialObject.normalizedMoore.lowerFace.splitting.inclusion_comp_projection U n

/-- Source-signed normalized projections are natural in the simplicial object. -/
@[reassoc, stacks 019A "source-signed normalized projection naturality"]
theorem app_naturality {U V : SimplicialObject A} (f : U ⟶ V) (n : ℕ) :
    f.app (op ⦋n⦌) ≫ app V n =
      app U n ≫ SimplicialObject.normalizedMoore.lowerFace.subobject.map f n :=
  SimplicialObject.normalizedMoore.lowerFace.splitting.projection_naturality f n

/-- The degenerate subobject is killed by the distinguished-summand projection. -/
@[reassoc]
theorem degenerate_arrow_comp_app (U : SimplicialObject A) (n : ℕ) :
    (AlgebraicTopology.DoldKan.degenerateSubobject U n).arrow ≫ app U n = 0 := by
  apply ((SimplicialObject.normalizedMoore.lowerFace.splitting U).comp_PInfty_eq_zero_iff _).mp
  rw [← AlgebraicTopology.DoldKan.degenerateComplex.arrow_comp_QInfty U n]
  erw [Category.assoc, AlgebraicTopology.DoldKan.QInfty_f_comp_PInfty_f, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The source-signed normalized projection components commute with all differentials. -/
@[reassoc, stacks 019A "source-signed normalized projection differential compatibility"]
theorem comm (U : SimplicialObject A) (i j : ℕ) :
    app U i ≫ (normalizedMooreComplex.lowerFace.obj U).d i j =
      ((alternatingFaceMapComplex A).obj U).d i j ≫ app U j := by
  have hd : (normalizedMooreComplex.lowerFace.obj U).d i j =
      (SimplicialObject.normalizedMoore.lowerFace.splitting U).d i j := by
    rw [SimplicialObject.Splitting.d, SimplicialObject.Splitting.cofan_inj_id]
    change _ = (SimplicialObject.normalizedMoore.lowerFace.subobject U i).arrow ≫
      ((alternatingFaceMapComplex A).obj U).d i j ≫ app U j
    erw [← Category.assoc, inclusion.app_comm, Category.assoc,
      inclusion_comp_app, Category.comp_id]
  rw [hd]
  exact ((SimplicialObject.normalizedMoore.lowerFace.splitting U).toKaroubiNondegComplexIsoN₁.inv.f).comm i j

end projection

/-- The source-signed normalized projection from the alternating-face complex. -/
@[stacks 019A "source-signed normalized projection"]
noncomputable def projection (U : SimplicialObject A) :
    (alternatingFaceMapComplex A).obj U ⟶ normalizedMooreComplex.lowerFace.obj U where
  f := projection.app U
  comm' i j _ := projection.comm U i j

namespace projection

/-- The degree-`n` component of the source-signed normalized projection. -/
@[simp, stacks 019A "source-signed normalized projection component formula"]
theorem f (U : SimplicialObject A) (n : ℕ) :
    (projection U).f n = app U n := rfl

/-- Source-signed normalized projections are natural as chain maps. -/
@[reassoc, stacks 019A "source-signed normalized chain projection naturality"]
theorem naturality {U V : SimplicialObject A} (f : U ⟶ V) :
    (alternatingFaceMapComplex A).map f ≫ projection V =
      projection U ≫ normalizedMooreComplex.lowerFace.map f := by
  ext n
  simp only [HomologicalComplex.comp_f, projection.f,
    AlgebraicTopology.normalizedMooreComplex.lowerFace.map_f]
  exact projection.app_naturality f n

/-- The source-signed normalized projections form a natural transformation. -/
@[stacks 019A "source-signed normalized projection natural transformation"]
noncomputable def natTrans :
    alternatingFaceMapComplex A ⟶ normalizedMooreComplex.lowerFace (A := A) where
  app := projection
  naturality _ _ f := naturality f

/-- The component of the source-signed normalized projection natural transformation. -/
@[simp, stacks 019A "source-signed normalized projection natural component"]
theorem natTrans_app (U : SimplicialObject A) :
    (natTrans (A := A)).app U = projection U := rfl

end projection

namespace degenerate

/-- The complementary projector associated to the source-signed normalized retract. -/
@[stacks 019A "source-signed degenerate projector"]
noncomputable def projector (U : SimplicialObject A) :
    (alternatingFaceMapComplex A).obj U ⟶ (alternatingFaceMapComplex A).obj U :=
  𝟙 _ - projection U ≫ normalizedMooreComplex.lowerFace.inclusion.app U

/-- The degree-`n` component of the source-signed complementary projector. -/
@[simp, stacks 019A "source-signed degenerate projector component"]
theorem projector_f (U : SimplicialObject A) (n : ℕ) :
    (projector U).f n =
      𝟙 _ - projection.app U n ≫
        (SimplicialObject.normalizedMoore.lowerFace.subobject U n).arrow := rfl

/-- The source-signed complementary projector is idempotent. -/
@[stacks 019A "source-signed degenerate projector idempotence"]
theorem projector_comp_self (U : SimplicialObject A) :
    projector U ≫ projector U = projector U := by
  have hi : normalizedMooreComplex.lowerFace.inclusion.app U ≫ projection U =
      𝟙 (normalizedMooreComplex.lowerFace.obj U) := by
    ext n
    simp only [HomologicalComplex.comp_f, projection.f,
      HomologicalComplex.id_f, Category.comp_id]
    exact projection.inclusion_comp_app U n
  let p := projection U ≫ normalizedMooreComplex.lowerFace.inclusion.app U
  have hp : p ≫ p = p := by
    dsimp [p]
    calc
      (projection U ≫ normalizedMooreComplex.lowerFace.inclusion.app U) ≫
          (projection U ≫ normalizedMooreComplex.lowerFace.inclusion.app U) =
          projection U ≫
            ((normalizedMooreComplex.lowerFace.inclusion.app U ≫ projection U) ≫
              normalizedMooreComplex.lowerFace.inclusion.app U) := by
                simp only [Category.assoc]
      _ = projection U ≫
            ((𝟙 _ : normalizedMooreComplex.lowerFace.obj U ⟶ _) ≫
              normalizedMooreComplex.lowerFace.inclusion.app U) := by
                rw [hi]
      _ = projection U ≫ normalizedMooreComplex.lowerFace.inclusion.app U := by
                simp only [Category.id_comp]
  simpa [projector, p] using
    (CategoryTheory.Idempotents.idem_of_id_sub_idem p hp)

namespace projection

set_option backward.isDefEq.respectTransparency false in
/-- The source-signed complementary projector factors degreewise through the degenerate subobject. -/
@[stacks 019A "source-signed degenerate projection component factorization"]
theorem app.factors (U : SimplicialObject A) (n : ℕ) :
    (AlgebraicTopology.DoldKan.degenerateSubobject U n).Factors ((projector U).f n) := by
  have hp : (projector U).f n ≫ AlgebraicTopology.DoldKan.PInfty.f n = 0 := by
    apply ((SimplicialObject.normalizedMoore.lowerFace.splitting U).comp_PInfty_eq_zero_iff _).mpr
    change (projector U).f n ≫
      AlgebraicTopology.normalizedMooreComplex.lowerFace.projection.app U n = 0
    simp only [projector_f, Preadditive.sub_comp, Category.id_comp, Category.assoc,
      AlgebraicTopology.normalizedMooreComplex.lowerFace.projection.inclusion_comp_app,
      Category.comp_id, sub_self]
    erw [Category.id_comp, Category.comp_id, sub_self]
  apply (Subobject.factors_iff _ _).2
  refine ⟨(projector U).f n ≫
    (AlgebraicTopology.DoldKan.degenerateSubobject U n).factorThru
      ((AlgebraicTopology.DoldKan.QInfty : K[U] ⟶ K[U]).f n)
      (AlgebraicTopology.DoldKan.degenerateComplex.π.app.factors U n), ?_⟩
  erw [Category.assoc, Subobject.factorThru_arrow]
  change (projector U).f n ≫
    (𝟙 _ - AlgebraicTopology.DoldKan.PInfty.f n) = (projector U).f n
  erw [Preadditive.comp_sub, Category.comp_id, hp, sub_zero]

/-- The degree-`n` source-signed projection onto the degenerate subobject. -/
@[stacks 019A "source-signed degenerate projection component"]
noncomputable def app (U : SimplicialObject A) (n : ℕ) :
    U.obj (op ⦋n⦌) ⟶
      (AlgebraicTopology.DoldKan.degenerateSubobject U n : A) :=
  (AlgebraicTopology.DoldKan.degenerateSubobject U n).factorThru
    ((projector U).f n) (app.factors U n)

/-- The source-signed degenerate projection recovers the complementary projector after inclusion. -/
@[reassoc, stacks 019A "source-signed degenerate projection component formula"]
theorem app_arrow (U : SimplicialObject A) (n : ℕ) :
    app U n ≫ (AlgebraicTopology.DoldKan.degenerateSubobject U n).arrow =
      (projector U).f n := Subobject.factorThru_arrow _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The source-signed degenerate projection components commute with the degenerate differentials. -/
@[stacks 019A "source-signed degenerate projection differential compatibility"]
theorem comm (U : SimplicialObject A) (i j : ℕ) :
    app U i ≫ (AlgebraicTopology.DoldKan.degenerateComplex U).d i j =
      ((alternatingFaceMapComplex A).obj U).d i j ≫ app U j := by
  apply (cancel_mono (AlgebraicTopology.DoldKan.degenerateSubobject U j).arrow).1
  calc
    (app U i ≫ (AlgebraicTopology.DoldKan.degenerateComplex U).d i j) ≫
        (AlgebraicTopology.DoldKan.degenerateSubobject U j).arrow =
      app U i ≫ (AlgebraicTopology.DoldKan.degenerateSubobject U i).arrow ≫
        ((alternatingFaceMapComplex A).obj U).d i j := by
          erw [Category.assoc, ← (AlgebraicTopology.DoldKan.degenerateComplex.ι U).comm i j]
          rfl
    _ = (projector U).f i ≫ ((alternatingFaceMapComplex A).obj U).d i j := by
      erw [← Category.assoc, app_arrow]
    _ = ((alternatingFaceMapComplex A).obj U).d i j ≫ (projector U).f j :=
      (projector U).comm i j
    _ = (((alternatingFaceMapComplex A).obj U).d i j ≫ app U j) ≫
        (AlgebraicTopology.DoldKan.degenerateSubobject U j).arrow := by
          erw [Category.assoc, app_arrow]

end projection

/-- The source-signed projection from the alternating-face complex to its degenerate subcomplex. -/
@[stacks 019A "source-signed degenerate projection"]
noncomputable def projection (U : SimplicialObject A) :
    (alternatingFaceMapComplex A).obj U ⟶ AlgebraicTopology.DoldKan.degenerateComplex U where
  f := projection.app U
  comm' i j _ := projection.comm U i j

namespace projection

/-- The degree-`n` component of the source-signed degenerate projection. -/
@[simp, stacks 019A "source-signed degenerate projection component projection"]
theorem f (U : SimplicialObject A) (n : ℕ) :
    (degenerate.projection U).f n = app U n := rfl

/-- The source-signed degenerate projection recovers the complementary projector after inclusion. -/
@[reassoc, stacks 019A "source-signed degenerate projection-inclusion formula"]
theorem comp_inclusion (U : SimplicialObject A) :
    degenerate.projection U ≫ AlgebraicTopology.DoldKan.degenerateComplex.ι U =
      projector U := by
  ext n
  simp only [HomologicalComplex.comp_f, degenerate.projection.f,
    AlgebraicTopology.DoldKan.degenerateComplex.ι.f, Category.assoc]
  exact degenerate.projection.app_arrow U n

set_option backward.isDefEq.respectTransparency false in
/-- Source-signed degenerate projections are natural in the simplicial object. -/
@[reassoc, stacks 019A "source-signed degenerate projection naturality"]
theorem naturality {U V : SimplicialObject A} (f : U ⟶ V) :
    (alternatingFaceMapComplex A).map f ≫ degenerate.projection V =
      degenerate.projection U ≫ AlgebraicTopology.DoldKan.degenerateComplex.map f := by
  ext n
  apply (cancel_mono (AlgebraicTopology.DoldKan.degenerateSubobject V n).arrow).1
  simp only [HomologicalComplex.comp_f, degenerate.projection.f,
    AlgebraicTopology.DoldKan.degenerateComplex.map.f, Category.assoc,
    AlgebraicTopology.DoldKan.degenerateComplex.map.app.arrow, app_arrow_assoc, app_arrow]
  change f.app (op ⦋n⦌) ≫ (projector V).f n =
    (projector U).f n ≫ f.app (op ⦋n⦌)
  simp only [projector_f, Preadditive.comp_sub, Preadditive.sub_comp,
    Category.comp_id, Category.id_comp, Category.assoc]
  rw [AlgebraicTopology.normalizedMooreComplex.lowerFace.projection.app_naturality_assoc,
    Category.assoc, SimplicialObject.normalizedMoore.lowerFace.subobject.map.arrow]
  erw [Category.id_comp]

/-- The source-signed degenerate projections form a natural transformation. -/
@[stacks 019A "source-signed degenerate projection natural transformation"]
noncomputable def natTrans :
    alternatingFaceMapComplex A ⟶
      AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A) where
  app := degenerate.projection
  naturality _ _ f := naturality f

/-- The component of the source-signed degenerate projection natural transformation. -/
@[simp, stacks 019A "source-signed degenerate projection natural component"]
theorem natTrans_app (U : SimplicialObject A) :
    (natTrans (A := A)).app U = degenerate.projection U := rfl

end projection

end degenerate

namespace decomposition

/-- The source-signed normalized--degenerate projection of the alternating-face complex. -/
@[stacks 019A "source-signed normalized-degenerate decomposition projection"]
noncomputable def hom (U : SimplicialObject A) :
    (alternatingFaceMapComplex A).obj U ⟶
      (normalizedMooreComplex.lowerFace.obj U) ⊞
        AlgebraicTopology.DoldKan.degenerateComplex U :=
  biprod.lift (projection U) (degenerate.projection U)

/-- The source-signed normalized--degenerate reconstruction map. -/
@[stacks 019A "source-signed normalized-degenerate reconstruction map"]
noncomputable def inv (U : SimplicialObject A) :
    (normalizedMooreComplex.lowerFace.obj U) ⊞
        AlgebraicTopology.DoldKan.degenerateComplex U ⟶
      (alternatingFaceMapComplex A).obj U :=
  biprod.desc (normalizedMooreComplex.lowerFace.inclusion.app U)
    (AlgebraicTopology.DoldKan.degenerateComplex.ι U)

/-- The source-signed decomposition projection and reconstruction compose to the identity. -/
@[reassoc, stacks 019A "source-signed normalized-degenerate decomposition inverse law"]
theorem hom_comp_inv (U : SimplicialObject A) :
    hom U ≫ inv U = 𝟙 _ := by
  have hs :
      (projection U ≫ normalizedMooreComplex.lowerFace.inclusion.app U : K[U] ⟶ K[U]) +
        (degenerate.projection U ≫
          AlgebraicTopology.DoldKan.degenerateComplex.ι U : K[U] ⟶ K[U]) = 𝟙 _ := by
    have hc : degenerate.projection U ≫
        AlgebraicTopology.DoldKan.degenerateComplex.ι U = degenerate.projector U :=
      degenerate.projection.comp_inclusion U
    calc
      (projection U ≫ normalizedMooreComplex.lowerFace.inclusion.app U : K[U] ⟶ K[U]) +
          (degenerate.projection U ≫
            AlgebraicTopology.DoldKan.degenerateComplex.ι U : K[U] ⟶ K[U]) =
        (projection U ≫ normalizedMooreComplex.lowerFace.inclusion.app U) +
          degenerate.projector U := by
            exact congrArg
              (fun f => (projection U ≫ normalizedMooreComplex.lowerFace.inclusion.app U) + f) hc
      _ = 𝟙 _ := by simp [degenerate.projector]
  rw [hom, inv, biprod.lift_desc]
  exact hs

set_option backward.isDefEq.respectTransparency false in
/-- The source-signed reconstruction and projection compose to the identity. -/
@[reassoc, stacks 019A "source-signed normalized-degenerate decomposition inverse law"]
theorem inv_comp_hom (U : SimplicialObject A) :
    inv U ≫ hom U = 𝟙 _ := by
  have hn : normalizedMooreComplex.lowerFace.inclusion.app U ≫ projection U = 𝟙 _ := by
    ext n
    exact projection.inclusion_comp_app U n
  have hz : AlgebraicTopology.DoldKan.degenerateComplex.ι U ≫ projection U = 0 := by
    ext n
    exact projection.degenerate_arrow_comp_app U n
  have hnd : normalizedMooreComplex.lowerFace.inclusion.app U ≫
      degenerate.projection U = 0 := by
    ext n
    apply (cancel_mono (AlgebraicTopology.DoldKan.degenerateSubobject U n).arrow).1
    simp only [HomologicalComplex.comp_f, degenerate.projection.f,
      inclusion.app_f, Category.assoc, degenerate.projection.app_arrow,
      degenerate.projector_f, Preadditive.comp_sub,
      projection.inclusion_comp_app_assoc, Category.comp_id, Category.id_comp, HomologicalComplex.zero_f, zero_comp, sub_self]
    erw [Category.comp_id, sub_self]
  have hdd : AlgebraicTopology.DoldKan.degenerateComplex.ι U ≫
      degenerate.projection U = 𝟙 _ := by
    ext n
    apply (cancel_mono (AlgebraicTopology.DoldKan.degenerateSubobject U n).arrow).1
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
      AlgebraicTopology.DoldKan.degenerateComplex.ι.f, degenerate.projection.f,
      Category.assoc, degenerate.projection.app_arrow, degenerate.projector_f,
      Preadditive.comp_sub, projection.degenerate_arrow_comp_app_assoc,
      Category.comp_id, Category.id_comp, zero_comp, sub_zero]
    erw [Category.comp_id]
  apply biprod.hom_ext' <;> apply biprod.hom_ext
  all_goals simp [inv, hom, Category.assoc, hn, hz, hnd, hdd]

/-- The alternating-face complex splits into the source-signed normalized and degenerate summands.
-/
@[stacks 019A "source-signed Dold-Kan normalized-degenerate decomposition"]
noncomputable def iso (U : SimplicialObject A) :
    (alternatingFaceMapComplex A).obj U ≅
      (normalizedMooreComplex.lowerFace.obj U) ⊞
        AlgebraicTopology.DoldKan.degenerateComplex U where
  hom := hom U
  inv := inv U
  hom_inv_id := hom_comp_inv U
  inv_hom_id := inv_comp_hom U

/- The following coordinate formulas are kept next to the concrete maps.  They are the stable
   rewriting interface for downstream proofs; users should not unfold the biproduct construction. -/

/-- The forward source-signed decomposition map is the pair of normalized and degenerate projections. -/
@[simp, stacks 019A "source-signed normalized-degenerate decomposition map formula"]
theorem hom_def (U : SimplicialObject A) :
    hom U =
      biprod.lift (projection U) (degenerate.projection U) := rfl

/-- The inverse source-signed decomposition map is induced by the two inclusions. -/
@[simp, stacks 019A "source-signed normalized-degenerate reconstruction map formula"]
theorem inv_def (U : SimplicialObject A) :
    inv U =
      biprod.desc (normalizedMooreComplex.lowerFace.inclusion.app U)
        (AlgebraicTopology.DoldKan.degenerateComplex.ι U) := rfl

/-- The forward map of the objectwise source-signed decomposition is its named projection map. -/
@[simp, stacks 019A "source-signed decomposition forward map"]
theorem iso_hom (U : SimplicialObject A) : (iso U).hom = hom U := rfl

/-- The inverse map of the objectwise source-signed decomposition is its named reconstruction. -/
@[simp, stacks 019A "source-signed decomposition inverse map"]
theorem iso_inv (U : SimplicialObject A) : (iso U).inv = inv U := rfl

/-- The normalized inclusion is the left biproduct coordinate of the source-signed decomposition. -/
@[reassoc, stacks 019A "source-signed normalized inclusion coordinate"]
theorem inclusion_comp_hom (U : SimplicialObject A) :
    normalizedMooreComplex.lowerFace.inclusion.app U ≫ (iso U).hom = biprod.inl := by
  rw [iso_hom U]
  calc
    normalizedMooreComplex.lowerFace.inclusion.app U ≫ hom U =
        (biprod.inl ≫ inv U) ≫ hom U := by
          rw [inv_def, biprod.inl_desc]
    _ = biprod.inl ≫ (inv U ≫ hom U) := by
          simp only [Category.assoc]
    _ = biprod.inl := by rw [inv_comp_hom, Category.comp_id]

/-- The normalized projection is the left coordinate of the source-signed decomposition. -/
@[reassoc, stacks 019A "source-signed normalized projection coordinate"]
theorem hom_comp_fst (U : SimplicialObject A) :
    (iso U).hom ≫ biprod.fst = projection U := by
  simpa [iso, hom] using (biprod.lift_fst (projection U) (degenerate.projection U))

/-- The degenerate projection is the right coordinate of the source-signed decomposition. -/
@[reassoc, stacks 019A "source-signed degenerate projection coordinate"]
theorem hom_comp_snd (U : SimplicialObject A) :
    (iso U).hom ≫ biprod.snd = degenerate.projection U := by
  simpa [iso, hom] using (biprod.lift_snd (projection U) (degenerate.projection U))

namespace degenerate.ι

/-- The degenerate inclusion is the right coordinate of the source-signed decomposition. -/
@[reassoc, stacks 019A "source-signed degenerate inclusion coordinate"]
theorem comp_hom (U : SimplicialObject A) :
    AlgebraicTopology.DoldKan.degenerateComplex.ι U ≫ (iso U).hom = biprod.inr := by
  rw [iso_hom U]
  have h : AlgebraicTopology.DoldKan.degenerateComplex.ι U =
      biprod.inr ≫ inv U := by
    change AlgebraicTopology.DoldKan.degenerateComplex.ι U =
      biprod.inr ≫ biprod.desc
        (normalizedMooreComplex.lowerFace.inclusion.app U)
        (AlgebraicTopology.DoldKan.degenerateComplex.ι U)
    exact (biprod.inr_desc _ _).symm
  calc
    AlgebraicTopology.DoldKan.degenerateComplex.ι U ≫ hom U =
        (biprod.inr ≫ inv U) ≫ hom U := by
          exact congrArg (fun f => f ≫ hom U) h
    _ = biprod.inr ≫ (inv U ≫ hom U) := by
      simp only [Category.assoc]
    _ = biprod.inr := by rw [inv_comp_hom, Category.comp_id]

end degenerate.ι

/-- The inverse decomposition sends the left biproduct inclusion to the normalized inclusion. -/
@[reassoc, stacks 019A "source-signed inverse decomposition normalized coordinate"]
theorem inl_comp_inv (U : SimplicialObject A) :
    biprod.inl ≫ (iso U).inv = normalizedMooreComplex.lowerFace.inclusion.app U := by
  simpa [iso, inv] using
    (biprod.inl_desc (normalizedMooreComplex.lowerFace.inclusion.app U)
      (AlgebraicTopology.DoldKan.degenerateComplex.ι U))

/-- The inverse decomposition sends the right biproduct inclusion to the degenerate inclusion. -/
@[reassoc, stacks 019A "source-signed inverse decomposition degenerate coordinate"]
theorem inr_comp_inv (U : SimplicialObject A) :
    biprod.inr ≫ (iso U).inv = AlgebraicTopology.DoldKan.degenerateComplex.ι U := by
  simpa [iso, inv] using
    (biprod.inr_desc (normalizedMooreComplex.lowerFace.inclusion.app U)
      (AlgebraicTopology.DoldKan.degenerateComplex.ι U))

namespace inclusion

/-- The normalized inclusion has zero component in the degenerate summand. -/
@[reassoc, stacks 019A "source-signed normalized inclusion annihilates the degenerate projection"]
theorem comp_degenerateProjection (U : SimplicialObject A) :
    normalizedMooreComplex.lowerFace.inclusion.app U ≫
        degenerate.projection U = 0 := by
  calc
    normalizedMooreComplex.lowerFace.inclusion.app U ≫ degenerate.projection U =
        normalizedMooreComplex.lowerFace.inclusion.app U ≫
          (iso U).hom ≫ biprod.snd := by
            simp only [Category.assoc, hom_comp_snd]
    _ = biprod.inl ≫ biprod.snd := by
      rw [← Category.assoc, inclusion_comp_hom]
    _ = 0 := biprod.inl_snd

end inclusion

namespace degenerate.ι

/-- The degenerate inclusion has zero component in the normalized summand. -/
@[reassoc, stacks 019A "source-signed degenerate inclusion annihilates the normalized projection"]
theorem comp_projection (U : SimplicialObject A) :
    AlgebraicTopology.DoldKan.degenerateComplex.ι U ≫ projection U = 0 := by
  have hfst := decomposition.hom_comp_fst U
  have hι := decomposition.degenerate.ι.comp_hom U
  calc
    AlgebraicTopology.DoldKan.degenerateComplex.ι U ≫ projection U =
        AlgebraicTopology.DoldKan.degenerateComplex.ι U ≫
          ((decomposition.iso U).hom ≫
            (biprod.fst :
              (normalizedMooreComplex.lowerFace.obj U) ⊞
                AlgebraicTopology.DoldKan.degenerateComplex U ⟶
              normalizedMooreComplex.lowerFace.obj U)) := by
      exact congrArg
        (fun f : ((alternatingFaceMapComplex A).obj U ⟶
          normalizedMooreComplex.lowerFace.obj U) =>
          AlgebraicTopology.DoldKan.degenerateComplex.ι U ≫ f) hfst.symm
    _ = biprod.inr ≫
        (biprod.fst :
          (normalizedMooreComplex.lowerFace.obj U) ⊞
            AlgebraicTopology.DoldKan.degenerateComplex U ⟶
          normalizedMooreComplex.lowerFace.obj U) := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫
          (biprod.fst :
            (normalizedMooreComplex.lowerFace.obj U) ⊞
              AlgebraicTopology.DoldKan.degenerateComplex U ⟶
            normalizedMooreComplex.lowerFace.obj U)) hι
    _ = 0 := biprod.inr_fst

end degenerate.ι

/-- The normalized and degenerate projectors sum to the identity on the alternating-face complex. -/
@[stacks 019A "source-signed normalized-degenerate projector sum"]
theorem projector_sum (U : SimplicialObject A) :
    (projection U ≫ normalizedMooreComplex.lowerFace.inclusion.app U :
        K[U] ⟶ K[U]) +
        (degenerate.projection U ≫
          AlgebraicTopology.DoldKan.degenerateComplex.ι U : K[U] ⟶ K[U]) = 𝟙 _ := by
  have hc : degenerate.projection U ≫
      AlgebraicTopology.DoldKan.degenerateComplex.ι U = degenerate.projector U :=
    degenerate.projection.comp_inclusion U
  calc
    (projection U ≫ normalizedMooreComplex.lowerFace.inclusion.app U : K[U] ⟶ K[U]) +
        (degenerate.projection U ≫
          AlgebraicTopology.DoldKan.degenerateComplex.ι U : K[U] ⟶ K[U]) =
      (projection U ≫ normalizedMooreComplex.lowerFace.inclusion.app U) +
        degenerate.projector U := by
          exact congrArg (fun f => (projection U ≫ normalizedMooreComplex.lowerFace.inclusion.app U) + f) hc
    _ = 𝟙 _ := by simp [degenerate.projector]

/-- The source-signed normalized inclusion followed by its chain projection is the identity. -/
@[reassoc, stacks 019A "source-signed normalized chain retract law"]
theorem inclusion_comp_projection (U : SimplicialObject A) :
    normalizedMooreComplex.lowerFace.inclusion.app U ≫ projection U =
      𝟙 (normalizedMooreComplex.lowerFace.obj U) := by
  ext n
  simp only [HomologicalComplex.comp_f, projection.f,
    HomologicalComplex.id_f, Category.comp_id]
  exact projection.inclusion_comp_app U n

/-- The functorial projection to the two source-signed summands. -/
@[stacks 019A "source-signed normalized-degenerate decomposition natural projection"]
noncomputable def toSummand :
    alternatingFaceMapComplex A ⟶
      (normalizedMooreComplex.lowerFace (A := A)) ⊞
        AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A) :=
  biprod.lift projection.natTrans
    (degenerate.projection.natTrans (A := A))

/-- The functorial reconstruction from the two source-signed summands. -/
@[stacks 019A "source-signed normalized-degenerate decomposition natural reconstruction"]
noncomputable def fromSummand :
    (normalizedMooreComplex.lowerFace (A := A)) ⊞
        AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A) ⟶
      alternatingFaceMapComplex A :=
  biprod.desc normalizedMooreComplex.lowerFace.inclusion.natTrans
    (AlgebraicTopology.DoldKan.degenerateComplex.ι.natTrans (C := A))

/-- The source-signed functorial projection and reconstruction compose to the identity. -/
@[stacks 019A "source-signed functorial decomposition inverse law"]
theorem to_comp_from :
    toSummand (A := A) ≫ fromSummand (A := A) = 𝟙 (alternatingFaceMapComplex A) := by
  rw [toSummand, fromSummand, biprod.lift_desc]
  apply NatTrans.ext
  funext U
  exact projector_sum U

/-- The source-signed functorial reconstruction and projection compose to the identity. -/
@[stacks 019A "source-signed functorial decomposition inverse law"]
theorem from_comp_to :
    fromSummand (A := A) ≫ toSummand (A := A) =
      𝟙 ((normalizedMooreComplex.lowerFace (A := A)) ⊞
        AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A)) := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext
  all_goals
    simp only [fromSummand, toSummand, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      Category.assoc, biprod.lift_fst, biprod.lift_snd, Category.id_comp,
      biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd]
    apply NatTrans.ext
    funext U
  · exact inclusion_comp_projection U
  · exact inclusion.comp_degenerateProjection U
  · exact degenerate.ι.comp_projection U
  · have h := congrArg (fun f => biprod.inr ≫ f ≫ biprod.snd) (inv_comp_hom U)
    simpa [inv, hom, Category.assoc] using h

/-- The source-signed normalized--degenerate decomposition as a natural isomorphism. -/
@[stacks 019A "source-signed normalized-degenerate decomposition natural isomorphism"]
noncomputable def natIso :
    alternatingFaceMapComplex A ≅
      (normalizedMooreComplex.lowerFace (A := A)) ⊞
        AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A) where
  hom := toSummand
  inv := fromSummand
  hom_inv_id := to_comp_from
  inv_hom_id := from_comp_to

/-- Evaluation identifies the functor-category source-signed summands with their objectwise
binary biproduct. -/
@[stacks 019A "source-signed decomposition evaluation comparison"]
noncomputable def evalIso (U : SimplicialObject A) :
    ( ((normalizedMooreComplex.lowerFace (A := A)) ⊞
        AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A)).obj U) ≅
      (normalizedMooreComplex.lowerFace.obj U) ⊞
        AlgebraicTopology.DoldKan.degenerateComplex U :=
  CategoryTheory.Limits.evalBiprodIso (normalizedMooreComplex.lowerFace (A := A))
    (AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A)) U

/-- The evaluated source-signed natural decomposition is the objectwise decomposition. -/
@[stacks 019A "source-signed decomposition component"]
theorem natIso.app (U : SimplicialObject A) :
    (natIso (A := A)).app U ≪≫ evalIso U = iso U := by
  apply Iso.ext
  dsimp only [natIso, evalIso, CategoryTheory.Limits.evalBiprodIso,
    CategoryTheory.Limits.pointwiseBiprodIso, biprod.uniqueUpToIso,
    Iso.app, Iso.trans, Iso.symm, eqToIso, pointwiseBinaryBicone,
    AlgebraicTopology.DoldKan.degenerateComplex.functor]
  simp only [eqToHom_refl, Category.comp_id]
  change (biprod.lift projection.natTrans (degenerate.projection.natTrans (A := A)) ≫
    biprod.desc
      (pointwiseBinaryBicone (normalizedMooreComplex.lowerFace (A := A))
        (AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A))).inl
      (pointwiseBinaryBicone (normalizedMooreComplex.lowerFace (A := A))
        (AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A))).inr).app U = hom U
  rw [biprod.lift_desc]
  change
    (projection U ≫ biprod.inl :
      (alternatingFaceMapComplex A).obj U ⟶
        (normalizedMooreComplex.lowerFace.obj U) ⊞ AlgebraicTopology.DoldKan.degenerateComplex U) +
    (degenerate.projection U ≫ biprod.inr :
      (alternatingFaceMapComplex A).obj U ⟶
        (normalizedMooreComplex.lowerFace.obj U) ⊞ AlgebraicTopology.DoldKan.degenerateComplex U) =
      hom U
  exact biprod.lift_eq.symm

/-- The forward evaluated natural decomposition is the objectwise forward decomposition map. -/
@[stacks 019A "forward source-signed decomposition component"]
theorem natIso.hom_app (U : SimplicialObject A) :
    (natIso (A := A)).hom.app U ≫ (evalIso U).hom = (iso U).hom := by
  exact congrArg Iso.hom (natIso.app U)

/-- The inverse of the evaluated source-signed decomposition is the inverse evaluation bridge
followed by the inverse functor-category component. -/
@[stacks 019A "inverse source-signed decomposition component"]
theorem natIso.inv_app (U : SimplicialObject A) :
    (evalIso U).inv ≫ (natIso (A := A)).inv.app U = (iso U).inv := by
  exact congrArg Iso.inv (natIso.app U)

/-- The normalized coordinate of the functorial source-signed decomposition is `projection`. -/
@[reassoc, stacks 019A "source-signed normalized coordinate of the functorial decomposition"]
theorem toSummand.app_fst (U : SimplicialObject A) :
    (toSummand (A := A)).app U ≫
      ((biprod.fst :
        (normalizedMooreComplex.lowerFace (A := A)) ⊞
          AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A) ⟶
        normalizedMooreComplex.lowerFace (A := A)).app U) = projection U := by
  change ((toSummand (A := A) ≫
    (biprod.fst :
      (normalizedMooreComplex.lowerFace (A := A)) ⊞
        AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A) ⟶
      normalizedMooreComplex.lowerFace (A := A))).app U) = projection U
  rw [show toSummand (A := A) ≫
      (biprod.fst :
        (normalizedMooreComplex.lowerFace (A := A)) ⊞
          AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A) ⟶
        normalizedMooreComplex.lowerFace (A := A)) = projection.natTrans (A := A) by
    simpa [toSummand] using
      (biprod.lift_fst (projection.natTrans (A := A))
        (degenerate.projection.natTrans (A := A)))]
  rfl

/-- The degenerate coordinate of the functorial source-signed decomposition is the source-signed
degenerate projection. -/
@[reassoc, stacks 019A "source-signed degenerate coordinate of the functorial decomposition"]
theorem toSummand.app_snd (U : SimplicialObject A) :
    (toSummand (A := A)).app U ≫
      ((biprod.snd :
        (normalizedMooreComplex.lowerFace (A := A)) ⊞
          AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A) ⟶
        AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A)).app U) =
      degenerate.projection U := by
  change ((toSummand (A := A) ≫
    (biprod.snd :
      (normalizedMooreComplex.lowerFace (A := A)) ⊞
        AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A) ⟶
      AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A))).app U) =
    degenerate.projection U
  rw [show toSummand (A := A) ≫
      (biprod.snd :
        (normalizedMooreComplex.lowerFace (A := A)) ⊞
          AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A) ⟶
        AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A)) =
      degenerate.projection.natTrans (A := A) by
    simpa [toSummand] using
      (biprod.lift_snd (projection.natTrans (A := A))
        (degenerate.projection.natTrans (A := A)))]
  rfl

/-- The functorial reconstruction restricts to the normalized inclusion on the left summand. -/
@[reassoc, stacks 019A "source-signed normalized coordinate of the functorial reconstruction"]
theorem fromSummand.inl_app (U : SimplicialObject A) :
    ((biprod.inl : normalizedMooreComplex.lowerFace (A := A) ⟶
        (normalizedMooreComplex.lowerFace (A := A)) ⊞
          AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A)).app U) ≫
      (fromSummand (A := A)).app U = normalizedMooreComplex.lowerFace.inclusion.app U := by
  change ((
    (biprod.inl : normalizedMooreComplex.lowerFace (A := A) ⟶
      (normalizedMooreComplex.lowerFace (A := A)) ⊞
        AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A)) ≫
      fromSummand (A := A)).app U) =
    normalizedMooreComplex.lowerFace.inclusion.app U
  rw [show
      (biprod.inl : normalizedMooreComplex.lowerFace (A := A) ⟶
        (normalizedMooreComplex.lowerFace (A := A)) ⊞
          AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A)) ≫
        fromSummand (A := A) =
      normalizedMooreComplex.lowerFace.inclusion.natTrans (A := A) by
    simpa [fromSummand] using
      (biprod.inl_desc (normalizedMooreComplex.lowerFace.inclusion.natTrans (A := A))
        (AlgebraicTopology.DoldKan.degenerateComplex.ι.natTrans (C := A)))]
  rfl

/-- The functorial reconstruction restricts to the degenerate inclusion on the right summand. -/
@[reassoc, stacks 019A "source-signed degenerate coordinate of the functorial reconstruction"]
theorem fromSummand.inr_app (U : SimplicialObject A) :
    ((biprod.inr : AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A) ⟶
        (normalizedMooreComplex.lowerFace (A := A)) ⊞
          AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A)).app U) ≫
      (fromSummand (A := A)).app U = AlgebraicTopology.DoldKan.degenerateComplex.ι U := by
  change ((
    (biprod.inr : AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A) ⟶
      (normalizedMooreComplex.lowerFace (A := A)) ⊞
        AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A)) ≫
      fromSummand (A := A)).app U) =
    AlgebraicTopology.DoldKan.degenerateComplex.ι U
  rw [show
      (biprod.inr : AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A) ⟶
        (normalizedMooreComplex.lowerFace (A := A)) ⊞
          AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A)) ≫
        fromSummand (A := A) =
      AlgebraicTopology.DoldKan.degenerateComplex.ι.natTrans (C := A) by
    simpa [fromSummand] using
      (biprod.inr_desc (normalizedMooreComplex.lowerFace.inclusion.natTrans (A := A))
        (AlgebraicTopology.DoldKan.degenerateComplex.ι.natTrans (C := A)))]
  rfl

end decomposition

/-- The natural source-signed normalized inclusion followed by the natural projection is the
identity. -/
@[reassoc, stacks 019A "natural source-signed normalized inclusion-projection retraction"]
theorem inclusion.natTrans_comp_projection :
    normalizedMooreComplex.lowerFace.inclusion.natTrans (A := A) ≫
        projection.natTrans (A := A) =
      𝟙 (normalizedMooreComplex.lowerFace (A := A)) := by
  apply NatTrans.ext
  funext U
  exact decomposition.inclusion_comp_projection U

namespace inclusion

/-- The natural source-signed normalized inclusion, equipped with its natural retraction. -/
@[stacks 019A "natural source-signed normalized split monomorphism"]
def splitMono :
    SplitMono (normalizedMooreComplex.lowerFace.inclusion.natTrans (A := A)) where
  retraction := projection.natTrans (A := A)
  id := inclusion.natTrans_comp_projection (A := A)

/-- The source-signed normalized inclusion at `U`, equipped with its canonical chain
retraction. -/
@[stacks 019A "source-signed normalized component split monomorphism"]
def appSplitMono (U : SimplicialObject A) :
    SplitMono (normalizedMooreComplex.lowerFace.inclusion.app U) where
  retraction := projection U
  id := decomposition.inclusion_comp_projection U

/-- The natural source-signed normalized inclusion is available to typeclass search as split. -/
@[instance, stacks 019A "natural source-signed normalized split monomorphism instance"]
theorem isSplitMono :
    IsSplitMono (normalizedMooreComplex.lowerFace.inclusion.natTrans (A := A)) :=
  ⟨⟨splitMono (A := A)⟩⟩

/-- Every component of the source-signed normalized inclusion is available to typeclass search as
split. -/
@[instance, stacks 019A "source-signed normalized component split monomorphism instance"]
theorem appIsSplitMono (U : SimplicialObject A) :
    IsSplitMono (normalizedMooreComplex.lowerFace.inclusion.app U) :=
  ⟨⟨appSplitMono U⟩⟩

end inclusion

namespace projection

/-- The natural source-signed normalized projection, equipped with its natural section. -/
@[stacks 019A "natural source-signed normalized split epimorphism"]
def splitEpi : SplitEpi (projection.natTrans (A := A)) where
  section_ := normalizedMooreComplex.lowerFace.inclusion.natTrans (A := A)
  id := inclusion.natTrans_comp_projection (A := A)

/-- The source-signed normalized projection at `U`, equipped with its canonical chain section. -/
@[stacks 019A "source-signed normalized component split epimorphism"]
def appSplitEpi (U : SimplicialObject A) : SplitEpi (projection U) where
  section_ := normalizedMooreComplex.lowerFace.inclusion.app U
  id := decomposition.inclusion_comp_projection U

/-- The natural source-signed normalized projection is available to typeclass search as split. -/
@[instance, stacks 019A "natural source-signed normalized split epimorphism instance"]
theorem isSplitEpi : IsSplitEpi (projection.natTrans (A := A)) :=
  ⟨⟨splitEpi (A := A)⟩⟩

/-- Every component of the source-signed normalized projection is available to typeclass search as
split. -/
@[instance, stacks 019A "source-signed normalized component split epimorphism instance"]
theorem appIsSplitEpi (U : SimplicialObject A) :
    IsSplitEpi (projection U) := ⟨⟨appSplitEpi U⟩⟩

end projection

/-- The natural degenerate inclusion followed by the natural source-signed degenerate projection is
the identity. -/
@[reassoc, stacks 019A "natural source-signed degenerate inclusion-projection retraction"]
theorem degenerate.ι.natTrans_comp_projection :
    AlgebraicTopology.DoldKan.degenerateComplex.ι.natTrans (C := A) ≫
        degenerate.projection.natTrans (A := A) =
      𝟙 (AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A)) := by
  apply NatTrans.ext
  funext U
  have h := congrArg (fun f => biprod.inr ≫ f ≫ biprod.snd)
    (decomposition.inv_comp_hom U)
  simpa [decomposition.inv, decomposition.hom, Category.assoc] using h

namespace degenerate.projection

/-- The degenerate inclusion followed by the source-signed degenerate projection is the identity. -/
@[reassoc, stacks 019A "source-signed degenerate inclusion-projection identity"]
theorem inclusion_comp (U : SimplicialObject A) :
    AlgebraicTopology.DoldKan.degenerateComplex.ι U ≫ degenerate.projection U = 𝟙 _ := by
  exact congrArg (fun f => f.app U) (degenerate.ι.natTrans_comp_projection (A := A))

/-- The natural source-signed degenerate projection, equipped with its natural section. -/
@[stacks 019A "natural source-signed degenerate split epimorphism"]
def splitEpi : SplitEpi (degenerate.projection.natTrans (A := A)) where
  section_ := AlgebraicTopology.DoldKan.degenerateComplex.ι.natTrans (C := A)
  id := degenerate.ι.natTrans_comp_projection (A := A)

/-- The source-signed degenerate projection at `U`, equipped with its canonical chain section. -/
@[stacks 019A "source-signed degenerate component split epimorphism"]
def appSplitEpi (U : SimplicialObject A) : SplitEpi (degenerate.projection U) where
  section_ := AlgebraicTopology.DoldKan.degenerateComplex.ι U
  id := inclusion_comp U

/-- The natural source-signed degenerate projection is available to typeclass search as split. -/
@[instance, stacks 019A "natural source-signed degenerate split epimorphism instance"]
theorem isSplitEpi : IsSplitEpi (degenerate.projection.natTrans (A := A)) :=
  ⟨⟨splitEpi (A := A)⟩⟩

/-- Every component of the source-signed degenerate projection is available to typeclass search as
split. -/
@[instance, stacks 019A "source-signed degenerate component split epimorphism instance"]
theorem appIsSplitEpi (U : SimplicialObject A) :
    IsSplitEpi (degenerate.projection U) := ⟨⟨appSplitEpi U⟩⟩

end degenerate.projection

namespace degenerate.ι

/-- The source-signed degenerate inclusion with the retraction supplied by the complementary
projection. -/
@[stacks 019A "source-signed degenerate inclusion split monomorphism"]
def splitMono :
    SplitMono (AlgebraicTopology.DoldKan.degenerateComplex.ι.natTrans (C := A)) :=
  degenerate.projection.splitEpi (A := A) |>.splitMono

/-- The source-signed degenerate inclusion at `U` with its complementary projection retraction. -/
@[stacks 019A "source-signed degenerate component split monomorphism"]
def appSplitMono (U : SimplicialObject A) :
    SplitMono (AlgebraicTopology.DoldKan.degenerateComplex.ι U) :=
  degenerate.projection.appSplitEpi U |>.splitMono

/-- The natural source-signed degenerate inclusion is available to typeclass search as split. -/
@[instance, stacks 019A "source-signed degenerate split monomorphism instance"]
theorem isSplitMono :
    IsSplitMono (AlgebraicTopology.DoldKan.degenerateComplex.ι.natTrans (C := A)) :=
  ⟨⟨splitMono (A := A)⟩⟩

/-- Every component of the source-signed degenerate inclusion is available to typeclass search as
split. -/
@[instance, stacks 019A "source-signed degenerate component split monomorphism instance"]
theorem appIsSplitMono (U : SimplicialObject A) :
    IsSplitMono (AlgebraicTopology.DoldKan.degenerateComplex.ι U) :=
  ⟨⟨appSplitMono U⟩⟩

end degenerate.ι

namespace decomposition

/-- The four structural maps of the source-signed normalized--degenerate decomposition form a
binary bicone with vertex the alternating-face complex. -/
@[stacks 019A "source-signed normalized-degenerate binary bicone"]
noncomputable def bicone (U : SimplicialObject A) :
    BinaryBicone (normalizedMooreComplex.lowerFace.obj U)
      (AlgebraicTopology.DoldKan.degenerateComplex U) where
  pt := (alternatingFaceMapComplex A).obj U
  fst := projection U
  snd := degenerate.projection U
  inl := normalizedMooreComplex.lowerFace.inclusion.app U
  inr := AlgebraicTopology.DoldKan.degenerateComplex.ι U
  inl_fst := inclusion_comp_projection U
  inl_snd := inclusion.comp_degenerateProjection U
  inr_fst := degenerate.ι.comp_projection U
  inr_snd := degenerate.projection.inclusion_comp U

/-- The source-signed normalized--degenerate binary bicone is a biproduct decomposition. -/
@[stacks 019A "source-signed normalized-degenerate binary biproduct"]
noncomputable def isBilimit (U : SimplicialObject A) :
    (bicone U).IsBilimit :=
  isBinaryBilimitOfTotal (bicone U) (projector_sum U)

/-- The natural transformation-level form of the source-signed normalized--degenerate bicone. -/
@[stacks 019A "source-signed normalized-degenerate natural binary bicone"]
noncomputable def natBicone :
    BinaryBicone (normalizedMooreComplex.lowerFace (A := A))
      (AlgebraicTopology.DoldKan.degenerateComplex.functor (C := A)) where
  pt := alternatingFaceMapComplex A
  fst := projection.natTrans (A := A)
  snd := degenerate.projection.natTrans (A := A)
  inl := normalizedMooreComplex.lowerFace.inclusion.natTrans (A := A)
  inr := AlgebraicTopology.DoldKan.degenerateComplex.ι.natTrans (C := A)
  inl_fst := NatTrans.ext (funext (fun U => inclusion_comp_projection U))
  inl_snd := NatTrans.ext (funext (fun U => inclusion.comp_degenerateProjection U))
  inr_fst := NatTrans.ext (funext (fun U => degenerate.ι.comp_projection U))
  inr_snd := NatTrans.ext (funext (fun U => degenerate.projection.inclusion_comp U))

/-- The natural source-signed normalized--degenerate bicone is a binary biproduct. -/
@[stacks 019A "source-signed normalized-degenerate natural binary biproduct"]
noncomputable def natIsBilimit :
    (natBicone (A := A)).IsBilimit :=
  isBinaryBilimitOfTotal (natBicone (A := A))
    (NatTrans.ext (funext (fun U => projector_sum U)))

end decomposition

namespace inclusion

/-- The source-signed degenerate summand as the cokernel of the normalized inclusion. -/
@[stacks 019A "source-signed normalized inclusion cokernel comparison"]
noncomputable def cokernelIso (U : SimplicialObject A) :
    cokernel (normalizedMooreComplex.lowerFace.inclusion.app U) ≅
      AlgebraicTopology.DoldKan.degenerateComplex U :=
  colimit.isoColimitCocone
    ⟨(decomposition.bicone U).inlCokernelCofork,
      BinaryBicone.isColimitInlCokernelCofork
        (decomposition.isBilimit U).isColimit⟩

/-- The source-signed degenerate projection is the quotient coordinate of the normalized
inclusion. -/
@[simp, reassoc, stacks 019A "source-signed normalized inclusion cokernel projection"]
theorem cokernelIso_hom_fac (U : SimplicialObject A) :
    cokernel.π (normalizedMooreComplex.lowerFace.inclusion.app U) ≫
        (cokernelIso U).hom = degenerate.projection U := by
  exact colimit.isoColimitCocone_ι_hom _ WalkingParallelPair.one

end inclusion

namespace degenerate.ι

/-- The source-signed normalized complex as the quotient by the degenerate subcomplex. -/
@[stacks 019A "source-signed quotient by the degenerate subcomplex"]
noncomputable def cokernelIso (U : SimplicialObject A) :
    cokernel (AlgebraicTopology.DoldKan.degenerateComplex.ι U) ≅
      normalizedMooreComplex.lowerFace.obj U :=
  colimit.isoColimitCocone
    ⟨(decomposition.bicone U).inrCokernelCofork,
      BinaryBicone.isColimitInrCokernelCofork
        (decomposition.isBilimit U).isColimit⟩

/-- The normalized projection is the quotient coordinate of the degenerate inclusion. -/
@[simp, reassoc, stacks 019A "source-signed degenerate inclusion cokernel projection"]
theorem cokernelIso_hom_fac (U : SimplicialObject A) :
    cokernel.π (AlgebraicTopology.DoldKan.degenerateComplex.ι U) ≫
        (cokernelIso U).hom =
      AlgebraicTopology.normalizedMooreComplex.lowerFace.projection U := by
  exact colimit.isoColimitCocone_ι_hom _ WalkingParallelPair.one

end degenerate.ι

namespace projection

/-- The source-signed degenerate complex as the kernel of the normalized projection. -/
@[stacks 019A "source-signed normalized projection kernel comparison"]
noncomputable def kernelIso (U : SimplicialObject A) :
    kernel (projection U) ≅ AlgebraicTopology.DoldKan.degenerateComplex U :=
  limit.isoLimitCone
    ⟨(decomposition.bicone U).fstKernelFork,
      BinaryBicone.isLimitFstKernelFork (decomposition.isBilimit U).isLimit⟩

/-- The degenerate inclusion is the kernel coordinate of the normalized projection. -/
@[simp, reassoc, stacks 019A "source-signed normalized projection kernel inclusion"]
theorem kernelIso_inv_fac (U : SimplicialObject A) :
    (kernelIso U).inv ≫ kernel.ι (projection U) =
      AlgebraicTopology.DoldKan.degenerateComplex.ι U := by
  exact limit.isoLimitCone_inv_π _ WalkingParallelPair.zero

end projection

namespace degenerate.projection

/-- The source-signed normalized complex as the kernel of the degenerate projection. -/
@[stacks 019A "source-signed degenerate projection kernel comparison"]
noncomputable def kernelIso (U : SimplicialObject A) :
    kernel (degenerate.projection U) ≅
      normalizedMooreComplex.lowerFace.obj U :=
  limit.isoLimitCone
    ⟨(decomposition.bicone U).sndKernelFork,
      BinaryBicone.isLimitSndKernelFork (decomposition.isBilimit U).isLimit⟩

/-- The normalized inclusion is the kernel coordinate of the degenerate projection. -/
@[simp, reassoc, stacks 019A "source-signed degenerate projection kernel inclusion"]
theorem kernelIso_inv_fac (U : SimplicialObject A) :
    (kernelIso U).inv ≫ kernel.ι (degenerate.projection U) =
      normalizedMooreComplex.lowerFace.inclusion.app U := by
  exact limit.isoLimitCone_inv_π _ WalkingParallelPair.zero

end degenerate.projection

end AlgebraicTopology.normalizedMooreComplex.lowerFace
