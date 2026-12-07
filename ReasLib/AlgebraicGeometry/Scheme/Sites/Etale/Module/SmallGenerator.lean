module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.UniverseLift

/-!
# Small generators on the small étale site

The coefficients are any ring sheaf on the small étale site, including its
structure sheaf. The index is the u-small model of the affine étale subsite.
We form the free representables and their sum in section universe u, then
lift sections and sheafify. In particular no sum indexed by all étale schemes
is claimed to have small sections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Etale.SmallGenerator

variable (S : Scheme.{u}) (R : Sheaf S.smallEtaleTopology RingCat.{u})

/-- A genuinely u-small index, from the proved essential smallness of the
canonical affine étale site. -/
abbrev Index : Type u := SmallModel.{u} S.AffineEtale

/-- Realize the small model in the canonical small étale site. -/
def realization : Index S ⥤ S.Etale :=
  (equivSmallModel.{u} S.AffineEtale).inverse ⋙ AffineEtale.Spec S

/-- Free module on the actual representable of the realized affine object. -/
def freeRepresentable (i : Index S) : PresheafOfModules.{u} R.obj :=
  (PresheafOfModules.free R.obj).obj (yoneda.obj ((realization S).obj i))

/-- The sum uses only the small model index. -/
def freeSum : PresheafOfModules.{u} R.obj := ∐ freeRepresentable S R

/-- The specified functor used for both the family and its coproduct. -/
def liftSheafify : PresheafOfModules.{u} R.obj ⥤ SheafOfModules.{u+1} R :=
  PresheafOfModules.UniverseLift.functor.{u, u, u+1} R.obj ⋙
    PresheafOfModules.sheafification.{u+1} (𝟙 R.obj)

/-- The coefficient module sheaves represented by the small affine model. -/
def family (i : Index S) : SheafOfModules.{u+1} R :=
  (liftSheafify S R).obj (freeRepresentable S R i)

/-- An actual object with small sections in the larger module universe. -/
def generator : SheafOfModules.{u+1} R :=
  (liftSheafify S R).obj (freeSum S R)

/-- The actual coproduct inclusions. -/
def inclusion (i : Index S) : family S R i ⟶ generator S R :=
  (liftSheafify S R).map (Sigma.ι (freeRepresentable S R) i)

/-- The displayed family and object form a coproduct cocone. -/
def cofan : Cofan (family S R) := Cofan.mk (generator S R) (inclusion S R)

/-- Carrier lifting preserves u-small sums before sheafification. -/
theorem liftSheafify_preservesSmallColimits :
    PreservesColimitsOfSize.{u, u} (liftSheafify S R) := by
  letI := PresheafOfModules.UniverseLift.sectionLiftPreservesSmallColimits.{u, u, u+1}
    R.obj
  exact comp_preservesColimits _ _

/-- The coproduct property is proved from actual colimit preservation. -/
def cofan_isColimit : IsColimit (cofan S R) := by
  letI := liftSheafify_preservesSmallColimits S R
  exact (Cofan.isColimitMapCoconeEquiv (liftSheafify S R)
    (freeRepresentable S R) _).toFun
    (isColimitOfPreserves (liftSheafify S R)
      (coproductIsCoproduct (freeRepresentable S R)))

/-- Each generating sheaf has u-small sections, by the proved comparison
between sheafification and literal carrier lifting. -/
theorem family_small (i : Index S) (X : S.Etaleᵒᵖ) :
    Small.{u} ((family S R i).val.obj X) :=
  SheafOfModules.UniverseLift.FixedCoefficients.small_sheafification_lift.{u, u, u+1}
    R (freeRepresentable S R i) X

/-- Smallness of the sum is proved on the small-index presheaf sum, rather
than assumed for the large-site generator. -/
theorem generator_small (X : S.Etaleᵒᵖ) :
    Small.{u} ((generator S R).val.obj X) :=
  SheafOfModules.UniverseLift.FixedCoefficients.small_sheafification_lift.{u, u, u+1}
    R (freeSum S R) X

set_option backward.isDefEq.respectTransparency false in
/-- Extend a section of an arbitrary large presheaf linearly on the lifted
free representable. At `Y`, the basis vector `f : Y ⟶ X` maps to `M.map f.op x`.
The target is not required to have small sections. -/
def liftedFreeDesc (X : S.Etale) (M : PresheafOfModules.{u + 1} R.obj)
    (x : M.obj (op X)) :
    (PresheafOfModules.UniverseLift.functor.{u, u, u + 1} R.obj).obj
      ((PresheafOfModules.free R.obj).obj (yoneda.obj X)) ⟶ M where
  app Y := ModuleCat.ofHom
    (((Finsupp.lift (M.obj Y) (R.obj.obj Y) (Y.unop ⟶ X))
      (fun f ↦ M.map f.op x)).comp ULift.moduleEquiv.toLinearMap)
  naturality {Y Z} g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    obtain ⟨a⟩ := a
    change (Finsupp.lift (M.obj Z) (R.obj.obj Z) (Z.unop ⟶ X) _)
        (((PresheafOfModules.free R.obj).obj (yoneda.obj X)).map g a) =
      M.map g ((Finsupp.lift (M.obj Y) (R.obj.obj Y) (Y.unop ⟶ X) _) a)
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simpa only [map_add] using congrArg₂ (· + ·) ha hb
    | single f r =>
      have hm : (((PresheafOfModules.free R.obj).obj (yoneda.obj X)).map g
          (Finsupp.single f r)) = Finsupp.single (g.unop ≫ f) (R.obj.map g r) := by
        dsimp [PresheafOfModules.free, PresheafOfModules.freeObj, ModuleCat.freeDesc]
        erw [Finsupp.lift_apply, Finsupp.sum_single_index]
        · change (R.obj.map g r) • Finsupp.single (g.unop ≫ f) (1 : R.obj.obj Z) = _
          simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
        · simp
      rw [hm]
      simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul,
        PresheafOfModules.map_smul]
      rw [← M.map_comp_apply]
      rfl
set_option backward.isDefEq.respectTransparency false in
/-- The extension sends each actual free generator to the restricted section. -/
@[simp] theorem liftedFreeDesc_mk (X : S.Etale) (M : PresheafOfModules.{u + 1} R.obj)
    (x : M.obj (op X)) (Y : S.Etaleᵒᵖ) (f : Y.unop ⟶ X) :
    (liftedFreeDesc S R X M x).app Y (ULift.up (ModuleCat.freeMk f)) = M.map f.op x := by
  change (Finsupp.lift (M.obj Y) (R.obj.obj Y) (Y.unop ⟶ X)
    (fun g ↦ M.map g.op x)) (Finsupp.single f 1) = _
  simp [Finsupp.lift_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on the lifted identity basis vector, with inverse given by
explicit finite linear combinations, for arbitrary large targets. -/
def liftedFreeYonedaEquiv (X : S.Etale) (M : PresheafOfModules.{u + 1} R.obj) :
    ((PresheafOfModules.UniverseLift.functor.{u, u, u + 1} R.obj).obj
      ((PresheafOfModules.free R.obj).obj (yoneda.obj X)) ⟶ M) ≃ M.obj (op X) where
  toFun f := f.app (op X) (ULift.up (ModuleCat.freeMk (𝟙 X)))
  invFun := liftedFreeDesc S R X M
  right_inv x := by simp [PresheafOfModules.map_id]
  left_inv f := by
    apply PresheafOfModules.hom_ext
    intro Y
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a⟩
    let up : ((Y.unop ⟶ X) →₀ R.obj.obj Y) →ₗ[R.obj.obj Y]
        ULift.{u + 1} ((Y.unop ⟶ X) →₀ R.obj.obj Y) :=
      ULift.moduleEquiv.symm.toLinearMap
    have he :
        ((liftedFreeDesc S R X M (f.app (op X) (ULift.up (ModuleCat.freeMk (𝟙 X))))).app Y).hom.comp up =
          (f.app Y).hom.comp up := by
      apply Finsupp.lhom_ext'
      intro g
      apply LinearMap.ext_ring
      change (liftedFreeDesc S R X M _).app Y (ULift.up (ModuleCat.freeMk g)) =
        f.app Y (ULift.up (ModuleCat.freeMk g))
      rw [liftedFreeDesc_mk]
      have hg := PresheafOfModules.naturality_apply f g.op
        (ULift.up (ModuleCat.freeMk (𝟙 X)))
      have hm :
          ((PresheafOfModules.UniverseLift.functor.{u, u, u + 1} R.obj).obj
            ((PresheafOfModules.free R.obj).obj (yoneda.obj X))).map g.op
            (ULift.up (ModuleCat.freeMk (𝟙 X))) = ULift.up (ModuleCat.freeMk g) := by
        change ULift.up
          ((((PresheafOfModules.free R.obj).obj (yoneda.obj X)).map g.op)
            (ModuleCat.freeMk (𝟙 X))) = _
        congr 1
        change (ModuleCat.freeDesc _) (ModuleCat.freeMk (𝟙 X)) = _
        rw [ModuleCat.freeDesc_apply]
        change ModuleCat.freeMk (g ≫ 𝟙 X) = _
        rw [Category.comp_id]
      rw [hm] at hg
      exact hg.symm
    exact LinearMap.congr_fun he a

/-- The sheafified lifted free affine module represents evaluation, including
on sheaves whose sections are too large to descend through carrier lifting. -/
def familyEquiv (i : Index S) (M : SheafOfModules.{u + 1} R) :
    (family S R i ⟶ M) ≃ M.val.obj (op ((realization S).obj i)) :=
  (PresheafOfModules.sheafificationHomEquiv.{u + 1} (𝟙 R.obj)
    (P := (PresheafOfModules.UniverseLift.functor.{u, u, u + 1} R.obj).obj
      (freeRepresentable S R i)) (F := M)).trans
    (liftedFreeYonedaEquiv S R ((realization S).obj i) _)

/-- Evaluation is natural in the large target sheaf. -/
lemma familyEquiv_comp (i : Index S) {M N : SheafOfModules.{u + 1} R}
    (f : family S R i ⟶ M) (g : M ⟶ N) :
    familyEquiv S R i N (f ≫ g) =
      g.val.app _ (familyEquiv S R i M f) := by
  exact congrArg (liftedFreeYonedaEquiv S R ((realization S).obj i) _)
    ((PresheafOfModules.sheafificationAdjunction.{u + 1} (𝟙 R.obj)).homEquiv_naturality_right f g)


/-- The small affine family separates arbitrary large-section module sheaves.
Evaluation detects morphisms on its small-model objects; the model equivalence
and cover-dense affine restriction then detect morphisms on the whole site. -/
theorem family_isSeparating :
    ObjectProperty.IsSeparating (.ofObj (family S R)) := by
  intro M N f g h
  have hmodel (i : Index S) :
      f.val.app (op ((realization S).obj i)) = g.val.app (op ((realization S).obj i)) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨k, rfl⟩ := (familyEquiv S R i M).surjective x
    exact (familyEquiv_comp S R i k f).symm.trans
      ((congrArg (familyEquiv S R i N) (h _ ⟨i⟩ k)).trans
        (familyEquiv_comp S R i k g))
  apply (SheafOfModules.toSheaf R).map_injective
  apply ((AffineEtale.Spec S).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
    (AffineEtale.topology S) S.smallEtaleTopology).map_injective
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext A
  let e := equivSmallModel.{u} S.AffineEtale
  let eA := (AffineEtale.Spec S).mapIso (e.unitIso.app A.unop)
  change ((SheafOfModules.toSheaf R).map f).hom.app
      (op ((AffineEtale.Spec S).obj A.unop)) =
    ((SheafOfModules.toSheaf R).map g).hom.app _
  apply (cancel_epi (M.val.presheaf.map eA.hom.op)).mp
  change M.val.presheaf.map eA.hom.op ≫
      ((SheafOfModules.toSheaf R).map f).hom.app _ =
    M.val.presheaf.map eA.hom.op ≫ ((SheafOfModules.toSheaf R).map g).hom.app _
  rw [NatTrans.naturality, NatTrans.naturality]
  have hi := hmodel (e.functor.obj A.unop)
  exact congrArg (fun k ↦ k ≫ N.val.presheaf.map eA.hom.op)
    (show ((SheafOfModules.toSheaf R).map f).hom.app
      (op ((realization S).obj (e.functor.obj A.unop))) =
      ((SheafOfModules.toSheaf R).map g).hom.app _ from by
      ext x
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hi) x)

/-- The actual small-section coproduct is a separator in the larger universe. -/
theorem generator_isSeparator : IsSeparator (generator S R) :=
  isSeparator_of_isColimit_cofan (family_isSeparating S R) (cofan_isColimit S R)

end AlgebraicGeometry.Scheme.Etale.SmallGenerator
