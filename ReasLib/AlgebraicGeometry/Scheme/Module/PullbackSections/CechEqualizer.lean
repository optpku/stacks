module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardFpqc.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.Module.PullbackSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.SmallAffine.Descent
public import ReasLib.Algebra.Amitsur.Acyclic

/-!
# Actual pullback sections on a standard affine fpqc cover

The coefficient ring is the product of the global function rings of the given
charts, with the actual restriction homomorphism from the base. The affine
tensor comparisons identify its augmented degree-zero sequence with sections
of the pullback module and the two actual overlap restrictions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct ChangeOfRings

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace AlgebraicGeometry.Scheme.Modules.PullbackSections.CechEqualizer

variable {T : Scheme.{u}} (cover : StandardFpqcCover T)

local instance chartAffine (i : Fin cover.n) : IsAffine (cover.U i) := cover.isAffine i
local instance chartAlgebra (i : Fin cover.n) : Algebra Γ(T, ⊤) Γ(cover.U i, ⊤) :=
  (cover.map i).appTop.hom.toAlgebra
local instance productAlgebra : Algebra Γ(T, ⊤) (∀ i, Γ(cover.U i, ⊤)) :=
  cover.toAffineFamily.sectionsPiMap.toAlgebra
local instance overlapAlgebra (i j : Fin cover.n) :
    Algebra Γ(T, ⊤) Γ(Limits.pullback (cover.map i) (cover.map j), ⊤) :=
  (Limits.pullback.fst (cover.map i) (cover.map j) ≫ cover.map i).appTop.hom.toAlgebra

/-- The actual chart as an object over the base. -/
def chart (i : Fin cover.n) : Over T := Over.mk (cover.map i)

/-- The actual fiber-product overlap, with its common map to the base. -/
def overlap (i j : Fin cover.n) : Over T :=
  Over.mk (Limits.pullback.fst (cover.map i) (cover.map j) ≫ cover.map i)

local instance overlapAffine (i j : Fin cover.n) : IsAffine (overlap cover i j).left := by
  letI : IsAffine T := cover.isAffineTarget
  change IsAffine (Limits.pullback (cover.map i) (cover.map j))
  infer_instance

local instance chartOverAffine (i : Fin cover.n) : IsAffine (chart cover i).left :=
  cover.isAffine i

/-- First projection of the overlap, over the base. -/
def first (i j : Fin cover.n) : overlap cover i j ⟶ chart cover i :=
  Over.homMk (Limits.pullback.fst (cover.map i) (cover.map j))

/-- Second projection of the overlap, over the base. -/
def second (i j : Fin cover.n) : overlap cover i j ⟶ chart cover j :=
  Over.homMk (Limits.pullback.snd (cover.map i) (cover.map j)) Limits.pullback.condition.symm

variable (F : T.Modules)

/-- Families of actual sections on the charts. -/
abbrev Sections := ∀ i : Fin cover.n, sectionModule ((pullback (cover.map i)).obj F)

/-- Families of actual sections on the pairwise overlaps. -/
abbrev OverlapSections := ∀ i j : Fin cover.n,
  sectionModule ((pullback (overlap cover i j).hom).obj F)

/-- Restriction of a base section to all the charts, via the pullback units. -/
def restrict : sectionModule F →+ Sections cover F where
  toFun m i := (globalSectionsPullback (cover.map i) F).hom m
  map_zero' := by ext i; exact map_zero _
  map_add' m n := by ext i; exact map_add _ m n

/-- First overlap restriction minus second overlap restriction. -/
def difference : Sections cover F →+ OverlapSections cover F where
  toFun s i j := (map F (first cover i j)).hom (s i) -
    (map F (second cover i j)).hom (s j)
  map_zero' := by
    ext i j
    exact sub_eq_zero.mpr ((map_zero _).trans (map_zero _).symm)
  map_add' s t := by
    ext i j
    dsimp only [Pi.add_apply]
    rw [map_add, map_add]
    abel

/-- Compatibility uses the two actual restriction maps on the actual fiber product. -/
def Compatible (s : Sections cover F) : Prop :=
  ∀ i j, (map F (first cover i j)).hom (s i) =
    (map F (second cover i j)).hom (s j)

/-- Vanishing of the concrete difference is precisely geometric compatibility. -/
theorem compatible_iff (s : Sections cover F) :
    Compatible cover F s ↔ difference cover F s = 0 := by
  constructor
  · intro hs
    ext i j
    exact sub_eq_zero.mpr (hs i j)
  · intro hs i j
    exact sub_eq_zero.mp (congrFun (congrFun hs i) j)

/-- The product ring homomorphism evaluates to the actual restriction on each chart. -/
@[simp] theorem productRestriction_apply (r : Γ(T, ⊤)) (i : Fin cover.n) :
    cover.toAffineFamily.sectionsPiMap r i = (cover.map i).appTop r := rfl

/-- The ring map used here is the actual map to global functions on the finite
scheme coproduct, transported by the canonical product-of-sections isomorphism. -/
theorem productRestriction_eq_coproduct :
    cover.toAffineFamily.sectionsPiMap =
      cover.toAffineFamily.coproductSectionsIso.hom.hom.comp (Sigma.desc cover.map).appTop.hom :=
  cover.toAffineFamily.sectionsPiMap_eq

/-- A section pulled back from the base satisfies the actual overlap condition. -/
theorem restrict_compatible (m : sectionModule F) :
    Compatible cover F (restrict cover F m) := by
  intro i j
  exact (map_pullback F (first cover i j) m).trans
    (map_pullback F (second cover i j) m).symm

/-- The actual product restriction, including the empty-cover case, is faithfully flat. -/
theorem productRestriction_faithfullyFlat :
    Module.FaithfullyFlat Γ(T, ⊤) (∀ i, Γ(cover.U i, ⊤)) := by
  letI : IsAffine T := cover.isAffineTarget
  exact cover.toAffineFamily.sectionsPiMap_faithfullyFlat cover.flat cover.cover

/-- The existing acyclicity theorem applies to the actual covering restriction ring. -/
theorem actualAmitsur_acyclic :
    (Algebra.Amitsur.extended Γ(T, ⊤) (∀ i, Γ(cover.U i, ⊤)) (sectionModule F)).Acyclic := by
  letI := productRestriction_faithfullyFlat cover
  exact Algebra.Amitsur.extended.acyclicOfFaithfullyFlat _ _ _

variable [F.IsQuasicoherent]

/-- Degree-zero tensor coefficients identified with actual chart sections. -/
def degreeZeroEquiv :
    ((∀ i, Γ(cover.U i, ⊤)) ⊗[Γ(T, ⊤)] sectionModule F) ≃+ Sections cover F := by
  letI : IsAffine T := cover.isAffineTarget
  exact (cover.toAffineFamily.cechZeroEquiv (sectionModule F)).toAddEquiv.trans
    (AddEquiv.piCongrRight fun i ↦ (affineTensorIso (cover.map i) F).toLinearEquiv.toAddEquiv)

/-- Degree-one tensor coefficients identified with actual overlap sections. -/
def degreeOneEquiv :
    (((∀ i, Γ(cover.U i, ⊤)) ⊗[Γ(T, ⊤)] (∀ i, Γ(cover.U i, ⊤))) ⊗[Γ(T, ⊤)]
      sectionModule F) ≃+ OverlapSections cover F := by
  letI : IsAffine T := cover.isAffineTarget
  exact (cover.toAffineFamily.cechOneEquiv (sectionModule F)).toAddEquiv.trans
    (AddEquiv.piCongrRight fun i ↦ AddEquiv.piCongrRight fun j ↦
      (affineTensorIso (overlap cover i j).hom F).toLinearEquiv.toAddEquiv)

@[simp] theorem degreeZeroEquiv_tmul (a : ∀ i, Γ(cover.U i, ⊤))
    (m : sectionModule F) (i : Fin cover.n) :
    degreeZeroEquiv cover F (a ⊗ₜ[Γ(T, ⊤)] m) i =
      tensorToSections (cover.map i) F (a i ⊗ₜ[Γ(T, ⊤)] m) := rfl

/-- The augmentation is exactly the actual pullback of a base section. -/
theorem degreeZeroEquiv_augmentation (m : sectionModule F) :
    degreeZeroEquiv cover F (cover.toAffineFamily.moduleAugmentation (sectionModule F) m) =
      restrict cover F m := by
  ext i
  change tensorToSections (cover.map i) F ((1 : Γ(cover.U i, ⊤)) ⊗ₜ[Γ(T, ⊤)] m) = _
  rw [tensorToSections_tmul, one_smul]
  rfl

/-- The affine comparison transports coefficient restriction to actual restriction. -/
theorem map_tensor [IsAffine T] {A B : Over T} [IsAffine A.left] [IsAffine B.left] (φ : A ⟶ B)
    (a : Γ(B.left, ⊤)) (m : sectionModule F) :
    (map F φ).hom (tensorToSections B.hom F (a ⊗ₜ[Γ(T, ⊤), B.hom.appTop.hom] m)) =
      tensorToSections A.hom F
        (φ.left.appTop.hom a ⊗ₜ[Γ(T, ⊤), A.hom.appTop.hom] m) := by
  rw [← tensorToSections_naturality F φ, affineTensorMap_tmul]

/-- The tensor differential is the difference of the actual overlap restrictions. -/
theorem degreeOneEquiv_differential
    (x : (∀ i, Γ(cover.U i, ⊤)) ⊗[Γ(T, ⊤)] sectionModule F) :
    degreeOneEquiv cover F (cover.toAffineFamily.moduleDifference (sectionModule F) x) =
      difference cover F (degreeZeroEquiv cover F x) := by
  letI : IsAffine T := cover.isAffineTarget
  letI : Algebra Γ(T, ⊤) (∀ i, Γ(cover.toAffineFamily.U i, ⊤)) :=
    cover.toAffineFamily.sectionsPiMap.toAlgebra
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [(cover.toAffineFamily.moduleDifference (sectionModule F)).map_zero,
      (degreeZeroEquiv cover F).map_zero, (difference cover F).map_zero]
    exact (degreeOneEquiv cover F).map_zero
  | tmul a m =>
    ext i j
    rw [AffineFamilyOver.moduleDifference_tmul, TensorProduct.sub_tmul,
      (degreeOneEquiv cover F).map_sub]
    change tensorToSections (overlap cover i j).hom F
        (cover.toAffineFamily.cechOneEquiv (sectionModule F)
          ((a ⊗ₜ[Γ(T, ⊤)] 1) ⊗ₜ[Γ(T, ⊤)] m) i j) -
      tensorToSections (overlap cover i j).hom F
        (cover.toAffineFamily.cechOneEquiv (sectionModule F)
          ((1 ⊗ₜ[Γ(T, ⊤)] a) ⊗ₜ[Γ(T, ⊤)] m) i j) = _
    rw [AffineFamilyOver.cechOneEquiv_tmul, AffineFamilyOver.cechOneEquiv_tmul]
    simp only [Pi.one_apply, map_one, mul_one, one_mul]
    change _ = (map F (first cover i j)).hom
        (tensorToSections (cover.map i) F (a i ⊗ₜ[Γ(T, ⊤)] m)) -
      (map F (second cover i j)).hom
        (tensorToSections (cover.map j) F (a j ⊗ₜ[Γ(T, ⊤)] m))
    exact congrArg₂ (· - ·)
      (map_tensor F (first cover i j) (a i) m).symm
      (map_tensor F (second cover i j) (a j) m).symm
  | add x y hx hy =>
    rw [(cover.toAffineFamily.moduleDifference (sectionModule F)).map_add,
      (degreeOneEquiv cover F).map_add, (degreeZeroEquiv cover F).map_add,
      (difference cover F).map_add, hx, hy]

/-- A base section is determined by its restrictions to a standard fpqc cover. -/
theorem restrict_injective : Function.Injective (restrict cover F) := by
  letI : IsAffine T := cover.isAffineTarget
  intro m n h
  apply cover.toAffineFamily.moduleAugmentation_injective (sectionModule F) cover.flat cover.cover
  apply (degreeZeroEquiv cover F).injective
  simpa only [degreeZeroEquiv_augmentation] using h

/-- Compatible actual chart sections come from one and only one base section. -/
theorem existsUnique_of_compatible (s : Sections cover F) (hs : Compatible cover F s) :
    ∃! m : sectionModule F, restrict cover F m = s := by
  letI : IsAffine T := cover.isAffineTarget
  have hz : cover.toAffineFamily.moduleDifference (sectionModule F)
      ((degreeZeroEquiv cover F).symm s) = 0 := by
    apply (degreeOneEquiv cover F).injective
    rw [degreeOneEquiv_differential, AddEquiv.apply_symm_apply,
      (degreeOneEquiv cover F).map_zero]
    exact (compatible_iff cover F s).mp hs
  obtain ⟨m, hm⟩ := (cover.toAffineFamily.moduleAugmentation_exact
    (sectionModule F) cover.flat cover.cover _).mp hz
  refine ⟨m, ?_, ?_⟩
  · change restrict cover F m = s
    rw [← degreeZeroEquiv_augmentation, hm, AddEquiv.apply_symm_apply]
  · intro n hn
    apply restrict_injective cover F
    exact hn.trans (by rw [← degreeZeroEquiv_augmentation, hm, AddEquiv.apply_symm_apply])


/-- The concrete equalizer condition, in both directions. -/
theorem compatible_iff_existsUnique (s : Sections cover F) :
    Compatible cover F s ↔ ∃! m : sectionModule F, restrict cover F m = s := by
  constructor
  · exact existsUnique_of_compatible cover F s
  · rintro ⟨m, rfl, _⟩
    exact restrict_compatible cover F m

/-- Restriction along an actual refinement arrow, viewed over the fixed base. -/
def refinementArrow {other : StandardFpqcCover T}
    (r : AffineFamilyOver.Refinement other.toAffineFamily cover.toAffineFamily)
    (k : Fin other.n) : chart other k ⟶ chart cover (r.toIndex k) :=
  Over.homMk (r.lift k) (r.fac k)

/-- Restrict an actual section family along the component maps of a refinement. -/
def refinementMap {other : StandardFpqcCover T}
    (r : AffineFamilyOver.Refinement other.toAffineFamily cover.toAffineFamily) :
    Sections cover F →+ Sections other F where
  toFun s k := (map F (refinementArrow cover r k)).hom (s (r.toIndex k))
  map_zero' := by ext k; exact map_zero _
  map_add' s t := by ext k; exact map_add _ _ _

omit [F.IsQuasicoherent] in
/-- Pulling back a base section commutes with every component of an affine refinement. -/
@[simp] theorem refinementMap_restrict {other : StandardFpqcCover T}
    (r : AffineFamilyOver.Refinement other.toAffineFamily cover.toAffineFamily)
    (m : sectionModule F) :
    refinementMap cover F r (restrict cover F m) = restrict other F m := by
  ext k
  exact map_pullback F (refinementArrow cover r k) m

omit [F.IsQuasicoherent] in
/-- The same descended section works after restriction to a refining cover. -/
theorem refinement_descends {other : StandardFpqcCover T}
    (r : AffineFamilyOver.Refinement other.toAffineFamily cover.toAffineFamily)
    (s : Sections cover F) (m : sectionModule F) (hm : restrict cover F m = s) :
    restrict other F m = refinementMap cover F r s := by
  rw [← hm, refinementMap_restrict]

/-- Refinement preserves compatible actual section families. -/
theorem refinement_compatible {other : StandardFpqcCover T}
    (r : AffineFamilyOver.Refinement other.toAffineFamily cover.toAffineFamily)
    (s : Sections cover F) (hs : Compatible cover F s) :
    Compatible other F (refinementMap cover F r s) := by
  obtain ⟨m, rfl, _⟩ := existsUnique_of_compatible cover F s hs
  rw [refinementMap_restrict]
  exact restrict_compatible other F m

/-- Two compatible families descend to the same base section exactly when their
restrictions to a specified common refinement agree. -/
theorem commonRefinement_iff {other common : StandardFpqcCover T}
    (r : AffineFamilyOver.Refinement common.toAffineFamily cover.toAffineFamily)
    (q : AffineFamilyOver.Refinement common.toAffineFamily other.toAffineFamily)
    (s : Sections cover F) (t : Sections other F)
    (hs : Compatible cover F s) (ht : Compatible other F t) :
    refinementMap cover F r s = refinementMap other F q t ↔
      ∃ m : sectionModule F, restrict cover F m = s ∧ restrict other F m = t := by
  obtain ⟨m, hm, _⟩ := existsUnique_of_compatible cover F s hs
  obtain ⟨n, hn, _⟩ := existsUnique_of_compatible other F t ht
  constructor
  · intro h
    have he : m = n := restrict_injective common F (by
      simpa only [← hm, ← hn, refinementMap_restrict] using h)
    exact ⟨m, hm, by rw [he]; exact hn⟩
  · rintro ⟨a, ha, hb⟩
    rw [← ha, ← hb, refinementMap_restrict, refinementMap_restrict]

omit [F.IsQuasicoherent] in
/-- All further restrictions of a descended section are the canonical pullback.
This includes arrows to a chart and arrows to an overlap. -/
theorem restriction_of_descended (s : Sections cover F) (m : sectionModule F)
    (hm : restrict cover F m = s) (i : Fin cover.n)
    {A : Over T} (φ : A ⟶ chart cover i) :
    (map F φ).hom (s i) = (globalSectionsPullback A.hom F).hom m := by
  rw [← hm]
  exact map_pullback F φ m


/-- The canonical restriction morphism into the kernel of the actual Čech difference. -/
def kernelRestriction : AddCommGrpCat.of (sectionModule F) ⟶
    AddCommGrpCat.of (difference cover F).ker :=
  AddCommGrpCat.ofHom {
    toFun m := ⟨restrict cover F m,
      (compatible_iff cover F _).mp (restrict_compatible cover F m)⟩
    map_zero' := by apply Subtype.ext; exact map_zero _
    map_add' m n := by apply Subtype.ext; exact map_add _ m n }

/-- The specified restriction morphism is invertible, by existence and uniqueness of descent. -/
theorem kernelRestriction_isIso : IsIso (kernelRestriction cover F) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro m n h
    exact restrict_injective cover F (congrArg Subtype.val h)
  · rintro ⟨s, hs⟩
    obtain ⟨m, hm, _⟩ := existsUnique_of_compatible cover F s
      ((compatible_iff cover F s).mpr hs)
    exact ⟨m, Subtype.ext hm⟩

/-- Glue an actual compatible family using the inverse of the specified restriction morphism.
Its invertibility is proved in `kernelRestriction_isIso`; no unproved existence or arbitrary
isomorphism is used to supply data. -/
def glue (s : Sections cover F) (hs : Compatible cover F s) : sectionModule F :=
  letI := kernelRestriction_isIso cover F
  inv (kernelRestriction cover F) ⟨s, (compatible_iff cover F s).mp hs⟩

/-- The glued section has exactly the prescribed chart restrictions. -/
@[simp] theorem restrict_glue (s : Sections cover F) (hs : Compatible cover F s) :
    restrict cover F (glue cover F s hs) = s := by
  letI := kernelRestriction_isIso cover F
  exact congrArg Subtype.val (ConcreteCategory.congr_hom
    (IsIso.inv_hom_id (kernelRestriction cover F)) ⟨s, (compatible_iff cover F s).mp hs⟩)

/-- Gluing the restrictions of a base section recovers that section. -/
@[simp] theorem glue_restrict (m : sectionModule F) :
    glue cover F (restrict cover F m) (restrict_compatible cover F m) = m := by
  apply restrict_injective cover F
  exact restrict_glue cover F _ _

/-- The gluing rule commutes with refinement of the covering charts. -/
theorem glue_refinement {other : StandardFpqcCover T}
    (r : AffineFamilyOver.Refinement other.toAffineFamily cover.toAffineFamily)
    (s : Sections cover F) (hs : Compatible cover F s) :
    glue other F (refinementMap cover F r s) (refinement_compatible cover F r s hs) =
      glue cover F s hs := by
  apply restrict_injective other F
  rw [restrict_glue, ← refinementMap_restrict cover F r, restrict_glue]

/-- Gluing is independent of a common refinement of two covers. -/
theorem glue_commonRefinement {other common : StandardFpqcCover T}
    (r : AffineFamilyOver.Refinement common.toAffineFamily cover.toAffineFamily)
    (q : AffineFamilyOver.Refinement common.toAffineFamily other.toAffineFamily)
    (s : Sections cover F) (t : Sections other F)
    (hs : Compatible cover F s) (ht : Compatible other F t)
    (h : refinementMap cover F r s = refinementMap other F q t) :
    glue cover F s hs = glue other F t ht := by
  apply restrict_injective common F
  rw [← refinementMap_restrict cover F r, ← refinementMap_restrict other F q,
    restrict_glue, restrict_glue]
  exact h

/-- Restricting the glued section to any object over a chart is the restriction
of the prescribed section on that chart. -/
theorem glue_restriction (s : Sections cover F) (hs : Compatible cover F s)
    (i : Fin cover.n) {A : Over T} (φ : A ⟶ chart cover i) :
    (globalSectionsPullback A.hom F).hom (glue cover F s hs) =
      (map F φ).hom (s i) :=
  (restriction_of_descended cover F s _ (restrict_glue cover F s hs) i φ).symm

end AlgebraicGeometry.Scheme.Modules.PullbackSections.CechEqualizer
