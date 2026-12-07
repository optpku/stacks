module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Reflection of isomorphisms by a finite étale geometric fiber

For a connected base, bijectivity on one geometric fiber forces the finite
étale morphism to have rank one on each connected component of its target.
The inverse is supplied by the native finite-flat rank-one construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {X : Scheme.{u}}
variable {K : Type u} [Field K] [IsAlgClosed K]
variable (point : Spec (.of K) ⟶ X)

/-- A clopen part of a finite étale cover of a connected base is empty if
it has no lift of the specified geometric point. -/
private theorem clopen_eq_empty_of_no_lift [ConnectedSpace X]
    {W : Scheme.{u}} (g : W ⟶ X) [IsFinite g] [Etale g]
    (U : Set W) (hU : IsClopen U)
    (h : ∀ (l : Spec (.of K) ⟶ W), l ≫ g = point → l default ∉ U) :
    U = ∅ := by
  have himage : IsClopen (g '' U) :=
    ⟨g.isClosedMap _ hU.1, g.isOpenMap _ hU.2⟩
  have hempty : g '' U = ∅ := by
    rcases isClopen_iff.mp himage with he | he
    · exact he
    · obtain ⟨w, hw, hwp⟩ := he.symm ▸ Set.mem_univ (point default)
      obtain ⟨l, hl, hlw⟩ := Scheme.exists_fac_of_etale_of_isSepClosed g point w hwp
      exact False.elim (h l hl (hlw ▸ hw))
  exact Set.image_eq_empty.mp hempty

/-- Bijectivity on one geometric fiber detects an isomorphism. The complements
of the image and of the diagonal image have clopen images in the connected
base, and neither complement has a lift of the specified geometric point. -/
theorem isIso_of_finiteFiber_bijective [ConnectedSpace X] {Y Z : FiniteEtale X}
    (f : Y ⟶ Z) (hf : Function.Bijective ((finiteFiber point).map f)) :
    IsIso f.left := by
  letI : IsFinite Y.hom := Y.prop.1
  letI : Etale Y.hom := Y.prop.2
  letI : IsFinite Z.hom := Z.prop.1
  letI : Etale Z.hom := Z.prop.2
  letI : IsSeparated Z.hom := IsSeparated.of_isAffineHom Z.hom
  letI : IsFinite (f.left ≫ Z.hom) := by
    rw [MorphismProperty.Over.w f]
    exact Y.prop.1
  letI : Etale (f.left ≫ Z.hom) := by
    rw [MorphismProperty.Over.w f]
    exact Y.prop.2
  letI : IsFinite f.left := IsFinite.of_comp f.left Z.hom
  letI : Etale f.left := Etale.of_comp f.left Z.hom
  have hrange : (Set.range f.left)ᶜ = ∅ := by
    apply clopen_eq_empty_of_no_lift point Z.hom _
      (show IsClopen (Set.range f.left) from
        ⟨f.left.isClosedMap.isClosed_range, f.left.isOpenMap.isOpen_range⟩).compl
    intro l hl hbad
    let z : (fiber point).obj Z := Over.homMk l hl
    obtain ⟨y, hy⟩ := hf.2 z
    have hy' : y.left ≫ f.left = l :=
      congrArg (fun e : (fiber point).obj Z ↦ e.left) hy
    exact hbad ⟨y.left (default : Spec (.of K)), by
      change ((y.left : Spec (.of K) ⟶ Y.left) ≫ f.left) (default : Spec (.of K)) =
        l (default : Spec (.of K))
      exact congrArg (fun e ↦ e (default : Spec (.of K))) hy'⟩
  letI : Surjective f.left := ⟨by
    intro z
    by_contra hz
    have hmem : z ∈ (Set.range f.left)ᶜ := hz
    rw [hrange] at hmem
    exact hmem⟩
  let P := pullback f.left f.left
  let g : P ⟶ X := pullback.fst f.left f.left ≫ Y.hom
  have hbase : pullback.fst f.left f.left ≫ Y.hom =
      pullback.snd f.left f.left ≫ Y.hom := by
    rw [← MorphismProperty.Over.w f, ← Category.assoc, pullback.condition,
      Category.assoc]
  have hdiag : (Set.range (pullback.diagonal f.left))ᶜ = ∅ := by
    apply clopen_eq_empty_of_no_lift point g _
      (show IsClopen (Set.range (pullback.diagonal f.left)) from
        ⟨(pullback.diagonal f.left).isClosedEmbedding.isClosed_range,
          (pullback.diagonal f.left).isOpenEmbedding.isOpen_range⟩).compl
    intro l hl hbad
    let a : (fiber point).obj Y := Over.homMk (l ≫ pullback.fst f.left f.left) hl
    let b : (fiber point).obj Y := Over.homMk (l ≫ pullback.snd f.left f.left)
      (by
        change (l ≫ pullback.snd f.left f.left) ≫ Y.hom = point
        rw [Category.assoc, ← hbase]
        exact hl)
    have hab : a = b := hf.1 (by
      apply Over.OverMorphism.ext
      change (l ≫ pullback.fst f.left f.left) ≫ f.left =
        (l ≫ pullback.snd f.left f.left) ≫ f.left
      simp only [Category.assoc, pullback.condition])
    have hab' : l ≫ pullback.fst f.left f.left = l ≫ pullback.snd f.left f.left :=
      congrArg (fun e : (fiber point).obj Y ↦ e.left) hab
    have hl' : (l ≫ pullback.fst f.left f.left) ≫ pullback.diagonal f.left = l := by
      apply pullback.hom_ext <;> simp [hab']
    exact hbad ⟨(l ≫ pullback.fst f.left f.left) default, by
      simpa only [← Scheme.Hom.comp_apply] using congrArg (fun e ↦ e default) hl'⟩
  letI : Surjective (pullback.diagonal f.left) :=
    ⟨by
      intro z
      by_contra hz
      have hmem : z ∈ (Set.range (pullback.diagonal f.left))ᶜ := hz
      rw [hdiag] at hmem
      exact hmem⟩
  letI : IsIso (pullback.diagonal f.left) :=
    Flat.isIso_of_surjective_of_mono (pullback.diagonal f.left)
  letI : Mono f.left := (pullback.isIso_diagonal_iff f.left).mp inferInstance
  exact Flat.isIso_of_surjective_of_mono f.left

/-- A bijection on the specified geometric fiber makes the rank of the
finite étale map equal to one everywhere on its target. Every connected
component of the target meets this fiber, and rank is locally constant.
This is the rank argument of Stacks, Tag 0BNB. -/
theorem finrank_eq_one_of_finiteFiber_bijective [ConnectedSpace X] {Y Z : FiniteEtale X} (f : Y ⟶ Z)
    (hf : Function.Bijective ((finiteFiber point).map f)) :
    Scheme.Hom.finrank f.left = 1 := by
  letI := isIso_of_finiteFiber_bijective point f hf
  exact Scheme.Hom.finrank_eq_one_of_isIso f.left

/-- The reverse cover map uses the actual inverse scheme morphism obtained
from finite-flat rank one; it remains over the same base. -/
def inverseOfFiniteFiberBijective [ConnectedSpace X] {Y Z : FiniteEtale X} (f : Y ⟶ Z)
    (hf : Function.Bijective ((finiteFiber point).map f)) : Z ⟶ Y := by
  letI : IsFinite Z.hom := Z.prop.1
  letI hsep : IsSeparated Z.hom := IsSeparated.of_isAffineHom Z.hom
  letI hfinite : IsFinite (f.left ≫ Z.hom) := by
    rw [MorphismProperty.Over.w f]
    exact Y.prop.1
  letI : IsFinite f.left := @IsFinite.of_comp Y.left Z.left X f.left Z.hom hfinite hsep
  letI : Etale Z.hom := Z.prop.2
  letI : Etale (f.left ≫ Z.hom) := by
    rw [MorphismProperty.Over.w f]
    exact Y.prop.2
  letI : Etale f.left := MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale)
    f.left Z.hom Z.prop.2 inferInstance
  letI : IsIso f.left := (Scheme.Hom.isIso_iff_finrank_eq f.left).mpr
    (finrank_eq_one_of_finiteFiber_bijective point f hf)
  exact MorphismProperty.Over.homMk (inv f.left) (by
    rw [← MorphismProperty.Over.w f, IsIso.inv_hom_id_assoc])

/-- The reverse map is a left inverse of the specified cover morphism. -/
theorem inverseOfFiniteFiberBijective_comp [ConnectedSpace X]
    {Y Z : FiniteEtale X} (f : Y ⟶ Z)
    (hf : Function.Bijective ((finiteFiber point).map f)) :
    inverseOfFiniteFiberBijective point f hf ≫ f = 𝟙 Z := by
  letI := isIso_of_finiteFiber_bijective point f hf
  ext1
  exact IsIso.inv_hom_id f.left

/-- The reverse map is a right inverse of the specified cover morphism. -/
theorem comp_inverseOfFiniteFiberBijective [ConnectedSpace X]
    {Y Z : FiniteEtale X} (f : Y ⟶ Z)
    (hf : Function.Bijective ((finiteFiber point).map f)) :
    f ≫ inverseOfFiniteFiberBijective point f hf = 𝟙 Y := by
  letI := isIso_of_finiteFiber_bijective point f hf
  ext1
  exact IsIso.hom_inv_id f.left

/-- Reflection of an isomorphism uses the specified inverse cover map. -/
instance finiteFiber_reflectsIsomorphisms [ConnectedSpace X] :
    (finiteFiber point).ReflectsIsomorphisms where
  reflects f h := by
    let hf := ConcreteCategory.bijective_of_isIso ((finiteFiber point).map f)
    exact ⟨⟨inverseOfFiniteFiberBijective point f hf,
      comp_inverseOfFiniteFiberBijective point f hf,
      inverseOfFiniteFiberBijective_comp point f hf⟩⟩

end AlgebraicGeometry.Scheme.FiniteEtale
