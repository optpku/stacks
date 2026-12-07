module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Cech.Amitsur
public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily.Site
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small

/-!
# Faithfully flat restriction maps for standard affine covers

This module records faithful flatness of the restriction homomorphism from an affine
covered object to the coproduct of a finite standard affine covering family. It also constructs the all-degree
comparison between actual affine intersections and tensor powers, identifying the recursive
models with categorical products and the public Amitsur conerve.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open SheafOfModules.RingedSite.Cech

noncomputable section

universe u v w

namespace AlgebraicGeometry.AffineFamilyOver

open Opposite

variable {T : Scheme.{u}} (family : AffineFamilyOver T)

/-- Restriction to the members of a finite affine family, including the empty family. -/
def sectionsPiMap : Γ(T, ⊤) →+* ∀ i, Γ(family.U i, ⊤) :=
  RingHom.pi (fun i ↦ (family.map i).appTop.hom)

@[simp] theorem sectionsPiMap_apply (r : Γ(T, ⊤)) (i : Fin family.n) :
    sectionsPiMap family r i = (family.map i).appTop r := rfl

/-- The fan on the actual finite product of chart rings. -/
def sectionsPiFan : Fan (fun i : Fin family.n ↦ Γ(family.U i, ⊤)) :=
  Fan.mk (CommRingCat.of (∀ i, Γ(family.U i, ⊤)))
    (fun i ↦ CommRingCat.ofHom (Pi.evalRingHom _ i))

/-- Componentwise ring homomorphisms give the universal map to the product of chart rings. -/
def sectionsPiFanIsLimit : IsLimit (sectionsPiFan family) :=
  Fan.IsLimit.mk _
    (fun s ↦ CommRingCat.ofHom (RingHom.pi (fun i ↦ (s.proj i).hom)))
    (by intro s i; rfl)
    (by
      intro s m h
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      funext i
      exact congrArg (fun k ↦ k.hom x) (h i))

/-- Global sections turn the scheme coproduct into the actual product ring.
Both directions are supplied by the two proved limit universal properties. -/
def coproductSectionsIso :
    Γ(∐ family.U, ⊤) ≅ CommRingCat.of (∀ i, Γ(family.U i, ⊤)) :=
  ((isLimitMapConeFanMkEquiv Scheme.Γ (fun i ↦ op (family.U i)) _)
    (isLimitOfPreserves Scheme.Γ (Cofan.IsColimit.op
      (coproductIsCoproduct family.U)))).conePointUniqueUpToIso
        (sectionsPiFanIsLimit family)

@[reassoc] theorem coproductSectionsIso_hom_eval (i : Fin family.n) :
    (coproductSectionsIso family).hom ≫ CommRingCat.ofHom (Pi.evalRingHom _ i) =
      (Sigma.ι family.U i).appTop := by
  change (sectionsPiFanIsLimit family).lift _ ≫ _ = _
  exact (sectionsPiFanIsLimit family).fac _ (Discrete.mk i)

/-- The coproduct/product comparison carries the coproduct restriction to the componentwise
restriction map. -/
theorem sectionsPiMap_eq :
    sectionsPiMap family = (coproductSectionsIso family).hom.hom.comp
      (Sigma.desc family.map).appTop.hom := by
  have h : CommRingCat.ofHom (sectionsPiMap family) =
      (Sigma.desc family.map).appTop ≫ (coproductSectionsIso family).hom := by
    apply (sectionsPiFanIsLimit family).hom_ext
    rintro ⟨i⟩
    change (family.map i).appTop =
      ((Sigma.desc family.map).appTop ≫ (coproductSectionsIso family).hom) ≫
        CommRingCat.ofHom (Pi.evalRingHom _ i)
    rw [Category.assoc, coproductSectionsIso_hom_eval,
      ← Scheme.Hom.comp_appTop, Sigma.ι_desc]
  exact congrArg CommRingCat.Hom.hom h

/-- A finite, jointly surjective family of flat maps from affines to an affine has faithfully
flat coproduct restriction. No geometric cover certificate is used. -/
theorem coproduct_appTop_faithfullyFlat [IsAffine T]
    (hflat : ∀ i, Flat (family.map i)) (hcover : family.Covers) :
    (Sigma.desc family.map).appTop.hom.FaithfullyFlat := by
  letI : ∀ i, IsAffine (family.U i) := family.isAffine
  letI : ∀ i, Flat (family.map i) := hflat
  haveI : Surjective (Sigma.desc family.map) := ⟨by
    intro x
    obtain ⟨i, y, hy⟩ := hcover x
    refine ⟨Sigma.ι family.U i y, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
    exact hy⟩
  exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp
    ⟨inferInstance, inferInstance⟩

/-- The canonical map to the finite product of chart rings is faithfully flat. -/
theorem sectionsPiMap_faithfullyFlat [IsAffine T]
    (hflat : ∀ i, Flat (family.map i)) (hcover : family.Covers) :
    (sectionsPiMap family).FaithfullyFlat := by
  rw [sectionsPiMap_eq]
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _
    (coproduct_appTop_faithfullyFlat family hflat hcover)
    (RingHom.FaithfullyFlat.of_bijective
      (coproductSectionsIso family).commRingCatIsoToRingEquiv.bijective)

/-- An empty jointly covering family forces the target scheme to be empty. -/
theorem isEmpty_of_cover_of_n_eq_zero (hcover : family.Covers) (hzero : family.n = 0) :
    IsEmpty T := by
  constructor
  intro x
  obtain ⟨i, _⟩ := hcover x
  exact Nat.not_lt_zero i.val (hzero ▸ i.isLt)

/-- Empty families cover precisely empty targets. -/
theorem covers_iff_isEmpty_of_n_eq_zero (hzero : family.n = 0) :
    family.Covers ↔ IsEmpty T :=
  ⟨fun h ↦ isEmpty_of_cover_of_n_eq_zero family h hzero,
    fun h x ↦ h.false x |>.elim⟩

/-- The ring of target sections is a zero ring for an empty covering family. -/
theorem sections_subsingleton_of_empty_cover
    (hcover : family.Covers) (hzero : family.n = 0) : Subsingleton Γ(T, ⊤) := by
  letI : IsEmpty T := family.isEmpty_of_cover_of_n_eq_zero hcover hzero
  infer_instance

/-- On an empty affine target the product restriction is faithfully flat, also for no charts. -/
theorem sectionsPiMap_faithfullyFlat_of_isEmpty [IsEmpty T] :
    (family.sectionsPiMap).FaithfullyFlat := by
  apply sectionsPiMap_faithfullyFlat
  · intro i
    infer_instance
  · intro x
    exact isEmptyElim x

end AlgebraicGeometry.AffineFamilyOver

namespace AlgebraicGeometry.Scheme.Hom

open scoped TensorProduct

variable {T X Y : Scheme.{u}} [IsAffine T] [IsAffine X] [IsAffine Y]
  (f : X ⟶ T) (g : Y ⟶ T)

/-- Sections on the actual affine fiber product satisfy the ring pushout universal property. -/
theorem pullbackSections_isPushout : IsPushout f.appTop g.appTop
    (pullback.fst f g).appTop (pullback.snd f g).appTop := by
  letI (j : WalkingCospan) : IsAffine ((cospan f g).obj j) := by
    rcases j with (_ | _ | _)
    · exact ‹IsAffine T›
    · exact ‹IsAffine X›
    · exact ‹IsAffine Y›
  exact (IsPullback.map Scheme.Γ.rightOp (IsPullback.of_hasPullback f g)).unop.flip

/-- The canonical tensor-product comparison for global sections on an affine fiber product.
Its inverse comes from the proved pushout universal properties, with no unproved existence
or invertibility assertion. -/
def pullbackSectionsTensorIso :
    letI := f.appTop.hom.toAlgebra
    letI := g.appTop.hom.toAlgebra
    CommRingCat.of (Γ(X, ⊤) ⊗[Γ(T, ⊤)] Γ(Y, ⊤)) ≅ Γ(pullback f g, ⊤) := by
  letI := f.appTop.hom.toAlgebra
  letI := g.appTop.hom.toAlgebra
  exact (CommRingCat.isPushout_tensorProduct Γ(T, ⊤) Γ(X, ⊤) Γ(Y, ⊤)).isoIsPushout
    _ _ (pullbackSections_isPushout f g)

/-- The first tensor inclusion is exactly restriction along the first overlap projection. -/
@[reassoc] theorem includeLeft_pullbackSectionsTensorIso :
    letI := f.appTop.hom.toAlgebra
    letI := g.appTop.hom.toAlgebra
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
      (R := Γ(T, ⊤)) (A := Γ(X, ⊤)) (B := Γ(Y, ⊤))) ≫
        (pullbackSectionsTensorIso f g).hom = (pullback.fst f g).appTop := by
  letI := f.appTop.hom.toAlgebra
  letI := g.appTop.hom.toAlgebra
  exact IsPushout.inl_isoIsPushout_hom _ _ _ _

/-- The second tensor inclusion is exactly restriction along the second overlap projection. -/
@[reassoc] theorem includeRight_pullbackSectionsTensorIso :
    letI := f.appTop.hom.toAlgebra
    letI := g.appTop.hom.toAlgebra
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight
      (R := Γ(T, ⊤)) (A := Γ(X, ⊤)) (B := Γ(Y, ⊤))).toRingHom ≫
        (pullbackSectionsTensorIso f g).hom = (pullback.snd f g).appTop := by
  letI := f.appTop.hom.toAlgebra
  letI := g.appTop.hom.toAlgebra
  exact IsPushout.inr_isoIsPushout_hom _ _ _ _

/-- The tensor comparison sends `a ⊗ b` to the product of the two actual restrictions. -/
@[simp] theorem pullbackSectionsTensorIso_hom_tmul (a : Γ(X, ⊤)) (b : Γ(Y, ⊤)) :
    letI := f.appTop.hom.toAlgebra
    letI := g.appTop.hom.toAlgebra
    (pullbackSectionsTensorIso f g).hom (a ⊗ₜ[Γ(T, ⊤)] b) =
      (pullback.fst f g).appTop a * (pullback.snd f g).appTop b := by
  letI := f.appTop.hom.toAlgebra
  letI := g.appTop.hom.toAlgebra
  have hl := congrArg (fun h ↦ h.hom a) (includeLeft_pullbackSectionsTensorIso f g)
  have hr := congrArg (fun h ↦ h.hom b) (includeRight_pullbackSectionsTensorIso f g)
  calc
    (pullbackSectionsTensorIso f g).hom (a ⊗ₜ[Γ(T, ⊤)] b) =
        (pullbackSectionsTensorIso f g).hom
          ((a ⊗ₜ[Γ(T, ⊤)] 1) * (1 ⊗ₜ[Γ(T, ⊤)] b)) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    _ = (pullbackSectionsTensorIso f g).hom (a ⊗ₜ[Γ(T, ⊤)] 1) *
        (pullbackSectionsTensorIso f g).hom (1 ⊗ₜ[Γ(T, ⊤)] b) :=
      map_mul _ _ _
    _ = _ := congrArg₂ (· * ·) hl hr

/-- The fiber-product sections comparison as an algebra equivalence over the base sections.
The target algebra structure is restriction along the common composite to the base. -/
def pullbackSectionsTensorAlgEquiv :
    letI := f.appTop.hom.toAlgebra
    letI := g.appTop.hom.toAlgebra
    letI := (pullback.fst f g ≫ f).appTop.hom.toAlgebra
    (Γ(X, ⊤) ⊗[Γ(T, ⊤)] Γ(Y, ⊤)) ≃ₐ[Γ(T, ⊤)] Γ(pullback f g, ⊤) := by
  letI := f.appTop.hom.toAlgebra
  letI := g.appTop.hom.toAlgebra
  letI := (pullback.fst f g ≫ f).appTop.hom.toAlgebra
  refine { (pullbackSectionsTensorIso f g).commRingCatIsoToRingEquiv with commutes' := ?_ }
  intro r
  change (pullbackSectionsTensorIso f g).hom.hom
    (algebraMap Γ(T, ⊤) (Γ(X, ⊤) ⊗[Γ(T, ⊤)] Γ(Y, ⊤)) r) =
      (pullback.fst f g ≫ f).appTop.hom r
  rw [Algebra.TensorProduct.algebraMap_apply]
  change (pullbackSectionsTensorIso f g).hom (f.appTop r ⊗ₜ[Γ(T, ⊤)] 1) = _
  rw [pullbackSectionsTensorIso_hom_tmul, map_one, mul_one,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

end AlgebraicGeometry.Scheme.Hom


namespace AlgebraicGeometry

variable {C : Type w} [Category.{v} C] (p : C ⥤ Scheme.{u}) (U : C)
    {n : ℕ} (family : Fin n → Over U)
    [HasCoproduct (fun i ↦ (family i).left)]
    [PreservesColimit (Discrete.functor (fun i ↦ (family i).left)) p]
/-- Sections of the site coproduct are the actual product of chart rings. The
comparison uses the proved preservation of this coproduct by `p`. -/
def siteCoproductSectionsIso (h_affine : ∀ i, IsAffine (p.obj (family i).left)) :
    Γ(p.obj (∐ fun i ↦ (family i).left), ⊤) ≅
      CommRingCat.of (∀ i, Γ(p.obj (family i).left, ⊤)) :=
  Scheme.Γ.mapIso (asIso (sigmaComparison p (fun i ↦ (family i).left))).op ≪≫
    (AffineFamilyOver.ofSiteFamily p U n family h_affine).coproductSectionsIso

set_option backward.isDefEq.respectTransparency false in
/-- Projection onto a chart is restriction along its actual coproduct inclusion. -/
@[reassoc] theorem siteCoproductSectionsIso_hom_eval
    (h_affine : ∀ i, IsAffine (p.obj (family i).left)) (i : Fin n) :
    (siteCoproductSectionsIso p U family h_affine).hom ≫
      CommRingCat.ofHom (Pi.evalRingHom _ i) =
        (p.map (Sigma.ι (fun j ↦ (family j).left) i)).appTop := by
  change ((sigmaComparison p (fun i ↦ (family i).left)).appTop ≫
    (AffineFamilyOver.coproductSectionsIso
      (AffineFamilyOver.ofSiteFamily p U n family h_affine)).hom) ≫ _ = _
  calc
    _ = (sigmaComparison p (fun i ↦ (family i).left)).appTop ≫
        ((AffineFamilyOver.ofSiteFamily p U n family h_affine).coproductSectionsIso.hom ≫
          CommRingCat.ofHom (Pi.evalRingHom _ i)) := Category.assoc _ _ _
    _ = (sigmaComparison p (fun i ↦ (family i).left)).appTop ≫
        (Sigma.ι (fun j ↦ p.obj (family j).left) i).appTop :=
      congrArg (fun k ↦ (sigmaComparison p (fun i ↦ (family i).left)).appTop ≫ k)
        ((AffineFamilyOver.ofSiteFamily p U n family h_affine).coproductSectionsIso_hom_eval i)
    _ = _ := by rw [← Scheme.Hom.comp_appTop, ι_comp_sigmaComparison]


set_option backward.isDefEq.respectTransparency false in
/-- The Over coproduct restriction agrees with the componentwise product restriction. -/
theorem siteCoproductSectionsMap_eq
    (h_affine : ∀ i, IsAffine (p.obj (family i).left)) :
    (AffineFamilyOver.ofSiteFamily p U n family h_affine).sectionsPiMap =
      (siteCoproductSectionsIso p U family h_affine).hom.hom.comp
        (coproductSectionsMap (p.op ⋙ Scheme.Γ) U family) := by
  apply RingHom.ext
  intro r
  funext i
  change (p.map (family i).hom).appTop r =
    ((p.map (Sigma.desc (fun j ↦ (family j).hom))).appTop ≫
      ((siteCoproductSectionsIso p U family h_affine).hom ≫
        CommRingCat.ofHom (Pi.evalRingHom _ i))) r
  rw [siteCoproductSectionsIso_hom_eval, ← Scheme.Hom.comp_appTop,
    ← p.map_comp, Sigma.ι_desc]

set_option backward.isDefEq.respectTransparency false in
/-- The restriction map of a finite affine, jointly covering flat family remains faithfully flat
when the site-to-schemes functor preserves its coproduct. -/
theorem coproductSectionsMap_faithfullyFlat_of_flat (h_affine : ∀ i, IsAffine (p.obj (family i).left))
    [IsAffine (p.obj U)] (hf : ∀ i, Flat (p.map (family i).hom))
    (hc : (AffineFamilyOver.ofSiteFamily p U n family h_affine).Covers) :
    (coproductSectionsMap (p.op ⋙ Scheme.Γ) U family).FaithfullyFlat := by
  letI (i : Fin n) : IsAffine (p.obj (family i).left) := h_affine i
  letI (i : Fin n) : Flat (p.map (family i).hom) := hf i
  let c := sigmaComparison p (fun i ↦ (family i).left)
  let f := Sigma.desc (fun i ↦ p.map (family i).hom)
  have h : c ≫ p.map (Sigma.desc (fun i ↦ (family i).hom)) = f := by
    apply Sigma.hom_ext
    intro i
    rw [← Category.assoc, ι_comp_sigmaComparison, ← p.map_comp, Sigma.ι_desc]
    dsimp only [f]
    rw [Sigma.ι_desc]
  have h' : p.map (Sigma.desc (fun i ↦ (family i).hom)) = inv c ≫ f := by
    rw [← h, IsIso.inv_hom_id_assoc]
  haveI : IsAffine (p.obj (∐ fun i ↦ (family i).left)) := IsAffine.of_isIso (inv c)
  haveI : Surjective f := ⟨by
    intro x
    obtain ⟨i, y, hy⟩ := hc x
    refine ⟨Sigma.ι (fun j ↦ p.obj (family j).left) i y, ?_⟩
    change (Sigma.desc (fun i ↦ p.map (family i).hom)) (Sigma.ι (fun j ↦ p.obj (family j).left) i y) = x
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
    exact hy⟩
  haveI : Flat (p.map (Sigma.desc (fun i ↦ (family i).hom))) := by
    rw [h']
    infer_instance
  haveI : Surjective (p.map (Sigma.desc (fun i ↦ (family i).hom))) := by
    rw [h']
    infer_instance
  change (p.map (Sigma.desc (fun i ↦ (family i).hom))).appTop.hom.FaithfullyFlat
  exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine _).mp
    ⟨inferInstance, inferInstance⟩

end AlgebraicGeometry

namespace AlgebraicGeometry.StandardTopology

/-- Flatness of the members of a standard affine family. The syntomic branch uses the existing
standard-syntomic ring-map theorem; the other branches use mathlib's flatness instances. -/
theorem ChartCondition.flat (τ : StandardTopology) {T : Scheme.{u}} [IsAffine T]
    (family : AffineFamilyOver T) (hc : τ.ChartCondition family) (i : Fin family.n) :
    Flat (family.map i) := by
  letI : IsAffine (family.U i) := family.isAffine i
  cases τ with
  | zariski =>
    letI := (hc i).1
    infer_instance
  | etale =>
    letI := hc i
    infer_instance
  | fppf => exact (hc i).1
  | smooth =>
    rw [HasRingHomProperty.iff_of_isAffine (P := @Flat)]
    letI := (family.map i).appTop.hom.toAlgebra
    letI : Algebra.IsStandardSmooth Γ(T, ⊤) Γ(family.U i, ⊤) := hc i
    exact (inferInstance : Module.Flat Γ(T, ⊤) Γ(family.U i, ⊤))
  | syntomic =>
    rw [HasRingHomProperty.iff_of_isAffine (P := @Flat)]
    exact (standardSyntomic_appTop_syntomic (family.map i) (hc i)).1

/-- For a standard affine cover in any big standard topology, restriction from the covered
affine scheme to the coproduct of the covering schemes is faithfully flat. -/
theorem coproductSectionsMap_faithfullyFlat
    (τ : StandardTopology) (S : Scheme.{u}) (U : Over S) (n : ℕ)
    (𝒰 : Fin n → Over U)
    (h_affine : ∀ i, IsAffine ((Over.forget S).obj (𝒰 i).left))
    (h_cover : τ.IsCover
      (AffineFamilyOver.ofSiteFamily (Over.forget S) U n 𝒰 h_affine))
    [HasCoproduct (fun i ↦ (𝒰 i).left)] :
    RingHom.FaithfullyFlat
      (coproductSectionsMap ((Over.forget S).op ⋙ Scheme.Γ) U 𝒰) := by
  letI : IsAffine ((Over.forget S).obj U) := h_cover.1
  exact AlgebraicGeometry.coproductSectionsMap_faithfullyFlat_of_flat
    (Over.forget S) U 𝒰 h_affine
    (ChartCondition.flat τ _ h_cover.2.2) h_cover.2.1

end AlgebraicGeometry.StandardTopology

namespace AlgebraicGeometry.SmallStandardTopology

variable (S : Scheme.{u}) (n : ℕ) (F : Fin n → S.Etale)
/-- The coproduct cocone of étale schemes, with the actual disjoint union as source. -/
def etaleCoproductCofan : Cofan F := by
  let X := fun i ↦ (F i).left
  letI (i : Fin n) : Etale (F i).hom := (F i).prop
  haveI : Etale (Sigma.desc (fun i ↦ (F i).hom)) :=
    IsZariskiLocalAtSource.sigmaDesc (fun i ↦ (F i).prop)
  exact Cofan.mk (Scheme.Etale.mk (Sigma.desc (fun i ↦ (F i).hom)))
    (fun i ↦ MorphismProperty.Over.homMk (Sigma.ι X i) (Sigma.ι_desc _ i))

/-- The small étale source-scheme functor preserves the finite coproduct, including the empty one. -/
theorem etaleToScheme_preservesCoproduct :
    PreservesColimit (Discrete.functor F) (SmallStandardTopology.toScheme .etale S) := by
  let p := SmallStandardTopology.toScheme .etale S
  have hc : IsColimit (p.mapCocone (etaleCoproductCofan S n F)) := by
    dsimp only [etaleCoproductCofan]
    apply (isColimitMapCoconeCofanMkEquiv p F _).symm.toFun
    exact coproductIsCoproduct (fun i ↦ (F i).left)
  have hover : IsColimit ((Scheme.Etale.forget S).mapCocone (etaleCoproductCofan S n F)) :=
    isColimitOfReflects (Over.forget S) hc
  have hsmall : IsColimit (etaleCoproductCofan S n F) :=
    isColimitOfReflects (Scheme.Etale.forget S) hover
  exact preservesColimit_of_preserves_colimit_cocone hsmall hc


set_option backward.isDefEq.respectTransparency false in
/-- For a standard affine cover on the small Zariski or small étale site, restriction from
the covered affine scheme to the coproduct of the covering schemes is faithfully flat. -/
theorem coproductSectionsMap_faithfullyFlat
    (σ : SmallStandardTopology) (S : Scheme.{u}) (U : σ.site S)
    (n : ℕ) (𝒰 : Fin n → Over U)
    (h_affine : ∀ i, IsAffine ((σ.toScheme S).obj (𝒰 i).left))
    (h_cover : σ.toStandard.IsCover
      (AffineFamilyOver.ofSiteFamily (σ.toScheme S) U n 𝒰 h_affine))
    [HasCoproduct (fun i ↦ (𝒰 i).left)] :
    RingHom.FaithfullyFlat
      (coproductSectionsMap ((σ.toScheme S).op ⋙ Scheme.Γ) U 𝒰) := by
  cases σ with
  | zariski =>
    let p := SmallStandardTopology.toScheme .zariski S
    let f := Sigma.desc (fun i ↦ (𝒰 i).hom)
    haveI : IsOpenImmersion U.hom := U.prop
    haveI : IsOpenImmersion (p.map f ≫ U.hom) := by
      change IsOpenImmersion (f.left ≫ U.hom)
      rw [CategoryTheory.Over.w]
      exact (∐ fun i ↦ (𝒰 i).left).prop
    haveI : IsOpenImmersion (p.map f) := IsOpenImmersion.of_comp _ U.hom
    haveI : Surjective (p.map f) := ⟨by
      intro x
      obtain ⟨i, y, hy⟩ := h_cover.2.1 x
      refine ⟨(p.map (Sigma.ι (fun j ↦ (𝒰 j).left) i)) y, ?_⟩
      change (p.map (Sigma.desc (fun i ↦ (𝒰 i).hom)))
        ((p.map (Sigma.ι (fun j ↦ (𝒰 j).left) i)) y) = x
      rw [← Scheme.Hom.comp_apply, ← p.map_comp, Sigma.ι_desc]
      exact hy⟩
    haveI : Epi (p.map f).base := (TopCat.epi_iff_surjective _).mpr (p.map f).surjective
    haveI : IsIso (p.map f) := IsOpenImmersion.isIso _
    change (p.map f).appTop.hom.FaithfullyFlat
    exact RingHom.FaithfullyFlat.of_bijective
      (ConcreteCategory.bijective_of_isIso (p.map f).appTop)
  | etale =>
    letI : IsAffine ((SmallStandardTopology.toScheme .etale S).obj U) := h_cover.1
    letI : PreservesColimit (Discrete.functor (fun i ↦ (𝒰 i).left))
        (SmallStandardTopology.toScheme .etale S) :=
      etaleToScheme_preservesCoproduct S n (fun i ↦ (𝒰 i).left)
    apply AlgebraicGeometry.coproductSectionsMap_faithfullyFlat_of_flat
      (SmallStandardTopology.toScheme .etale S) U 𝒰 h_affine
    · intro i
      letI : Etale ((SmallStandardTopology.toScheme .etale S).map (𝒰 i).hom) :=
        h_cover.2.2 i
      infer_instance
    · exact h_cover.2.1

end AlgebraicGeometry.SmallStandardTopology

open TensorProduct
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Hom

/-- Left-associated actual iterated fiber products. Degree `p` has `p + 1` factors.
The convention starts with the source, so it also applies when the source is empty. -/
def cechIterated {T X : Scheme.{u}} (f : X ⟶ T) : ℕ → Over T
  | 0 => Over.mk f
  | p + 1 => Over.mk (pullback.fst (cechIterated f p).hom f ≫ (cechIterated f p).hom)

instance cechIterated_isAffine {T X : Scheme.{u}} [IsAffine T] [IsAffine X]
    (f : X ⟶ T) (p : ℕ) : IsAffine (cechIterated f p).left := by
  induction p with
  | zero => exact ‹IsAffine X›
  | succ p ih =>
    change IsAffine (pullback (cechIterated f p).hom f)
    letI := ih
    infer_instance

local instance cechIteratedAlgebra {T X : Scheme.{u}} (f : X ⟶ T) (p : ℕ) :
    Algebra Γ(T, ⊤) Γ((cechIterated f p).left, ⊤) :=
  (cechIterated f p).hom.appTop.hom.toAlgebra

/-- The explicit, left-associated tensor powers of source sections over target sections.
This is an algebra object, keeping the algebra structures in recursive constructions explicit. -/
def cechTensor {T X : Scheme.{u}} (f : X ⟶ T) : ℕ → CommAlgCat Γ(T, ⊤) :=
  letI := f.appTop.hom.toAlgebra
  fun p => match p with
  | 0 => CommAlgCat.of Γ(T, ⊤) Γ(X, ⊤)
  | p + 1 => CommAlgCat.of Γ(T, ⊤) (cechTensor f p ⊗[Γ(T, ⊤)] Γ(X, ⊤))

/-- Sections on an actual iterated intersection, as an algebra by its displayed map to the base. -/
def cechIteratedSections {T X : Scheme.{u}} (f : X ⟶ T) (p : ℕ) :
    CommAlgCat Γ(T, ⊤) :=
  letI := (cechIterated f p).hom.appTop.hom.toAlgebra
  CommAlgCat.of Γ(T, ⊤) Γ((cechIterated f p).left, ⊤)

/-- The all-degree tensor/sections comparison. Both directions are constructed recursively
from the proved binary affine-pullback universal property; no invertibility assertion is chosen.
No covering or flatness hypothesis is needed for this geometric comparison. -/
def cechTensorSectionsEquiv {T X : Scheme.{u}} [IsAffine T] [IsAffine X]
    (f : X ⟶ T) : (p : ℕ) → cechTensor f p ≃ₐ[Γ(T, ⊤)] cechIteratedSections f p
  | 0 => by
    letI := f.appTop.hom.toAlgebra
    exact AlgEquiv.refl
  | p + 1 => by
    letI := f.appTop.hom.toAlgebra
    letI := (cechIterated f p).hom.appTop.hom.toAlgebra
    exact (Algebra.TensorProduct.congr (cechTensorSectionsEquiv f p)
      (AlgEquiv.refl : Γ(X, ⊤) ≃ₐ[Γ(T, ⊤)] Γ(X, ⊤))).trans
        (pullbackSectionsTensorAlgEquiv (cechIterated f p).hom f)

/-- The recursive tensor formula is multiplication of the two actual projection restrictions. -/
@[simp] theorem cechTensorSectionsEquiv_succ_tmul
    {T X : Scheme.{u}} [IsAffine T] [IsAffine X] (f : X ⟶ T) (p : ℕ)
    (a : cechTensor f p) (b : Γ(X, ⊤)) :
    letI := f.appTop.hom.toAlgebra
    cechTensorSectionsEquiv f (p + 1) (a ⊗ₜ[Γ(T, ⊤)] b) =
      (pullback.fst (cechIterated f p).hom f).appTop
        (cechTensorSectionsEquiv f p a) *
      (pullback.snd (cechIterated f p).hom f).appTop b := by
  letI := f.appTop.hom.toAlgebra
  change (pullbackSectionsTensorAlgEquiv (cechIterated f p).hom f)
    ((cechTensorSectionsEquiv f p a) ⊗ₜ[Γ(T, ⊤)] b) = _
  exact pullbackSectionsTensorIso_hom_tmul (cechIterated f p).hom f _ _

set_option backward.isDefEq.respectTransparency false in
/-- The inverse comparison recovers both tensor factors from the product of their
projection restrictions. -/
@[simp] theorem cechTensorSectionsEquiv_symm_succ_tmul
    {T X : Scheme.{u}} [IsAffine T] [IsAffine X] (f : X ⟶ T) (p : ℕ)
    (a : cechTensor f p) (b : Γ(X, ⊤)) :
    letI := f.appTop.hom.toAlgebra
    (cechTensorSectionsEquiv f (p + 1)).symm
      ((pullback.fst (cechIterated f p).hom f).appTop
        (cechTensorSectionsEquiv f p a) *
        (pullback.snd (cechIterated f p).hom f).appTop b) = a ⊗ₜ[Γ(T, ⊤)] b := by
  letI := f.appTop.hom.toAlgebra
  rw [← cechTensorSectionsEquiv_succ_tmul, AlgEquiv.symm_apply_apply]

/-- The comparison with arbitrary coefficients, in every degree. Its inverse is the tensor
of the explicit inverse on rings with the identity of the coefficient module. -/
def cechTensorCoefficientsEquiv {T X : Scheme.{u}} [IsAffine T] [IsAffine X]
    (f : X ⟶ T) (M : Type v) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ) :
    (cechTensor f p ⊗[Γ(T, ⊤)] M) ≃ₗ[Γ(T, ⊤)]
      (cechIteratedSections f p ⊗[Γ(T, ⊤)] M) :=
  TensorProduct.congr (cechTensorSectionsEquiv f p).toLinearEquiv
    (LinearEquiv.refl Γ(T, ⊤) M)

@[simp] theorem cechTensorCoefficientsEquiv_tmul
    {T X : Scheme.{u}} [IsAffine T] [IsAffine X] (f : X ⟶ T)
    (M : Type v) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ)
    (a : cechTensor f p) (m : M) :
    cechTensorCoefficientsEquiv f M p (a ⊗ₜ[Γ(T, ⊤)] m) =
      cechTensorSectionsEquiv f p a ⊗ₜ[Γ(T, ⊤)] m := rfl

@[simp] theorem cechTensorCoefficientsEquiv_symm_tmul
    {T X : Scheme.{u}} [IsAffine T] [IsAffine X] (f : X ⟶ T)
    (M : Type v) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ)
    (a : cechIteratedSections f p) (m : M) :
    (cechTensorCoefficientsEquiv f M p).symm (a ⊗ₜ[Γ(T, ⊤)] m) =
      (cechTensorSectionsEquiv f p).symm a ⊗ₜ[Γ(T, ⊤)] m := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Delete a factor in the actual left-associated iterated fiber product. -/
def cechIteratedFace {T X : Scheme.{u}} (f : X ⟶ T) :
    (p : ℕ) → Fin (p + 2) → (cechIterated f (p + 1) ⟶ cechIterated f p)
  | 0 => Fin.cases
      (Over.homMk (pullback.snd f f) (pullback.condition (f := f) (g := f)).symm)
      (fun _ => Over.homMk (pullback.fst f f))
  | p + 1 => Fin.lastCases
      (Over.homMk (pullback.fst (cechIterated f (p + 1)).hom f))
      (fun i => Over.homMk
        (pullback.lift
          (pullback.fst (cechIterated f (p + 1)).hom f ≫ (cechIteratedFace f p i).left)
          (pullback.snd (cechIterated f (p + 1)).hom f)
          (by rw [Category.assoc, Over.w]; exact pullback.condition))
        (by
          change _ ≫ (pullback.fst (cechIterated f p).hom f ≫ _) =
            pullback.fst (cechIterated f (p + 1)).hom f ≫ _
          rw [← Category.assoc, pullback.lift_fst, Category.assoc, Over.w]))

/-- Insert a unit in the specified tensor factor. The same indexing convention is used
by `cechIteratedFace`, so position zero in degree zero is `1 ⊗ a`. -/
def cechTensorCoface {T X : Scheme.{u}} (f : X ⟶ T) :
    (p : ℕ) → Fin (p + 2) → (cechTensor f p →ₐ[Γ(T, ⊤)] cechTensor f (p + 1)) :=
  letI := f.appTop.hom.toAlgebra
  fun p => match p with
  | 0 => Fin.cases Algebra.TensorProduct.includeRight (fun _ => Algebra.TensorProduct.includeLeft)
  | p + 1 => Fin.lastCases Algebra.TensorProduct.includeLeft
      (fun i => Algebra.TensorProduct.map (cechTensorCoface f p i) (AlgHom.id _ _))

/-- A map over the base induces an algebra homomorphism on sections, with the algebra
structures specified by the two structure arrows rather than by a chosen scalar tower. -/
def cechSectionsMap {T : Scheme.{u}} {Y Z : Over T} (g : Y ⟶ Z) :
    letI := Z.hom.appTop.hom.toAlgebra
    letI := Y.hom.appTop.hom.toAlgebra
    Γ(Z.left, ⊤) →ₐ[Γ(T, ⊤)] Γ(Y.left, ⊤) := by
  letI := Z.hom.appTop.hom.toAlgebra
  letI := Y.hom.appTop.hom.toAlgebra
  refine { g.left.appTop.hom with commutes' := ?_ }
  intro r
  change (Z.hom.appTop ≫ g.left.appTop) r = Y.hom.appTop r
  rw [← Scheme.Hom.comp_appTop, Over.w g]

set_option backward.isDefEq.respectTransparency false in
/-- Every tensor coface is restriction along the corresponding actual projection.
This checks the unit-insertion maps before taking an alternating sum. -/
theorem cechTensorSectionsEquiv_coface
    {T X : Scheme.{u}} [IsAffine T] [IsAffine X] (f : X ⟶ T) (p : ℕ) (i : Fin (p + 2)) :
    (cechTensorSectionsEquiv f (p + 1)).toAlgHom.comp (cechTensorCoface f p i) =
      (cechSectionsMap (cechIteratedFace f p i)).comp
        (cechTensorSectionsEquiv f p).toAlgHom := by
  letI := f.appTop.hom.toAlgebra
  induction p with
  | zero =>
    fin_cases i
    · ext a
      change cechTensorSectionsEquiv f 1 (1 ⊗ₜ[Γ(T, ⊤)] a) = (pullback.snd f f).appTop a
      rw [cechTensorSectionsEquiv_succ_tmul]
      simp only [map_one, one_mul]
      rfl
    · ext a
      change cechTensorSectionsEquiv f 1 (a ⊗ₜ[Γ(T, ⊤)] 1) = (pullback.fst f f).appTop a
      rw [cechTensorSectionsEquiv_succ_tmul]
      simp only [map_one, mul_one]
      rfl
  | succ p ih =>
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [cechTensorCoface]
      simp only [Fin.lastCases_last]
      ext a
      change cechTensorSectionsEquiv f (p + 2) (a ⊗ₜ[Γ(T, ⊤)] 1) = _
      rw [cechTensorSectionsEquiv_succ_tmul]
      simp only [map_one, mul_one]
      simp only [cechSectionsMap, cechIteratedFace, Fin.lastCases_last, Over.homMk_left]
      rfl
    · rw [cechTensorCoface]
      simp only [Fin.lastCases_castSucc]
      apply Algebra.TensorProduct.ext'
      intro a b
      change cechTensorSectionsEquiv f (p + 2)
          (cechTensorCoface f p i a ⊗ₜ[Γ(T, ⊤)] b) =
        (cechIteratedFace f (p + 1) i.castSucc).left.appTop
          (cechTensorSectionsEquiv f (p + 1) (a ⊗ₜ[Γ(T, ⊤)] b))
      rw [cechTensorSectionsEquiv_succ_tmul, cechTensorSectionsEquiv_succ_tmul, map_mul]
      have hi := congrArg (fun h => h a) (ih i)
      change cechTensorSectionsEquiv f (p + 1) (cechTensorCoface f p i a) =
        (cechIteratedFace f p i).left.appTop (cechTensorSectionsEquiv f p a) at hi
      rw [hi]
      congr 1
      · have hk : (cechIteratedFace f (p + 1) i.castSucc).left ≫
            pullback.fst (cechIterated f p).hom f =
          pullback.fst (cechIterated f (p + 1)).hom f ≫ (cechIteratedFace f p i).left := by
          simp only [cechIteratedFace, Fin.lastCases_castSucc, Over.homMk_left, pullback.lift_fst]
        have h := congrArg (fun g => g.appTop.hom (cechTensorSectionsEquiv f p a)) hk
        dsimp only [cechIterated, Over.mk, Over.left, Over.hom, CostructuredArrow.mk] at h ⊢
        simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using h.symm
      · have hk : (cechIteratedFace f (p + 1) i.castSucc).left ≫
            pullback.snd (cechIterated f p).hom f =
          pullback.snd (cechIterated f (p + 1)).hom f := by
          simp only [cechIteratedFace, Fin.lastCases_castSucc, Over.homMk_left, pullback.lift_snd]
        have h := congrArg (fun g => g.appTop.hom b) hk
        dsimp only [cechIterated, Over.mk, Over.left, Over.hom, CostructuredArrow.mk] at h ⊢
        simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using h.symm


/-- The coface comparison remains valid after tensoring with any coefficient module. -/
theorem cechTensorCoefficientsEquiv_coface
    {T X : Scheme.{u}} [IsAffine T] [IsAffine X] (f : X ⟶ T)
    (M : Type v) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ) (i : Fin (p + 2)) :
    (cechTensorCoefficientsEquiv f M (p + 1)).toLinearMap ∘ₗ
        (cechTensorCoface f p i).toLinearMap.rTensor M =
      (cechSectionsMap (cechIteratedFace f p i)).toLinearMap.rTensor M ∘ₗ
        (cechTensorCoefficientsEquiv f M p).toLinearMap := by
  ext a m
  exact congrArg (fun x => x ⊗ₜ[Γ(T, ⊤)] m)
    (congrArg (fun h => h a) (cechTensorSectionsEquiv_coface f p i))

/-- The alternating unit-insertion differential on the explicit tensor powers. -/
def cechTensorDifferential {T X : Scheme.{u}} (f : X ⟶ T)
    (M : Type v) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ) :
    (cechTensor f p ⊗[Γ(T, ⊤)] M) →ₗ[Γ(T, ⊤)]
      (cechTensor f (p + 1) ⊗[Γ(T, ⊤)] M) :=
  ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
    (cechTensorCoface f p i).toLinearMap.rTensor M

set_option backward.isDefEq.respectTransparency false in
/-- In degree zero the alternating-coface convention is second restriction minus first.
This records the sign explicitly; the earlier three-term `coefficientDifferential` uses the
opposite, first-minus-second convention. -/
@[simp] theorem cechTensorDifferential_zero_tmul
    {T X : Scheme.{u}} (f : X ⟶ T)
    (M : Type v) [AddCommGroup M] [Module Γ(T, ⊤) M]
    (a : Γ(X, ⊤)) (m : M) :
    letI := f.appTop.hom.toAlgebra
    cechTensorDifferential f M 0 (a ⊗ₜ[Γ(T, ⊤)] m) =
      (1 ⊗ₜ[Γ(T, ⊤)] a - a ⊗ₜ[Γ(T, ⊤)] 1) ⊗ₜ[Γ(T, ⊤)] m := by
  letI := f.appTop.hom.toAlgebra
  dsimp only [cechTensor] at *
  unfold cechTensorDifferential
  erw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.rTensor_tmul]
  change (1 ⊗ₜ[Γ(T, ⊤)] a) ⊗ₜ[Γ(T, ⊤)] m +
    (-1 : ℤ) • ((a ⊗ₜ[Γ(T, ⊤)] 1) ⊗ₜ[Γ(T, ⊤)] m) = _
  simp only [TensorProduct.sub_tmul, sub_eq_add_neg, neg_smul, one_smul,
    TensorProduct.add_tmul, TensorProduct.neg_tmul]


/-- The actual alternating projection-restriction differential on iterated intersections. -/
def cechIteratedDifferential {T X : Scheme.{u}} (f : X ⟶ T)
    (M : Type v) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ) :
    (cechIteratedSections f p ⊗[Γ(T, ⊤)] M) →ₗ[Γ(T, ⊤)]
      (cechIteratedSections f (p + 1) ⊗[Γ(T, ⊤)] M) :=
  ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
    (cechSectionsMap (cechIteratedFace f p i)).toLinearMap.rTensor M

set_option backward.isDefEq.respectTransparency false in
/-- All alternating differentials commute with the explicit comparison, with the usual
coface sign convention `(-1)^i`. -/
theorem cechTensorCoefficientsEquiv_differential
    {T X : Scheme.{u}} [IsAffine T] [IsAffine X] (f : X ⟶ T)
    (M : Type v) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ) :
    (cechTensorCoefficientsEquiv f M (p + 1)).toLinearMap ∘ₗ cechTensorDifferential f M p =
      cechIteratedDifferential f M p ∘ₗ (cechTensorCoefficientsEquiv f M p).toLinearMap := by
  apply LinearMap.ext
  intro x
  simp only [cechTensorDifferential, cechIteratedDifferential, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  erw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun y => (-1 : ℤ) ^ (i : ℕ) • y)
    (LinearMap.congr_fun (cechTensorCoefficientsEquiv_coface f M p i) x)


set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The displayed projection onto a factor of the recursive intersection. -/
def cechIteratedProjection {T X : Scheme.{u}} (f : X ⟶ T) :
    (p : ℕ) → Fin (p + 1) → (cechIterated f p ⟶ Over.mk f)
  | 0 => fun _ ↦ 𝟙 _
  | p + 1 => Fin.lastCases
      (Over.homMk (pullback.snd (cechIterated f p).hom f) pullback.condition.symm)
      (fun i ↦ Over.homMk (pullback.fst (cechIterated f p).hom f) ≫
        cechIteratedProjection f p i)

set_option backward.isDefEq.respectTransparency false in
/-- The universal map into the recursive intersection, formed by actual pullback lifts. -/
def cechIteratedLift {T X : Scheme.{u}} (f : X ⟶ T) {Y : Over T} :
    (p : ℕ) → (Fin (p + 1) → (Y ⟶ Over.mk f)) → (Y ⟶ cechIterated f p)
  | 0, a => a 0
  | p + 1, a => Over.homMk
      (pullback.lift (cechIteratedLift f p (fun i ↦ a i.castSucc)).left
        (a (Fin.last (p + 1))).left (by
          rw [Over.w]
          exact (Over.w (a (Fin.last (p + 1)))).symm))
      (by
        change _ ≫ (pullback.fst (cechIterated f p).hom f ≫ (cechIterated f p).hom) = _
        rw [← Category.assoc, pullback.lift_fst, Over.w])

@[reassoc (attr := simp)]
theorem cechIteratedLift_projection {T X : Scheme.{u}} (f : X ⟶ T) {Y : Over T}
    (p : ℕ) (a : Fin (p + 1) → (Y ⟶ Over.mk f)) (i : Fin (p + 1)) :
    cechIteratedLift f p a ≫ cechIteratedProjection f p i = a i := by
  induction p with
  | zero => fin_cases i; simp [cechIteratedLift, cechIteratedProjection]
  | succ p ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · apply Over.OverMorphism.ext
      simp [cechIteratedLift, cechIteratedProjection]
    · simp only [cechIteratedProjection, Fin.lastCases_castSucc]
      rw [← Category.assoc]
      have h : cechIteratedLift f (p + 1) a ≫
          Over.homMk (pullback.fst (cechIterated f p).hom f) =
          cechIteratedLift f p (fun k ↦ a k.castSucc) := by
        apply Over.OverMorphism.ext
        simp [cechIteratedLift]
      rw [h, ih]

/-- Maps to the recursive intersection are determined by the factor projections. -/
theorem cechIterated_hom_ext {T X : Scheme.{u}} (f : X ⟶ T) {Y : Over T}
    (p : ℕ) (a b : Y ⟶ cechIterated f p)
    (h : ∀ i, a ≫ cechIteratedProjection f p i = b ≫ cechIteratedProjection f p i) :
    a = b := by
  induction p with
  | zero => simpa [cechIteratedProjection] using h 0
  | succ p ih =>
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact congrArg (fun k ↦ k.left)
        (ih (a ≫ Over.homMk (pullback.fst (cechIterated f p).hom f))
          (b ≫ Over.homMk (pullback.fst (cechIterated f p).hom f))
          (fun i ↦ by simpa [cechIteratedProjection, Category.assoc] using h i.castSucc))
    · simpa [cechIteratedProjection] using congrArg (fun k ↦ k.left) (h (Fin.last (p + 1)))

/-- The recursive model is a limit fan for the existing categorical product diagram. -/
def cechIteratedFanIsLimit {T X : Scheme.{u}} (f : X ⟶ T) (p : ℕ) :
    IsLimit (Fan.mk (cechIterated f p) (cechIteratedProjection f p)) :=
  Fan.IsLimit.mk _ (fun s ↦ cechIteratedLift f p s.proj)
    (fun s i ↦ cechIteratedLift_projection f p s.proj i)
    (fun s m hm ↦ cechIterated_hom_ext f p m _ (fun i ↦ by
      rw [cechIteratedLift_projection]; exact hm i))

/-- Identification with the very product used by the categorical Čech construction.
The inverse is the recursive pullback lift of the categorical projections. -/
def cechIteratedProductIso {T X : Scheme.{u}} (f : X ⟶ T) (p : ℕ) :
    cechIterated f p ≅ ∏ᶜ fun _ : Fin (p + 1) ↦ Over.mk f :=
  (cechIteratedFanIsLimit f p).conePointUniqueUpToIso (productIsProduct _)

@[reassoc (attr := simp)]
theorem cechIteratedProductIso_hom_π {T X : Scheme.{u}} (f : X ⟶ T)
    (p : ℕ) (i : Fin (p + 1)) :
    (cechIteratedProductIso f p).hom ≫ Pi.π (fun _ : Fin (p + 1) ↦ Over.mk f) i =
      cechIteratedProjection f p i :=
  (productIsProduct _).fac _ (Discrete.mk i)

/-- Deleting a geometric factor reindexes the actual product projections. -/
theorem cechIteratedFace_projection {T X : Scheme.{u}} (f : X ⟶ T) (p : ℕ)
    (i : Fin (p + 2)) (j : Fin (p + 1)) :
    cechIteratedFace f p i ≫ cechIteratedProjection f p j =
      cechIteratedProjection f (p + 1) (i.succAbove j) := by
  induction p with
  | zero =>
    fin_cases i <;> fin_cases j <;> apply Over.OverMorphism.ext <;>
      simp [cechIteratedFace, cechIteratedProjection, cechIterated] <;> rfl
  | succ p ih =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp [cechIteratedFace, cechIteratedProjection]
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · apply Over.OverMorphism.ext
        simp [cechIteratedFace, cechIteratedProjection]
      · rw [Fin.castSucc_succAbove_castSucc]
        have h : cechIteratedFace f (p + 1) i.castSucc ≫
            Over.homMk (pullback.fst (cechIterated f p).hom f) =
            Over.homMk (pullback.fst (cechIterated f (p + 1)).hom f) ≫
              cechIteratedFace f p i := by
          apply Over.OverMorphism.ext
          simp [cechIteratedFace]
        simp only [cechIteratedProjection, Fin.lastCases_castSucc]
        rw [← Category.assoc, h, Category.assoc, ih]
        rfl

/-- The recursive face, under the product identification, is the existing categorical
product map which omits the specified factor. -/
theorem cechIteratedProductIso_face {T X : Scheme.{u}} (f : X ⟶ T) (p : ℕ)
    (i : Fin (p + 2)) :
    cechIteratedFace f p i ≫ (cechIteratedProductIso f p).hom =
      (cechIteratedProductIso f (p + 1)).hom ≫
        Pi.map' i.succAbove (fun _ ↦ 𝟙 (Over.mk f)) := by
  apply Pi.hom_ext
  intro j
  simp only [Category.assoc, cechIteratedProductIso_hom_π, Pi.map'_comp_π,
    Category.comp_id, cechIteratedFace_projection]

/-- The factor inclusion into the explicit tensor powers. -/
def cechTensorInclusion {T X : Scheme.{u}} (f : X ⟶ T) :
    letI := f.appTop.hom.toAlgebra
    (p : ℕ) → Fin (p + 1) → (Γ(X, ⊤) →ₐ[Γ(T, ⊤)] cechTensor f p) :=
  letI := f.appTop.hom.toAlgebra
  fun p ↦ match p with
  | 0 => fun _ ↦ AlgHom.id _ _
  | p + 1 => Fin.lastCases Algebra.TensorProduct.includeRight
      (fun i ↦ Algebra.TensorProduct.includeLeft.comp (cechTensorInclusion f p i))

/-- The universal map out of the tensor powers, using tensor-product lifts. -/
def cechTensorDesc {T X : Scheme.{u}} (f : X ⟶ T) (B : CommAlgCat Γ(T, ⊤)) :
    letI := f.appTop.hom.toAlgebra
    (p : ℕ) → (Fin (p + 1) → (Γ(X, ⊤) →ₐ[Γ(T, ⊤)] B)) →
      (cechTensor f p →ₐ[Γ(T, ⊤)] B) :=
  letI := f.appTop.hom.toAlgebra
  fun p ↦ match p with
  | 0 => fun a ↦ a 0
  | p + 1 => fun a ↦ Algebra.TensorProduct.lift
      (cechTensorDesc f B p (fun i ↦ a i.castSucc)) (a (Fin.last (p + 1)))
      (fun _ _ ↦ .all _ _)

@[simp]
theorem cechTensorDesc_inclusion {T X : Scheme.{u}} (f : X ⟶ T)
    (B : CommAlgCat Γ(T, ⊤)) (p : ℕ) :
    letI := f.appTop.hom.toAlgebra
    ∀ (a : Fin (p + 1) → (Γ(X, ⊤) →ₐ[Γ(T, ⊤)] B)) (i : Fin (p + 1)),
      (cechTensorDesc f B p a).comp (cechTensorInclusion f p i) = a i := by
  letI := f.appTop.hom.toAlgebra
  induction p with
  | zero => intro a i; fin_cases i; simp [cechTensorDesc, cechTensorInclusion]
  | succ p ih =>
    intro a i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [cechTensorDesc, cechTensorInclusion, Fin.lastCases_last]
      exact Algebra.TensorProduct.lift_comp_includeRight' _ _ _
    · simp only [cechTensorDesc, cechTensorInclusion, Fin.lastCases_castSucc]
      erw [← AlgHom.comp_assoc, Algebra.TensorProduct.lift_comp_includeLeft]
      exact ih _ j

/-- Maps out of the tensor powers are determined by the displayed factor inclusions. -/
theorem cechTensor_hom_ext {T X : Scheme.{u}} (f : X ⟶ T)
    (B : CommAlgCat Γ(T, ⊤)) (p : ℕ) :
    letI := f.appTop.hom.toAlgebra
    ∀ (a b : cechTensor f p →ₐ[Γ(T, ⊤)] B),
      (∀ i, a.comp (cechTensorInclusion f p i) = b.comp (cechTensorInclusion f p i)) → a = b := by
  letI := f.appTop.hom.toAlgebra
  induction p with
  | zero => intro a b h; simpa [cechTensorInclusion] using h 0
  | succ p ih =>
    intro a b h
    apply Algebra.TensorProduct.ext
    · apply ih
      intro i
      simpa [cechTensorInclusion, AlgHom.comp_assoc] using h i.castSucc
    · apply AlgHom.ext
      intro x
      have hx := AlgHom.congr_fun (h (Fin.last (p + 1))) x
      simp only [cechTensorInclusion, Fin.lastCases_last, AlgHom.comp_apply] at hx
      change a (1 ⊗ₜ[Γ(T, ⊤)] x) = b (1 ⊗ₜ[Γ(T, ⊤)] x) at hx
      exact hx

/-- The map from recursive tensors to the actual wide-pushout Amitsur conerve. -/
def cechTensorToConerve {T X : Scheme.{u}} (f : X ⟶ T) (p : ℕ) :
    letI := f.appTop.hom.toAlgebra
    cechTensor f p →ₐ[Γ(T, ⊤)]
      (Algebra.Amitsur.ringArrow Γ(T, ⊤) Γ(X, ⊤)).cechConerve.obj (SimplexCategory.mk p) := by
  letI := f.appTop.hom.toAlgebra
  exact cechTensorDesc f _ p (fun i ↦
    (WidePushout.ι (fun _ : Fin (p + 1) ↦
      (Algebra.Amitsur.ringArrow Γ(T, ⊤) Γ(X, ⊤)).hom) i).hom)

/-- The reverse map from the actual Amitsur conerve is its wide-pushout descent map
with the displayed tensor-factor inclusions. -/
def cechTensorFromConerve {T X : Scheme.{u}} (f : X ⟶ T) (p : ℕ) :
    letI := f.appTop.hom.toAlgebra
    (Algebra.Amitsur.ringArrow Γ(T, ⊤) Γ(X, ⊤)).cechConerve.obj (SimplexCategory.mk p) →ₐ[Γ(T, ⊤)]
      cechTensor f p := by
  letI := f.appTop.hom.toAlgebra
  exact (WidePushout.desc (CommAlgCat.ofHom (Algebra.ofId Γ(T, ⊤) (cechTensor f p)))
    (fun i ↦ CommAlgCat.ofHom (cechTensorInclusion f p i)) (fun i ↦ by ext) :
      (Algebra.Amitsur.ringArrow Γ(T, ⊤) Γ(X, ⊤)).cechConerve.obj (SimplexCategory.mk p) ⟶
        cechTensor f p).hom

@[simp]
theorem cechTensorToConerve_inclusion {T X : Scheme.{u}} (f : X ⟶ T) (p : ℕ)
    (i : Fin (p + 1)) :
    letI := f.appTop.hom.toAlgebra
    (cechTensorToConerve f p).comp (cechTensorInclusion f p i) =
      (WidePushout.ι (fun _ : Fin (p + 1) ↦
        (Algebra.Amitsur.ringArrow Γ(T, ⊤) Γ(X, ⊤)).hom) i).hom :=
  cechTensorDesc_inclusion f _ p _ i

@[simp]
theorem cechTensorFromConerve_ι {T X : Scheme.{u}} (f : X ⟶ T) (p : ℕ)
    (i : Fin (p + 1)) :
    letI := f.appTop.hom.toAlgebra
    (WidePushout.ι (fun _ : Fin (p + 1) ↦
      (Algebra.Amitsur.ringArrow Γ(T, ⊤) Γ(X, ⊤)).hom) i) ≫
        CommAlgCat.ofHom (cechTensorFromConerve f p) =
      CommAlgCat.ofHom (cechTensorInclusion f p i) := by
  letI := f.appTop.hom.toAlgebra
  exact WidePushout.ι_desc _ _ _ _ i

/-- The recursive tensors and the public Amitsur conerve, with both actual maps.
No unproved invertibility certificate is used to obtain the inverse. -/
def cechTensorConerveIso {T X : Scheme.{u}} (f : X ⟶ T) (p : ℕ) :
    letI := f.appTop.hom.toAlgebra
    cechTensor f p ≅
      (Algebra.Amitsur.ringArrow Γ(T, ⊤) Γ(X, ⊤)).cechConerve.obj (SimplexCategory.mk p) := by
  letI := f.appTop.hom.toAlgebra
  refine ⟨CommAlgCat.ofHom (cechTensorToConerve f p),
    CommAlgCat.ofHom (cechTensorFromConerve f p), ?_, ?_⟩
  · apply CommAlgCat.hom_ext
    apply cechTensor_hom_ext f _ p
    intro i
    change ((cechTensorFromConerve f p).comp (cechTensorToConerve f p)).comp _ = _
    rw [AlgHom.comp_assoc, cechTensorToConerve_inclusion]
    exact congrArg CommAlgCat.Hom.hom (cechTensorFromConerve_ι f p i)
  · apply WidePushout.hom_ext
    · intro i
      rw [← Category.assoc, cechTensorFromConerve_ι]
      exact congrArg CommAlgCat.ofHom (cechTensorToConerve_inclusion f p i)
    · ext

/-- Unit insertion reindexes tensor factors by the standard simplex coface. -/
theorem cechTensorCoface_inclusion {T X : Scheme.{u}} (f : X ⟶ T) (p : ℕ)
    (i : Fin (p + 2)) :
    letI := f.appTop.hom.toAlgebra
    ∀ j : Fin (p + 1),
      (cechTensorCoface f p i).comp (cechTensorInclusion f p j) =
        cechTensorInclusion f (p + 1) (i.succAbove j) := by
  letI := f.appTop.hom.toAlgebra
  induction p with
  | zero =>
    intro j
    fin_cases i <;> fin_cases j <;> rfl
  | succ p ih =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · intro j
      simp [cechTensorCoface, cechTensorInclusion]
    · intro j
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · simp only [cechTensorCoface, cechTensorInclusion, Fin.lastCases_castSucc,
          Fin.lastCases_last, Fin.succAbove_ne_last_last (a := i.castSucc) (by simp)]
        simpa only [AlgHom.comp_id] using
          (Algebra.TensorProduct.map_comp_includeRight (cechTensorCoface f p i)
            (AlgHom.id Γ(T, ⊤) Γ(X, ⊤)))
      · rw [Fin.castSucc_succAbove_castSucc]
        simp only [cechTensorCoface, cechTensorInclusion, Fin.lastCases_castSucc]
        erw [← AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft,
          AlgHom.comp_assoc]
        rw [ih]
        rfl

/-- The recursive cofaces are precisely the cofaces of the existing Amitsur conerve. -/
theorem cechTensorConerveIso_coface {T X : Scheme.{u}} (f : X ⟶ T) (p : ℕ)
    (i : Fin (p + 2)) :
    letI := f.appTop.hom.toAlgebra
    CommAlgCat.ofHom (cechTensorCoface f p i) ≫ (cechTensorConerveIso f (p + 1)).hom =
      (cechTensorConerveIso f p).hom ≫
        (Algebra.Amitsur.ringArrow Γ(T, ⊤) Γ(X, ⊤)).cechConerve.map (SimplexCategory.δ i) := by
  letI := f.appTop.hom.toAlgebra
  apply CommAlgCat.hom_ext
  apply cechTensor_hom_ext f _ p
  intro j
  change ((cechTensorToConerve f (p + 1)).comp (cechTensorCoface f p i)).comp
      (cechTensorInclusion f p j) = _
  rw [AlgHom.comp_assoc, cechTensorCoface_inclusion, cechTensorToConerve_inclusion]
  change _ = (((Algebra.Amitsur.ringArrow Γ(T, ⊤) Γ(X, ⊤)).cechConerve.map
    (SimplexCategory.δ i)).hom.comp (cechTensorToConerve f p)).comp
      (cechTensorInclusion f p j)
  rw [AlgHom.comp_assoc, cechTensorToConerve_inclusion]
  have h : WidePushout.ι (fun _ : Fin (p + 1) ↦
        (Algebra.Amitsur.ringArrow Γ(T, ⊤) Γ(X, ⊤)).hom) j ≫
      (Algebra.Amitsur.ringArrow Γ(T, ⊤) Γ(X, ⊤)).cechConerve.map (SimplexCategory.δ i) =
      WidePushout.ι (fun _ : Fin (p + 2) ↦
        (Algebra.Amitsur.ringArrow Γ(T, ⊤) Γ(X, ⊤)).hom) (i.succAbove j) := by
    dsimp [Arrow.cechConerve]
    rw [WidePushout.ι_desc]
    rfl
  exact (congrArg CommAlgCat.Hom.hom h).symm

/-- The explicit tensor powers with coefficients are the terms of the public complex. -/
def cechTensorAmitsurEquiv {T X : Scheme.{u}} (f : X ⟶ T)
    (M : Type u) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ) :
    letI := f.appTop.hom.toAlgebra
    (cechTensor f p ⊗[Γ(T, ⊤)] M) ≃ₗ[Γ(T, ⊤)]
      (Algebra.Amitsur.complex Γ(T, ⊤) Γ(X, ⊤) M).X p := by
  letI := f.appTop.hom.toAlgebra
  exact TensorProduct.congr (CommAlgCat.algEquivOfIso (cechTensorConerveIso f p)).toLinearEquiv
    (LinearEquiv.refl Γ(T, ⊤) M)

/-- Cofaces with coefficients agree with the actual public Amitsur cosimplicial object. -/
theorem cechTensorAmitsurEquiv_coface {T X : Scheme.{u}} (f : X ⟶ T)
    (M : Type u) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ) (i : Fin (p + 2)) :
    letI := f.appTop.hom.toAlgebra
    (cechTensorAmitsurEquiv f M (p + 1)).toLinearMap ∘ₗ
        (cechTensorCoface f p i).toLinearMap.rTensor M =
      ((Algebra.Amitsur.augmented Γ(T, ⊤) Γ(X, ⊤) M).right.δ i).hom ∘ₗ
        (cechTensorAmitsurEquiv f M p).toLinearMap := by
  letI := f.appTop.hom.toAlgebra
  ext a m
  exact congrArg (fun x ↦ x ⊗ₜ[Γ(T, ⊤)] m)
    (congrArg (fun h ↦ h.hom a) (cechTensorConerveIso_coface f p i))

/-- The differential on recursive tensors is the differential of the public Amitsur complex. -/
theorem cechTensorAmitsurEquiv_differential {T X : Scheme.{u}} (f : X ⟶ T)
    (M : Type u) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ) :
    letI := f.appTop.hom.toAlgebra
    (cechTensorAmitsurEquiv f M (p + 1)).toLinearMap ∘ₗ cechTensorDifferential f M p =
      ((Algebra.Amitsur.complex Γ(T, ⊤) Γ(X, ⊤) M).d p (p + 1)).hom ∘ₗ
        (cechTensorAmitsurEquiv f M p).toLinearMap := by
  letI := f.appTop.hom.toAlgebra
  have hd : (Algebra.Amitsur.complex Γ(T, ⊤) Γ(X, ⊤) M).d p (p + 1) =
      AlgebraicTopology.AlternatingCofaceMapComplex.objD
        (Algebra.Amitsur.augmented Γ(T, ⊤) Γ(X, ⊤) M).right p :=
    by
      dsimp only [Algebra.Amitsur.complex, AlgebraicTopology.alternatingCofaceMapComplex,
        AlgebraicTopology.AlternatingCofaceMapComplex.obj]
      exact CochainComplex.of_d _ _ p
  rw [hd]
  apply LinearMap.ext
  intro x
  simp only [cechTensorDifferential, AlgebraicTopology.AlternatingCofaceMapComplex.objD,
    LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
    ModuleCat.hom_sum, ModuleCat.hom_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun y ↦ (-1 : ℤ) ^ (i : ℕ) • y)
    (LinearMap.congr_fun (cechTensorAmitsurEquiv_coface f M p i) x)

/-- Identification of the public Amitsur term with sections of the recursive geometric
intersection, with arbitrary coefficients. -/
def cechAmitsurCoefficientsEquiv {T X : Scheme.{u}} [IsAffine T] [IsAffine X]
    (f : X ⟶ T) (M : Type u) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ) :
    letI := f.appTop.hom.toAlgebra
    (Algebra.Amitsur.complex Γ(T, ⊤) Γ(X, ⊤) M).X p ≃ₗ[Γ(T, ⊤)]
      (cechIteratedSections f p ⊗[Γ(T, ⊤)] M) := by
  letI := f.appTop.hom.toAlgebra
  exact (cechTensorAmitsurEquiv f M p).symm ≪≫ₗ cechTensorCoefficientsEquiv f M p

/-- The inverse on coefficients is the actual tensor inverse on sections followed by
the explicit map to the public conerve. -/
@[simp] theorem cechAmitsurCoefficientsEquiv_symm_tmul
    {T X : Scheme.{u}} [IsAffine T] [IsAffine X] (f : X ⟶ T)
    (M : Type u) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ)
    (a : cechIteratedSections f p) (m : M) :
    letI := f.appTop.hom.toAlgebra
    (cechAmitsurCoefficientsEquiv f M p).symm (a ⊗ₜ[Γ(T, ⊤)] m) =
      cechTensorToConerve f p ((cechTensorSectionsEquiv f p).symm a) ⊗ₜ[Γ(T, ⊤)] m := by
  letI := f.appTop.hom.toAlgebra
  rfl

/-- The all-degree sections equivalence intertwines the existing Amitsur differential
with actual alternating projection restrictions. -/
theorem cechAmitsurCoefficientsEquiv_differential
    {T X : Scheme.{u}} [IsAffine T] [IsAffine X] (f : X ⟶ T)
    (M : Type u) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ) :
    letI := f.appTop.hom.toAlgebra
    (cechAmitsurCoefficientsEquiv f M (p + 1)).toLinearMap ∘ₗ
        ((Algebra.Amitsur.complex Γ(T, ⊤) Γ(X, ⊤) M).d p (p + 1)).hom =
      cechIteratedDifferential f M p ∘ₗ (cechAmitsurCoefficientsEquiv f M p).toLinearMap := by
  letI := f.appTop.hom.toAlgebra
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (cechTensorAmitsurEquiv f M p).surjective y
  have ht := LinearMap.congr_fun (cechTensorAmitsurEquiv_differential f M p) x
  have hg := LinearMap.congr_fun (cechTensorCoefficientsEquiv_differential f M p) x
  simp only [LinearMap.comp_apply] at ht hg
  change cechTensorCoefficientsEquiv f M (p + 1)
    ((cechTensorAmitsurEquiv f M (p + 1)).symm
      (((Algebra.Amitsur.complex Γ(T, ⊤) Γ(X, ⊤) M).d p (p + 1)).hom
        (cechTensorAmitsurEquiv f M p x))) =
    cechIteratedDifferential f M p
      (cechTensorCoefficientsEquiv f M p
        ((cechTensorAmitsurEquiv f M p).symm (cechTensorAmitsurEquiv f M p x)))
  erw [← ht, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact hg


/-- The tensor-factor inclusions are restriction along the displayed geometric projections. -/
theorem cechTensorSectionsEquiv_inclusion
    {T X : Scheme.{u}} [IsAffine T] [IsAffine X] (f : X ⟶ T) (p : ℕ) :
    letI := f.appTop.hom.toAlgebra
    ∀ i : Fin (p + 1),
      (cechTensorSectionsEquiv f p).toAlgHom.comp (cechTensorInclusion f p i) =
        cechSectionsMap (cechIteratedProjection f p i) := by
  letI := f.appTop.hom.toAlgebra
  induction p with
  | zero =>
    intro i
    fin_cases i
    ext b
    change b = (𝟙 X : X ⟶ X).appTop b
    simp
  | succ p ih =>
    intro i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · ext b
      simp only [cechTensorInclusion, cechIteratedProjection, Fin.lastCases_last,
        AlgHom.comp_apply, cechSectionsMap, Over.homMk_left]
      change cechTensorSectionsEquiv f (p + 1) (1 ⊗ₜ[Γ(T, ⊤)] b) =
        (pullback.snd (cechIterated f p).hom f).appTop b
      erw [cechTensorSectionsEquiv_succ_tmul]
      simp only [map_one, one_mul]
    · ext b
      simp only [cechTensorInclusion, cechIteratedProjection, Fin.lastCases_castSucc,
        AlgHom.comp_apply, cechSectionsMap, Over.homMk_left]
      change cechTensorSectionsEquiv f (p + 1)
          (cechTensorInclusion f p i b ⊗ₜ[Γ(T, ⊤)] 1) =
        (pullback.fst (cechIterated f p).hom f ≫
          (cechIteratedProjection f p i).left).appTop b
      erw [cechTensorSectionsEquiv_succ_tmul, map_one, mul_one]
      have h := AlgHom.congr_fun (ih i) b
      change cechTensorSectionsEquiv f p (cechTensorInclusion f p i b) =
        (cechIteratedProjection f p i).left.appTop b at h
      have hc := congrArg (fun k ↦ k.hom b)
        (Scheme.Hom.comp_appTop (pullback.fst (cechIterated f p).hom f)
          (cechIteratedProjection f p i).left)
      exact (congrArg (fun x ↦ (pullback.fst (cechIterated f p).hom f).appTop x) h).trans hc.symm

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

open Opposite SheafOfModules.RingedSite.Cech

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type w} [Category.{v} C] (q : C ⥤ Scheme.{u}) (U : C)
    {n : ℕ} (family : Fin n → Over U)
    [HasFiniteProducts (Over U)] [HasCoproduct (fun i ↦ (family i).left)]

/-- Send a site tuple intersection to the actual iterated scheme intersection by applying
the scheme functor to each chart projection and coproduct inclusion. No preservation
assumption on the functor is needed to construct this forward map. -/
def siteComparisonIntersectionToIterated (p : ℕ)
    (a : Fin (p + 1) → ULift.{u} (Fin n)) :
    (Over.post q).obj (comparisonIntersection U family (SimplexCategory.mk p) a) ⟶
      Scheme.Hom.cechIterated (q.map (Sigma.desc (fun i ↦ (family i).hom))) p :=
  Scheme.Hom.cechIteratedLift _ p (fun k ↦
    Over.homMk (q.map (comparisonProjection U family (SimplexCategory.mk p) a k))
      (by
        change q.map _ ≫ q.map _ = q.map _
        erw [← q.map_comp, comparisonProjection_comp]))

/-- The map to the recursive model has precisely the actual chart restrictions as factors. -/
@[reassoc (attr := simp)]
theorem siteComparisonIntersectionToIterated_projection (p : ℕ)
    (a : Fin (p + 1) → ULift.{u} (Fin n)) (k : Fin (p + 1)) :
    (siteComparisonIntersectionToIterated q U family p a ≫
      Scheme.Hom.cechIteratedProjection (q.map (Sigma.desc (fun i ↦ (family i).hom))) p k).left =
        q.map (comparisonProjection U family (SimplexCategory.mk p) a k) := by
  erw [siteComparisonIntersectionToIterated, Scheme.Hom.cechIteratedLift_projection]
  rfl

/-- The public forward algebra comparison is the recursive tensor/sections equivalence
followed by restriction to the site tuple intersection. In particular this applies to the
actual coproduct arrow of the small affine étale site, including the empty family. -/
theorem siteComparisonAlgebraMap_eq_iterated [IsAffine (q.obj U)]
    [IsAffine (q.obj (∐ fun i ↦ (family i).left))] (p : ℕ)
    (a : Fin (p + 1) → ULift.{u} (Fin n)) :
    let f := q.map (Sigma.desc (fun i ↦ (family i).hom))
    letI := f.appTop.hom.toAlgebra
    letI := (Scheme.Hom.cechIterated f p).hom.appTop.hom.toAlgebra
    letI := ((Over.post q).obj (comparisonIntersection U family (SimplexCategory.mk p) a)).hom.appTop.hom.toAlgebra
    letI : Algebra Γ(q.obj U, ⊤)
        ((q.op ⋙ Scheme.Γ).obj (op (comparisonIntersection U family (SimplexCategory.mk p) a).left)) :=
      (q.map (comparisonIntersection U family (SimplexCategory.mk p) a).hom).appTop.hom.toAlgebra
    CommAlgCat.ofHom (Scheme.Hom.cechTensorToConerve f p) ≫
        comparisonAlgebraMap (q.op ⋙ Scheme.Γ) U family (SimplexCategory.mk p) a =
      (CommAlgCat.ofHom (Scheme.Hom.cechTensorSectionsEquiv f p).toAlgHom :
        Scheme.Hom.cechTensor f p ⟶ Scheme.Hom.cechIteratedSections f p) ≫
      (CommAlgCat.ofHom
        (Scheme.Hom.cechSectionsMap (siteComparisonIntersectionToIterated q U family p a)) :
          Scheme.Hom.cechIteratedSections f p ⟶
            comparisonAlgebra (q.op ⋙ Scheme.Γ) U family (SimplexCategory.mk p) a) := by
  dsimp only
  let f := q.map (Sigma.desc (fun i ↦ (family i).hom))
  letI := f.appTop.hom.toAlgebra
  letI := (Scheme.Hom.cechIterated f p).hom.appTop.hom.toAlgebra
  letI := ((Over.post q).obj (comparisonIntersection U family (SimplexCategory.mk p) a)).hom.appTop.hom.toAlgebra
  letI := CommAlgCat.algebra (comparisonAlgebra (q.op ⋙ Scheme.Γ) U family (SimplexCategory.mk p) a)
  letI : Algebra ((q.op ⋙ Scheme.Γ).obj (op U)) Γ(q.obj (∐ fun i ↦ (family i).left), ⊤) :=
    f.appTop.hom.toAlgebra
  letI : Algebra Γ(q.obj U, ⊤)
      (comparisonAlgebra (q.op ⋙ Scheme.Γ) U family (SimplexCategory.mk p) a) := by
    change Algebra Γ(q.obj U, ⊤) Γ(q.obj (comparisonIntersection U family (SimplexCategory.mk p) a).left, ⊤)
    exact (q.map (comparisonIntersection U family (SimplexCategory.mk p) a).hom).appTop.hom.toAlgebra
  apply CommAlgCat.hom_ext
  apply Scheme.Hom.cechTensor_hom_ext f (comparisonAlgebra (q.op ⋙ Scheme.Γ) U family
    (SimplexCategory.mk p) a) p
  intro k
  change ((comparisonAlgebraMap (q.op ⋙ Scheme.Γ) U family (SimplexCategory.mk p) a).hom.comp
      (Scheme.Hom.cechTensorToConerve f p)).comp _ = _
  erw [AlgHom.comp_assoc, Scheme.Hom.cechTensorToConerve_inclusion]
  have h := congrArg CommAlgCat.Hom.hom
    (comparisonAlgebraMap_ι (q.op ⋙ Scheme.Γ) U family (SimplexCategory.mk p) a k)
  change (comparisonAlgebraMap (q.op ⋙ Scheme.Γ) U family (SimplexCategory.mk p) a).hom.comp _ = _ at h
  erw [h, AlgHom.comp_assoc, Scheme.Hom.cechTensorSectionsEquiv_inclusion]
  apply AlgHom.ext
  intro b
  change (q.map (comparisonProjection U family (SimplexCategory.mk p) a k)).appTop b =
    (siteComparisonIntersectionToIterated q U family p a).left.appTop
      ((Scheme.Hom.cechIteratedProjection f p k).left.appTop b)
  erw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
  exact congrArg (fun g ↦ g.appTop b)
    (siteComparisonIntersectionToIterated_projection q U family p a k).symm

/-- On tensor generators the public coefficient comparison restricts the recursive geometric
section and multiplies it by the restricted coefficient. -/
theorem siteComparisonModuleComponent_eq_iterated [IsAffine (q.obj U)]
    [IsAffine (q.obj (∐ fun i ↦ (family i).left))]
    (M : PresheafOfModules.{u} ((q.op ⋙ Scheme.Γ) ⋙ forget₂ CommRingCat RingCat))
    (p : ℕ) (a : Fin (p + 1) → ULift.{u} (Fin n)) :
    let f := q.map (Sigma.desc (fun i ↦ (family i).hom))
    letI := f.appTop.hom.toAlgebra
    ∀ (b : Scheme.Hom.cechTensor f p) (m : M.obj (op U)),
      comparisonModuleComponent (q.op ⋙ Scheme.Γ) U family M (SimplexCategory.mk p) a
          (Scheme.Hom.cechTensorAmitsurEquiv f (M.obj (op U)) p
            (b ⊗ₜ[Γ(q.obj U, ⊤)] m)) =
        (siteComparisonIntersectionToIterated q U family p a).left.appTop
            (Scheme.Hom.cechTensorSectionsEquiv f p b) •
          M.map (comparisonIntersection U family (SimplexCategory.mk p) a).hom.op m := by
  dsimp only
  let f := q.map (Sigma.desc (fun i ↦ (family i).hom))
  letI := f.appTop.hom.toAlgebra
  intro b m
  change comparisonModuleComponent (q.op ⋙ Scheme.Γ) U family M (SimplexCategory.mk p) a
    (Scheme.Hom.cechTensorToConerve f p b ⊗ₜ[Γ(q.obj U, ⊤)] m) = _
  erw [comparisonModuleComponent_tmul]
  exact congrArg (fun x ↦ x •
    M.map (comparisonIntersection U family (SimplexCategory.mk p) a).hom.op m)
      (congrArg (fun g ↦ g.hom b) (siteComparisonAlgebraMap_eq_iterated q U family p a))

/-- The site-to-recursive comparison preserves each omitted-factor coface with its original
index. Thus it is compatible with the public alternating sign convention. -/
theorem siteComparisonIntersectionToIterated_face (p : ℕ) (i : Fin (p + 2))
    (a : Fin (p + 2) → ULift.{u} (Fin n)) :
    (Over.post q).map (comparisonIntersectionMap U family (SimplexCategory.δ i) a) ≫
        siteComparisonIntersectionToIterated q U family p (a ∘ i.succAbove) =
      siteComparisonIntersectionToIterated q U family (p + 1) a ≫
        Scheme.Hom.cechIteratedFace (q.map (Sigma.desc (fun j ↦ (family j).hom))) p i := by
  apply Scheme.Hom.cechIterated_hom_ext
  intro j
  erw [Category.assoc, Category.assoc, Scheme.Hom.cechIteratedFace_projection]
  apply Over.OverMorphism.ext
  change q.map (comparisonIntersectionMap U family (SimplexCategory.δ i) a).left ≫
      (siteComparisonIntersectionToIterated q U family p (a ∘ i.succAbove) ≫
        Scheme.Hom.cechIteratedProjection _ p j).left =
    (siteComparisonIntersectionToIterated q U family (p + 1) a ≫
      Scheme.Hom.cechIteratedProjection _ (p + 1) (i.succAbove j)).left
  erw [siteComparisonIntersectionToIterated_projection, siteComparisonIntersectionToIterated_projection,
    ← q.map_comp]
  exact congrArg q.map (comparisonIntersectionMap_projection U family (SimplexCategory.δ i) a j)

/-- The forward component of the public `comparisonComplex` on recursive tensor generators.
This is the bridge from the actual scheme coproduct model to the public site complex. -/
theorem siteComparisonComplex_eq_iterated [IsAffine (q.obj U)]
    [IsAffine (q.obj (∐ fun i ↦ (family i).left))]
    (M : PresheafOfModules.{u} ((q.op ⋙ Scheme.Γ) ⋙ forget₂ CommRingCat RingCat))
    (p : ℕ) (a : Fin (p + 1) → ULift.{u} (Fin n)) :
    let f := q.map (Sigma.desc (fun i ↦ (family i).hom))
    letI := f.appTop.hom.toAlgebra
    ∀ (b : Scheme.Hom.cechTensor f p) (m : M.obj (op U)),
      (Pi.π (fun c : Fin (p + 1) → ULift.{u} (Fin n) ↦
        (comparisonSections (q.op ⋙ Scheme.Γ) U M).obj
          (op (comparisonIntersection U family (SimplexCategory.mk p) c))) a)
        ((comparisonComplex (q.op ⋙ Scheme.Γ) U family M).f p
          (Scheme.Hom.cechTensorAmitsurEquiv f (M.obj (op U)) p
            (b ⊗ₜ[Γ(q.obj U, ⊤)] m))) =
        (siteComparisonIntersectionToIterated q U family p a).left.appTop
            (Scheme.Hom.cechTensorSectionsEquiv f p b) •
          M.map (comparisonIntersection U family (SimplexCategory.mk p) a).hom.op m := by
  dsimp only
  let f := q.map (Sigma.desc (fun i ↦ (family i).hom))
  letI := f.appTop.hom.toAlgebra
  intro b m
  change (comparisonDegree (q.op ⋙ Scheme.Γ) U family M (SimplexCategory.mk p) ≫ Pi.π _ a)
    (Scheme.Hom.cechTensorAmitsurEquiv f (M.obj (op U)) p
      (b ⊗ₜ[Γ(q.obj U, ⊤)] m)) = _
  erw [comparisonDegree_π]
  exact siteComparisonModuleComponent_eq_iterated q U family M p a b m

end AlgebraicGeometry
