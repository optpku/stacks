module

public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.Refinement
import Mathlib.Tactic.CrossRefAttribute
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Augmented Cech complexes of presheaf-target hypercoverings

This leaf relates the augmentation of a presheaf-target hypercovering to degree-zero Cech
cohomology. The complex and cohomology objects themselves remain owned by
`HypercoveringOf.Cech`.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.HypercoveringOf.Cech

open Limits Opposite
open scoped Simplicial

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [HasWeakSheafify J AddCommGrpCat.{max w v}]
variable {G : Cᵒᵖ ⥤ Type (max w v)}

omit [HasWeakSheafify J AddCommGrpCat.{max w v}] in
/-- Local surjectivity detects equality of maps into a sheaf. -/
private theorem hom_ext_of_locallySurjective
    {P Q F : Cᵒᵖ ⥤ Type (max w v)} (η : P ⟶ Q)
    [Presheaf.IsLocallySurjective J η] (hF : Presheaf.IsSheaf J F)
    (f g : Q ⟶ F) (h : η ≫ f = η ≫ g) : f = g := by
  ext T x
  apply (((isSheaf_iff_isSheaf_of_type J F).mp hF).isSeparated _
    (Presheaf.imageSieve_mem J η x)).ext
  intro V k hk
  obtain ⟨p, hp⟩ := hk
  change F.map k.op (f.app T x) = F.map k.op (g.app T x)
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← hp]
  exact congrArg (fun a ↦ a.app (op V) p) h

omit [HasWeakSheafify J AddCommGrpCat.{max w v}] in
/-- A map constant on the fibres of a locally surjective map descends by sheaf gluing. -/
private theorem exists_descent_of_locallySurjective
    {P Q F : Cᵒᵖ ⥤ Type (max w v)} (η : P ⟶ Q) (g : P ⟶ F)
    [Presheaf.IsLocallySurjective J η] (hF : Presheaf.IsSheaf J F)
    (hfibre : ∀ T (x y : P.obj T), η.app T x = η.app T y →
      g.app T x = g.app T y) : ∃ f : Q ⟶ F, η ≫ f = g := by
  let family {T : Cᵒᵖ} (x : Q.obj T) :=
    (Presieve.FamilyOfElements.localPreimage η x).map g
  have hcompat {T : Cᵒᵖ} (x : Q.obj T) : (family x).Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ h
    change F.map g₁.op (g.app _ (Presheaf.localPreimage η x f₁ h₁)) =
      F.map g₂.op (g.app _ (Presheaf.localPreimage η x f₂ h₂))
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    apply hfibre
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply,
      Presheaf.app_localPreimage, Presheaf.app_localPreimage]
    simpa only [← Functor.map_comp_apply, ← op_comp] using
      congrArg (fun f ↦ Q.map f.op x) h
  let a {T : Cᵒᵖ} (x : Q.obj T) : F.obj T :=
    ((isSheaf_iff_isSheaf_of_type J F).mp hF _
      (Presheaf.imageSieve_mem J η x)).amalgamate (family x) (hcompat x)
  have ha {T : Cᵒᵖ} (x : Q.obj T) {V : C} (k : V ⟶ T.unop)
      (p : P.obj (op V)) (hp : η.app _ p = Q.map k.op x) :
      F.map k.op (a x) = g.app _ p := by
    have h := Presieve.IsSheafFor.valid_glue
      ((isSheaf_iff_isSheaf_of_type J F).mp hF _ (Presheaf.imageSieve_mem J η x))
      (hcompat x) k ⟨p, hp⟩
    change F.map k.op (a x) = g.app _ (Presheaf.localPreimage η x k ⟨p, hp⟩) at h
    rw [h]
    apply hfibre
    exact (Presheaf.app_localPreimage η x k ⟨p, hp⟩).trans hp.symm
  have hn {T V : Cᵒᵖ} (f : T ⟶ V) (x : Q.obj T) :
      F.map f (a x) = a (Q.map f x) := by
    apply (((isSheaf_iff_isSheaf_of_type J F).mp hF).isSeparated _
      (Presheaf.imageSieve_mem J η (Q.map f x))).ext
    intro W k hk
    obtain ⟨p, hp⟩ := hk
    rw [← Functor.map_comp_apply]
    change F.map (k ≫ f.unop).op (a x) = _
    rw [ha x (k ≫ f.unop) p (by
      simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using hp)]
    exact (ha (Q.map f x) k p hp).symm
  refine ⟨{ app := fun T ↦ TypeCat.ofHom a
            naturality := fun T V f ↦ by ext x; exact (hn f x).symm }, ?_⟩
  ext T p
  change a (η.app T p) = g.app T p
  simpa using ha (η.app T p) (𝟙 T.unop) p (by simp)

omit [HasWeakSheafify J AddCommGrpCat.{max w v}] in
/-- The two locally surjective matching maps give the expected coequalizer on maps to a
sheaf. Higher matching maps are not needed for this assertion. -/
private theorem exists_augmentation_descent
    (K : HypercoveringOf J G) {F : Cᵒᵖ ⥤ Type (max w v)}
    (hF : Presheaf.IsSheaf J F)
    (g : (hypercoveringPresheaf K.simplicial).obj (op ⦋0⦌) ⟶ F)
    (hg : (hypercoveringPresheaf K.simplicial).δ 0 ≫ g =
      (hypercoveringPresheaf K.simplicial).δ 1 ≫ g) :
    ∃ f : G ⟶ F, K.zeroMap ≫ f = g := by
  letI hzero : Presheaf.IsLocallySurjective J K.zeroMap := K.isLocalHypercover.zero
  letI hone : Presheaf.IsLocallySurjective J K.oneMap := K.isLocalHypercover.one
  apply exists_descent_of_locallySurjective K.zeroMap g hF
  have hpb : pullback.fst K.zeroMap K.zeroMap ≫ g =
      pullback.snd K.zeroMap K.zeroMap ≫ g := by
    apply hom_ext_of_locallySurjective K.oneMap hF
    change K.augmentedPresheaf.oneMap ≫
        (pullback.fst K.augmentedPresheaf.zeroMap K.augmentedPresheaf.zeroMap ≫ g) =
      K.augmentedPresheaf.oneMap ≫
        (pullback.snd K.augmentedPresheaf.zeroMap K.augmentedPresheaf.zeroMap ≫ g)
    rw [← Category.assoc, ← Category.assoc, SimplicialObject.Augmented.oneMap_fst,
      SimplicialObject.Augmented.oneMap_snd]
    exact hg
  intro T x y hxy
  let E := (evaluation Cᵒᵖ (Type (max w v))).obj T
  let hc := isLimitOfHasPullbackOfPreservesLimit E K.zeroMap K.zeroMap
  let e := PullbackCone.IsLimit.equivPullbackObj hc
  let z := e.symm ⟨(x, y), hxy⟩
  have hx : (pullback.fst K.zeroMap K.zeroMap).app T z = x :=
    PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst hc _
  have hy : (pullback.snd K.zeroMap K.zeroMap).app T z = y :=
    PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd hc _
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, hx, hy] using
    congrArg (fun a ↦ a.app T z) hpb

/-- The composite free-abelian/sheafification adjunction, on underlying sets of morphisms. -/
private def sectionsEquiv (P : Cᵒᵖ ⥤ Type (max w v))
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    (J.freeAbelianSheaf P ⟶ I) ≃
      (P ⟶ I.obj ⋙ CategoryTheory.forget AddCommGrpCat.{max w v}) :=
  ((sheafificationAdjunction J AddCommGrpCat.{max w v}).homEquiv
    (FreeAbelianPresheaf.obj P) I).trans
      ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv P I.obj)

set_option backward.isDefEq.respectTransparency false in
private theorem sectionsEquiv_naturality {P Q : Cᵒᵖ ⥤ Type (max w v)}
    (f : P ⟶ Q) (I : Sheaf J AddCommGrpCat.{max w v})
    (g : J.freeAbelianSheaf Q ⟶ I) :
    sectionsEquiv P I (J.freeAbelianSheafFunctor.map f ≫ g) =
      f ≫ sectionsEquiv Q I g := by
  have h₁ := (sheafificationAdjunction J AddCommGrpCat.{max w v}).homEquiv_naturality_left
    (FreeAbelianPresheaf.map f) g
  have h₂ := (AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv_naturality_left f
    (((sheafificationAdjunction J AddCommGrpCat.{max w v}).homEquiv
      (FreeAbelianPresheaf.obj Q) I) g)
  exact (congrArg ((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv P I.obj) h₁).trans h₂

/-- Sections of a type-valued presheaf with coefficients in an abelian sheaf, represented by
morphisms from its free abelian sheafification. -/
abbrev targetSections (G : Cᵒᵖ ⥤ Type (max w v))
    (I : Sheaf J AddCommGrpCat.{max w v}) : AddCommGrpCat.{max u v w} :=
  (sectionsFunctor I).obj (op G)

/-- Target sections are morphisms from the free abelian sheaf on the target presheaf. -/
theorem targetSections_eq (G : Cᵒᵖ ⥤ Type (max w v))
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    targetSections G I = ((J.freeAbelianSheaf G : Sheaf J AddCommGrpCat.{max w v}) ⟶ I) := rfl

/-- The degree-zero cochain map induced contravariantly by the hypercovering augmentation. -/
abbrev augmentationMap (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    targetSections G I ⟶ (complex K I).X 0 :=
  (sectionsFunctor I).map K.zeroMap.op

/-- A degree-one face induces a coface map from degree zero to degree one in the sections
complex. -/
abbrev faceMap (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) (i : Fin 2) :
    (complex K I).X 0 ⟶ (complex K I).X 1 :=
  (sectionsFunctor I).map
    (Limits.FormalCoproduct.toPresheaf.map (K.simplicial.δ i)).op

set_option backward.isDefEq.respectTransparency false in
/-- The augmented degree-zero map equalizes the two degree-one coface maps. -/
theorem augmentationMap_condition (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    augmentationMap K I ≫ faceMap K I 0 =
      augmentationMap K I ≫ faceMap K I 1 := by
  have h (i : Fin 2) :
      FormalCoproduct.toPresheaf.map (K.simplicial.δ i) ≫ K.zeroMap =
        K.augmentation.app (op ⦋1⦌) := by
    have hn := K.augmentation.naturality (SimplexCategory.δ i).op
    change FormalCoproduct.toPresheaf.map (K.simplicial.δ i) ≫ K.zeroMap =
      K.augmentation.app (op ⦋1⦌) ≫ 𝟙 G at hn
    exact hn.trans (Category.comp_id _)
  change (sectionsFunctor I).map K.zeroMap.op ≫
      (sectionsFunctor I).map (FormalCoproduct.toPresheaf.map (K.simplicial.δ 0)).op =
    (sectionsFunctor I).map K.zeroMap.op ≫
      (sectionsFunctor I).map (FormalCoproduct.toPresheaf.map (K.simplicial.δ 1)).op
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (sectionsFunctor I).map
  apply Quiver.Hom.unop_inj
  exact (h 0).trans (h 1).symm

/-- The canonical fork from target sections to the two degree-one coface maps. -/
def zeroFork (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    Fork (faceMap K I 0) (faceMap K I 1) :=
  Fork.ofι (augmentationMap K I) (augmentationMap_condition K I)

/-- The leg of `zeroFork` is the map induced by the hypercovering augmentation. -/
@[simp]
theorem zeroFork_ι (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    (zeroFork K I).ι = augmentationMap K I := rfl

/-- The canonical degree-zero fork satisfies the two-coface equalizer relation. -/
theorem zeroFork_condition (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    (zeroFork K I).ι ≫ faceMap K I 0 =
      (zeroFork K I).ι ≫ faceMap K I 1 :=
  (zeroFork K I).condition

set_option backward.isDefEq.respectTransparency false in
/-- In degree zero the alternating differential is the difference of the two cofaces. -/
theorem complex_d_zero (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    (complex K I).d 0 1 = faceMap K I 0 - faceMap K I 1 := by
  change AlgebraicTopology.AlternatingCofaceMapComplex.objD
    ((hypercoveringPresheaf K.simplicial).rightOp ⋙ sectionsFunctor I) 0 = _
  rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  change (1 : ℤ) • faceMap K I 0 + (-1 : ℤ) • faceMap K I 1 = _
  simp only [one_zsmul, neg_one_zsmul, sub_eq_add_neg]

/-- The actual augmentation takes target sections to zero-cocycles. -/
theorem augmentationMap_d (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    augmentationMap K I ≫ (complex K I).d 0 1 = 0 := by
  rw [complex_d_zero, Preadditive.comp_sub, augmentationMap_condition, sub_self]

/-- The lift of the actual augmentation to zero-cocycles, using the kernel universal property.
No choice of a comparison isomorphism enters this map. -/
def augmentationCyclesMap (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    targetSections G I ⟶ (complex K I).cycles 0 :=
  (complex K I).liftCycles (augmentationMap K I) 1 (by simp) (augmentationMap_d K I)

@[simp, reassoc]
theorem augmentationCyclesMap_iCycles (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    augmentationCyclesMap K I ≫ (complex K I).iCycles 0 = augmentationMap K I := by
  apply HomologicalComplex.liftCycles_i

/-- The canonical map from target sections to H⁰ is augmentation followed by passage from
zero-cocycles to cohomology classes. It is defined before any invertibility assertion. -/
def augmentationCohomologyMap (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    targetSections G I ⟶ cohomology K I 0 :=
  augmentationCyclesMap K I ≫ (complex K I).homologyπ 0

/-- Recovering a representative of the augmented class gives the original augmentation.
The inverse used here is mathlib's proved cycles-to-H⁰ isomorphism for an ℕ-cochain complex. -/
@[simp, reassoc]
theorem augmentationCohomologyMap_representative (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    augmentationCohomologyMap K I ≫ (complex K I).isoHomologyπ₀.inv ≫
      (complex K I).iCycles 0 = augmentationMap K I := by
  change (augmentationCyclesMap K I ≫ (complex K I).isoHomologyπ₀.hom) ≫
    (complex K I).isoHomologyπ₀.inv ≫ (complex K I).iCycles 0 = _
  rw [Category.assoc, Iso.hom_inv_id_assoc, augmentationCyclesMap_iCycles]

/-- The matching and sheaf-gluing assertion: the specified augmentation induces an
isomorphism on H⁰. Only local surjectivity in degrees zero and one is needed mathematically.
The proof descends matching zero-cocycles along `K.zeroMap`, using the local lifts of
`K.oneMap` to check overlap compatibility. -/
theorem augmentationCohomologyMap_isIso (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    IsIso (augmentationCohomologyMap K I) := by
  let P := (hypercoveringPresheaf K.simplicial).obj (op ⦋0⦌)
  have hF : Presheaf.IsSheaf J (I.obj ⋙ CategoryTheory.forget AddCommGrpCat.{max w v}) :=
    ((sheafForget J).obj I).property
  letI hzero : Presheaf.IsLocallySurjective J K.zeroMap := K.isLocalHypercover.zero
  have hbij : Function.Bijective (augmentationCyclesMap K I) := by
    constructor
    · intro x y hxy
      have h : augmentationMap K I x = augmentationMap K I y := by
        have h' := congrArg ((complex K I).iCycles 0) hxy
        simpa only [← ConcreteCategory.comp_apply, augmentationCyclesMap_iCycles] using h'
      apply (sectionsEquiv G I).injective
      apply hom_ext_of_locallySurjective K.zeroMap hF
      rw [← sectionsEquiv_naturality, ← sectionsEquiv_naturality]
      exact congrArg (sectionsEquiv P I) h
    · intro z
      let a : J.freeAbelianSheaf P ⟶ I := (complex K I).iCycles 0 z
      have hd : J.freeAbelianSheafFunctor.map
          ((hypercoveringPresheaf K.simplicial).δ 0) ≫ a =
          J.freeAbelianSheafFunctor.map
          ((hypercoveringPresheaf K.simplicial).δ 1) ≫ a := by
        have h := ConcreteCategory.congr_hom ((complex K I).iCycles_d 0 1) z
        rw [complex_d_zero] at h
        change faceMap K I 0 a - faceMap K I 1 a = 0 at h
        exact sub_eq_zero.mp h
      have hg : (hypercoveringPresheaf K.simplicial).δ 0 ≫ sectionsEquiv P I a =
          (hypercoveringPresheaf K.simplicial).δ 1 ≫ sectionsEquiv P I a := by
        rw [← sectionsEquiv_naturality, ← sectionsEquiv_naturality]
        exact congrArg (sectionsEquiv _ I) hd
      obtain ⟨b, hb⟩ := exists_augmentation_descent K hF (sectionsEquiv P I a) hg
      refine ⟨(sectionsEquiv G I).symm b, ?_⟩
      apply (AddCommGrpCat.mono_iff_injective ((complex K I).iCycles 0)).mp inferInstance
      change (augmentationCyclesMap K I ≫ (complex K I).iCycles 0)
        ((sectionsEquiv G I).symm b) = a
      rw [augmentationCyclesMap_iCycles]
      apply (sectionsEquiv P I).injective
      change sectionsEquiv P I (J.freeAbelianSheafFunctor.map K.zeroMap ≫ _) = _
      rw [sectionsEquiv_naturality, Equiv.apply_symm_apply]
      exact hb
  haveI : Mono (augmentationCyclesMap K I) :=
    (AddCommGrpCat.mono_iff_injective _).mpr hbij.injective
  haveI : Epi (augmentationCyclesMap K I) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr hbij.surjective
  haveI : IsIso (augmentationCyclesMap K I) := isIso_of_mono_of_epi _
  change IsIso (augmentationCyclesMap K I ≫ (complex K I).homologyπ 0)
  exact IsIso.comp_isIso' (by infer_instance)
    (inferInstanceAs (IsIso (complex K I).isoHomologyπ₀.hom))

/-- The H⁰ identification with target sections, with direction fixed by the actual
augmentation. Its inverse is the specified map, rather than an arbitrary isomorphism. -/
def cohomologyZeroIsoTargetSections (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    cohomology K I 0 ≅ targetSections G I :=
  letI := augmentationCohomologyMap_isIso K I
  (asIso (augmentationCohomologyMap K I)).symm

@[simp]
theorem cohomologyZeroIsoTargetSections_inv (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    (cohomologyZeroIsoTargetSections K I).inv = augmentationCohomologyMap K I := rfl

/-- The inverse of the H⁰ identification represents exactly the actual augmentation. -/
@[simp, reassoc]
theorem cohomologyZeroIsoTargetSections_inv_representative (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    (cohomologyZeroIsoTargetSections K I).inv ≫ (complex K I).isoHomologyπ₀.inv ≫
      (complex K I).iCycles 0 = augmentationMap K I :=
  augmentationCohomologyMap_representative K I

/-- Lemma 25.6.2 [stacks 09VV]: degree-zero Cech cohomology of a hypercovering of a presheaf is
canonically isomorphic to the sections of that presheaf. -/
@[stacks 09VV "degree-zero presheaf-target hypercovering Cech cohomology"]
theorem cohomology_zero_isomorphic_targetSections
    (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    IsIsomorphic (cohomology K I 0) (targetSections G I) :=
  ⟨cohomologyZeroIsoTargetSections K I⟩

end CategoryTheory.HypercoveringOf.Cech

/- The fork and the forward augmentation-to-H⁰ map are explicit. The inverse H⁰ identification
is the unique inverse of that map; its invertibility is proved by local matching and sheaf gluing. -/
