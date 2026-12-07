module

public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Sites.QuasiCompact
public import ReasLib.CategoryTheory.Sites.QuasiCompact.Sheaf
import ReasLib.CategoryTheory.Sites.QuasiCompact.Sheaf.Coproduct
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable
import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Cover

/-!
# Quasi-compact sheaves and representables

This file connects quasi-compact site objects with sheafified representables,
and records the locally-surjective descent principle for quasi-compact sheaves.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u v

namespace CategoryTheory.Sheaf.IsQuasiCompactObject

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasWeakSheafify J (Type (max u v))]

/-- Quasi-compact sheaves are closed under categorical quotients. -/
instance isClosedUnderQuotients :
    ObjectProperty.IsClosedUnderQuotients
      (IsQuasiCompactObject : ObjectProperty (Sheaf J (Type (max u v)))) where
  prop_of_epi {F G} q _ hF := by
    constructor
    intro ι Gᵢ _ π hπ
    let a : ∀ i, Gᵢ i ⟶ G := fun i ↦ Limits.Sigma.ι Gᵢ i ≫ π
    let P := fun i ↦ Limits.pullback (a i) q
    let b : ∀ i, P i ⟶ F := fun i ↦ Limits.pullback.snd (a i) q
    have ha : IsLocallySurjective (Limits.Sigma.desc a) := by
      have e : Limits.Sigma.desc a = π := by
        apply Limits.Sigma.hom_ext
        intro i
        exact Limits.Sigma.ι_desc a i
      rwa [e]
    have hb := LocalSurjectivity.sigmaDesc_pullbackSnd q Gᵢ a ha
    obtain ⟨T, hT, hbT⟩ := hF.finiteSubcoproduct P (Limits.Sigma.desc b) hb
    let qT : (∐ fun t : T ↦ P t.val) ⟶ ∐ fun t : T ↦ Gᵢ t.val :=
      Limits.Sigma.map (fun t ↦ Limits.pullback.fst (a t.val) q)
    have fac : qT ≫ Limits.Sigma.descReindex Gᵢ π (Subtype.val : T → ι) =
        Limits.Sigma.descReindex P (Limits.Sigma.desc b) (Subtype.val : T → ι) ≫ q := by
      apply Limits.Sigma.hom_ext
      intro t
      simp only [Limits.Sigma.descReindex, qT, Category.assoc, Limits.Sigma.ι_map_assoc,
        Limits.Sigma.ι_comp_map'_assoc, Category.id_comp,
        Limits.Sigma.ι_desc_assoc]
      exact Limits.pullback.condition
    letI : IsLocallySurjective
        (Limits.Sigma.descReindex P (Limits.Sigma.desc b) (Subtype.val : T → ι)) := hbT
    letI : Epi (qT ≫ Limits.Sigma.descReindex Gᵢ π (Subtype.val : T → ι)) := by
      rw [fac]
      infer_instance
    letI : Epi (Limits.Sigma.descReindex Gᵢ π (Subtype.val : T → ι)) :=
      epi_of_epi qT _
    exact ⟨T, hT, (Sheaf.isLocallySurjective_iff_epi _).2 inferInstance⟩

/-- Lemma 7.17.5 (0GMP) (2): a locally surjective image of a quasi-compact sheaf of
sets is quasi-compact. -/
@[stacks 0GMP "(2)"]
theorem of_locallySurjective
    {F G : Sheaf J (Type (max u v))} (π : F ⟶ G)
    (hπ : IsLocallySurjective π) (hF : F.IsQuasiCompactObject) :
    G.IsQuasiCompactObject := by
  letI : IsLocallySurjective π := hπ
  exact ObjectProperty.prop_of_epi
    (IsQuasiCompactObject : ObjectProperty (Sheaf J (Type (max u v)))) π hF

end CategoryTheory.Sheaf.IsQuasiCompactObject

namespace CategoryTheory.GrothendieckTopology.QuasiCompactObject

open CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasWeakSheafify J (Type (max u v))]

/-- Lemma 7.17.3 (0D06): a site object is quasi-compact exactly when its
sheafified representable is quasi-compact. -/
@[stacks 0D06]
theorem sheafifiedRepresentable_iff (U : C) :
    J.QuasiCompactObject U ↔ (J.sheafifiedRepresentable U).IsQuasiCompactObject := by
  classical
  have hcomp {F G : Sheaf J (Type (max u v))} {V : C}
      (a : J.sheafifiedRepresentable V ⟶ F) (b : F ⟶ G) :
      J.sheafifiedRepresentableHomEquiv G V (a ≫ b) =
        b.hom.app (op V) (J.sheafifiedRepresentableHomEquiv F V a) := by
    change uliftYonedaEquiv
      ((sheafificationAdjunction J (Type (max u v))).homEquiv _ _ (a ≫ b)) = _
    rw [(sheafificationAdjunction J (Type (max u v))).homEquiv_naturality_right]
    exact uliftYonedaEquiv_comp _ _
  have hres {V W : C} (f : W ⟶ V) (F : Sheaf J (Type (max u v)))
      (a : J.sheafifiedRepresentable V ⟶ F) :
      J.sheafifiedRepresentableHomEquiv F W (J.sheafifiedRepresentableMap f ≫ a) =
        F.obj.map f.op (J.sheafifiedRepresentableHomEquiv F V a) := by
    change uliftYonedaEquiv
      ((sheafificationAdjunction J (Type (max u v))).homEquiv _ _
        ((presheafToSheaf J (Type (max u v))).map (uliftYoneda.map f) ≫ a)) = _
    rw [(sheafificationAdjunction J (Type (max u v))).homEquiv_naturality_left]
    exact (uliftYonedaEquiv_naturality
      ((sheafificationAdjunction J (Type (max u v))).homEquiv _ F a) f.op).symm
  constructor
  · intro hU
    constructor
    intro ι F _ π hπ
    let a : ∀ i, F i ⟶ J.sheafifiedRepresentable U := fun i ↦ Sigma.ι F i ≫ π
    let p := Sigma.desc fun i ↦ (a i).hom
    have ha : IsLocallySurjective (Sigma.desc a) := by
      have he : Sigma.desc a = π := by
        apply Sigma.hom_ext
        intro i
        exact Sigma.ι_desc a i
      rwa [he]
    letI : Presheaf.IsLocallySurjective J p :=
      (LocalSurjectivity.sigmaDesc_iff_presheaf F a).1 ha
    let t := J.sheafifiedRepresentableHomEquiv (J.sheafifiedRepresentable U) U (𝟙 _)
    let R : J.Cover U := ⟨Presheaf.imageSieve p t, Presheaf.imageSieve_mem J p t⟩
    obtain ⟨T, hT, hcover⟩ := hU R
    have hlift (r : T) : ∃ i : ι, ∃ x : (F i).obj.obj (op r.val.Y),
        (a i).hom.app _ x = (J.sheafifiedRepresentable U).obj.map r.val.f.op t := by
      obtain ⟨z, hz⟩ := r.val.hf
      let E := (evaluation Cᵒᵖ (Type (max u v))).obj (op r.val.Y)
      obtain ⟨i, x, hx⟩ := Cofan.inj_jointly_surjective_of_isColimit
        (isColimitOfHasCoproductOfPreservesColimit E (fun i ↦ (F i).obj)) z
      refine ⟨i, x, ?_⟩
      have hfac := ConcreteCategory.congr_hom
        (NatTrans.congr_app (Sigma.ι_desc (fun i ↦ (a i).hom) i) (op r.val.Y)) x
      rw [NatTrans.comp_app, types_comp_apply] at hfac
      exact hfac.symm.trans (congrArg (p.app _) hx |>.trans hz)
    choose k x hx using hlift
    let Q : Set ι := Set.range k
    have hQ : Q.Finite := by
      letI := hT.to_subtype
      exact Set.finite_range k
    let b : ∀ r : T, J.sheafifiedRepresentable r.val.Y ⟶ F (k r) :=
      fun r ↦ (J.sheafifiedRepresentableHomEquiv _ _).symm (x r)
    have hb (r : T) : b r ≫ a (k r) = J.sheafifiedRepresentableMap r.val.f := by
      apply (J.sheafifiedRepresentableHomEquiv _ _).injective
      rw [hcomp, Equiv.apply_symm_apply, hx]
      simpa only [Category.comp_id] using
        (hres r.val.f (J.sheafifiedRepresentable U) (𝟙 _)).symm
    let q : (∐ fun r : T ↦ J.sheafifiedRepresentable r.val.Y) ⟶
        ∐ fun i : Q ↦ F i.val :=
      Sigma.desc fun r ↦ b r ≫ Sigma.ι (fun i : Q ↦ F i.val) ⟨k r, Set.mem_range_self r⟩
    have hfac : q ≫ Sigma.descReindex F π (Subtype.val : Q → ι) =
        Sigma.desc (fun r : T ↦ J.sheafifiedRepresentableMap r.val.f) := by
      apply Sigma.hom_ext
      intro r
      simp only [q, Sigma.ι_desc_assoc, Category.assoc, Sigma.descReindex,
        Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_desc]
      exact hb r
    letI : IsLocallySurjective
        (Sigma.desc fun r : T ↦ J.sheafifiedRepresentableMap r.val.f) :=
      (J.isLocallySurjective_sigmaDesc_sheafifiedRepresentableMap_iff _ _).2
        ((J.ofArrows_mem_iff_isLocallySurjective_sigmaDesc_uliftYoneda_map _).1 hcover)
    letI : Epi (q ≫ Sigma.descReindex F π (Subtype.val : Q → ι)) := by
      rw [hfac]
      infer_instance
    letI : Epi (Sigma.descReindex F π (Subtype.val : Q → ι)) := epi_of_epi q _
    exact ⟨Q, hQ, (Sheaf.isLocallySurjective_iff_epi _).2 inferInstance⟩
  · intro hU R
    let F := fun r : R.Arrow ↦ J.sheafifiedRepresentable r.Y
    let π := J.sheafifiedRepresentableCoverMap R
    obtain ⟨T, hT, hπ⟩ := hU.finiteSubcoproduct F π
      (J.sheafifiedRepresentableCoverMap_isLocallySurjective R)
    have he : Sigma.descReindex F π (Subtype.val : T → R.Arrow) =
        Sigma.desc (fun r : T ↦ J.sheafifiedRepresentableMap r.val.f) := by
      apply Sigma.hom_ext
      intro r
      simp only [Sigma.descReindex, Sigma.ι_comp_map'_assoc, Category.id_comp, π,
        GrothendieckTopology.sheafifiedRepresentableCoverMap,
        Sigma.ι_desc]
    rw [he] at hπ
    refine ⟨T, hT, ?_⟩
    exact (J.ofArrows_mem_iff_isLocallySurjective_sigmaDesc_uliftYoneda_map _).2
      ((J.isLocallySurjective_sigmaDesc_sheafifiedRepresentableMap_iff _ _).1 hπ)

/-- Lemma 7.17.5 (0GMP) (1): a locally-surjective sheafified-representable map
transports quasi-compactness to its target site object. -/
@[stacks 0GMP "(1)"]
theorem of_sheafifiedRepresentableMap
    {U V : C} (f : U ⟶ V)
    (hf : IsLocallySurjective (J.sheafifiedRepresentableMap f))
    (hU : J.QuasiCompactObject U) :
    J.QuasiCompactObject V := by
  apply (sheafifiedRepresentable_iff J V).2
  exact IsQuasiCompactObject.of_locallySurjective _ hf
    ((sheafifiedRepresentable_iff J U).1 hU)

end CategoryTheory.GrothendieckTopology.QuasiCompactObject
