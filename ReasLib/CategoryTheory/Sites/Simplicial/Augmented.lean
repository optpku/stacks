module

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Over
public import ReasLib.CategoryTheory.Sites.Simplicial.Homology
public import ReasLib.CategoryTheory.Sites.Simplicial.Augmented.Homology.LocalCech
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Exactness
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.Tactic.CrossRefAttribute
import ReasLib.AlgebraicTopology.SimplicialSet.Homotopy.Coskeletal

/-!
# Augmented simplicial presheaves

This leaf owns the degree-zero, degree-one, and higher matching maps associated to an
augmentation, together with the induced degree-zero homology comparison.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open AlgebraicTopology
open Limits
open Opposite
open SimplicialObject
open scoped Simplicial

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
section WeakSheafification

variable [HasWeakSheafify J AddCommGrpCat.{max w v}]

namespace SimplicialPresheaf.Homology

set_option backward.isDefEq.respectTransparency false in
/-- An explicit extra degeneracy contracts the actual free abelian sheaf complex in
positive degrees. Only weak sheafification is needed, including for the homology data
required by `ExactAt`. -/
theorem weak_exactAt_of_extraDegeneracy
    (A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type (max w v)))
    (ed : SimplicialObject.Augmented.ExtraDegeneracy A) {p : ℕ} (hp : 0 < p) :
    ((weakComplexFunctor J).obj A.left).ExactAt p := by
  cases p with
  | zero => exact (Nat.not_lt_zero _ hp).elim
  | succ n =>
      letI : HasZeroObject (Sheaf J AddCommGrpCat.{max w v}) :=
        hasZeroObject_of_hasTerminal_object
      let e := (ed.map J.freeAbelianSheafFunctor).homotopyEquiv
      let H := e.homotopyHomInvId.symm.toShortComplex (n + 1)
      apply ShortComplex.exact_of_contracting_identity _ H.h₁ H.h₂
      have hz : ((HomologicalComplex.shortComplexFunctor _ _ (n + 1)).map
          (e.hom ≫ e.inv)).τ₂ = 0 := by
        change (AlternatingFaceMapComplex.ε.app _).f (n + 1) ≫ _ = 0
        rw [AlternatingFaceMapComplex.ε_app_f_succ, zero_comp]
      have h := H.comm₂
      simpa only [Functor.map_id, ShortComplex.id_τ₂, hz, add_zero, zero_add, add_comm] using h.symm

namespace CechNerve

/-- The split Čech base case under weak sheafification, using the given section to
construct the extra degeneracy. No section is chosen from an unproved existence claim. -/
theorem weak_exactAt_of_splitEpi
    {P Q : Cᵒᵖ ⥤ Type (max w v)} (φ : P ⟶ Q) (s : SplitEpi φ)
    {p : ℕ} (hp : 0 < p) :
    ((weakComplexFunctor J).obj (Arrow.mk φ).cechNerve).ExactAt p :=
  weak_exactAt_of_extraDegeneracy J (Arrow.mk φ).augmentedCechNerve
    (Arrow.AugmentedCechNerve.extraDegeneracy (Arrow.mk φ) s) hp

/-- A locally surjective map of presheaves has locally acyclic augmented Čech
nerve in every positive degree.  The finite-support lifting and the
restriction-compatible prepend operators are supplied by
`SimplicialPresheaf.Homology.LocalCech`; the remaining descent from these
sectionwise local primitives to exactness of the weakly sheafified complex is
the dedicated weak exactness bridge.

This interface deliberately assumes only weak sheafification and local
surjectivity.  In particular, it does not choose a global section of `φ` and
does not depend on the strong sheafification theorem `succ_isZero` below. -/
theorem weak_exactAt_of_locallySurjective
    {ℱ 𝒢 : Cᵒᵖ ⥤ Type (max w v)}
    (φ : ℱ ⟶ 𝒢) [Presheaf.IsLocallySurjective J φ]
    {p : ℕ} (hp : 0 < p) :
    ((weakComplexFunctor J).obj (Arrow.mk φ).cechNerve).ExactAt p := by
  cases p with
  | zero => exact (Nat.not_lt_zero _ hp).elim
  | succ n => exact LocalCech.exactAt_succ J φ n

omit [HasWeakSheafify J AddCommGrpCat.{max w v}] in
/-- Positive Čech exactness in the site-sized coefficient universe. The proof
uses the proved local primitives and the local equality criterion for the
canonical unit, without the general weak-sheafification proof obligation. -/
theorem weak_exactAt_of_locallySurjective_siteSized
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    {ℱ 𝒢 : Cᵒᵖ ⥤ Type (max u v)}
    (φ : ℱ ⟶ 𝒢) [Presheaf.IsLocallySurjective J φ]
    {p : ℕ} (hp : 0 < p) :
    ((weakComplexFunctor J).obj (Arrow.mk φ).cechNerve).ExactAt p := by
  letI : HasZeroObject (Sheaf J AddCommGrpCat.{max u v}) :=
    hasZeroObject_of_hasTerminal_object
  cases p with
  | zero => exact (Nat.not_lt_zero _ hp).elim
  | succ n =>
      change (LocalCech.complex J φ).ExactAt (n + 1)
      apply (HomologicalComplex.exactAt_iff' (LocalCech.complex J φ)
        (n + 2) (n + 1) n (by simp) (by simp)).2
      let S := (LocalCech.presheafComplex φ).sc' (n + 2) (n + 1) n
      have hS := LocalCech.presheafComplex_locallyExact J φ n
      -- The site-sized concrete sheafification supplies homology. Prove the
      -- local descent here so this interface also works with older owners
      -- which do not yet expose the site-sized local-exactness bridge.
      have h : (Sheafification.LocalExactness.sheafified J S).Exact := by
        letI : HasSheafify J AddCommGrpCat.{max u v} := inferInstance
        letI := Presheaf.isLocallyInjective_toSheafify' J S.X₃
        letI := J.abelian_toSheafify_isLocallySurjective S.X₂
        apply ShortComplex.exact_of_isSectionwiseLocallyExact
        intro U s hs
        let T := Sheafification.LocalExactness.sheafified J S
        have hcover : Presheaf.imageSieve T.f.hom s ∈ J U := by
          apply J.transitive (Presheaf.imageSieve_mem J (toSheafify J S.X₂) s)
          intro V f hf
          obtain ⟨a, ha⟩ := hf
          have hga : (toSheafify J S.X₃).app (op V) (S.g.app (op V) a) = 0 := by
            calc
              _ = T.g.hom.app (op V) ((toSheafify J S.X₂).app (op V) a) :=
                ConcreteCategory.congr_hom
                  (congr_app (Sheafification.LocalExactness.unit_g J S) (op V)) a
              _ = T.g.hom.app (op V) (T.X₂.obj.map f.op s) := congrArg _ ha
              _ = T.X₃.obj.map f.op (T.g.hom.app (op U) s) :=
                NatTrans.naturality_apply T.g.hom f.op s
              _ = 0 := by rw [hs]; exact map_zero _
          have hzero := Presheaf.equalizerSieve_mem J (toSheafify J S.X₃)
            (S.g.app (op V) a) 0 (by simpa only [map_zero] using hga)
          apply J.transitive hzero
          intro W i hi
          have hai : S.g.app (op W) (S.X₂.map i.op a) = 0 := by
            rw [NatTrans.naturality_apply S.g i.op a]
            exact hi.trans (map_zero _)
          apply J.superset_covering _ (hS W (S.X₂.map i.op a) hai)
          intro Z k hk
          obtain ⟨t, ht⟩ := hk
          refine ⟨(toSheafify J S.X₁).app (op Z) t, ?_⟩
          change T.f.hom.app (op Z) ((toSheafify J S.X₁).app (op Z) t) =
            T.X₂.obj.map ((k ≫ i) ≫ f).op s
          calc
            _ = (toSheafify J S.X₂).app (op Z) (S.f.app (op Z) t) :=
              (ConcreteCategory.congr_hom
                (congr_app (Sheafification.LocalExactness.unit_f J S) (op Z)) t).symm
            _ = (toSheafify J S.X₂).app (op Z) (S.X₂.map k.op (S.X₂.map i.op a)) :=
              congrArg _ ht
            _ = T.X₂.obj.map k.op (T.X₂.obj.map i.op
                ((toSheafify J S.X₂).app (op V) a)) := by
              rw [NatTrans.naturality_apply (toSheafify J S.X₂) k.op,
                NatTrans.naturality_apply (toSheafify J S.X₂) i.op]
              rfl
            _ = T.X₂.obj.map k.op (T.X₂.obj.map i.op (T.X₂.obj.map f.op s)) := by
              rw [ha]
              rfl
            _ = _ := by simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
        refine ⟨⟨Presheaf.imageSieve T.f.hom s, hcover⟩, ?_⟩
        intro I
        exact I.hf
      apply ShortComplex.exact_of_iso (S₁ := Sheafification.LocalExactness.sheafified J
        ((LocalCech.presheafComplex φ).sc' (n + 2) (n + 1) n)) _ h
      refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
      · change 𝟙 _ ≫ (LocalCech.complex J φ).d (n + 2) (n + 1) =
          (presheafToSheaf J AddCommGrpCat).map
            ((LocalCech.presheafComplex φ).d (n + 2) (n + 1)) ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id]
        exact (LocalCech.sheafified_d J φ (n + 1)).symm
      · change 𝟙 _ ≫ (LocalCech.complex J φ).d (n + 1) n =
          (presheafToSheaf J AddCommGrpCat).map
            ((LocalCech.presheafComplex φ).d (n + 1) n) ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id]
        exact (LocalCech.sheafified_d J φ n).symm

end CechNerve

end SimplicialPresheaf.Homology

end WeakSheafification

variable [HasSheafify J AddCommGrpCat.{max w v}]
variable {K : SimplicialObject (Cᵒᵖ ⥤ Type (max w v))}
variable {𝒢 : Cᵒᵖ ⥤ Type (max w v)}

namespace SimplicialPresheaf.Homology

/-- The degree-zero homology map induced by an augmentation of a simplicial presheaf. -/
@[stacks 01GC "augmentation map"]
noncomputable abbrev augmentationMap
    (A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type (max w v))) :
    (functor.{w, v, u} J 0).obj A.left ⟶ J.freeAbelianSheaf.{max w v, v, u} A.right :=
  (functor.{w, v, u} J 0).map A.hom ≫ (constZeroIsoApp.{w, v, u} J A.right).hom

/-- The augmentation map is homology in degree zero followed by the constant-object natural
isomorphism. -/
@[simp]
theorem augmentationMap_def
    (A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type (max w v))) :
    augmentationMap.{w, v, u} J A =
      (functor.{w, v, u} J 0).map A.hom ≫ (constZeroIsoApp.{w, v, u} J A.right).hom := rfl

omit [HasSheafify J AddCommGrpCat] in
set_option backward.isDefEq.respectTransparency false in
private theorem freeAbelianMap_isIso_of_locallySurjective_mono
    [HasWeakSheafify J AddCommGrpCat.{max w v}]
    {P Q : Cᵒᵖ ⥤ Type (max w v)} (g : P ⟶ Q)
    [Mono g] [Presheaf.IsLocallySurjective J g] : IsIso (J.freeAbelianSheafFunctor.{max w v, v, u}.map g) := by
  let S := Subfunctor.range g
  have hS : S.sheafify J = ⊤ :=
    (Presheaf.isLocallySurjective_iff_range_sheafify_eq_top' J g).mp inferInstance
  haveI : IsIso (S.sheafify J).ι := (Subfunctor.eq_top_iff_isIso _).mp hS
  have hW : J.W S.ι := by
    intro R hR
    have hR' := (isSheaf_iff_isSheaf_of_type J R).mp hR
    constructor
    · intro a b hab
      apply (cancel_epi (S.sheafify J).ι).mp
      apply S.to_sheafify_lift_unique hR'
      simpa only [← Category.assoc, Subfunctor.homOfLe_ι] using hab
    · intro a
      refine ⟨inv (S.sheafify J).ι ≫ S.sheafifyLift a hR', ?_⟩
      change S.ι ≫ (inv (S.sheafify J).ι ≫ S.sheafifyLift a hR') = a
      rw [← Subfunctor.homOfLe_ι (S.le_sheafify J), Category.assoc,
        IsIso.hom_inv_id_assoc]
      exact S.to_sheafifyLift a hR'
  have hι : IsIso (J.freeAbelianSheafFunctor.{max w v, v, u}.map S.ι) :=
    J.W_isInvertedBy_whiskeringRight_presheafToSheaf AddCommGrpCat.free _ hW
  rw [← Subfunctor.toRange_ι g, Functor.map_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem quasiIso_of_section_and_homotopy
    {X Y : SimplicialObject (Type w)} (f : X ⟶ Y) (s : Y ⟶ X)
    (hs : s ≫ f = 𝟙 Y) (H : SimplicialObject.Homotopy (f ≫ s) (𝟙 X)) :
    QuasiIso ((alternatingFaceMapComplex AddCommGrpCat.{w}).map
      (Functor.whiskerRight f AddCommGrpCat.free)) := by
  let F := (SimplicialObject.whiskering (Type w) AddCommGrpCat.{w}).obj AddCommGrpCat.free
  let G := F ⋙ alternatingFaceMapComplex AddCommGrpCat.{w}
  let e : HomotopyEquiv (G.obj X) (G.obj Y) :=
    { hom := G.map f
      inv := G.map s
      homotopyHomInvId := by
        have h := (H.whiskerRight AddCommGrpCat.free).toChainHomotopy
        change _root_.Homotopy (G.map (f ≫ s)) (G.map (𝟙 X)) at h
        simpa only [Functor.map_comp, Functor.map_id] using h
      homotopyInvHomId := _root_.Homotopy.ofEq (by rw [← G.map_comp, hs, G.map_id]) }
  exact e.quasiIso_hom

end SimplicialPresheaf.Homology

namespace SimplicialPresheaf.Homology.CechNerve

section Sections

variable {P Q : Cᵒᵖ ⥤ Type (max w v)} (p : P ⟶ Q) (U : Cᵒᵖ)

private noncomputable abbrev evalFunctor := (evaluation Cᵒᵖ (Type (max w v))).obj U

private abbrev wideCospan {D : Type*} [Category* D] {A B : D} (f : A ⟶ B) (m : ℕ) :=
  WidePullbackShape.wideCospan B (fun _ : Fin (m + 1) ↦ A) (fun _ ↦ f)

private def sectionCospanIso (m : ℕ) :
    wideCospan p m ⋙ evalFunctor U ≅
      WidePullbackShape.wideCospan (Q.obj U) (fun _ : Fin (m + 1) ↦ P.obj U)
        (fun _ ↦ p.app U) :=
  WidePullbackShape.diagramIsoWideCospan (wideCospan p m ⋙ evalFunctor U)

set_option backward.isDefEq.respectTransparency false in
/-- The sectionwise Čech comparison is the comparison of the defining wide pullbacks. -/
private noncomputable def sectionIsoApp (Δ : SimplexCategoryᵒᵖ) :
    (evalFunctor U).obj ((Arrow.mk p).cechNerve.obj Δ) ≅
      (Arrow.mk (p.app U)).cechNerve.obj Δ :=
  preservesLimitIso (evalFunctor U) (wideCospan p Δ.unop.len) ≪≫
    HasLimit.isoOfNatIso (sectionCospanIso p U Δ.unop.len)

set_option backward.isDefEq.respectTransparency false in
private theorem sectionIsoApp_π (Δ : SimplexCategoryᵒᵖ) (i : Fin (Δ.unop.len + 1)) :
    (sectionIsoApp p U Δ).hom ≫ WidePullback.π (fun _ ↦ p.app U) i =
      (WidePullback.π (fun _ ↦ p) i).app U := by
  change ((_ ≫ (HasLimit.isoOfNatIso (sectionCospanIso p U Δ.unop.len)).hom) ≫
    limit.π (wideCospan (p.app U) Δ.unop.len) (some i)) = _
  rw [Category.assoc, HasLimit.isoOfNatIso_hom_π, ← Category.assoc, preservesLimitIso_hom_π]
  change (WidePullback.π (fun _ ↦ p) i).app U ≫ 𝟙 _ = _
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
private theorem sectionIsoApp_base (Δ : SimplexCategoryᵒᵖ) :
    (sectionIsoApp p U Δ).hom ≫
        WidePullback.base (J := Fin (Δ.unop.len + 1)) (fun _ ↦ p.app U) =
      (WidePullback.base (J := Fin (Δ.unop.len + 1)) (fun _ ↦ p)).app U := by
  change ((_ ≫ (HasLimit.isoOfNatIso (sectionCospanIso p U Δ.unop.len)).hom) ≫
    limit.π (wideCospan (p.app U) Δ.unop.len) none) = _
  rw [Category.assoc, HasLimit.isoOfNatIso_hom_π, ← Category.assoc, preservesLimitIso_hom_π]
  change (WidePullback.base (J := Fin (Δ.unop.len + 1)) (fun _ ↦ p)).app U ≫ 𝟙 _ = _
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
private noncomputable def sectionIso :
    (Arrow.mk p).cechNerve ⋙ evalFunctor U ≅ (Arrow.mk (p.app U)).cechNerve :=
  NatIso.ofComponents (sectionIsoApp p U) (fun {Δ Δ'} α ↦ by
    apply WidePullback.hom_ext
    · intro i
      simp only [Category.assoc]
      change ((Arrow.mk p).cechNerve.map α).app U ≫ (sectionIsoApp p U Δ').hom ≫
          WidePullback.π (fun _ ↦ p.app U) i =
        (sectionIsoApp p U Δ).hom ≫ (Arrow.mk (p.app U)).cechNerve.map α ≫
          WidePullback.π (fun _ ↦ p.app U) i
      have h₁ : (Arrow.mk p).cechNerve.map α ≫ WidePullback.π (fun _ ↦ p) i =
          WidePullback.π (fun _ ↦ p) (α.unop.toOrderHom i) := WidePullback.lift_π ..
      have h₂ : (Arrow.mk (p.app U)).cechNerve.map α ≫ WidePullback.π (fun _ ↦ p.app U) i =
          WidePullback.π (fun _ ↦ p.app U) (α.unop.toOrderHom i) := WidePullback.lift_π ..
      rw [sectionIsoApp_π, h₂, sectionIsoApp_π, ← NatTrans.comp_app, h₁]
    · simp only [Category.assoc]
      change ((Arrow.mk p).cechNerve.map α).app U ≫ (sectionIsoApp p U Δ').hom ≫
          WidePullback.base (J := Fin (Δ'.unop.len + 1)) (fun _ ↦ p.app U) =
        (sectionIsoApp p U Δ).hom ≫ (Arrow.mk (p.app U)).cechNerve.map α ≫
          WidePullback.base (J := Fin (Δ'.unop.len + 1)) (fun _ ↦ p.app U)
      have h₁ : (Arrow.mk p).cechNerve.map α ≫
          WidePullback.base (J := Fin (Δ'.unop.len + 1)) (fun _ ↦ p) =
          WidePullback.base (J := Fin (Δ.unop.len + 1)) (fun _ ↦ p) := WidePullback.lift_base ..
      have h₂ : (Arrow.mk (p.app U)).cechNerve.map α ≫
          WidePullback.base (J := Fin (Δ'.unop.len + 1)) (fun _ ↦ p.app U) =
          WidePullback.base (J := Fin (Δ.unop.len + 1)) (fun _ ↦ p.app U) := WidePullback.lift_base ..
      rw [sectionIsoApp_base, h₂, sectionIsoApp_base, ← NatTrans.comp_app, h₁])

set_option backward.isDefEq.respectTransparency false in
private theorem quasiIso_augmentation_of_surjective
    (hp : ∀ U : Cᵒᵖ, Function.Surjective (p.app U)) :
    QuasiIso ((complexFunctor.{w, v, u} J).map (Arrow.mk p).augmentedCechNerve.hom) := by
  apply quasiIso_of_sections
  intro U
  let B := (Arrow.mk (p.app U)).augmentedCechNerve
  let s : SplitEpi (p.app U) :=
    { section_ := TypeCat.ofHom (fun x ↦ (hp U x).choose)
      id := by
        ext x
        exact (hp U x).choose_spec }
  let ed := Arrow.AugmentedCechNerve.extraDegeneracy (Arrow.mk (p.app U)) s
  have hB := quasiIso_of_section_and_homotopy B.hom ed.section_
    ed.section_comp_hom ed.homotopy
  have hfac : NatTrans.flipApp (Arrow.mk p).augmentedCechNerve.hom U =
      (sectionIso p U).hom ≫ B.hom := by
    apply NatTrans.ext
    funext Δ
    exact (sectionIsoApp_base p U Δ).symm
  rw [hfac, Functor.whiskerRight_comp, Functor.map_comp]
  infer_instance

end Sections

variable {P Q : Cᵒᵖ ⥤ Type (max w v)} (φ : P ⟶ Q)

/-- The comparison from the surjection onto the image to the original arrow. -/
private def rangeArrow : Arrow.mk (Subfunctor.toRange φ) ⟶ Arrow.mk φ :=
  Arrow.homMk (𝟙 _) (Subfunctor.range φ).ι (Category.id_comp φ)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_cechNerve_range :
    IsIso (Arrow.mapCechNerve (rangeArrow φ)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Δ
  let p := Subfunctor.toRange φ
  let q := (Subfunctor.range φ).ι
  let π (i : Fin (Δ.unop.len + 1)) := WidePullback.π (fun _ ↦ φ) i
  let b := π 0 ≫ p
  have hb (i : Fin (Δ.unop.len + 1)) : π i ≫ p = b := by
    apply (cancel_mono q).mp
    simp [b, π, p, q]
  let k : (Arrow.mk φ).cechNerve.obj Δ ⟶ (Arrow.mk p).cechNerve.obj Δ :=
    WidePullback.lift b π hb
  let h := (Arrow.mapCechNerve (rangeArrow φ)).app Δ
  have hπ (i : Fin (Δ.unop.len + 1)) :
      h ≫ π i = WidePullback.π (fun _ ↦ p) i := by
    change WidePullback.lift (WidePullback.base (J := Fin (Δ.unop.len + 1))
      (fun _ ↦ p) ≫ q) (fun j ↦ WidePullback.π (fun _ ↦ p) j ≫ 𝟙 P) _ ≫ π i = _
    rw [show _ ≫ π i = WidePullback.π (fun _ ↦ p) i ≫ 𝟙 P from WidePullback.lift_π ..]
    exact Category.comp_id _
  have kπ (i : Fin (Δ.unop.len + 1)) :
      k ≫ WidePullback.π (fun _ ↦ p) i = π i := WidePullback.lift_π ..
  have ext₁ {X : Cᵒᵖ ⥤ Type (max w v)} {a b : X ⟶ (Arrow.mk p).cechNerve.obj Δ}
      (eq : ∀ i : Fin (Δ.unop.len + 1), a ≫ WidePullback.π (fun _ ↦ p) i =
        b ≫ WidePullback.π (fun _ ↦ p) i) : a = b := by
    apply WidePullback.hom_ext _ _ _ eq
    change a ≫ WidePullback.base (J := Fin (Δ.unop.len + 1)) (fun _ ↦ p) =
      b ≫ WidePullback.base (fun _ ↦ p)
    rw [← WidePullback.π_arrow (fun _ ↦ p) (0 : Fin (Δ.unop.len + 1)),
      ← Category.assoc, ← Category.assoc, eq]
  have ext₂ {X : Cᵒᵖ ⥤ Type (max w v)} {a b : X ⟶ (Arrow.mk φ).cechNerve.obj Δ}
      (eq : ∀ i : Fin (Δ.unop.len + 1), a ≫ π i = b ≫ π i) : a = b := by
    apply WidePullback.hom_ext _ _ _ eq
    change a ≫ WidePullback.base (J := Fin (Δ.unop.len + 1)) (fun _ ↦ φ) =
      b ≫ WidePullback.base (fun _ ↦ φ)
    rw [← WidePullback.π_arrow (fun _ ↦ φ) (0 : Fin (Δ.unop.len + 1)),
      ← Category.assoc, ← Category.assoc, eq]
  change IsIso h
  refine ⟨⟨k, ext₁ (fun i ↦ ?_), ext₂ (fun i ↦ ?_)⟩⟩
  · rw [Category.assoc, kπ, hπ, Category.id_comp]
  · rw [Category.assoc, hπ, kπ, Category.id_comp]

private theorem range_augmentation_quasiIso :
    QuasiIso ((complexFunctor.{w, v, u} J).map (Arrow.mk (Subfunctor.toRange φ)).augmentedCechNerve.hom) := by
  apply quasiIso_augmentation_of_surjective
  intro U x
  obtain ⟨y, hy⟩ := x.prop
  exact ⟨y, Subtype.ext hy⟩

/-- Lemma 25.4.2 (1): a locally surjective map of presheaves has acyclic positive-degree
homology in its augmented Cech nerve. -/
@[stacks 01GC "positive degrees"]
theorem succ_isZero
    {ℱ 𝒢 : Cᵒᵖ ⥤ Type (max w v)}
    (φ : ℱ ⟶ 𝒢) [Presheaf.IsLocallySurjective J φ] (n : ℕ) :
    IsZero ((functor.{w, v, u} J (n + 1)).obj (Arrow.mk φ).cechNerve) := by
  let A := (Arrow.mk (Subfunctor.toRange φ)).augmentedCechNerve
  let H := functor.{w, v, u} J (n + 1)
  letI : QuasiIso ((complexFunctor.{w, v, u} J).map A.hom) := range_augmentation_quasiIso J φ
  have hA : IsIso (H.map A.hom) :=
    inferInstanceAs (IsIso (HomologicalComplex.homologyMap
      ((complexFunctor.{w, v, u} J).map A.hom) (n + 1)))
  haveI := isIso_cechNerve_range φ
  exact (const_succ_isZero J A.right n).of_iso
    ((H.mapIso (asIso (Arrow.mapCechNerve (rangeArrow φ)))).symm ≪≫
      @asIso _ _ _ _ (H.map A.hom) hA)

/-- Lemma 25.4.2 (2): the degree-zero homology map for the augmented Cech nerve of a locally
surjective presheaf map is an isomorphism. -/
@[stacks 01GC "degree zero"]
theorem augmentationMap_isIso
    {ℱ 𝒢 : Cᵒᵖ ⥤ Type (max w v)}
    (φ : ℱ ⟶ 𝒢) [Presheaf.IsLocallySurjective J φ] :
    IsIso (augmentationMap.{w, v, u} J (Arrow.mk φ).augmentedCechNerve) := by
  let A := (Arrow.mk (Subfunctor.toRange φ)).augmentedCechNerve
  let B := (Arrow.mk φ).augmentedCechNerve
  let g := Arrow.mapCechNerve (rangeArrow φ)
  let q := (Subfunctor.range φ).ι
  let H := functor.{w, v, u} J 0
  letI : QuasiIso ((complexFunctor.{w, v, u} J).map A.hom) := range_augmentation_quasiIso J φ
  have hA : IsIso (H.map A.hom) :=
    inferInstanceAs (IsIso (HomologicalComplex.homologyMap ((complexFunctor.{w, v, u} J).map A.hom) 0))
  haveI : Presheaf.IsLocallySurjective J q :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac J (Subfunctor.toRange_ι φ)
  have hq : IsIso (J.freeAbelianSheafFunctor.{max w v, v, u}.map q) :=
    freeAbelianMap_isIso_of_locallySurjective_mono J q
  haveI : IsIso g := isIso_cechNerve_range φ
  have comm : g ≫ B.hom = A.hom ≫ (SimplicialObject.const _).map q :=
    (Arrow.mapAugmentedCechNerve (rangeArrow φ)).w
  have fac : H.map g ≫ augmentationMap.{w, v, u} J B =
      augmentationMap.{w, v, u} J A ≫ J.freeAbelianSheafFunctor.{max w v, v, u}.map q := by
    change H.map g ≫ (H.map B.hom ≫ (constZeroIsoApp.{w, v, u} J B.right).hom) =
      (H.map A.hom ≫ (constZeroIsoApp.{w, v, u} J A.right).hom) ≫ J.freeAbelianSheafFunctor.{max w v, v, u}.map q
    calc
      _ = H.map (g ≫ B.hom) ≫ (constZeroIsoApp.{w, v, u} J B.right).hom := by
        rw [H.map_comp, Category.assoc]
      _ = H.map (A.hom ≫ (SimplicialObject.const _).map q) ≫
          (constZeroIsoApp.{w, v, u} J B.right).hom :=
        congrArg (fun k ↦ H.map k ≫ (constZeroIsoApp.{w, v, u} J B.right).hom) comm
      _ = _ := by
        have hn : H.map ((SimplicialObject.const _).map q) ≫
            (constZeroIsoApp.{w, v, u} J B.right).hom =
            (constZeroIsoApp.{w, v, u} J A.right).hom ≫ J.freeAbelianSheafFunctor.{max w v, v, u}.map q :=
          constZeroIsoApp_naturality.{w, v, u} J q
        rw [H.map_comp, Category.assoc]
        calc
          _ = H.map A.hom ≫
              ((constZeroIsoApp.{w, v, u} J A.right).hom ≫ J.freeAbelianSheafFunctor.{max w v, v, u}.map q) :=
            congrArg (fun k ↦ H.map A.hom ≫ k) hn
          _ = _ := (Category.assoc _ _ _).symm
  have hcomp : IsIso (augmentationMap.{w, v, u} J A ≫ J.freeAbelianSheafFunctor.{max w v, v, u}.map q) :=
    IsIso.comp_isIso' (IsIso.comp_isIso' hA (constZeroIsoApp.{w, v, u} J A.right).isIso_hom) hq
  exact (isIso_comp_left_iff (H.map g) (augmentationMap.{w, v, u} J B)).mp (fac ▸ hcomp)

end SimplicialPresheaf.Homology.CechNerve

namespace SimplicialPresheaf.Homology.Comparison

set_option backward.isDefEq.respectTransparency false in
private theorem truncation_map_injective {X Y : SSet.{w}} (n : ℕ) [Y.IsCoskeletal n] :
    Function.Injective (fun f : X ⟶ Y ↦ (SSet.truncation n).map f) := by
  intro a b h
  exact Y.hom_ext_of_isRightKanExtension (𝟙 _) a b (by
    change (SSet.truncation n).map a ≫ 𝟙 _ = (SSet.truncation n).map b ≫ 𝟙 _
    simpa only [Category.comp_id] using h)

set_option backward.isDefEq.respectTransparency false in
private theorem boundaryLift {P Q : SSet.{w}} (p : P ⟶ Q) (n : ℕ)
    [P.IsCoskeletal n] [Q.IsCoskeletal n]
    (hbelow : ∀ j < n, Function.Bijective (p.app (op ⦋j⦌)))
    (hn : Function.Surjective (p.app (op ⦋n⦌))) :
    SSet.modelCategoryQuillen.I.rlp p := by
  rintro A B j ⟨m⟩
  refine ⟨?_⟩
  intro a b sq
  by_cases hm : m ≤ n
  · have hsurj : Function.Surjective (p.app (op ⦋m⦌)) := by
      rcases hm.lt_or_eq with h | rfl
      · exact (hbelow m h).surjective
      · exact hn
    obtain ⟨x, hx⟩ := hsurj (SSet.yonedaEquiv b)
    let l : (Δ[m] : SSet.{w}) ⟶ P := SSet.yonedaEquiv.symm x
    have hl : l ≫ p = b := by
      change SSet.yonedaEquiv.symm x ≫ p = b
      rw [SSet.yonedaEquiv_symm_comp, hx, Equiv.symm_apply_apply]
    refine CommSq.HasLift.mk' ⟨l, ?_, hl⟩
    cases m with
    | zero => exact SSet.boundary.hom_ext₀
    | succ m =>
      apply SSet.boundary.hom_ext
      intro j
      apply SSet.yonedaEquiv.injective
      apply (hbelow m (by omega)).injective
      simp only [← SSet.yonedaEquiv_comp, Category.assoc]
      rw [hl, ← sq.w]
  · let T := SSet.truncation.{w} n
    let j := (SSet.boundary.{w} m).ι
    let tj := T.map j
    haveI : IsIso tj := by
      rw [NatTrans.isIso_iff_isIso_app]
      rintro ⟨⟨⟨d⟩, hd⟩⟩
      change d ≤ n at hd
      rw [isIso_iff_bijective]
      refine ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
      change x ∈ (SSet.boundary m).obj (op ⦋d⦌)
      rw [SSet.boundary_obj_eq_univ d m (by omega)]
      exact Set.mem_univ _
    let I := (SimplexCategory.Truncated.inclusion n).op
    letI : P.IsRightKanExtension (L := I) (𝟙 (I ⋙ P)) :=
      SimplicialObject.IsCoskeletal.isRightKanExtension (X := P) (n := n)
    let l := P.liftOfIsRightKanExtension (L := I) (𝟙 (I ⋙ P)) (Δ[m] : SSet.{w})
      (inv tj ≫ T.map a)
    have hl : T.map l = inv tj ≫ T.map a := by
      have h := P.liftOfIsRightKanExtension_fac (L := I) (𝟙 (I ⋙ P)) (Δ[m] : SSet.{w})
        (inv tj ≫ T.map a)
      change T.map l ≫ 𝟙 _ = _ at h
      simpa only [Category.comp_id] using h
    refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
    · apply truncation_map_injective n
      change T.map (j ≫ l) = T.map a
      rw [T.map_comp, hl, IsIso.hom_inv_id_assoc]
    · apply truncation_map_injective n
      change T.map (l ≫ p) = T.map b
      rw [T.map_comp, hl, Category.assoc, ← T.map_comp, sq.w, T.map_comp,
        IsIso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A map of coskeletal simplicial sets lifts a diagram as soon as its top-dimensional
simplices lift. The pullback keeps every face and degeneracy relation; its coskeleton
reduces the construction to the boundary lifting property. -/
private theorem exists_lift_of_coskeletal_diagram {X Y A : SSet.{w}}
    (p : X ⟶ Y) (n : ℕ) [X.IsCoskeletal n] [Y.IsCoskeletal n]
    (hbelow : ∀ j < n, Function.Bijective (p.app (op ⦋j⦌)))
    (g : A ⟶ Y)
    (hn : ∀ a : A.obj (op ⦋n⦌), ∃ x, p.app (op ⦋n⦌) x = g.app (op ⦋n⦌) a) :
    ∃ l : A ⟶ X, l ≫ p = g := by
  let B : SSet.{w} :=
    { obj := fun j ↦ {z : A.obj j × X.obj j // p.app j z.2 = g.app j z.1}
      map := fun {j k} α ↦ ↾fun z ↦
        ⟨(A.map α z.1.1, X.map α z.1.2), by
          calc
            p.app k (X.map α z.1.2) = Y.map α (p.app j z.1.2) :=
              ConcreteCategory.congr_hom (p.naturality α) z.1.2
            _ = Y.map α (g.app j z.1.1) := congrArg (Y.map α) z.2
            _ = g.app k (A.map α z.1.1) :=
              (ConcreteCategory.congr_hom (g.naturality α) z.1.1).symm⟩
      map_id := by intro j; ext z <;> simp
      map_comp := by intro j k m α β; ext z <;> simp }
  let q : B ⟶ A := { app := fun _ ↦ ↾fun z ↦ z.1.1 }
  let e : B ⟶ X := { app := fun _ ↦ ↾fun z ↦ z.1.2 }
  have he : e ≫ p = q ≫ g := by ext j z; exact z.2
  have hqsurj (j : ℕ) (hj : j ≤ n) : Function.Surjective (q.app (op ⦋j⦌)) := by
    intro a
    obtain ⟨x, hx⟩ : ∃ x, p.app (op ⦋j⦌) x = g.app (op ⦋j⦌) a := by
      rcases hj.lt_or_eq with hj | rfl
      · exact (hbelow j hj).surjective _
      · exact hn a
    exact ⟨⟨(a, x), hx⟩, rfl⟩
  have hqinj (j : ℕ) (hj : j < n) : Function.Injective (q.app (op ⦋j⦌)) := by
    intro a b hab
    apply Subtype.ext
    apply Prod.ext hab
    apply (hbelow j hj).injective
    exact a.2.trans ((congrArg (g.app (op ⦋j⦌)) hab).trans b.2.symm)
  let T := SSet.truncation.{w} n
  let R := SimplicialObject.Truncated.cosk (C := Type w) n
  let c := SimplicialObject.coskAdj (C := Type w) n
  let r := R.map (T.map q)
  -- Prove coskeletality here from the adjunction, without using the admitted
  -- library instance for coskeleta.
  have hcosk (Z : SSet.{w}) : (R.obj (T.obj Z)).IsCoskeletal n := by
    apply (isCoskeletal_iff_isIso _ n).mpr
    have ht := c.right_triangle_components (T.obj Z)
    have hη : c.unit.app (R.obj (T.obj Z)) = inv (R.map (c.counit.app (T.obj Z))) := by
      apply (cancel_mono (R.map (c.counit.app (T.obj Z)))).mp
      rw [IsIso.inv_hom_id]
      exact ht
    rw [hη]
    infer_instance
  letI := hcosk B
  letI := hcosk A
  have hε (Z : SSet.{w}) (j : (SimplexCategory.Truncated n)ᵒᵖ) :
      Function.Bijective ((c.counit.app (T.obj Z)).app j) :=
    (isIso_iff_bijective _).mp inferInstance
  have hcoord (j : (SimplexCategory.Truncated n)ᵒᵖ)
      (x : (R.obj (T.obj B)).obj ((SimplexCategory.Truncated.inclusion n).op.obj j)) :
      (c.counit.app (T.obj A)).app j (r.app _ x) =
        q.app _ ((c.counit.app (T.obj B)).app j x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (c.counit_naturality (T.map q)) j) x
  have hrsurj (j : ℕ) (hj : j ≤ n) : Function.Surjective (r.app (op ⦋j⦌)) := by
    let d : (SimplexCategory.Truncated n)ᵒᵖ := op ⟨⦋j⦌, hj⟩
    intro a
    obtain ⟨b, hb⟩ := hqsurj j hj ((c.counit.app (T.obj A)).app d a)
    obtain ⟨x, hx⟩ := (hε B d).surjective b
    refine ⟨x, (hε A d).injective ?_⟩
    exact (hcoord d x).trans ((congrArg (q.app (op ⦋j⦌)) hx).trans hb)
  have hrinj (j : ℕ) (hj : j < n) : Function.Injective (r.app (op ⦋j⦌)) := by
    let d : (SimplexCategory.Truncated n)ᵒᵖ := op ⟨⦋j⦌, hj.le⟩
    intro a b hab
    apply (hε B d).injective
    apply hqinj j hj
    exact (hcoord d a).symm.trans
      ((congrArg ((c.counit.app (T.obj A)).app d) hab).trans (hcoord d b))
  have hr := boundaryLift r n (fun j hj ↦ ⟨hrinj j hj, hrsurj j hj.le⟩)
    (hrsurj n le_rfl)
  have hr' : (MorphismProperty.monomorphisms SSet.{w}).rlp r :=
    SSet.rlp_monomorphisms.symm.le r hr
  have sq : CommSq (initial.to (R.obj (T.obj B)))
      (initial.to (R.obj (T.obj A))) r (𝟙 _) := ⟨initial.hom_ext _ _⟩
  obtain ⟨⟨s, -, hs⟩⟩ := (hr' (initial.to (R.obj (T.obj A)))
    (MorphismProperty.monomorphisms.infer_property _)).sq_hasLift sq
  refine ⟨c.unit.app A ≫ s ≫ R.map (T.map e) ≫ inv (c.unit.app X), ?_⟩
  apply (cancel_mono (c.unit.app Y)).mp
  simp only [Category.assoc, ← c.unit_naturality p, IsIso.inv_hom_id_assoc]
  change c.unit.app A ≫ s ≫ R.map (T.map e) ≫ R.map (T.map p) = g ≫ c.unit.app Y
  rw [← R.map_comp, ← T.map_comp, he, T.map_comp, R.map_comp]
  change c.unit.app A ≫ s ≫ r ≫ R.map (T.map g) = g ≫ c.unit.app Y
  rw [← Category.assoc s, hs, Category.id_comp]
  exact c.unit_naturality g

set_option backward.isDefEq.respectTransparency false in
private theorem quasiIso_of_coskeletal_sections {X Y : SSet.{w}} (p : X ⟶ Y) (n : ℕ)
    [X.IsCoskeletal n] [Y.IsCoskeletal n]
    (hbelow : ∀ j < n, Function.Bijective (p.app (op ⦋j⦌)))
    (hn : Function.Surjective (p.app (op ⦋n⦌))) :
    QuasiIso ((alternatingFaceMapComplex AddCommGrpCat.{w}).map
      (Functor.whiskerRight p AddCommGrpCat.free)) := by
  have hp : (MorphismProperty.monomorphisms SSet.{w}).rlp p :=
    SSet.rlp_monomorphisms.symm.le p (boundaryLift p n hbelow hn)
  have hsq : CommSq (initial.to X) (initial.to Y) p (𝟙 Y) :=
    ⟨initial.hom_ext _ _⟩
  obtain ⟨⟨s, -, hs⟩⟩ := (hp (initial.to Y) (MorphismProperty.monomorphisms.infer_property _)
    ).sq_hasLift hsq
  have h : ∀ j < n, (p ≫ s).app (op ⦋j⦌) = (𝟙 X : X ⟶ X).app (op ⦋j⦌) := by
    intro j hj
    apply ConcreteCategory.hom_ext
    intro x
    apply (hbelow j hj).injective
    have hp' : (p ≫ s) ≫ p = p := by rw [Category.assoc, hs, Category.comp_id]
    simpa using ConcreteCategory.congr_hom (NatTrans.congr_app hp' (op ⦋j⦌)) x
  exact quasiIso_of_section_and_homotopy p s hs
    (SSet.Homotopy.coskeletal.ofEqBelow h).toSimplicialObjectHomotopy

section FiniteLimits

variable {D : Type} [SmallCategory D]
variable {F G : D ⥤ Cᵒᵖ ⥤ Type (max w v)}

set_option backward.isDefEq.respectTransparency false in
private theorem eq_of_limit_projections {c : Cone F} (hc : IsLimit c) {U : Cᵒᵖ}
    {x y : c.pt.obj U} (h : ∀ j, (c.π.app j).app U x = (c.π.app j).app U y) :
    x = y := by
  let E := (evaluation Cᵒᵖ (Type (max w v))).obj U
  apply (Types.isLimitEquivSections (isLimitOfPreserves E hc)).injective
  exact Functor.sections_ext_iff.mpr h

omit [HasSheafify J AddCommGrpCat] in
set_option backward.isDefEq.respectTransparency false in
/-- A finite limit of locally surjective inclusions is locally surjective. On the common
covering sieve, injectivity makes the lifted coordinates compatible. -/
private theorem limit_injective_locallySurjective [Finite D]
    (τ : F ⟶ G)
    (hinj : ∀ j U, Function.Injective ((τ.app j).app U))
    (hsurj : ∀ j, Presheaf.IsLocallySurjective J (τ.app j))
    {c₁ : Cone F} {c₂ : Cone G} (h₁ : IsLimit c₁) (h₂ : IsLimit c₂)
    (f : c₁.pt ⟶ c₂.pt)
    (comm : ∀ j, f ≫ c₂.π.app j = c₁.π.app j ≫ τ.app j) :
    (∀ U, Function.Injective (f.app U)) ∧ Presheaf.IsLocallySurjective J f := by
  have hcomp (j : D) (U : Cᵒᵖ) (x : c₁.pt.obj U) :
      (c₂.π.app j).app U (f.app U x) = (τ.app j).app U ((c₁.π.app j).app U x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (comm j) U) x
  constructor
  · intro U x y hxy
    apply eq_of_limit_projections h₁
    intro j
    apply hinj j U
    rw [← hcomp, ← hcomp, hxy]
  · classical
    letI := Fintype.ofFinite D
    constructor
    intro U x
    let S (j : D) := Presheaf.imageSieve (τ.app j) ((c₂.π.app j).app (op U) x)
    have hS (s : Finset D) : s.inf S ∈ J U := by
      induction s using Finset.induction_on with
      | empty => simpa using J.top_mem U
      | insert j s hj ih =>
        rw [Finset.inf_insert]
        exact J.intersection_covering (hsurj j |>.imageSieve_mem _) ih
    apply J.superset_covering _ (hS Finset.univ)
    intro V g hg
    let E := (evaluation Cᵒᵖ (Type (max w v))).obj (op V)
    let x' := c₂.pt.map g.op x
    have hex (j : D) : ∃ y : (F.obj j).obj (op V),
        (τ.app j).app (op V) y = (c₂.π.app j).app (op V) x' := by
      have hj : S j g := Finset.inf_le (f := S) (Finset.mem_univ j) _ hg
      change ∃ y : (F.obj j).obj (op V), (τ.app j).app (op V) y =
        (G.obj j).map g.op ((c₂.π.app j).app (op U) x) at hj
      rw [← NatTrans.naturality_apply (c₂.π.app j)] at hj
      exact hj
    choose y hy using hex
    have hcompat : y ∈ (F ⋙ E).sections := by
      intro j k a
      apply hinj k (op V)
      calc
        (τ.app k).app (op V) ((F.map a).app (op V) (y j)) =
            (G.map a).app (op V) ((τ.app j).app (op V) (y j)) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (τ.naturality a) (op V)) (y j)
        _ = (G.map a).app (op V) ((c₂.π.app j).app (op V) x') :=
          congrArg ((G.map a).app (op V)) (hy j)
        _ = (c₂.π.app k).app (op V) x' :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (c₂.w a) (op V)) x'
        _ = (τ.app k).app (op V) (y k) := (hy k).symm
    let e := Types.isLimitEquivSections (isLimitOfPreserves E h₁)
    let z := e.symm ⟨y, hcompat⟩
    refine ⟨z, ?_⟩
    change f.app (op V) z = x'
    apply eq_of_limit_projections h₂
    intro j
    rw [hcomp]
    have hz : (c₁.π.app j).app (op V) z = y j :=
      Types.isLimitEquivSections_symm_apply (isLimitOfPreserves E h₁) ⟨y, hcompat⟩ j
    rw [hz, hy]

end FiniteLimits

section Range

variable {D : Type*} [Category* D]
variable {F G : D ⥤ Cᵒᵖ ⥤ Type (max w v)} (τ : F ⟶ G)

/-- Take the range in the product of the two indexing categories, so that restriction in
either variable preserves it. -/
private def rangeDiagram : D ⥤ Cᵒᵖ ⥤ Type (max w v) :=
  Functor.curry.obj (Subfunctor.range (Functor.uncurry.map τ)).toFunctor

private def toRangeDiagram : F ⟶ rangeDiagram τ :=
  (Functor.currying.unitIso.app F).hom ≫ Functor.curry.map (Subfunctor.toRange (Functor.uncurry.map τ))

private def rangeDiagramι : rangeDiagram τ ⟶ G :=
  Functor.curry.map (Subfunctor.range (Functor.uncurry.map τ)).ι ≫
    (Functor.currying.unitIso.app G).inv

private theorem rangeDiagram_fac : toRangeDiagram τ ≫ rangeDiagramι τ = τ := by
  ext j U x
  rfl

private theorem rangeDiagram_injective (j : D) (U : Cᵒᵖ) :
    Function.Injective (((rangeDiagramι τ).app j).app U) :=
  Subtype.val_injective

private theorem toRangeDiagram_surjective (j : D) (U : Cᵒᵖ) :
    Function.Surjective (((toRangeDiagram τ).app j).app U) := by
  intro x
  obtain ⟨y, hy⟩ := x.prop
  exact ⟨y, Subtype.ext hy⟩

end Range

set_option backward.isDefEq.respectTransparency false in
private theorem isCoskeletal_eval (X : SimplicialObject (Cᵒᵖ ⥤ Type (max w v)))
    (n : ℕ) [X.IsCoskeletal n] (U : Cᵒᵖ) :
    SimplicialObject.IsCoskeletal (X ⋙ (evaluation Cᵒᵖ (Type (max w v))).obj U) n := by
  let T := (SimplexCategory.Truncated.inclusion n).op
  let E := (evaluation Cᵒᵖ (Type (max w v))).obj U
  have h := Functor.PreservesRightKanExtension.preserves (G := E) (L := T)
    (F := T ⋙ X) X (𝟙 (T ⋙ X))
  have hh : (Functor.associator T X E).inv ≫ Functor.whiskerRight (𝟙 (T ⋙ X)) E =
      𝟙 (T ⋙ X ⋙ E) := by
    apply NatTrans.ext
    funext j
    change 𝟙 _ ≫ E.map (𝟙 _) = 𝟙 _
    simp
  rw [hh] at h
  exact ⟨h⟩

omit [HasSheafify J AddCommGrpCat] in
set_option backward.isDefEq.respectTransparency false in
/-- The sectionwise-surjective factor of coskeleton comparison transports
sectionwise exactness to the actual weakly sheafified source complex.
The comparison chain map is the one induced by the specified simplicial map
`f`; this is a restricted interface and does not assume target exactness in
the general local-surjective comparison. -/
theorem weak_exactAt_of_coskeletal_sectionwise_surjective
    [HasWeakSheafify J AddCommGrpCat.{max w v}]
    {L K : SimplicialObject (Cᵒᵖ ⥤ Type (max w v))}
    (f : L ⟶ K) (n p : ℕ)
    (hbelow : ∀ j < n, IsIso (f.app (op ⦋j⦌)))
    (hSurj : ∀ U : Cᵒᵖ, Function.Surjective ((f.app (op ⦋n⦌)).app U))
    (hL : L.IsCoskeletal n) (hK : K.IsCoskeletal n)
    (hExact : ∀ U : Cᵒᵖ,
      ((alternatingFaceMapComplex AddCommGrpCat.{max w v}).obj
        ((K ⋙ (evaluation Cᵒᵖ (Type (max w v))).obj U) ⋙
          AddCommGrpCat.free)).ExactAt p) :
    ((weakComplexFunctor J).obj L).ExactAt p := by
  apply SimplicialPresheaf.Homology.weak_exactAt_of_sections_exact J L p
  intro U
  letI := hL
  letI := hK
  letI : QuasiIso ((alternatingFaceMapComplex AddCommGrpCat.{max w v}).map
      (Functor.whiskerRight (NatTrans.flipApp f U) AddCommGrpCat.free)) := by
    refine @quasiIso_of_coskeletal_sections _ _ (NatTrans.flipApp f U) n
      (isCoskeletal_eval L n U) (isCoskeletal_eval K n U) ?_ (hSurj U)
    intro j hj
    letI := hbelow j hj
    change Function.Bijective ((f.app (op ⦋j⦌)).app U)
    exact (isIso_iff_bijective ((f.app (op ⦋j⦌)).app U)).mp inferInstance
  exact (exactAt_iff_of_quasiIsoAt
    ((alternatingFaceMapComplex AddCommGrpCat.{max w v}).map
      (Functor.whiskerRight (NatTrans.flipApp f U) AddCommGrpCat.free)) p).mpr (hExact U)

omit [HasSheafify J AddCommGrpCat] in
set_option backward.isDefEq.respectTransparency false in
/-- Compatible local lifting of a finite simplicial diagram through the original map `f`.
Only the nondegenerate `n`-simplices of the diagram must be finite. A common
covering sieve lifts those simplices; lower degrees and degenerate simplices
are transported by the given isomorphisms. A pullback retains every face and
degeneracy relation; the coskeleton universal property extends the lift in
every higher degree. In particular the
composite is the restriction of the entire given diagram, not just its vertices.

This includes finitely generated simplicial subobjects (and finite truncated diagrams
after taking their coskeleton). No sheafification, monomorphism or sectionwise
surjectivity assumption is needed. -/
theorem locally_lift_finite_diagram
    {L K : SimplicialObject (Cᵒᵖ ⥤ Type (max w v))}
    (f : L ⟶ K) (n : ℕ)
    (hbelow : ∀ j < n, IsIso (f.app (op ⦋j⦌)))
    (hSurj : Presheaf.IsLocallySurjective J (f.app (op ⦋n⦌)))
    (hL : L.IsCoskeletal n) (hK : K.IsCoskeletal n)
    (A : SSet.{max w v}) [Finite (A.nonDegenerate n)]
    (U : C) (g : A ⟶ K.flip.obj (op U)) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ (V : C) (a : V ⟶ U), S a →
      ∃ l : A ⟶ L.flip.obj (op V),
        l ≫ NatTrans.flipApp f (op V) = g ≫ K.flip.map a.op := by
  classical
  letI := hSurj
  letI := hL
  letI := hK
  letI := Fintype.ofFinite (A.nonDegenerate n)
  let S (x : A.nonDegenerate n) :=
    Presheaf.imageSieve (f.app (op ⦋n⦌)) (g.app (op ⦋n⦌) x.1)
  have hS (t : Finset (A.nonDegenerate n)) : t.inf S ∈ J U := by
    induction t using Finset.induction_on with
    | empty => simpa using J.top_mem U
    | insert x t hx ih =>
      rw [Finset.inf_insert]
      exact J.intersection_covering (hSurj.imageSieve_mem _) ih
  refine ⟨Finset.univ.inf S, hS Finset.univ, ?_⟩
  intro V a ha
  letI : SimplicialObject.IsCoskeletal (L.flip.obj (op V)) n := isCoskeletal_eval L n (op V)
  letI : SimplicialObject.IsCoskeletal (K.flip.obj (op V)) n := isCoskeletal_eval K n (op V)
  apply exists_lift_of_coskeletal_diagram (NatTrans.flipApp f (op V)) n
    (fun j hj ↦ ?_) (g ≫ K.flip.map a.op) (fun x ↦ ?_)
  · letI := hbelow j hj
    exact (isIso_iff_bijective ((f.app (op ⦋j⦌)).app (op V))).mp inferInstance
  · by_cases hx : x ∈ A.nonDegenerate n
    · exact Finset.inf_le (f := S) (Finset.mem_univ ⟨x, hx⟩) a ha
    · have hx' : x ∈ A.degenerate n :=
        (A.mem_degenerate_iff_notMem_nonDegenerate x).mpr hx
      obtain ⟨m, hm, α, y, rfl⟩ := hx'
      letI := hbelow m hm
      let p := NatTrans.flipApp f (op V)
      let b := g ≫ K.flip.map a.op
      obtain ⟨z, hz⟩ := ((isIso_iff_bijective ((f.app (op ⦋m⦌)).app (op V))).mp
        inferInstance).surjective (b.app (op ⦋m⦌) y)
      refine ⟨(L.flip.obj (op V)).map α.op z, ?_⟩
      calc
        p.app (op ⦋n⦌) ((L.flip.obj (op V)).map α.op z) =
            (K.flip.obj (op V)).map α.op (p.app (op ⦋m⦌) z) :=
          ConcreteCategory.congr_hom (p.naturality α.op) z
        _ = (K.flip.obj (op V)).map α.op (b.app (op ⦋m⦌) y) :=
          congrArg ((K.flip.obj (op V)).map α.op) hz
        _ = b.app (op ⦋n⦌) (A.map α.op y) :=
          (ConcreteCategory.congr_hom (b.naturality α.op) y).symm

omit [HasSheafify J AddCommGrpCat] in
set_option backward.isDefEq.respectTransparency false in
/-- In every degree where `f` is invertible, any lift is the canonical transport
by its inverse. Applied below `n`, this also determines the degenerate simplices
in degree `n` by naturality of the lift. -/
theorem lift_app_eq_inv
    {L K : SimplicialObject (Cᵒᵖ ⥤ Type (max w v))}
    (f : L ⟶ K) (A : SSet.{max w v}) (U V : C) (a : V ⟶ U)
    (g : A ⟶ K.flip.obj (op U)) (l : A ⟶ L.flip.obj (op V))
    (hl : l ≫ NatTrans.flipApp f (op V) = g ≫ K.flip.map a.op)
    (j : ℕ) [IsIso (f.app (op ⦋j⦌))] :
    l.app (op ⦋j⦌) =
      (g ≫ K.flip.map a.op).app (op ⦋j⦌) ≫ inv ((f.app (op ⦋j⦌)).app (op V)) := by
  have h : l.app (op ⦋j⦌) ≫ (f.app (op ⦋j⦌)).app (op V) =
      (g ≫ K.flip.map a.op).app (op ⦋j⦌) := NatTrans.congr_app hl (op ⦋j⦌)
  rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

omit [HasSheafify J AddCommGrpCat] in
/-- The finite-subobject form of `locally_lift_finite_diagram`. The last equality
identifies the composite with `f` with the original inclusion after restriction. -/
theorem locally_lift_finite_subcomplex
    {L K : SimplicialObject (Cᵒᵖ ⥤ Type (max w v))}
    (f : L ⟶ K) (n : ℕ)
    (hbelow : ∀ j < n, IsIso (f.app (op ⦋j⦌)))
    (hSurj : Presheaf.IsLocallySurjective J (f.app (op ⦋n⦌)))
    (hL : L.IsCoskeletal n) (hK : K.IsCoskeletal n)
    (U : C) (A : SSet.Subcomplex (K.flip.obj (op U))) [SSet.Finite A.toSSet] :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ (V : C) (a : V ⟶ U), S a →
      ∃ l : A.toSSet ⟶ L.flip.obj (op V),
        l ≫ NatTrans.flipApp f (op V) = A.ι ≫ K.flip.map a.op :=
  locally_lift_finite_diagram J f n hbelow hSurj hL hK A.toSSet U A.ι

omit [HasSheafify J AddCommGrpCat] in
/-- Applying free abelianization and the alternating-face construction to a
finite local lift preserves its actual commutative triangle.  This is the
chain-map equation used when the lifted finite support is a cycle or a
boundary; it is independent of any exactness assertion on the target. -/
theorem finite_lift_chain_map_comm
    {A X Y : SSet.{max w v}} (p : X ⟶ Y) (q : A ⟶ Y) (l : A ⟶ X)
    (hl : l ≫ p = q) :
    (alternatingFaceMapComplex AddCommGrpCat.{max w v}).map
          (Functor.whiskerRight l AddCommGrpCat.free) ≫
        (alternatingFaceMapComplex AddCommGrpCat.{max w v}).map
          (Functor.whiskerRight p AddCommGrpCat.free) =
      (alternatingFaceMapComplex AddCommGrpCat.{max w v}).map
        (Functor.whiskerRight q AddCommGrpCat.free) := by
  rw [← Functor.map_comp, ← Functor.whiskerRight_comp]
  rw [hl]

omit [HasSheafify J AddCommGrpCat] in
/-- A finite chain supported in a finite simplicial subobject has a local
chain lift.  The input `hz` records the actual finite-support factorization;
the conclusion is the restriction equation for the original simplicial map,
so no sectionwise surjectivity or target exactness is assumed. -/
theorem locally_lift_finite_chain
    {L K : SimplicialObject (Cᵒᵖ ⥤ Type (max w v))}
    (f : L ⟶ K) (n : ℕ)
    (hbelow : ∀ j < n, IsIso (f.app (op ⦋j⦌)))
    (hSurj : Presheaf.IsLocallySurjective J (f.app (op ⦋n⦌)))
    (hL : L.IsCoskeletal n) (hK : K.IsCoskeletal n)
    (U : C) (A : SSet.Subcomplex (K.flip.obj (op U))) [SSet.Finite A.toSSet]
    (p : ℕ)
    (zA : FreeAbelianGroup (A.toSSet.obj (op ⦋p⦌)))
    (z : FreeAbelianGroup ((K.flip.obj (op U)).obj (op ⦋p⦌)))
    (hz : FreeAbelianGroup.map (A.ι.app (op ⦋p⦌)) zA = z) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ (V : C) (a : V ⟶ U), S a →
      ∃ y : FreeAbelianGroup ((L.flip.obj (op V)).obj (op ⦋p⦌)),
        FreeAbelianGroup.map ((NatTrans.flipApp f (op V)).app (op ⦋p⦌)) y =
          FreeAbelianGroup.map ((K.flip.map a.op).app (op ⦋p⦌)) z := by
  obtain ⟨S, hS, hlocal⟩ := locally_lift_finite_subcomplex J f n hbelow hSurj hL hK U A
  refine ⟨S, hS, ?_⟩
  intro V a ha
  obtain ⟨l, hl⟩ := hlocal V a ha
  refine ⟨FreeAbelianGroup.map (l.app (op ⦋p⦌)) zA, ?_⟩
  have hdeg := NatTrans.congr_app hl (op ⦋p⦌)
  have hmap :
      FreeAbelianGroup.map (((NatTrans.flipApp f (op V)).app (op ⦋p⦌)).hom ∘
        (l.app (op ⦋p⦌)).hom) zA =
      FreeAbelianGroup.map (((K.flip.map a.op).app (op ⦋p⦌)).hom ∘
        (A.ι.app (op ⦋p⦌)).hom) zA := by
    apply congrArg (fun k => FreeAbelianGroup.map k zA)
    funext x
    exact ConcreteCategory.congr_hom hdeg x
  calc
    FreeAbelianGroup.map ((NatTrans.flipApp f (op V)).app (op ⦋p⦌))
        (FreeAbelianGroup.map (l.app (op ⦋p⦌)) zA) =
      FreeAbelianGroup.map (((NatTrans.flipApp f (op V)).app (op ⦋p⦌)).hom ∘
        (l.app (op ⦋p⦌)).hom) zA := by rw [FreeAbelianGroup.map_comp_apply]
    _ = FreeAbelianGroup.map (((K.flip.map a.op).app (op ⦋p⦌)).hom ∘
        (A.ι.app (op ⦋p⦌)).hom) zA := hmap
    _ = FreeAbelianGroup.map ((K.flip.map a.op).app (op ⦋p⦌))
        (FreeAbelianGroup.map (A.ι.app (op ⦋p⦌)) zA) := by rw [FreeAbelianGroup.map_comp_apply]
    _ = FreeAbelianGroup.map ((K.flip.map a.op).app (op ⦋p⦌)) z :=
      congrArg (FreeAbelianGroup.map ((K.flip.map a.op).app (op ⦋p⦌)).hom) hz

omit [HasSheafify J AddCommGrpCat] in
/-- The alternating-face differential commutes with every finite lift.  This
is the chain-level boundary equation used after the local chain lift, with no
boundary relation hidden in the hypotheses. -/
theorem finite_lift_boundary_comm
    {A X : SSet.{max w v}} (l : A ⟶ X) (n : ℕ) :
    ((alternatingFaceMapComplex AddCommGrpCat.{max w v}).map
          (Functor.whiskerRight l AddCommGrpCat.free)).f (n + 1) ≫
        ((alternatingFaceMapComplex AddCommGrpCat.{max w v}).obj
          (X ⋙ AddCommGrpCat.free)).d (n + 1) n =
      ((alternatingFaceMapComplex AddCommGrpCat.{max w v}).obj
          (A ⋙ AddCommGrpCat.free)).d (n + 1) n ≫
        ((alternatingFaceMapComplex AddCommGrpCat.{max w v}).map
          (Functor.whiskerRight l AddCommGrpCat.free)).f n := by
  exact ((alternatingFaceMapComplex AddCommGrpCat.{max w v}).map
    (Functor.whiskerRight l AddCommGrpCat.free)).comm (n + 1) n

omit [HasSheafify J AddCommGrpCat] in
set_option backward.isDefEq.respectTransparency false in
/-- A cycle in a finite simplicial diagram lifts locally through the original chain map.
Only finiteness of its nondegenerate `n`-simplices is needed. -/
theorem locally_lift_diagram_cycle
    {L K : SimplicialObject (Cᵒᵖ ⥤ Type (max w v))}
    (f : L ⟶ K) (n : ℕ)
    (hbelow : ∀ j < n, IsIso (f.app (op ⦋j⦌)))
    (hSurj : Presheaf.IsLocallySurjective J (f.app (op ⦋n⦌)))
    (hL : L.IsCoskeletal n) (hK : K.IsCoskeletal n)
    (A : SSet.{max w v}) [Finite (A.nonDegenerate n)]
    (U : C) (g : A ⟶ K.flip.obj (op U)) (p : ℕ)
    (z : (sectionComplexFunctor.obj A).X p)
    (hz : (sectionComplexFunctor.obj A).d p (p - 1) z = 0) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ (V : C) (a : V ⟶ U), S a →
      ∃ y : (sectionComplexFunctor.obj (L.flip.obj (op V))).X p,
        (sectionComplexFunctor.obj (L.flip.obj (op V))).d p (p - 1) y = 0 ∧
        (sectionComplexFunctor.map (NatTrans.flipApp f (op V))).f p y =
          (sectionComplexFunctor.map (g ≫ K.flip.map a.op)).f p z := by
  obtain ⟨S, hS, hs⟩ := locally_lift_finite_diagram J f n hbelow hSurj hL hK A U g
  refine ⟨S, hS, ?_⟩
  intro V a ha
  obtain ⟨l, hl⟩ := hs V a ha
  refine ⟨(sectionComplexFunctor.map l).f p z, ?_, ?_⟩
  · have hc := ConcreteCategory.congr_hom ((sectionComplexFunctor.map l).comm p (p - 1)) z
    change _ = (sectionComplexFunctor.map l).f (p - 1)
      ((sectionComplexFunctor.obj A).d p (p - 1) z) at hc
    simpa only [hz, map_zero, ConcreteCategory.comp_apply] using hc
  · have hc := congrArg (fun k => (sectionComplexFunctor.map k).f p) hl
    simpa only [Functor.map_comp, HomologicalComplex.comp_f,
      ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom hc z

omit [HasSheafify J AddCommGrpCat] in
set_option backward.isDefEq.respectTransparency false in
/-- Every cycle of the original alternating-face complex has a local cycle lift.
There is no exactness assumption on the target. The statement includes `p = 0`: its
outgoing differential is `d 0 0 = 0`, so every zero-chain is a cycle. -/
theorem locally_lift_cycle
    {L K : SimplicialObject (Cᵒᵖ ⥤ Type (max w v))}
    (f : L ⟶ K) (n : ℕ)
    (hbelow : ∀ j < n, IsIso (f.app (op ⦋j⦌)))
    (hSurj : Presheaf.IsLocallySurjective J (f.app (op ⦋n⦌)))
    (hL : L.IsCoskeletal n) (hK : K.IsCoskeletal n)
    (U : C) (p : ℕ) (z : (sectionComplexFunctor.obj (K.flip.obj (op U))).X p)
    (hz : (sectionComplexFunctor.obj (K.flip.obj (op U))).d p (p - 1) z = 0) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ (V : C) (a : V ⟶ U), S a →
      ∃ y : (sectionComplexFunctor.obj (L.flip.obj (op V))).X p,
        (sectionComplexFunctor.obj (L.flip.obj (op V))).d p (p - 1) y = 0 ∧
        (sectionComplexFunctor.map (NatTrans.flipApp f (op V))).f p y =
          (sectionComplexFunctor.map (K.flip.map a.op)).f p z := by
  obtain ⟨A, hA, zA, hzA⟩ := exists_finite_chain_factorization (K.flip.obj (op U)) p z
  letI := hA
  have hcycle : (sectionComplexFunctor.obj A.toSSet).d p (p - 1) zA = 0 := by
    apply sectionComplex_inclusion_injective A (p - 1)
    have hc := ConcreteCategory.congr_hom ((sectionComplexFunctor.map A.ι).comm p (p - 1)) zA
    change _ = (sectionComplexFunctor.map A.ι).f (p - 1)
      ((sectionComplexFunctor.obj A.toSSet).d p (p - 1) zA) at hc
    simp only [ConcreteCategory.comp_apply] at hc
    rw [← hc, hzA, hz, map_zero]
  obtain ⟨S, hS, hs⟩ := locally_lift_diagram_cycle J f n hbelow hSurj hL hK A.toSSet U A.ι p zA hcycle
  refine ⟨S, hS, ?_⟩
  intro V a ha
  obtain ⟨y, hy, hfy⟩ := hs V a ha
  refine ⟨y, hy, ?_⟩
  simpa only [Functor.map_comp, HomologicalComplex.comp_f,
    ConcreteCategory.comp_apply, hzA] using hfy

omit [HasSheafify J AddCommGrpCat] in
set_option backward.isDefEq.respectTransparency false in
/-- Local boundary detection on a simultaneous source and target diagram.
The given target primitive and source cycle use the same local lift of `B`.
The coskeletal homotopy runs from the restricted source diagram to `j` followed
by this lift. Its actual chain commutator gives the primitive `H(z) + lift(b)`,
with the sign determined by `toChainHomotopy`, also when `p = 0`. -/
theorem locally_detect_diagram_boundary
    {L K : SimplicialObject (Cᵒᵖ ⥤ Type (max w v))}
    (f : L ⟶ K) (n : ℕ)
    (hbelow : ∀ j < n, IsIso (f.app (op ⦋j⦌)))
    (hSurj : Presheaf.IsLocallySurjective J (f.app (op ⦋n⦌)))
    (hL : L.IsCoskeletal n) (hK : K.IsCoskeletal n)
    (A B : SSet.{max w v}) [Finite (B.nonDegenerate n)]
    (U : C) (g : A ⟶ L.flip.obj (op U)) (q : B ⟶ K.flip.obj (op U))
    (j : A ⟶ B) (hj : g ≫ NatTrans.flipApp f (op U) = j ≫ q)
    (p : ℕ) (z : (sectionComplexFunctor.obj A).X p)
    (hz : (sectionComplexFunctor.obj A).d p (p - 1) z = 0)
    (b : (sectionComplexFunctor.obj B).X (p + 1))
    (hb : (sectionComplexFunctor.map j).f p z =
      (sectionComplexFunctor.obj B).d (p + 1) p b) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ (V : C) (a : V ⟶ U), S a →
      ∃ y : (sectionComplexFunctor.obj (L.flip.obj (op V))).X (p + 1),
        (sectionComplexFunctor.obj (L.flip.obj (op V))).d (p + 1) p y =
          (sectionComplexFunctor.map (g ≫ L.flip.map a.op)).f p z := by
  obtain ⟨S, hS, hs⟩ := locally_lift_finite_diagram J f n hbelow hSurj hL hK B U q
  refine ⟨S, hS, ?_⟩
  intro V a ha
  obtain ⟨l, hl⟩ := hs V a ha
  let r := g ≫ L.flip.map a.op
  let t := j ≫ l
  have hcomp : r ≫ NatTrans.flipApp f (op V) = t ≫ NatTrans.flipApp f (op V) := by
    have hn : L.flip.map a.op ≫ NatTrans.flipApp f (op V) =
        NatTrans.flipApp f (op U) ≫ K.flip.map a.op :=
      by
        ext Δ x
        exact ConcreteCategory.congr_hom ((f.app Δ).naturality a.op) x
    dsimp [r, t]
    rw [Category.assoc, hn, ← Category.assoc, hj, Category.assoc,
      Category.assoc j l (NatTrans.flipApp f (op V)), hl]
  have heq : ∀ i < n, r.app (op ⦋i⦌) = t.app (op ⦋i⦌) := by
    intro i hi
    letI := hbelow i hi
    apply (cancel_mono ((f.app (op ⦋i⦌)).app (op V))).mp
    exact NatTrans.congr_app hcomp (op ⦋i⦌)
  letI := hL
  letI : SimplicialObject.IsCoskeletal (L.flip.obj (op V)) n := isCoskeletal_eval L n (op V)
  let H : _root_.Homotopy (sectionComplexFunctor.map r) (sectionComplexFunctor.map t) :=
    ((SSet.Homotopy.coskeletal.ofEqBelow heq).toSimplicialObjectHomotopy.whiskerRight
    AddCommGrpCat.free).toChainHomotopy
  have hb' : (sectionComplexFunctor.map t).f p z =
      (sectionComplexFunctor.obj (L.flip.obj (op V))).d (p + 1) p
        ((sectionComplexFunctor.map l).f (p + 1) b) := by
    calc
      _ = (sectionComplexFunctor.map l).f p ((sectionComplexFunctor.map j).f p z) := by
        simp only [t, Functor.map_comp, HomologicalComplex.comp_f, ConcreteCategory.comp_apply]
      _ = (sectionComplexFunctor.map l).f p
          ((sectionComplexFunctor.obj B).d (p + 1) p b) := congrArg _ hb
      _ = _ := by
        simpa only [ConcreteCategory.comp_apply] using
          (ConcreteCategory.congr_hom ((sectionComplexFunctor.map l).comm (p + 1) p) b).symm
  exact ⟨H.hom p (p + 1) z + (sectionComplexFunctor.map l).f (p + 1) b,
    homotopy_boundary_formula H p z hz _ hb'⟩

omit [HasSheafify J AddCommGrpCat] in
set_option backward.isDefEq.respectTransparency false in
/-- The original alternating-face chain map detects boundaries locally, in every degree.
The common finite target subcomplex contains both the image of the source cycle
support and the target primitive support. A single covering sieve lifts this
whole subcomplex. No sectionwise target exactness or boundary transport formula
is assumed. In degree zero the cycle condition is automatic (`d 0 0 = 0`). -/
theorem locally_detect_boundary
    {L K : SimplicialObject (Cᵒᵖ ⥤ Type (max w v))}
    (f : L ⟶ K) (n : ℕ)
    (hbelow : ∀ j < n, IsIso (f.app (op ⦋j⦌)))
    (hSurj : Presheaf.IsLocallySurjective J (f.app (op ⦋n⦌)))
    (hL : L.IsCoskeletal n) (hK : K.IsCoskeletal n)
    (U : C) (p : ℕ) (z : (sectionComplexFunctor.obj (L.flip.obj (op U))).X p)
    (hz : (sectionComplexFunctor.obj (L.flip.obj (op U))).d p (p - 1) z = 0)
    (b : (sectionComplexFunctor.obj (K.flip.obj (op U))).X (p + 1))
    (hb : (sectionComplexFunctor.map (NatTrans.flipApp f (op U))).f p z =
      (sectionComplexFunctor.obj (K.flip.obj (op U))).d (p + 1) p b) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ (V : C) (a : V ⟶ U), S a →
      ∃ y : (sectionComplexFunctor.obj (L.flip.obj (op V))).X (p + 1),
        (sectionComplexFunctor.obj (L.flip.obj (op V))).d (p + 1) p y =
          (sectionComplexFunctor.map (L.flip.map a.op)).f p z := by
  classical
  obtain ⟨A, hA, zA, hzA⟩ := exists_finite_chain_factorization (L.flip.obj (op U)) p z
  obtain ⟨B₀, hB₀, b₀, hb₀⟩ := exists_finite_chain_factorization (K.flip.obj (op U)) (p + 1) b
  letI := hA
  letI := hB₀
  let R := SSet.Subcomplex.range (A.ι ≫ NatTrans.flipApp f (op U))
  let B : SSet.Subcomplex (K.flip.obj (op U)) := ⨆ t : Bool, if t then R else B₀
  have hR : R ≤ B := le_iSup_of_le true le_rfl
  have hB₀B : B₀ ≤ B := le_iSup_of_le false le_rfl
  letI : SSet.Finite B.toSSet := (SSet.finite_iSup_iff _).2 (fun t => by
    cases t <;> dsimp <;> infer_instance)
  let j : A.toSSet ⟶ B.toSSet := SSet.Subcomplex.lift _ hR
  let i : B₀.toSSet ⟶ B.toSSet := SSet.Subcomplex.homOfLE hB₀B
  have hj : A.ι ≫ NatTrans.flipApp f (op U) = j ≫ B.ι :=
    (SSet.Subcomplex.lift_ι _ hR).symm
  have hi : i ≫ B.ι = B₀.ι := SSet.Subcomplex.homOfLE_ι hB₀B
  have hzAc : (sectionComplexFunctor.obj A.toSSet).d p (p - 1) zA = 0 := by
    apply sectionComplex_inclusion_injective A (p - 1)
    have hc := ConcreteCategory.congr_hom ((sectionComplexFunctor.map A.ι).comm p (p - 1)) zA
    change _ = (sectionComplexFunctor.map A.ι).f (p - 1)
      ((sectionComplexFunctor.obj A.toSSet).d p (p - 1) zA) at hc
    simp only [ConcreteCategory.comp_apply] at hc
    rw [← hc, hzA, hz, map_zero]
  have hib : (sectionComplexFunctor.map B.ι).f (p + 1)
      ((sectionComplexFunctor.map i).f (p + 1) b₀) = b := by
    have hc := congrArg (fun k => (sectionComplexFunctor.map k).f (p + 1)) hi
    have he := ConcreteCategory.congr_hom hc b₀
    simpa only [Functor.map_comp, HomologicalComplex.comp_f,
      ConcreteCategory.comp_apply, hb₀] using he
  have hbB : (sectionComplexFunctor.map j).f p zA =
      (sectionComplexFunctor.obj B.toSSet).d (p + 1) p
        ((sectionComplexFunctor.map i).f (p + 1) b₀) := by
    apply sectionComplex_inclusion_injective B p
    have hc := congrArg (fun k => (sectionComplexFunctor.map k).f p) hj
    have he := ConcreteCategory.congr_hom hc zA
    simp only [Functor.map_comp, HomologicalComplex.comp_f,
      ConcreteCategory.comp_apply, hzA] at he
    rw [← he, hb]
    have hd := ConcreteCategory.congr_hom
      ((sectionComplexFunctor.map B.ι).comm (p + 1) p)
      ((sectionComplexFunctor.map i).f (p + 1) b₀)
    simpa only [ConcreteCategory.comp_apply, hib] using hd
  obtain ⟨S, hS, hs⟩ := locally_detect_diagram_boundary J f n hbelow hSurj hL hK
    A.toSSet B.toSSet U A.ι B.ι j hj p zA hzAc
    ((sectionComplexFunctor.map i).f (p + 1) b₀) hbB
  refine ⟨S, hS, ?_⟩
  intro V a ha
  obtain ⟨y, hy⟩ := hs V a ha
  refine ⟨y, ?_⟩
  simpa only [Functor.map_comp, HomologicalComplex.comp_f,
    ConcreteCategory.comp_apply, hzA] using hy

private theorem finite_matchingIndex (n : ℕ) (Δ : SimplexCategoryᵒᵖ) :
    Finite (StructuredArrow Δ (SimplexCategory.Truncated.inclusion n).op) := by
  let I := (SimplexCategory.Truncated.inclusion n).op
  letI : Finite (SimplexCategory.Truncated n)ᵒᵖ := by
    refine Finite.of_injective (fun j ↦
      (⟨j.unop.obj.len, Nat.lt_succ_of_le j.unop.property⟩ : Fin (n + 1))) ?_
    rintro ⟨⟨⟨a⟩, ha⟩⟩ ⟨⟨⟨b⟩, hb⟩⟩ h
    have hab : a = b := congrArg Fin.val h
    subst b
    rfl
  letI (j : (SimplexCategory.Truncated n)ᵒᵖ) : Finite (Δ ⟶ I.obj j) :=
    Finite.of_injective (fun g ↦ g.unop) (fun _ _ h ↦ Quiver.Hom.unop_inj h)
  refine Finite.of_injective
    (fun (j : StructuredArrow Δ I) ↦ (⟨j.right, j.hom⟩ : Σ j, Δ ⟶ I.obj j)) ?_
  exact (show Function.LeftInverse (fun x : Σ j, Δ ⟶ I.obj j ↦ StructuredArrow.mk x.2) _
    from fun j ↦ (StructuredArrow.eq_mk j).symm).injective

omit [HasSheafify J AddCommGrpCat] in
set_option backward.isDefEq.respectTransparency false in
/-- Local exactness is transported in both directions by the original alternating-face
chain map. This consumes the finite cycle lifts and simultaneous boundary detection,
without a monomorphism or sectionwise exactness assumption, including degree zero. -/
theorem locallyExact_iff_of_coskeletal_surjective
    {L K : SimplicialObject (Cᵒᵖ ⥤ Type (max w v))}
    (f : L ⟶ K) (n p : ℕ)
    (hbelow : ∀ j < n, IsIso (f.app (op ⦋j⦌)))
    (hSurj : Presheaf.IsLocallySurjective J (f.app (op ⦋n⦌)))
    (hL : L.IsCoskeletal n) (hK : K.IsCoskeletal n) :
    Sheafification.LocalExactness.IsLocallyExact J
        (((presheafComplexFunctor (C := C)).obj L).sc p) ↔
      Sheafification.LocalExactness.IsLocallyExact J
        (((presheafComplexFunctor (C := C)).obj K).sc p) := by
  apply locallyExact_iff_of_local_cycle_lifting J
    ((presheafComplexFunctor (C := C)).map f) p
  · intro U z hz
    rw [presheafComplexFunctor_d_app] at hz
    obtain ⟨S, hS, hs⟩ := locally_lift_cycle J f n hbelow hSurj hL hK U p z hz
    refine ⟨S, hS, ?_⟩
    intro V a ha
    obtain ⟨y, hy, hfy⟩ := hs V a ha
    refine ⟨y, ?_, hfy⟩
    rw [presheafComplexFunctor_d_app]
    exact hy
  · intro U z hz b hb
    rw [presheafComplexFunctor_d_app] at hz hb
    obtain ⟨S, hS, hs⟩ := locally_detect_boundary J f n hbelow hSurj hL hK U p z hz b hb
    refine ⟨S, hS, ?_⟩
    intro V a ha
    obtain ⟨y, hy⟩ := hs V a ha
    refine ⟨y, ?_⟩
    rw [presheafComplexFunctor_d_app]
    exact hy

omit [HasSheafify J AddCommGrpCat] in
/-- Finite coskeleton comparison in the site-sized coefficient universe,
including degree zero. The local cycle and boundary criteria are transported
by `presheafComplexFunctor.map f`, and `weakComplexFunctor_map` identifies
the induced weak comparison with the free abelian sheaf chain map of `f`.
The unrestricted coefficient-universe comparison is a separate obligation. -/
theorem weak_exactAt_iff_of_coskeletal_surjective_siteSized
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    {L K : SimplicialObject (Cᵒᵖ ⥤ Type (max u v))}
    (f : L ⟶ K) (n p : ℕ)
    (hbelow : ∀ j < n, IsIso (f.app (op ⦋j⦌)))
    (hSurj : Presheaf.IsLocallySurjective J (f.app (op ⦋n⦌)))
    (hL : L.IsCoskeletal n) (hK : K.IsCoskeletal n) :
    ((weakComplexFunctor J).obj L).ExactAt p ↔
      ((weakComplexFunctor J).obj K).ExactAt p := by
  rw [weak_exactAt_iff_locallyExact_siteSized J L p,
    weak_exactAt_iff_locallyExact_siteSized J K p]
  exact Comparison.locallyExact_iff_of_coskeletal_surjective J f n p hbelow hSurj hL hK

omit [HasSheafify J AddCommGrpCat] in
set_option backward.isDefEq.respectTransparency false in
/-- The locally dense monomorphism part of finite coskeleton comparison needs only
weak sheafification. Finitely many coordinate lifts are made on a common covering
sieve, and injectivity makes them compatible. The chain map is the image of `f`.

This applies to the image-inclusion part of the usual coskeleton factorization;
it does not assert the general comparison for a non-monic map in degree `n`. -/
theorem weak_map_isIso_of_coskeletal_mono
    [HasWeakSheafify J AddCommGrpCat.{max w v}]
    {L K : SimplicialObject (Cᵒᵖ ⥤ Type (max w v))}
    (f : L ⟶ K) (n : ℕ)
    (hbelow : ∀ j < n, IsIso (f.app (op ⦋j⦌)))
    (hmono : Mono (f.app (op ⦋n⦌)))
    (hSurj : Presheaf.IsLocallySurjective J (f.app (op ⦋n⦌)))
    (hL : L.IsCoskeletal n) (hK : K.IsCoskeletal n) :
    IsIso ((weakComplexFunctor J).map f) := by
  let P := Cᵒᵖ ⥤ Type (max w v)
  let T := truncation (C := P) n
  let R := Truncated.cosk (C := P) n
  let I := (SimplexCategory.Truncated.inclusion n).op
  let a := coskAdj (C := P) n
  let τ := T.map f
  let r := R.map τ
  have hτ (j : (SimplexCategory.Truncated n)ᵒᵖ) :
      (∀ U, Function.Injective ((τ.app j).app U)) ∧
        Presheaf.IsLocallySurjective J (τ.app j) := by
    obtain ⟨⟨⟨d⟩, hd⟩⟩ := j
    change d ≤ n at hd
    have hm : Mono (f.app (op ⦋d⦌)) := by
      rcases hd.lt_or_eq with hd' | rfl
      · letI := hbelow d hd'
        infer_instance
      · exact hmono
    have hs : Presheaf.IsLocallySurjective J (f.app (op ⦋d⦌)) := by
      rcases hd.lt_or_eq with hd' | rfl
      · letI := hbelow d hd'
        infer_instance
      · exact hSurj
    exact ⟨fun U ↦ (mono_iff_injective _).mp
      ((NatTrans.mono_iff_mono_app _).mp hm U), hs⟩
  have hKan (N : SimplicialObject.Truncated P n) :
      (R.obj N).IsRightKanExtension (a.counit.app N) := by
    dsimp only [R, a, coskAdj]
    rw [Functor.ranAdjunction_counit]
    infer_instance
  letI := hKan (T.obj L)
  letI := hKan (T.obj K)
  let ℓL := Functor.isPointwiseRightKanExtensionOfIsRightKanExtension
    (R.obj (T.obj L)) (a.counit.app (T.obj L))
  let ℓK := Functor.isPointwiseRightKanExtensionOfIsRightKanExtension
    (R.obj (T.obj K)) (a.counit.app (T.obj K))
  have hr (Δ : SimplexCategoryᵒᵖ) :
      (∀ U, Function.Injective ((r.app Δ).app U)) ∧
        Presheaf.IsLocallySurjective J (r.app Δ) := by
    letI : Finite (StructuredArrow Δ I) := finite_matchingIndex n Δ
    apply limit_injective_locallySurjective J
      (Functor.whiskerLeft (StructuredArrow.proj Δ I) τ)
      (fun j ↦ (hτ j.right).1) (fun j ↦ (hτ j.right).2)
      (ℓL Δ) (ℓK Δ) (r.app Δ)
    intro j
    change r.app Δ ≫ (R.obj (T.obj K)).map j.hom ≫
        (a.counit.app (T.obj K)).app j.right =
      ((R.obj (T.obj L)).map j.hom ≫
        (a.counit.app (T.obj L)).app j.right) ≫ τ.app j.right
    rw [← Category.assoc, ← r.naturality, Category.assoc, Category.assoc]
    exact congrArg (fun k ↦ (R.obj (T.obj L)).map j.hom ≫ k)
      (NatTrans.congr_app (a.counit_naturality τ) j.right)
  haveI : IsIso (Functor.whiskerRight r J.freeAbelianSheafFunctor.{max w v, v, u}) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro Δ
    letI : Mono (r.app Δ) := (NatTrans.mono_iff_mono_app _).mpr
      (fun U ↦ (mono_iff_injective _).mpr ((hr Δ).1 U))
    letI := (hr Δ).2
    exact freeAbelianMap_isIso_of_locallySurjective_mono J (r.app Δ)
  haveI : IsIso ((weakComplexFunctor J).map r) :=
    inferInstanceAs (IsIso ((alternatingFaceMapComplex _).map
      (Functor.whiskerRight r J.freeAbelianSheafFunctor.{max w v, v, u})))
  letI := (isCoskeletal_iff_isIso L n).mp hL
  letI := (isCoskeletal_iff_isIso K n).mp hK
  have hfac : a.unit.app L ≫ r = f ≫ a.unit.app K := a.unit_naturality f
  have hi : IsIso ((weakComplexFunctor J).map f ≫
      (weakComplexFunctor J).map (a.unit.app K)) := by
    rw [← Functor.map_comp, ← hfac, Functor.map_comp]
    infer_instance
  exact (isIso_comp_right_iff _ ((weakComplexFunctor J).map (a.unit.app K))).mp hi

omit [HasSheafify J AddCommGrpCat] in
/-- Exactness transport for the original simplicial map in the locally dense
monomorphism case of finite coskeleton comparison, including degree zero. -/
theorem weak_exactAt_iff_of_coskeletal_mono
    [HasWeakSheafify J AddCommGrpCat.{max w v}]
    {L K : SimplicialObject (Cᵒᵖ ⥤ Type (max w v))}
    (f : L ⟶ K) (n p : ℕ)
    (hbelow : ∀ j < n, IsIso (f.app (op ⦋j⦌)))
    (hmono : Mono (f.app (op ⦋n⦌)))
    (hSurj : Presheaf.IsLocallySurjective J (f.app (op ⦋n⦌)))
    (hL : L.IsCoskeletal n) (hK : K.IsCoskeletal n) :
    ((weakComplexFunctor J).obj L).ExactAt p ↔
      ((weakComplexFunctor J).obj K).ExactAt p := by
  letI := weak_map_isIso_of_coskeletal_mono J f n hbelow hmono hSurj hL hK
  let e := asIso ((weakComplexFunctor J).map f)
  exact ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 25.4.3: a map of `n`-coskeletal simplicial presheaves that is an isomorphism below
`n` and locally surjective in degree `n` induces isomorphisms on homology. -/
@[stacks 01GD]
theorem ofCoskUnit
    {L K : SimplicialObject (Cᵒᵖ ⥤ Type (max w v))}
    (f : L ⟶ K) (n i : ℕ)
    (hbelow : ∀ j < n, IsIso (f.app (op ⦋j⦌)))
    (hSurj : Presheaf.IsLocallySurjective J (f.app (op ⦋n⦌)))
    (hL : IsIso ((coskAdj n).unit.app L))
    (hK : IsIso ((coskAdj n).unit.app K)) :
    IsIso ((functor.{w, v, u} J i).map f) := by
  let P := Cᵒᵖ ⥤ Type (max w v)
  let T := truncation (C := P) n
  let R := Truncated.cosk (C := P) n
  let I := (SimplexCategory.Truncated.inclusion n).op
  let a := coskAdj (C := P) n
  let τ := T.map f
  let M := rangeDiagram τ
  let e := toRangeDiagram τ
  let q := rangeDiagramι τ
  let p := a.unit.app L ≫ R.map e
  let r := R.map q
  let εM := a.counit.app M
  let εK := a.counit.app (T.obj K)
  have hfac : p ≫ r = f ≫ a.unit.app K := by
    change (a.unit.app L ≫ R.map e) ≫ R.map q = _
    rw [Category.assoc, ← R.map_comp, rangeDiagram_fac]
    exact a.unit_naturality f
  have hp : T.map p ≫ εM = e :=
    ((a.unit_comp_map_eq_iff e p).mp rfl).symm
  have hq (j : (SimplexCategory.Truncated n)ᵒᵖ) : Presheaf.IsLocallySurjective J (q.app j) := by
    have hτ : Presheaf.IsLocallySurjective J (τ.app j) := by
      obtain ⟨⟨⟨d⟩, hd⟩⟩ := j
      change d ≤ n at hd
      rcases hd.lt_or_eq with hd' | rfl
      · letI := hbelow d hd'
        exact inferInstanceAs (Presheaf.IsLocallySurjective J (f.app (op ⦋d⦌)))
      · exact hSurj
    letI := hτ
    exact Presheaf.isLocallySurjective_of_isLocallySurjective_fac J
      (NatTrans.congr_app (rangeDiagram_fac τ) j)
  -- Finite matching limits preserve the local density of the image inclusion.
  have hKan (N : SimplicialObject.Truncated P n) :
      (R.obj N).IsRightKanExtension (a.counit.app N) := by
    dsimp only [R, a, coskAdj]
    rw [Functor.ranAdjunction_counit]
    infer_instance
  letI := hKan M
  letI := hKan (T.obj K)
  let ℓM := Functor.isPointwiseRightKanExtensionOfIsRightKanExtension (R.obj M) εM
  let ℓK := Functor.isPointwiseRightKanExtensionOfIsRightKanExtension (R.obj (T.obj K)) εK
  have hr (Δ : SimplexCategoryᵒᵖ) :
      (∀ U, Function.Injective ((r.app Δ).app U)) ∧
        Presheaf.IsLocallySurjective J (r.app Δ) := by
    letI : Finite (StructuredArrow Δ I) := finite_matchingIndex n Δ
    apply limit_injective_locallySurjective J
      (Functor.whiskerLeft (StructuredArrow.proj Δ I) q)
      (fun j ↦ rangeDiagram_injective τ j.right)
      (fun j ↦ hq j.right)
      (ℓM Δ) (ℓK Δ) (r.app Δ)
    intro j
    change r.app Δ ≫ (R.obj (T.obj K)).map j.hom ≫ εK.app j.right =
      ((R.obj M).map j.hom ≫ εM.app j.right) ≫ q.app j.right
    rw [← Category.assoc, ← r.naturality, Category.assoc, Category.assoc]
    have hh := NatTrans.congr_app (a.counit_naturality q) j.right
    exact congrArg (fun k ↦ (R.obj M).map j.hom ≫ k) hh
  have hsr (Δ : SimplexCategoryᵒᵖ) : IsIso (J.freeAbelianSheafFunctor.{max w v, v, u}.map (r.app Δ)) := by
    letI : Mono (r.app Δ) :=
      (NatTrans.mono_iff_mono_app _).mpr (fun U ↦ (mono_iff_injective _).mpr ((hr Δ).1 U))
    letI := (hr Δ).2
    exact freeAbelianMap_isIso_of_locallySurjective_mono J (r.app Δ)
  -- Over each object of the site, the other factor lifts all simplex boundaries.
  letI : L.IsCoskeletal n := (isCoskeletal_iff_isIso L n).mpr hL
  letI : (R.obj M).IsCoskeletal n := by
    apply (isCoskeletal_iff_isIso (R.obj M) n).mpr
    exact isIso_of_comp_hom_eq_id (R.map εM) (a.right_triangle_components M)
  have hcoord (j : (SimplexCategory.Truncated n)ᵒᵖ) (U : Cᵒᵖ) :
      ((εM.app j).app U) ∘ ((p.app (I.obj j)).app U) = (e.app j).app U := by
    funext x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hp j) U) x
  have hps (j : (SimplexCategory.Truncated n)ᵒᵖ) (U : Cᵒᵖ) :
      Function.Surjective ((p.app (I.obj j)).app U) := by
    have hε : Function.Bijective ((εM.app j).app U) := (isIso_iff_bijective _).mp inferInstance
    apply (Function.Surjective.of_comp_iff' hε _).mp
    rw [hcoord]
    exact toRangeDiagram_surjective τ j U
  have hpi (j : (SimplexCategory.Truncated n)ᵒᵖ) (U : Cᵒᵖ) (hj : j.unop.obj.len < n) :
      Function.Injective ((p.app (I.obj j)).app U) := by
    have hτ : Function.Injective ((τ.app j).app U) := by
      obtain ⟨⟨⟨d⟩, hd⟩⟩ := j
      letI := hbelow d hj
      exact ((isIso_iff_bijective ((f.app (op ⦋d⦌)).app U)).mp inferInstance).injective
    have he : Function.Injective ((e.app j).app U) := by
      intro x y hxy
      apply hτ
      have h := NatTrans.congr_app (NatTrans.congr_app (rangeDiagram_fac τ) j) U
      exact (ConcreteCategory.congr_hom h x).symm.trans
        ((congrArg ((q.app j).app U) hxy).trans (ConcreteCategory.congr_hom h y))
    have h := he
    rw [← hcoord] at h
    exact h.of_comp
  letI : QuasiIso ((complexFunctor.{w, v, u} J).map p) := by
    apply quasiIso_of_sections
    intro U
    refine @quasiIso_of_coskeletal_sections _ _ (NatTrans.flipApp p U) n
      (isCoskeletal_eval L n U) (isCoskeletal_eval (R.obj M) n U) ?_ ?_
    · intro d hd
      let j : (SimplexCategory.Truncated n)ᵒᵖ := op ⟨⦋d⦌, hd.le⟩
      exact ⟨hpi j U hd, hps j U⟩
    · exact hps (op ⟨⦋n⦌, le_rfl⟩) U
  let H := functor.{w, v, u} J i
  have hpH : IsIso (H.map p) :=
    inferInstanceAs (IsIso (HomologicalComplex.homologyMap ((complexFunctor.{w, v, u} J).map p) i))
  have hrH : IsIso (H.map r) := by
    haveI : IsIso (Functor.whiskerRight r J.freeAbelianSheafFunctor.{max w v, v, u}) :=
      (NatTrans.isIso_iff_isIso_app _).mpr hsr
    change IsIso (((alternatingFaceMapComplex _) ⋙
      HomologicalComplex.homologyFunctor _ _ i).map (Functor.whiskerRight r J.freeAbelianSheafFunctor.{max w v, v, u}))
    infer_instance
  have hpr : IsIso (H.map f ≫ H.map (a.unit.app K)) := by
    rw [← H.map_comp, ← hfac, H.map_comp]
    exact IsIso.comp_isIso' hpH hrH
  letI := hK
  exact (isIso_comp_right_iff (H.map f) (H.map (a.unit.app K))).mp hpr

/-- A coskeletal formulation of the homology-isomorphism criterion for simplicial
presheaves. -/
theorem ofCoskeletal
    {L K : SimplicialObject (Cᵒᵖ ⥤ Type (max w v))}
    (f : L ⟶ K) (n i : ℕ)
    (hbelow : ∀ j < n, IsIso (f.app (op ⦋j⦌)))
    (hSurj : Presheaf.IsLocallySurjective J (f.app (op ⦋n⦌)))
    (hL : L.IsCoskeletal n) (hK : K.IsCoskeletal n) :
    IsIso ((functor.{w, v, u} J i).map f) :=
  ofCoskUnit J f n i hbelow hSurj
    ((isCoskeletal_iff_isIso L n).mp hL) ((isCoskeletal_iff_isIso K n).mp hK)

end SimplicialPresheaf.Homology.Comparison

end CategoryTheory
