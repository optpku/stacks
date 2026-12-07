module

public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Comparison
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Serre
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
public import Mathlib.CategoryTheory.Triangulated.LocalizingSubcategory
public import Mathlib.Algebra.Homology.FullSubcategory
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded-Above Derived Comparison

This file restricts the weak-Serre derived comparison to bounded-above
objects. Under the epi-lift condition, the comparison is an equivalence.
-/

open CategoryTheory.ObjectProperty
open CategoryTheory.Limits
open DerivedCategory.TStructure

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.Minus.CohomologyIn.Comparison


namespace LocalizationBridge

set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits HomologicalComplex

variable {A : Type u} [Category.{v} A]

section Bridge

variable [Preadditive A] (P : ObjectProperty A)

/-- The actual homotopy image of bounded-above complexes with terms in `P`.
In particular, membership is invariant under homotopy equivalence, unlike a
condition on the terms of a chosen representative of a homotopy object. -/
abbrev complexToHomotopy : CochainComplex.Minus.TermsIn P ⥤
    HomotopyCategory A (ComplexShape.up ℤ) :=
  CochainComplex.Minus.TermsIn.ι P ⋙ HomotopyCategory.quotient A (ComplexShape.up ℤ)

/-- The isomorphism-closed essential image, with no chosen inverse image objects. -/
def homotopyImage : ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ)) :=
  (complexToHomotopy P).essImage

/-- The canonical bridge to the true essential image. -/
def toHomotopyImage : CochainComplex.Minus.TermsIn P ⥤
    (homotopyImage P).FullSubcategory :=
  (complexToHomotopy P).toEssImage

/-- Forgetting the essential-image proof recovers the quotient of the original complex. -/
def toHomotopyImageCompιIso :
    toHomotopyImage P ⋙ (homotopyImage P).ι ≅ complexToHomotopy P :=
  (complexToHomotopy P).toEssImageCompι

@[simp] theorem toHomotopyImage_obj_obj (K : CochainComplex.Minus.TermsIn P) :
    ((toHomotopyImage P).obj K).obj = (complexToHomotopy P).obj K := rfl

@[simp] theorem toHomotopyImage_map_hom {K L : CochainComplex.Minus.TermsIn P}
    (f : K ⟶ L) :
    ((toHomotopyImage P).map f).hom = (complexToHomotopy P).map f := rfl

instance homotopyImage_closedUnderIsomorphisms :
    (homotopyImage P).IsClosedUnderIsomorphisms :=
  inferInstanceAs (complexToHomotopy P).essImage.IsClosedUnderIsomorphisms

instance toHomotopyImage_essSurj : (toHomotopyImage P).EssSurj :=
  inferInstanceAs (complexToHomotopy P).toEssImage.EssSurj

end Bridge

section Abelian

variable [Abelian A]

/-- The cokernel criterion for a monomorphism of cochain complexes to be a
quasi-isomorphism, in the form needed by the replacement bridge. -/
theorem quasiIso_of_mono_of_acyclic_cokernel {K L : CochainComplex A ℤ}
    (α : K ⟶ L) [Mono α] (hc : (cokernel α).Acyclic) : QuasiIso α := by
  let C := ShortComplex.mk α (cokernel.π α) (cokernel.condition α)
  have hC : C.ShortExact := { exact := C.exact_of_g_is_cokernel (cokernelIsCokernel α) }
  have hz (j : ℤ) : IsZero ((cokernel α).homology j) :=
    ((cokernel α).exactAt_iff_isZero_homology j).mp (hc j)
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  haveI : Mono (_root_.HomologicalComplex.homologyMap α j) :=
    (hC.homology_exact₁ (j - 1) j (by simp)).mono_g ((hz (j - 1)).eq_of_src _ _)
  haveI : Epi (_root_.HomologicalComplex.homologyMap α j) :=
    (hC.homology_exact₂ j).epi_f ((hz j).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

section Replacement

variable (P : ObjectProperty A) [P.IsSerreClass] [P.HasEpiLift]

/-- Seeded replacement that simultaneously retains two specified maps into the
ambient complex (in particular, the numerator and denominator of a left roof).
The additional seed consists of arbitrary prescribed degreewise subobjects
in `P`; it need not be stable under the differential. -/
theorem exists_replacement_preserving_maps
    (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyLE a)
    (hH : ∀ n : ℤ, P (K.homology n))
    (B : ∀ n : ℤ, Subobject (K.X n))
    (hB : ∀ n : ℤ, P (B n : A))
    (U V : CochainComplex.Minus.TermsIn P)
    (f : (U : CochainComplex A ℤ) ⟶ K) (s : (V : CochainComplex A ℤ) ⟶ K) :
    ∃ (Q : CochainComplex.Minus.TermsIn P)
      (α : (Q : CochainComplex A ℤ) ⟶ K),
      (Q : CochainComplex A ℤ).IsStrictlyLE a ∧ Mono α ∧ (cokernel α).Acyclic ∧ QuasiIso α ∧
      (∀ n : ℤ, ∃ i : (B n : A) ⟶ (Q : CochainComplex A ℤ).X n,
        i ≫ α.f n = (B n).arrow) ∧
      ∃ (f' : U ⟶ Q) (s' : V ⟶ Q),
        (CochainComplex.Minus.TermsIn.ι P).map f' ≫ α = f ∧
        (CochainComplex.Minus.TermsIn.ι P).map s' ≫ α = s ∧
        (QuasiIso ((CochainComplex.Minus.TermsIn.ι P).map s') ↔ QuasiIso s) := by
  classical
  let B' (n : ℤ) := B n ⊔ imageSubobject ((B (n - 1)).arrow ≫ K.d (n - 1) n)
  have hB' (n : ℤ) : P (B' n : A) :=
    CochainComplex.Minus.TermsIn.SeededConstruction.prop_sup P _ _ (hB n)
      (P.prop_of_epi (factorThruImageSubobject
        ((B (n - 1)).arrow ≫ K.d (n - 1) n)) (hB (n - 1)))
  have hB'd (n : ℤ) : (B' (n + 1)).Factors ((B' n).arrow ≫ K.d n (n + 1)) := by
    apply CochainComplex.Minus.TermsIn.SeededConstruction.factors_sup
    · apply Subobject.factors_of_le _ le_sup_right
      have e : n + 1 - 1 = n := by omega
      rw [e]
      simpa only [Category.id_comp] using
        imageSubobject_factors_comp_self ((B n).arrow ≫ K.d n (n + 1))
          (𝟙 (B n : A))
    · rw [imageSubobject_arrow_comp_eq_zero (by simp [Category.assoc])]
      exact Subobject.factors_zero
  let F (n : ℤ) := imageSubobject (f.f n)
  let S (n : ℤ) := imageSubobject (s.f n)
  let D (n : ℤ) := (B' n ⊔ F n) ⊔ S n
  have hF (n : ℤ) : P (F n : A) :=
    P.prop_of_epi (factorThruImageSubobject (f.f n)) (U.property n)
  have hS (n : ℤ) : P (S n : A) :=
    P.prop_of_epi (factorThruImageSubobject (s.f n)) (V.property n)
  have hD (n : ℤ) : P (D n : A) :=
    CochainComplex.Minus.TermsIn.SeededConstruction.prop_sup P _ _
      (CochainComplex.Minus.TermsIn.SeededConstruction.prop_sup P _ _ (hB' n) (hF n)) (hS n)
  have hFd (n : ℤ) : (F (n + 1)).Factors ((F n).arrow ≫ K.d n (n + 1)) := by
    apply (Subobject.factors_iff _ _).mpr
    exact ⟨imageSubobjectMap (Arrow.homMk'
      ((U : CochainComplex A ℤ).d n (n + 1)) (K.d n (n + 1)) (f.comm n (n + 1)).symm),
      imageSubobjectMap_arrow _⟩
  have hSd (n : ℤ) : (S (n + 1)).Factors ((S n).arrow ≫ K.d n (n + 1)) := by
    apply (Subobject.factors_iff _ _).mpr
    exact ⟨imageSubobjectMap (Arrow.homMk'
      ((V : CochainComplex A ℤ).d n (n + 1)) (K.d n (n + 1)) (s.comm n (n + 1)).symm),
      imageSubobjectMap_arrow _⟩
  have hDd (n : ℤ) : (D (n + 1)).Factors ((D n).arrow ≫ K.d n (n + 1)) := by
    apply CochainComplex.Minus.TermsIn.SeededConstruction.factors_sup
    · apply CochainComplex.Minus.TermsIn.SeededConstruction.factors_sup
      · exact Subobject.factors_of_le _ (le_sup_left.trans le_sup_left) (hB'd n)
      · exact Subobject.factors_of_le _ (le_sup_right.trans le_sup_left) (hFd n)
    · exact Subobject.factors_of_le _ le_sup_right (hSd n)
  obtain ⟨Q, α, hQ, hm, hc, hQP, hi⟩ :=
    CochainComplex.Minus.TermsIn.exists_seeded_mono_of_homology P a K hK hH D hD
      (fun n => (Subobject.factors_iff _ _).mp (hDd n) |>.imp (fun _ h => h.symm))
  letI := hm
  -- These proof-local lifts come from the proved seeded replacement; each is
  -- uniquely determined by its composite with the monomorphism `α.f n`.
  choose i hi using hi
  let R : CochainComplex.Minus.TermsIn P := ⟨⟨Q, a, hQ⟩, hQP⟩
  have lift_map (W : CochainComplex.Minus.TermsIn P)
      (g : (W : CochainComplex A ℤ) ⟶ K)
      (hg : ∀ n : ℤ, imageSubobject (g.f n) ≤ D n) :
      ∃ g' : W ⟶ R, (CochainComplex.Minus.TermsIn.ι P).map g' ≫ α = g := by
    let l (n : ℤ) := factorThruImageSubobject (g.f n) ≫
      Subobject.ofLE _ _ (hg n) ≫ i n
    have hl (n : ℤ) : l n ≫ α.f n = g.f n := by
      simp [l, Category.assoc, hi]
    let γ : (W : CochainComplex A ℤ) ⟶ Q :=
      { f := l
        comm' := fun n m _ => by
          haveI : Mono (α.f m) := inferInstance
          apply (cancel_mono (α.f m)).mp
          calc
            (l n ≫ Q.d n m) ≫ α.f m = l n ≫ (α.f n ≫ K.d n m) := by
              rw [Category.assoc, ← α.comm]
            _ = g.f n ≫ K.d n m := by rw [← Category.assoc, hl]
            _ = (W : CochainComplex A ℤ).d n m ≫ g.f m := g.comm n m
            _ = ((W : CochainComplex A ℤ).d n m ≫ l m) ≫ α.f m := by
              rw [Category.assoc, hl] }
    exact ⟨⟨⟨γ⟩⟩, HomologicalComplex.hom_ext _ _ hl⟩
  obtain ⟨f', hf'⟩ := lift_map U f (fun n => le_sup_right.trans le_sup_left)
  obtain ⟨s', hs'⟩ := lift_map V s (fun n => le_sup_right)
  haveI hα : QuasiIso α := quasiIso_of_mono_of_acyclic_cokernel α hc
  refine ⟨R, α, hQ, hm, hc, hα, ?_, f', s', hf', hs', ?_⟩
  · intro n
    exact ⟨Subobject.ofLE _ _ (le_sup_left.trans (le_sup_left.trans le_sup_left)) ≫ i n, by
      rw [Category.assoc, hi]
      exact Subobject.ofLE_arrow _⟩
  · rw [← hs']
    exact (quasiIso_iff_comp_right _ α).symm

/-- Every map from a bounded-above termwise-`P` complex into an acyclic
complex factors through a bounded-above, acyclic, termwise-`P` complex.
The target need not be bounded: smart truncation first bounds it. -/
theorem exists_factor_through_acyclic
    (U : CochainComplex.Minus.TermsIn P) (K : CochainComplex A ℤ)
    (hK : K.Acyclic) (f : (U : CochainComplex A ℤ) ⟶ K) :
    ∃ (Q : CochainComplex.Minus.TermsIn P) (a : U ⟶ Q)
      (b : (Q : CochainComplex A ℤ) ⟶ K),
      (Q : CochainComplex A ℤ).Acyclic ∧
      (CochainComplex.Minus.TermsIn.ι P).map a ≫ b = f := by
  obtain ⟨n, hn⟩ := U.obj.property
  letI := hn
  let T := K.truncLE n
  have hT : T.Acyclic := hK.truncLE _
  let g : (U : CochainComplex A ℤ) ⟶ T :=
    inv ((U : CochainComplex A ℤ).ιTruncLE n) ≫ CochainComplex.truncLEMap f n
  have hg : g ≫ K.ιTruncLE n = f := by simp [g, Category.assoc]
  have hH (j : ℤ) : P (T.homology j) :=
    P.prop_of_isZero ((T.exactAt_iff_isZero_homology j).mp (hT j))
  obtain ⟨Q, α, _, _, _, hα, _, a, _, ha, _, _⟩ :=
    exists_replacement_preserving_maps P n T (by infer_instance) hH
      (fun j => ⊥) (fun j => P.prop_of_isZero ((isZero_zero A).of_iso Subobject.botCoeIsoZero))
      U U g g
  letI := hα
  have hQ : (Q : CochainComplex A ℤ).Acyclic :=
    fun j => (exactAt_iff_of_quasiIsoAt α j).mpr (hT j)
  exact ⟨Q, a, α ≫ K.ιTruncLE n, hQ, by
    change a.hom.hom ≫ (α ≫ K.ιTruncLE n) = f
    change a.hom.hom ≫ α = g at ha
    rw [← Category.assoc, ha, hg]⟩

/-- The true essential image is left localizing with respect to acyclic
homotopy objects. This is the factorization input for Verdier localization;
it uses neither the admitted derived comparison equivalence nor inverse image
choices for objects of the essential image. -/
instance homotopyImage_isVerdierLeftLocalizing :
    (homotopyImage P).IsVerdierLeftLocalizing (HomotopyCategory.subcategoryAcyclic A) where
  fac {X Y} f hX hY := by
    obtain ⟨U, ⟨e⟩⟩ := hX
    obtain ⟨K, rfl⟩ := Y.quotient_obj_surjective
    have hK := (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic K).mp hY
    obtain ⟨g, hg⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_surjective
      (e.hom ≫ f)
    obtain ⟨Q, a, b, hQ, hab⟩ := exists_factor_through_acyclic P U K hK g
    refine ⟨(complexToHomotopy P).obj Q,
      e.inv ≫ (complexToHomotopy P).map a,
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map b,
      (complexToHomotopy P).obj_mem_essImage Q,
      (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).mpr hQ, ?_⟩
    change (e.inv ≫ (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map a.hom.hom) ≫
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map b = f
    change a.hom.hom ≫ b = g at hab
    rw [Category.assoc, ← Functor.map_comp, hab, hg, Iso.inv_hom_id_assoc]

end Replacement

end Abelian

end LocalizationBridge


variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
variable (P : ObjectProperty A)

section Basic

variable [IsWeakSerreClass P]
variable [HasDerivedCategory.{w} P.FullSubcategory]

namespace Ambient

/-- The derived functor of the weak Serre inclusion preserves bounded-above
objects. -/
theorem obj_mem (X : DerivedCategory.Minus P.FullSubcategory) :
    (t.minus : ObjectProperty (DerivedCategory A))
      ((DerivedCategory.Minus.ι ⋙ P.ι.mapDerivedCategory).obj X) := by
  obtain ⟨n, hn⟩ := X.property
  letI := hn
  obtain ⟨K, hK, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE X.obj n
  letI := hK
  let e' : P.ι.mapDerivedCategory.obj X.obj ≅
      DerivedCategory.Q.obj ((P.ι.mapHomologicalComplex (.up ℤ)).obj K) :=
    P.ι.mapDerivedCategory.mapIso e ≪≫ P.ι.mapDerivedCategoryFactors.app K
  haveI : (DerivedCategory.Q.obj
      ((P.ι.mapHomologicalComplex (.up ℤ)).obj K)).IsLE n := inferInstance
  exact ⟨n, t.isLE_of_iso e'.symm n⟩

/-- The restriction of the derived weak Serre inclusion to bounded-above
derived categories. -/
noncomputable abbrev functor :
    DerivedCategory.Minus P.FullSubcategory ⥤ DerivedCategory.Minus A :=
  (t.minus : ObjectProperty (DerivedCategory A)).lift
    (DerivedCategory.Minus.ι ⋙ P.ι.mapDerivedCategory) (obj_mem P)

/-- Forgetting the bounded-above restriction recovers the unbounded derived
inclusion on bounded-above objects. -/
noncomputable def compιIso :
    functor P ⋙ DerivedCategory.Minus.ι ≅
      DerivedCategory.Minus.ι ⋙ P.ι.mapDerivedCategory :=
  (t.minus : ObjectProperty (DerivedCategory A)).liftCompιIso
    (DerivedCategory.Minus.ι ⋙ P.ι.mapDerivedCategory) (obj_mem P)

namespace functor

/-- The underlying object of the bounded-above ambient restriction is the
ordinary derived image under the inclusion. -/
@[simp, stacks 0FCL "bounded-above ambient comparison object computation"]
theorem obj_obj (X : DerivedCategory.Minus P.FullSubcategory) :
    ((functor P).obj X).obj = P.ι.mapDerivedCategory.obj X.obj := rfl

/-- The underlying morphism of the bounded-above ambient restriction is the
ordinary derived map under the inclusion. -/
@[simp, stacks 0FCL "bounded-above ambient comparison map computation"]
theorem map_hom {X Y : DerivedCategory.Minus P.FullSubcategory} (f : X ⟶ Y) :
    ((functor P).map f).hom = P.ι.mapDerivedCategory.map f.hom := rfl

end functor

end Ambient

/-- The bounded-above derived functor of the weak Serre inclusion has
cohomology in the ambient object property. -/
theorem obj_mem (X : DerivedCategory.Minus P.FullSubcategory) :
    DerivedCategory.Minus.cohomologyIn P ((Ambient.functor P).obj X) :=
  DerivedCategory.CohomologyIn.Comparison.obj_mem P X.obj

/-- The canonical bounded-above comparison from the derived category of the
weak Serre full subcategory to the ambient cohomology-in subcategory. -/
@[stacks 0FCL]
noncomputable abbrev functor :
    DerivedCategory.Minus P.FullSubcategory ⥤
      DerivedCategory.Minus.CohomologyIn P :=
  (DerivedCategory.Minus.cohomologyIn P).lift
    (Ambient.functor P) (obj_mem P)

/-- Forgetting the bounded-above comparison recovers the bounded-above
derived functor of the inclusion. -/
noncomputable def compιIso :
    functor P ⋙ (DerivedCategory.Minus.cohomologyIn P).ι ≅
      Ambient.functor P :=
  (DerivedCategory.Minus.cohomologyIn P).liftCompιIso
    (Ambient.functor P) (obj_mem P)

namespace functor

/-- Forgetting the cohomology condition on a bounded-above comparison object
recovers the ambient bounded-above restriction. -/
@[simp, stacks 0FCL "bounded-above comparison object computation"]
theorem obj_obj (X : DerivedCategory.Minus P.FullSubcategory) :
    ((functor P).obj X).obj = (Ambient.functor P).obj X := rfl

/-- Forgetting the cohomology condition on a bounded-above comparison map
recovers the ambient bounded-above restriction. -/
@[simp, stacks 0FCL "bounded-above comparison map computation"]
theorem map_hom {X Y : DerivedCategory.Minus P.FullSubcategory} (f : X ⟶ Y) :
    ((functor P).map f).hom = (Ambient.functor P).map f := rfl

end functor

omit [HasDerivedCategory A] [HasDerivedCategory P.FullSubcategory] in
/-- Homology of the ambient complex obtained from a complex in the weak Serre
subcategory belongs to `P`, by exactness of the inclusion. -/
theorem image_homology_mem (K : CochainComplex P.FullSubcategory ℤ) (n : ℤ) :
    P (((P.ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology n) :=
  P.prop_of_iso ((K.sc n).mapHomologyIso P.ι).symm (K.homology n).property


end Basic

/-- Regard a termwise-`P` complex as a complex in the full subcategory, without
selecting a new representative or changing any differential. -/
def termwiseComplex (K : CochainComplex A ℤ) (hK : ∀ n, P (K.X n)) :
    CochainComplex P.FullSubcategory ℤ where
  X n := ⟨K.X n, hK n⟩
  d i j := P.homMk (K.d i j)
  shape i j hij := by ext; exact K.shape i j hij
  d_comp_d' i j k _ _ := by ext; exact K.d_comp_d i j k

section Equivalence

variable [P.IsSerreClass]
variable [HasDerivedCategory.{w} P.FullSubcategory]

omit [HasDerivedCategory A] [HasDerivedCategory P.FullSubcategory] in
/-- The zero seed in the Serre replacement gives a bounded-above termwise
model, with its actual monomorphism and acyclic cokernel. -/
theorem exists_zeroSeed_replacement [P.HasEpiLift]
    (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyLE a)
    (hH : ∀ n : ℤ, P (K.homology n)) :
    ∃ (Q : CochainComplex A ℤ) (α : Q ⟶ K),
      Q.IsStrictlyLE a ∧ Mono α ∧ (Limits.cokernel α).Acyclic ∧
        (∀ n : ℤ, P (Q.X n)) := by
  obtain ⟨Q, α, hQ, hα, hc, hP, _⟩ :=
    CochainComplex.Minus.TermsIn.exists_seeded_mono_of_homology P a K hK hH
      (fun _ => ⊥) (fun _ => P.prop_of_isZero ((Limits.isZero_zero A).of_iso Subobject.botCoeIsoZero))
      (fun n => ⟨0, by simp⟩)
  exact ⟨Q, α, hQ, hα, hc, hP⟩

omit [HasDerivedCategory A] [HasDerivedCategory P.FullSubcategory] in
/-- A monomorphism with acyclic cokernel is inverted by the derived
localization. This uses the actual short exact cokernel sequence. -/
theorem quasiIso_of_mono_of_acyclic_cokernel
    {Q K : CochainComplex A ℤ} (α : Q ⟶ K) [Mono α]
    (hc : (Limits.cokernel α).Acyclic) : QuasiIso α := by
  let S := ShortComplex.mk α (Limits.cokernel.π α) (Limits.cokernel.condition α)
  have hS : S.ShortExact :=
    { exact := S.exact_of_g_is_cokernel (Limits.cokernelIsCokernel α) }
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  haveI : Mono (HomologicalComplex.homologyMap α n) :=
    (hS.homology_exact₁ (n - 1) n (by simp)).mono_g
      ((hc (n - 1)).isZero_homology.eq_of_src _ _)
  haveI : Epi (HomologicalComplex.homologyMap α n) :=
    (hS.homology_exact₂ n).epi_f ((hc n).isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

omit [HasDerivedCategory A] [HasDerivedCategory P.FullSubcategory] in
/-- Seed the replacement with the image of a specified chain map. The map
then factors through the actual replacement inclusion; in particular, this
can retain the numerator or denominator of a right roof. -/
theorem exists_replacement_containing_map [P.HasEpiLift]
    (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyLE a)
    (hH : ∀ n : ℤ, P (K.homology n))
    (U : CochainComplex A ℤ) (hU : ∀ n : ℤ, P (U.X n)) (f : U ⟶ K) :
    ∃ (Q : CochainComplex A ℤ) (α : Q ⟶ K) (g : U ⟶ Q),
      Q.IsStrictlyLE a ∧ Mono α ∧ QuasiIso α ∧
        (∀ n : ℤ, P (Q.X n)) ∧ g ≫ α = f := by
  classical
  let B (n : ℤ) := imageSubobject (f.f n)
  have hB (n : ℤ) : P (B n : A) :=
    P.prop_of_epi (factorThruImageSubobject (f.f n)) (hU n)
  have hBd (n : ℤ) : ∃ β : (B n : A) ⟶ (B (n + 1) : A),
      (B n).arrow ≫ K.d n (n + 1) = β ≫ (B (n + 1)).arrow := by
    let sq : Arrow.mk (f.f n) ⟶ Arrow.mk (f.f (n + 1)) :=
      Arrow.homMk (U.d n (n + 1)) (K.d n (n + 1)) (f.comm n (n + 1)).symm
    exact ⟨imageSubobjectMap sq, (imageSubobjectMap_arrow sq).symm⟩
  obtain ⟨Q, α, hQ, hm, hc, hP, hi⟩ :=
    CochainComplex.Minus.TermsIn.exists_seeded_mono_of_homology P a K hK hH B hB hBd
  letI := hm
  choose i hi using hi
  let g₀ (n : ℤ) := factorThruImageSubobject (f.f n) ≫ i n
  have hg (n : ℤ) : g₀ n ≫ α.f n = f.f n := by
    dsimp only [g₀]
    rw [Category.assoc, hi, imageSubobject_arrow_comp]
  let g : U ⟶ Q :=
    { f := g₀
      comm' := fun n m _ => by
        apply (cancel_mono (α.f m)).mp
        rw [Category.assoc, ← α.comm, ← Category.assoc, hg, Category.assoc, hg, f.comm] }
  refine ⟨Q, α, g, hQ, hm, quasiIso_of_mono_of_acyclic_cokernel α hc, hP, ?_⟩
  ext n
  exact hg n

/-- Essential surjectivity follows from the zero-seed replacement, without
using the comparison equivalence. The complex in the Serre subcategory is
obtained by lifting the terms and differentials of the replacement. -/
theorem essSurj_of_zeroSeed [P.HasEpiLift] : (functor P).EssSurj where
  mem_essImage X := by
    obtain ⟨a, ha⟩ := X.obj.property
    letI := ha
    obtain ⟨K, hK, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE X.obj.obj a
    have hH (n : ℤ) : P (K.homology n) := by
      exact P.prop_of_iso
        ((DerivedCategory.homologyFunctor A n).mapIso e ≪≫
          (DerivedCategory.homologyFunctorFactors A n).app K) (X.property n)
    obtain ⟨Q, α, hQ, hm, hc, hP⟩ := exists_zeroSeed_replacement P a K hK hH
    letI := hm
    have hα : QuasiIso α := quasiIso_of_mono_of_acyclic_cokernel α hc
    let qA : CochainComplex A ℤ ⥤ DerivedCategory.{w} A := DerivedCategory.Q
    have hαq : IsIso (qA.map α) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso A α).2 hα
    let eα : qA.obj Q ≅ qA.obj K := @asIso _ _ _ _ (qA.map α) hαq
    let L : CochainComplex P.FullSubcategory ℤ := Q.liftObjectProperty P hP
    haveI : L.IsStrictlyLE a :=
      (CochainComplex.isStrictlyLE_mapHomologicalComplex_obj_iff L P.ι a).mp hQ
    let Y : DerivedCategory.Minus P.FullSubcategory :=
      ⟨DerivedCategory.Q.obj L, ⟨a, inferInstance⟩⟩
    refine ⟨Y, ⟨(DerivedCategory.Minus.cohomologyIn P).isoMk
      ((t.minus : ObjectProperty (DerivedCategory A)).isoMk ?_)⟩⟩
    exact P.ι.mapDerivedCategoryFactors.app L ≪≫
      eα ≪≫ e.symm

omit [HasDerivedCategory A] [HasDerivedCategory P.FullSubcategory] in
/-- The seeded subcomplex construction, with its actual inclusion certified as a
quasi-isomorphism. The prescribed subobjects remain factorizations through that inclusion. -/
theorem exists_seeded_quasiIso [P.HasEpiLift]
    (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyLE a)
    (hH : ∀ n : ℤ, P (K.homology n))
    (B : ∀ n : ℤ, CategoryTheory.Subobject (K.X n))
    (hB : ∀ n : ℤ, P (B n : A))
    (hd : ∀ n : ℤ, ∃ β : (B n : A) ⟶ (B (n + 1) : A),
      (B n).arrow ≫ K.d n (n + 1) = β ≫ (B (n + 1)).arrow) :
    ∃ (Q : CochainComplex A ℤ) (α : Q ⟶ K),
      Q.IsStrictlyLE a ∧ Mono α ∧ QuasiIso α ∧
      (∀ n : ℤ, P (Q.X n)) ∧
      (∀ n : ℤ, ∃ i : (B n : A) ⟶ Q.X n, i ≫ α.f n = (B n).arrow) := by
  obtain ⟨Q, α, hQ, hm, hc, hP, hf⟩ :=
    CochainComplex.Minus.TermsIn.exists_seeded_mono_of_homology P a K hK hH B hB hd
  letI := hm
  exact ⟨Q, α, hQ, hm, quasiIso_of_mono_of_acyclic_cokernel α hc, hP, hf⟩

omit [HasDerivedCategory A] [HasDerivedCategory P.FullSubcategory] in
/-- A zero seed gives a bounded-above representative in the Serre subcategory. -/
theorem exists_termwise_quasiIso [P.HasEpiLift]
    (a : ℤ) (K : CochainComplex A ℤ) (hK : K.IsStrictlyLE a)
    (hH : ∀ n : ℤ, P (K.homology n)) :
    ∃ (Q : CochainComplex A ℤ) (α : Q ⟶ K),
      Q.IsStrictlyLE a ∧ QuasiIso α ∧ (∀ n : ℤ, P (Q.X n)) := by
  obtain ⟨Q, α, hQ, _, hα, hP, _⟩ := exists_seeded_quasiIso P a K hK hH
    (fun _ => ⊥)
    (fun _ => P.prop_of_iso CategoryTheory.Subobject.botCoeIsoZero.symm
      (P.prop_zero))
    (fun _ => ⟨0, by simp⟩)
  exact ⟨Q, α, hQ, hα, hP⟩

/-- Naturality of the canonical comparison with localization, in a form suited
to calculating images of roofs. -/
theorem map_Q {K L : CochainComplex P.FullSubcategory ℤ} (f : K ⟶ L) :
    P.ι.mapDerivedCategory.map (DerivedCategory.Q.map f) =
      P.ι.mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((P.ι.mapHomologicalComplex (ComplexShape.up ℤ)).map f) ≫
        P.ι.mapDerivedCategoryFactors.inv.app L :=
  (NatIso.naturality_2 P.ι.mapDerivedCategoryFactors f).symm

/-- Refine a bounded-above ambient roof by a termwise-`P` subcomplex. Both legs
then lift through the full inclusion, and the denominator is still a quasi-isomorphism. -/
theorem map_surjective_on_representatives [P.HasEpiLift]
    (K L : CochainComplex P.FullSubcategory ℤ) (a : ℤ) [K.IsStrictlyLE a]
    (φ : P.ι.mapDerivedCategory.obj (DerivedCategory.Q.obj K) ⟶
      P.ι.mapDerivedCategory.obj (DerivedCategory.Q.obj L)) :
    ∃ ψ : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L,
      P.ι.mapDerivedCategory.map ψ = φ := by
  let F := P.ι.mapHomologicalComplex (ComplexShape.up ℤ)
  let f := P.ι.mapDerivedCategoryFactors.inv.app K ≫ φ ≫
    P.ι.mapDerivedCategoryFactors.hom.app L
  obtain ⟨T, hT, s, hs, g, hf⟩ := DerivedCategory.right_fac_of_isStrictlyLE f a
  letI := hT
  letI := hs
  haveI : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso A s).mp hs
  have hH (n : ℤ) : P (T.homology n) :=
    P.prop_of_iso (asIso (HomologicalComplex.homologyMap s n)).symm
      (image_homology_mem P K n)
  obtain ⟨Q, α, hQ, hα, hP⟩ := exists_termwise_quasiIso P a T hT hH
  letI := hα
  let U := termwiseComplex P Q hP
  let s' : U ⟶ K := F.preimage (α ≫ s)
  let g' : U ⟶ L := F.preimage (α ≫ g)
  have hs' : F.map s' = α ≫ s := F.map_preimage _
  have hg' : F.map g' = α ≫ g := F.map_preimage _
  haveI : QuasiIso s' := by
    apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology s' P.ι).mp
    change QuasiIso (F.map s')
    rw [hs']
    infer_instance
  have hrel : DerivedCategory.Q.map (F.map s') ≫ f =
      DerivedCategory.Q.map (F.map g') := by
    rw [hs', hg', DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp, hf]
    simp [Category.assoc]
  have hrel' : P.ι.mapDerivedCategory.map (DerivedCategory.Q.map s') ≫ φ =
      P.ι.mapDerivedCategory.map (DerivedCategory.Q.map g') := by
    rw [map_Q, map_Q]
    calc
      (P.ι.mapDerivedCategoryFactors.hom.app U ≫
          DerivedCategory.Q.map (F.map s') ≫
          P.ι.mapDerivedCategoryFactors.inv.app K) ≫ φ =
          P.ι.mapDerivedCategoryFactors.hom.app U ≫
            (DerivedCategory.Q.map (F.map s') ≫ f) ≫
            P.ι.mapDerivedCategoryFactors.inv.app L := by simp [f, Category.assoc, Functor.comp_obj]
      _ = _ := by rw [hrel]
  refine ⟨inv (DerivedCategory.Q.map s') ≫ DerivedCategory.Q.map g', ?_⟩
  apply (cancel_epi (P.ι.mapDerivedCategory.map (DerivedCategory.Q.map s'))).mp
  simpa only [Functor.map_comp, Functor.map_inv, IsIso.hom_inv_id_assoc] using hrel'.symm

/-- Fullness on bounded-above derived objects follows by transporting the roof
calculation along their bounded-above representatives. -/
theorem ambient_full [P.HasEpiLift] : (Ambient.functor P).Full where
  map_surjective {X Y} f := by
    obtain ⟨a, hbound⟩ := X.property
    letI := hbound
    obtain ⟨K, hK, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE X.obj a
    obtain ⟨b, hbound⟩ := Y.property
    letI := hbound
    obtain ⟨L, hL, ⟨e'⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE Y.obj b
    letI := hK
    obtain ⟨g, hg⟩ := map_surjective_on_representatives P K L a
      (P.ι.mapDerivedCategory.map e.inv ≫ f.hom ≫ P.ι.mapDerivedCategory.map e'.hom)
    refine ⟨(t.minus : ObjectProperty (DerivedCategory P.FullSubcategory)).homMk
      (e.hom ≫ g ≫ e'.inv), ?_⟩
    ext
    change P.ι.mapDerivedCategory.map (e.hom ≫ g ≫ e'.inv) = f.hom
    simp only [Functor.map_comp, hg]
    simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      Functor.map_id, Category.id_comp, ← Functor.map_comp]
    change f.hom ≫ 𝟙 (P.ι.mapDerivedCategory.obj Y.obj) = f.hom
    exact Category.comp_id f.hom

/-- Equality after ambient localization can be witnessed by a common denominator
in the Serre subcategory. A bounded homotopy roof is first refined by a termwise-`P`
quasi-isomorphism, and faithfulness of the inclusion on homotopies reflects the equality. -/
theorem Q_map_injective [P.HasEpiLift]
    (K L : CochainComplex P.FullSubcategory ℤ) (a b : ℤ)
    [K.IsStrictlyLE a] [L.IsStrictlyLE b] (f g : K ⟶ L)
    (h : P.ι.mapDerivedCategory.map (DerivedCategory.Q.map f) =
      P.ι.mapDerivedCategory.map (DerivedCategory.Q.map g)) :
    DerivedCategory.Q.map f = DerivedCategory.Q.map g := by
  let F := P.ι.mapHomologicalComplex (ComplexShape.up ℤ)
  let H := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  have hA : DerivedCategory.Q.map (F.map f) = DerivedCategory.Q.map (F.map g) := by
    simpa [map_Q, Category.assoc, Functor.comp_obj] using congrArg
      (fun k => P.ι.mapDerivedCategoryFactors.inv.app K ≫ k ≫
        P.ι.mapDerivedCategoryFactors.hom.app L) h
  let U : HomotopyCategory.Minus A := ⟨H.obj (F.obj K), ⟨a, by
    change CochainComplex.IsStrictlyLE (F.obj K) a
    dsimp only [F]
    infer_instance⟩⟩
  let V : HomotopyCategory.Minus A := ⟨H.obj (F.obj L), ⟨b, by
    change CochainComplex.IsStrictlyLE (F.obj L) b
    dsimp only [F]
    infer_instance⟩⟩
  let f' : U ⟶ V := (HomotopyCategory.minus A).homMk (H.map (F.map f))
  let g' : U ⟶ V := (HomotopyCategory.minus A).homMk (H.map (F.map g))
  have h' : (DerivedCategory.Minus.Qh A).map f' =
      (DerivedCategory.Minus.Qh A).map g' := by
    ext
    change DerivedCategory.Qh.map (H.map (F.map f)) =
      DerivedCategory.Qh.map (H.map (F.map g))
    calc
      DerivedCategory.Qh.map (H.map (F.map f)) =
          (DerivedCategory.quotientCompQhIso A).hom.app (F.obj K) ≫
            DerivedCategory.Q.map (F.map f) ≫
            (DerivedCategory.quotientCompQhIso A).inv.app (F.obj L) :=
        (NatIso.naturality_2 (DerivedCategory.quotientCompQhIso A) (F.map f)).symm
      _ = (DerivedCategory.quotientCompQhIso A).hom.app (F.obj K) ≫
            DerivedCategory.Q.map (F.map g) ≫
            (DerivedCategory.quotientCompQhIso A).inv.app (F.obj L) := by rw [hA]
      _ = _ := NatIso.naturality_2 (DerivedCategory.quotientCompQhIso A) (F.map g)
  letI : (HomotopyCategory.Minus.quasiIso A).HasRightCalculusOfFractions := by
    rw [← HomotopyCategory.Minus.acyclic_trW_eq_quasiIso A]
    infer_instance
  obtain ⟨Z, s, hs, hfg⟩ := (MorphismProperty.map_eq_iff_precomp
    (DerivedCategory.Minus.Qh A) (HomotopyCategory.Minus.quasiIso A) f' g').mp h'
  obtain ⟨s₀, hs₀⟩ := H.map_surjective s.hom
  have hsqh : IsIso (DerivedCategory.Qh.map (H.map s₀)) := by
    apply (DerivedCategory.isIso_Qh_map_iff _).mpr
    rw [hs₀]
    exact hs
  have hsiso : IsIso (DerivedCategory.Q.map s₀) :=
    (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso A) s₀).mp hsqh
  haveI : QuasiIso s₀ := (DerivedCategory.isIso_Q_map_iff_quasiIso A s₀).mp hsiso
  obtain ⟨c, hZ⟩ := Z.property
  have hH (n : ℤ) : P (Z.obj.as.homology n) :=
    P.prop_of_iso (asIso (HomologicalComplex.homologyMap s₀ n)).symm
      (image_homology_mem P K n)
  obtain ⟨Q, α, hQ, hα, hP⟩ := exists_termwise_quasiIso P c Z.obj.as hZ hH
  letI := hα
  let T := termwiseComplex P Q hP
  let t : T ⟶ K := F.preimage (α ≫ s₀)
  have ht : F.map t = α ≫ s₀ := F.map_preimage _
  haveI : QuasiIso t := by
    apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology t P.ι).mp
    change QuasiIso (F.map t)
    rw [ht]
    infer_instance
  have hfg₀ : H.map s₀ ≫ H.map (F.map f) = H.map s₀ ≫ H.map (F.map g) := by
    have hh := congrArg (fun k => k.hom) hfg
    change s.hom ≫ H.map (F.map f) = s.hom ≫ H.map (F.map g) at hh
    rw [← hs₀] at hh
    exact hh
  have heq : (HomotopyCategory.quotient P.FullSubcategory (ComplexShape.up ℤ)).map
      (t ≫ f) =
      (HomotopyCategory.quotient P.FullSubcategory (ComplexShape.up ℤ)).map (t ≫ g) := by
    apply (P.ι.mapHomotopyCategory (ComplexShape.up ℤ)).map_injective
    simp only [Functor.mapHomotopyCategory_map]
    change H.map (F.map (t ≫ f)) = H.map (F.map (t ≫ g))
    rw [F.map_comp, F.map_comp, ht]
    simpa only [Functor.map_comp, Category.assoc] using H.map α ≫= hfg₀
  rw [← cancel_epi (DerivedCategory.Q.map t), ← DerivedCategory.Q.map_comp,
    ← DerivedCategory.Q.map_comp]
  exact DerivedCategory.Q_map_eq_of_homotopy P.FullSubcategory
    (HomotopyCategory.homotopyOfEq _ _ heq)

/-- Faithfulness on bounded-above representatives follows by clearing a roof
in the source, then reflecting equality of its numerator using a common refinement. -/
theorem map_injective_on_representatives [P.HasEpiLift]
    (K L : CochainComplex P.FullSubcategory ℤ) (a b : ℤ)
    [K.IsStrictlyLE a] [L.IsStrictlyLE b]
    (f g : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L)
    (h : P.ι.mapDerivedCategory.map f = P.ι.mapDerivedCategory.map g) : f = g := by
  have hzero : P.ι.mapDerivedCategory.map (f - g) = 0 := by
    rw [Functor.map_sub, h, sub_self]
  obtain ⟨T, hT, s, hs, k, hk⟩ := DerivedCategory.right_fac_of_isStrictlyLE (f - g) a
  letI := hT
  letI := hs
  have hnum : P.ι.mapDerivedCategory.map (DerivedCategory.Q.map k) =
      P.ι.mapDerivedCategory.map (DerivedCategory.Q.map (0 : T ⟶ L)) := by
    have hh := congrArg (fun z => P.ι.mapDerivedCategory.map (DerivedCategory.Q.map s) ≫ z) hzero
    simpa [hk, Functor.map_comp, Functor.map_inv] using hh
  have hkzero := Q_map_injective P T L a b k 0 hnum
  rw [Functor.map_zero] at hkzero
  rw [← sub_eq_zero, hk, hkzero, comp_zero]

/-- The ambient bounded-above comparison is faithful. -/
theorem ambient_faithful [P.HasEpiLift] : (Ambient.functor P).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨a, hbound⟩ := X.property
    letI := hbound
    obtain ⟨K, hK, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE X.obj a
    obtain ⟨b, hbound⟩ := Y.property
    letI := hbound
    obtain ⟨L, hL, ⟨e'⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE Y.obj b
    letI := hK
    letI := hL
    have hfg := map_injective_on_representatives P K L a b
      (e.inv ≫ f.hom ≫ e'.hom) (e.inv ≫ g.hom ≫ e'.hom)
      (by
        simpa only [Functor.map_comp, Ambient.functor.map_hom] using congrArg
          (fun z => P.ι.mapDerivedCategory.map e.inv ≫ z.hom ≫
            P.ι.mapDerivedCategory.map e'.hom) h)
    ext
    simpa only [cancel_epi, cancel_mono] using hfg

theorem essSurj [P.HasEpiLift] : (functor P).EssSurj := essSurj_of_zeroSeed P

/-- The bounded-above derived comparison is an equivalence for a Serre class
satisfying the epi-lift condition. -/
@[stacks 0FCL]
instance isEquivalence [P.HasEpiLift] : Functor.IsEquivalence (functor P) := by
  letI := ambient_full P
  letI := ambient_faithful P
  letI : (functor P).Full := Functor.Full.of_comp_faithful_iso (compιIso P)
  letI : (functor P).Faithful := Functor.Faithful.of_comp_iso (compιIso P)
  letI := essSurj P
  exact {}

variable [P.HasEpiLift]

#synth (functor P).EssSurj
#synth (functor P).Full
#synth (functor P).Faithful

end Equivalence

end CategoryTheory.DerivedCategory.Minus.CohomologyIn.Comparison
