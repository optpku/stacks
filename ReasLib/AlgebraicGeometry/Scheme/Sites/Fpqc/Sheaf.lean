module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import ReasLib.CategoryTheory.Sites.Over.SheafFiber

@[expose] public section

open CategoryTheory
open Opposite

universe u v

namespace AlgebraicGeometry

namespace FpqcSheafTest

open CategoryTheory.Over.SheafFiber

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- A family in the total presheaf glues by first gluing its structural arrows,
then gluing its sections over the resulting, specified arrow. -/
theorem total_isSheafFor_ofArrows {S T : Scheme.{u}}
    (F : (Over S)ᵒᵖ ⥤ Type (max u v)) {I : Type*}
    (U : I → Scheme.{u}) (f : ∀ i, U i ⟶ T)
    (hbase : Presieve.IsSheafFor (yoneda.obj S) (Presieve.ofArrows U f))
    (hfiber : ∀ a : T ⟶ S, Presieve.IsSheafFor F
      (Presieve.ofArrows (fun i ↦ Over.mk (f i ≫ a))
        (fun i ↦ Over.homMk (V := Over.mk a) (f i) rfl))) :
    Presieve.IsSheafFor (total F) (Presieve.ofArrows U f) := by
  rw [Presieve.isSheafFor_arrows_iff] at hbase ⊢
  intro x hx
  obtain ⟨a, ha, hau⟩ := hbase (fun i ↦ (x i).1) (by
    intro i j W gi gj h
    exact congrArg Sigma.fst (hx i j W gi gj h))
  change ∀ i, f i ≫ a = (x i).1 at ha
  let V (i : I) : Over S := Over.mk (f i ≫ a)
  let g (i : I) : V i ⟶ Over.mk a := Over.homMk (f i) rfl
  let s (i : I) : F.obj (op (V i)) := sectionOfTotal F (x i) (ha i).symm
  have hs : Presieve.Arrows.Compatible F g s := by
    intro i j W gi gj h
    have he := hx i j W.left gi.left gj.left ((Over.forget S).congr_map h)
    have hi : ((total F).map gi.left.op (x i)).1 = W.hom := by
      change gi.left ≫ (x i).1 = W.hom
      rw [← ha i]
      exact Over.w gi
    have hj : ((total F).map gj.left.op (x j)).1 = W.hom := by
      change gj.left ≫ (x j).1 = W.hom
      rw [← ha j]
      exact Over.w gj
    rw [← sectionOfTotal_map F gi (x i) (ha i).symm hi,
      ← sectionOfTotal_map F gj (x j) (ha j).symm hj]
    congr 1
  have hfa : Presieve.IsSheafFor F (Presieve.ofArrows V g) := hfiber a
  rw [Presieve.isSheafFor_arrows_iff] at hfa
  obtain ⟨t, ht, htu⟩ := hfa s hs
  refine ⟨⟨a, t⟩, ?_, ?_⟩
  · intro i
    exact (total_map_section F (g i) t).trans
      ((congrArg (Sigma.mk (f i ≫ a)) (ht i)).trans
        (mk_sectionOfTotal F (x i) (ha i).symm))
  · rintro ⟨b, z⟩ hz
    have hb : b = a := hau b (fun i ↦ congrArg Sigma.fst (hz i))
    subst b
    apply congrArg (Sigma.mk a)
    apply htu z
    intro i
    have hi := (total_map_section F (g i) z).symm.trans (hz i)
    exact eq_of_heq (Sigma.mk.inj
      (hi.trans (mk_sectionOfTotal F (x i) (ha i).symm).symm)).2

/-- A slice sheaf has a sheaf of total sections whenever the base is representable
and the topology is subcanonical. -/
theorem total_isSheaf (J : GrothendieckTopology Scheme.{u}) [J.Subcanonical]
    (S : Scheme.{u}) (F : (Over S)ᵒᵖ ⥤ Type (max u v))
    (hF : Presheaf.IsSheaf (J.over S) F) : Presheaf.IsSheaf J (total F) := by
  rw [isSheaf_iff_isSheaf_of_type] at hF ⊢
  intro T R hR
  obtain ⟨I, U, f, rfl⟩ := R.exists_eq_ofArrows
  rw [← Presieve.isSheafFor_iff_generate]
  apply total_isSheafFor_ofArrows F U f
  · exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (J := J) (yoneda.obj S)).isSheafFor _ hR
  · intro a
    apply hF.isSheafFor
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    change Sieve.ofArrows U f ∈ J T
    exact hR

/-- Reading the fiber over the identity recovers the specified slice sections. -/
def totalFiberIso {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type (max u v)) :
    F ≅ (fiber (projection F) (ULift.up (𝟙 S))).toFunctor :=
  NatIso.ofComponents (fun X ↦ {
    hom := ↾fun x ↦ ⟨⟨X.unop.hom, x⟩, by simp [fiber, projection]⟩
    inv := ↾fun x ↦ sectionOfTotal F x.val (by
      simpa [fiber, projection] using congrArg ULift.down x.property)
    hom_inv_id := by ext x; rfl
    inv_hom_id := by
      ext x
      apply Subtype.ext
      exact mk_sectionOfTotal F x.val _ }) (by
        intro X Y f
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext
        exact (total_map_section F f.unop x).symm)

/-- Sheafness of total sections implies sheafness in the slice. -/
theorem isSheaf_of_total (J : GrothendieckTopology Scheme.{u}) [J.Subcanonical]
    (S : Scheme.{u}) (F : (Over S)ᵒᵖ ⥤ Type (max u v))
    (hF : Presheaf.IsSheaf J (total F)) : Presheaf.IsSheaf (J.over S) F := by
  apply (Presheaf.isSheaf_of_iso_iff (totalFiberIso F)).mpr
  apply fiber_isSheaf J _ _ hF
  rw [isSheaf_iff_isSheaf_of_type]
  exact (Presieve.isSheaf_comp_uliftFunctor_iff J).mpr
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (J := J) (yoneda.obj S))

end FpqcSheafTest

/-- A presheaf on schemes over a base scheme is a sheaf for the fpqc topology. -/
abbrev isFpqcSheaf (S : Scheme.{u}) (F : (CategoryTheory.Over S)ᵒᵖ ⥤ Type v) : Prop :=
  Presheaf.IsSheaf (Scheme.fpqcTopology.over S) F

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Fpqc sheafness on schemes over a base is equivalent to Zariski sheafness
and the singleton sheaf condition for affine faithfully flat morphisms. -/
theorem isSheaf_fpqcTopology_over_iff_zariski_and_affineFaithfullyFlat
    (S : Scheme.{u}) (F : (CategoryTheory.Over S)ᵒᵖ ⥤ Type v) :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over S) F ↔
      Presheaf.IsSheaf (Scheme.zariskiTopology.over S) F ∧
        (∀ {U V : CategoryTheory.Over S} (f : V ⟶ U)
          [IsAffine U.left] [IsAffine V.left] [Flat f.left] [Surjective f.left],
          Presieve.IsSheafFor F (Presieve.singleton f)) := by
  constructor
  · intro hF
    refine ⟨hF.of_le (fun U R hR ↦ Scheme.zariskiTopology_le_fpqcTopology _ hR), ?_⟩
    intro U V f _ _ _ _
    apply ((isSheaf_iff_isSheaf_of_type _ _).mp hF).isSheafFor
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_generate,
      ← Sieve.arrows_generate_map_eq_functorPushforward, Sieve.generate_sieve]
    simpa using Precoverage.generate_mem_toGrothendieck f.left.singleton_mem_fpqcPrecoverage
  · rintro ⟨hzar, hff⟩
    let F' := F ⋙ uliftFunctor.{u}
    have hzar' : Presheaf.IsSheaf (Scheme.zariskiTopology.over S) F' := by
      rw [isSheaf_iff_isSheaf_of_type, Presieve.isSheaf_comp_uliftFunctor_iff]
      exact (isSheaf_iff_isSheaf_of_type _ _).mp hzar
    have htotal : Presheaf.IsSheaf Scheme.fpqcTopology
        (CategoryTheory.Over.SheafFiber.total F') := by
      rw [Scheme.fpqcTopology_eq_propQCTopology, isSheaf_iff_isSheaf_of_type,
        isSheaf_type_propQCTopology_iff]
      refine ⟨(isSheaf_iff_isSheaf_of_type _ _).mp
        (FpqcSheafTest.total_isSheaf _ S F' hzar'), ?_⟩
      intro R T f hf hs
      letI := hf
      letI := hs
      rw [← Presieve.ofArrows_pUnit.{0}]
      apply FpqcSheafTest.total_isSheafFor_ofArrows F'
      · simpa only [Presieve.ofArrows_pUnit] using
          (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
            (J := Scheme.fpqcTopology) (yoneda.obj S)).isSheafFor _
            (Precoverage.generate_mem_toGrothendieck
              (Spec.map f).singleton_mem_fpqcPrecoverage)
      · intro a
        rw [Presieve.ofArrows_of_unique]
        let U : Over S := Over.mk a
        let V : Over S := Over.mk (Spec.map f ≫ a)
        let g : V ⟶ U := Over.homMk (Spec.map f) rfl
        haveI : IsAffine U.left := inferInstanceAs (IsAffine (Spec R))
        haveI : IsAffine V.left := inferInstanceAs (IsAffine (Spec T))
        haveI : Flat g.left := hf
        haveI : Surjective g.left := hs
        exact Presieve.isSheafFor_comp_uliftFunctor_iff.mpr (hff g)
    rw [isSheaf_iff_isSheaf_of_type]
    apply (Presieve.isSheaf_comp_uliftFunctor_iff (Scheme.fpqcTopology.over S)).mp
    exact (isSheaf_iff_isSheaf_of_type _ _).mp
      (FpqcSheafTest.isSheaf_of_total _ S F' htotal)

end AlgebraicGeometry
