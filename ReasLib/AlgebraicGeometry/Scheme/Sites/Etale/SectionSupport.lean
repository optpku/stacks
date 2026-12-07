module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

variable {S : Scheme.{u}}

/-- A section vanishes on an open when its restriction to the corresponding étale subobject is
zero. -/
def vanishesOn (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (U : S.Etale)
    (σ : F.1.obj (op U)) (W : U.left.Opens) : Prop :=
  F.1.map
      (MorphismProperty.Over.homMk W.ι :
        (Scheme.Etale.mk (W.ι ≫ U.hom) : S.Etale) ⟶ U).op σ = 0

/-- The small-étale point induced by a geometric point of the underlying scheme of an étale
object. -/
noncomputable def geometricStalkPoint (U : S.Etale)
    (ū : Scheme.GeometricPoint U.left) : (S.smallEtaleTopology).Point :=
  @Scheme.pointSmallEtale S ū.K inferInstance
    (@IsSepClosed.of_isAlgClosed ū.K inferInstance ū.isAlgClosed) (ū.hom ≫ U.hom)

/-- The value of a local section in the geometric stalk determined by a geometric point. -/
noncomputable def geometricGerm (U : S.Etale)
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    (σ : F.1.obj (op U)) (ū : Scheme.GeometricPoint U.left) :
    (((geometricStalkPoint U ū).presheafFiber :
      (S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u}).obj F.1 : Type u) :=
  (geometricStalkPoint U ū).toPresheafFiber U
    (Over.homMk ū.hom :
      Over.mk (ū.hom ≫ U.hom) ⟶ (Scheme.Etale.forget S).obj U) F.1 σ

set_option backward.isDefEq.respectTransparency false in
/-- A local section has a largest Zariski open on which it vanishes. -/
theorem exists_largest_vanishing_open
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (U : S.Etale)
    (σ : F.1.obj (op U)) :
    ∃ W : U.left.Opens, vanishesOn F U σ W ∧
      ∀ V : U.left.Opens, vanishesOn F U σ V → V ≤ W := by
  let I := {V : U.left.Opens // vanishesOn F U σ V}
  let W : U.left.Opens := ⨆ i : I, i.val
  let V (i : I) : S.Etale := Scheme.Etale.mk (i.val.ι ≫ U.hom)
  let UW : S.Etale := Scheme.Etale.mk (W.ι ≫ U.hom)
  let a : UW ⟶ U := MorphismProperty.Over.homMk W.ι
  let f (i : I) : V i ⟶ UW := MorphismProperty.Over.homMk
    (U.left.homOfLE (show i.val ≤ W from le_iSup (fun i : I => i.val) i))
    (by simp [UW, V])
  have hc : Sieve.ofArrows V f ∈ S.smallEtaleTopology UW := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp x.property
    refine Set.mem_iUnion.mpr ⟨i, ⟨x.val, hi⟩, ?_⟩
    apply Subtype.ext
    exact U.left.homOfLE_apply (le_iSup (fun i : I => i.val) i) _
  have hf (i : I) : f i ≫ a =
      (MorphismProperty.Over.homMk i.val.ι : V i ⟶ U) := by
    apply MorphismProperty.Over.Hom.ext
    exact U.left.homOfLE_ι (le_iSup (fun i : I => i.val) i)
  let r := F.1.map a.op σ
  let e : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.1.obj (op UW) :=
    AddCommGrpCat.ofHom
      { toFun := fun n => n.down • r
        map_zero' := zero_zsmul _
        map_add' := fun _ _ => add_zsmul _ _ _ }
  have he : e = 0 := by
    apply F.property.hom_ext_ofArrows f hc
    intro i
    ext n
    simp only [CategoryTheory.Limits.zero_comp]
    change (F.1.map (f i).op).hom (n.down • r) = 0
    rw [map_zsmul]
    have hz : F.1.map (f i).op r = 0 := by
      change F.1.map (f i).op (F.1.map a.op σ) = 0
      rw [← AddCommGrpCat.comp_apply, ← F.1.map_comp, ← op_comp, hf]
      exact i.property
    rw [hz, smul_zero]
  have hr := ConcreteCategory.congr_hom he (ULift.up 1)
  refine ⟨W, ?_, ?_⟩
  · change r = 0
    change (1 : ℤ) • r = 0 at hr
    simpa only [one_zsmul] using hr
  · intro V hV
    exact le_iSup (fun i : I => i.val) ⟨V, hV⟩

set_option backward.isDefEq.respectTransparency false in
/-- For an étale morphism, a section vanishes after restriction exactly when its image lies in an
open on which it vanishes maximally. -/
theorem restrict_eq_zero_iff_image_subset
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (U : S.Etale)
    (σ : F.1.obj (op U)) (W : U.left.Opens)
    (hW : vanishesOn F U σ W)
    (hmax : ∀ V : U.left.Opens, vanishesOn F U σ V → V ≤ W)
    {V : S.Etale} (φ : V ⟶ U) :
    F.1.map φ.op σ = 0 ↔ Set.range φ.left ⊆ (W : Set U.left) := by
  constructor
  · intro hz
    let O : U.left.Opens := ⟨Set.range φ.left, φ.left.isOpenMap.isOpen_range⟩
    let UO : S.Etale := Scheme.Etale.mk (O.ι ≫ U.hom)
    let a : UO ⟶ U := MorphismProperty.Over.homMk O.ι
    let l := IsOpenImmersion.lift O.ι φ.left (by simpa [O])
    have hl : l ≫ O.ι = φ.left := IsOpenImmersion.lift_fac _ _ _
    let b : V ⟶ UO := MorphismProperty.Over.homMk l (by
      change l ≫ (O.ι ≫ U.hom) = V.hom
      rw [← Category.assoc, hl]
      exact φ.w)
    have hb : b ≫ a = φ := by apply MorphismProperty.Over.Hom.ext; exact hl
    have hc : Sieve.ofArrows (fun _ : Unit => V) (fun _ => b) ∈ S.smallEtaleTopology UO := by
      apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨y, hy⟩ := x.property
      have hxy : l y = x := by
        apply Subtype.ext
        change O.ι (l y) = x.val
        rw [← Scheme.Hom.comp_apply, hl]
        exact hy
      exact Set.mem_iUnion.mpr ⟨(), y, hxy⟩
    have hv : vanishesOn F U σ O := by
      let r := F.1.map a.op σ
      let e : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.1.obj (op UO) :=
        AddCommGrpCat.ofHom
          { toFun := fun n => n.down • r
            map_zero' := zero_zsmul _
            map_add' := fun _ _ => add_zsmul _ _ _ }
      have he : e = 0 := by
        apply F.property.hom_ext_ofArrows (fun _ : Unit => b) hc
        intro i
        ext n
        simp only [CategoryTheory.Limits.zero_comp]
        change (F.1.map b.op).hom (n.down • r) = 0
        rw [map_zsmul]
        have hr : F.1.map b.op r = 0 := by
          change F.1.map b.op (F.1.map a.op σ) = 0
          rw [← AddCommGrpCat.comp_apply, ← F.1.map_comp, ← op_comp, hb, hz]
        rw [hr, smul_zero]
      have hr := ConcreteCategory.congr_hom he (ULift.up 1)
      change (1 : ℤ) • r = 0 at hr
      change r = 0
      simpa only [one_zsmul] using hr
    exact hmax O hv
  · intro h
    let l := IsOpenImmersion.lift W.ι φ.left (by simpa using h)
    have hl : l ≫ W.ι = φ.left := IsOpenImmersion.lift_fac _ _ _
    let a : Scheme.Etale.mk (W.ι ≫ U.hom) ⟶ U := MorphismProperty.Over.homMk W.ι
    let b : V ⟶ Scheme.Etale.mk (W.ι ≫ U.hom) := MorphismProperty.Over.homMk l (by
      change l ≫ (W.ι ≫ U.hom) = V.hom
      rw [← Category.assoc, hl]
      exact φ.w)
    have hb : b ≫ a = φ := by apply MorphismProperty.Over.Hom.ext; exact hl
    rw [← hb, op_comp, F.1.map_comp, AddCommGrpCat.comp_apply]
    change F.1.map b.op (F.1.map a.op σ) = 0
    rw [show F.1.map a.op σ = 0 from hW]
    exact map_zero _

set_option backward.isDefEq.respectTransparency false in
/-- A geometric germ vanishes exactly at the geometric points contained in the maximal vanishing
open. -/
theorem geometric_germ_eq_zero_iff_mem
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (U : S.Etale)
    (σ : F.1.obj (op U)) (W : U.left.Opens)
    (hW : vanishesOn F U σ W)
    (hmax : ∀ V : U.left.Opens, vanishesOn F U σ V → V ≤ W)
    (ū : Scheme.GeometricPoint U.left) :
    geometricGerm U F σ ū = 0 ↔ ū.image ∈ W := by
  letI := ū.field
  letI := ū.isAlgClosed
  let p := geometricStalkPoint U ū
  let x : p.fiber.obj U := Over.homMk ū.hom
  have he : geometricGerm U F σ ū = 0 ↔
      ∃ (V : S.Etale) (φ : V ⟶ U) (v : p.fiber.obj V),
        p.fiber.map φ v = x ∧ F.1.map φ.op σ = 0 := by
    have h := p.toPresheafFiber_eq_iff' U x σ (0 : F.1.obj (op U))
    change p.toPresheafFiber U x F.1 σ = 0 ↔ _
    simpa only [map_zero] using h
  rw [he]
  constructor
  · rintro ⟨V, φ, v, hv, hz⟩
    have hh : v.left ≫ φ.left = ū.hom := congrArg (fun f => f.left) hv
    have hi : φ.left (v.left (default : Spec (CommRingCat.of ū.K))) = ū.image :=
      congrArg (fun f : Spec (CommRingCat.of ū.K) ⟶ U.left => f default) hh
    rw [← hi]
    exact (restrict_eq_zero_iff_image_subset F U σ W hW hmax φ).mp hz ⟨_, rfl⟩
  · intro hu
    have hrange : Set.range ū.hom ⊆ Set.range W.ι := by
      rintro _ ⟨y, rfl⟩
      have hy : y = default := Subsingleton.elim _ _
      subst y
      exact ⟨⟨ū.image, hu⟩, rfl⟩
    let l := IsOpenImmersion.lift W.ι ū.hom hrange
    have hl : l ≫ W.ι = ū.hom := IsOpenImmersion.lift_fac _ _ _
    let V : S.Etale := Scheme.Etale.mk (W.ι ≫ U.hom)
    let φ : V ⟶ U := MorphismProperty.Over.homMk W.ι
    let v : p.fiber.obj V := Over.homMk l (by
      change l ≫ (W.ι ≫ U.hom) = ū.hom ≫ U.hom
      rw [← Category.assoc, hl])
    refine ⟨V, φ, v, ?_, hW⟩
    apply CategoryTheory.Over.OverMorphism.ext
    exact hl

end AlgebraicGeometry.Scheme.Etale

end
