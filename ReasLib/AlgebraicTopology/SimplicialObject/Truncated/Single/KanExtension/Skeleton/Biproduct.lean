module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Single.KanExtension.Skeleton
public import ReasLib.AlgebraicTopology.SimplexCategory.EpiMono.Biproduct
public import ReasLib.CategoryTheory.Limits.Shapes.Biproducts.Diagonal

/-!
# Biproduct model for the skeleton of a concentrated truncated simplicial object

This leaf identifies each pointwise skeleton colimit with the biproduct indexed by epic simplex
morphisms and packages the identification naturally in the coefficient object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open SimplexCategory
open scoped SimplexCategory.Truncated Simplicial

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Truncated

variable {A : Type u} [Category.{v} A]

namespace concentrated.skeleton.biproduct

variable [HasZeroObject A] [HasZeroMorphisms A]

namespace Internal

open skeleton.Internal

/-- The top-degree cocone leg into the biproduct of epic maps `[n] ⟶ [k]`; it is zero when the
associated map is not epic. -/
private noncomputable def coconeApp (B : A) {k n : ℕ}
    [HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B)]
    (j : CostructuredArrow (SimplexCategory.Truncated.inclusion k).op (op ⦋n⦌))
    (hX : j.left.unop.1.len = k) :
    (diagram B k n).obj j ⟶ ⨁ fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B :=
  @dite _ (Epi (j.hom.unop ≫ eqToHom (SimplexCategory.ext hX)))
    (Classical.propDecidable _)
    (fun hf ↦
      eqToHom (if_pos hX) ≫
        Limits.biproduct.ι (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B)
          ⟨j.hom.unop ≫ eqToHom (SimplexCategory.ext hX), hf⟩)
    (fun _ ↦ 0)

/-- The raw component used to assemble the explicit biproduct-valued skeleton cocone. -/
private noncomputable def natTransApp (B : A) {k n : ℕ}
    [HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B)]
    (j : CostructuredArrow (SimplexCategory.Truncated.inclusion k).op (op ⦋n⦌)) :
    (diagram B k n).obj j ⟶ ⨁ fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B :=
  if hX : j.left.unop.1.len = k then coconeApp B j hX else 0

/-- The raw skeleton cocone components `natTransApp B` are natural in the costructured arrow. -/
private theorem natTrans_naturality (B : A) {k n : ℕ}
    [HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B)]
    {j j' : CostructuredArrow (SimplexCategory.Truncated.inclusion k).op (op ⦋n⦌)}
    (φ : j ⟶ j') :
    (diagram B k n).map φ ≫ natTransApp B j' =
      natTransApp B j ≫
        ((Functor.const _).obj (⨁ fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B)).map φ := by
  set_option backward.isDefEq.respectTransparency false in
    classical
    obtain ⟨X, f, rfl⟩ := j.mk_surjective
    obtain ⟨Y, g, rfl⟩ := j'.mk_surjective
    obtain ⟨⟨⟨x⟩, hx⟩⟩ := X
    obtain ⟨⟨⟨y⟩, hy⟩⟩ := Y
    have hw : g.unop ≫ φ.left.unop.hom = f.unop := by
      simpa using congrArg Quiver.Hom.unop φ.w
    by_cases hxk : x = k
    · subst x
      by_cases hf : Mono f
      · letI := hf
        haveI : Epi f.unop := inferInstance
        have hyk : y = k := by
          by_contra h
          haveI : Epi (g.unop ≫ φ.left.unop.hom) := by rw [hw]; infer_instance
          haveI : Epi φ.left.unop.hom := epi_of_epi g.unop φ.left.unop.hom
          exact h (Nat.le_antisymm hy (SimplexCategory.len_le_of_epi φ.left.unop.hom))
        subst y
        by_cases hφ : φ.left.unop.hom = 𝟙 ⦋k⦌
        · have hw' : g.unop ≫ 𝟙 ⦋k⦌ = f.unop :=
            (congrArg (fun a : ⦋k⦌ ⟶ ⦋k⦌ ↦ g.unop ≫ a) hφ).symm.trans hw
          have hgf : g = f := Quiver.Hom.unop_inj
            ((Category.comp_id g.unop).symm.trans hw')
          subst f
          letI : Mono g := hf
          have hg : Mono g := inferInstance
          simp [natTransApp, coconeApp, diagram, concentrated, concentrated.raw.map,
            concentrated.raw.topEndomorphism, hφ, hg]
          exact Category.id_comp _
        · haveI : Epi (g.unop ≫ φ.left.unop.hom) := by rw [hw]; infer_instance
          haveI : Epi φ.left.unop.hom := epi_of_epi g.unop φ.left.unop.hom
          exact (hφ (SimplexCategory.eq_id_of_epi _)).elim
      · by_cases hyk : y = k
        · subst y
          by_cases hφ : φ.left.unop.hom = 𝟙 ⦋k⦌
          · have hw' : g.unop ≫ 𝟙 ⦋k⦌ = f.unop :=
              (congrArg (fun a : ⦋k⦌ ⟶ ⦋k⦌ ↦ g.unop ≫ a) hφ).symm.trans hw
            have hgf : g = f := Quiver.Hom.unop_inj
              ((Category.comp_id g.unop).symm.trans hw')
            subst f
            simp [natTransApp, coconeApp, diagram, concentrated, concentrated.raw.map,
              concentrated.raw.topEndomorphism, hφ, hf]
          · rw [show (diagram B k n).map φ = 0 by
              simp [diagram, concentrated, concentrated.raw.map,
                concentrated.raw.topEndomorphism, hφ]]
            simp [natTransApp, coconeApp, diagram, concentrated, concentrated.raw.map, hf]
        · have hleg : natTransApp B (CostructuredArrow.mk g) = 0 := by
            simp [natTransApp, hyk]
          rw [hleg, comp_zero]
          simp [natTransApp, coconeApp, diagram, concentrated, concentrated.raw.map, hf]
    · have hz : IsZero ((diagram B k n).obj (CostructuredArrow.mk f)) := by
        change IsZero (if x = k then B else ⊥_ A)
        rw [if_neg hxk]
        exact initialIsInitial.isZero
      exact hz.eq_of_src _ _

/-- The natural transformation underlying the explicit biproduct-valued skeleton cocone. -/
private noncomputable def natTrans (B : A) (k n : ℕ)
    [HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B)] :
    diagram B k n ⟶ (Functor.const _).obj (⨁ fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B) where
  app := natTransApp B
  naturality _ _ φ := natTrans_naturality B φ

/-- A component of the skeleton cocone natural transformation is its explicit raw component. -/
private theorem natTrans.app (B : A) {k n : ℕ}
    [HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B)]
    (j : CostructuredArrow (SimplexCategory.Truncated.inclusion k).op (op ⦋n⦌)) :
    (natTrans B k n).app j = natTransApp B j := rfl

/-- An explicit biproduct-valued cocone on the pointwise skeleton diagram. A leg is zero away
from top degree or when its associated map `[n] ⟶ [k]` is not epic. -/
private noncomputable def cocone (B : A) (k n : ℕ)
    [HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B)] : Cocone (diagram B k n) where
  pt := ⨁ fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B
  ι := natTrans B k n

/-- The comparison from the pointwise skeleton colimit to its explicit biproduct model. -/
private noncomputable def colimitToBiproduct (B : A) (k n : ℕ)
    [HasColimit (diagram B k n)]
    [HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B)] :
    colimit (diagram B k n) ⟶ ⨁ fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B :=
  colimit.desc (diagram B k n) (cocone B k n)

/-- The comparison from the explicit biproduct model to the pointwise skeleton colimit. -/
private noncomputable def biproductToColimit (B : A) (k n : ℕ)
    [HasColimit (diagram B k n)]
    [HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B)] :
    (⨁ fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B) ⟶ colimit (diagram B k n) :=
  Limits.biproduct.desc fun f ↦
    (topIso B k).hom ≫ colimit.ι (diagram B k n) (topArrow f)

/-- The skeleton colimit comparison followed by its inverse is the identity. -/
private theorem colimitIso.hom_inv_id (B : A) (k n : ℕ)
    [HasColimit (diagram B k n)]
    [HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B)] :
    colimitToBiproduct B k n ≫ biproductToColimit B k n =
      𝟙 (colimit (diagram B k n)) := by
  set_option backward.isDefEq.respectTransparency false in
    classical
    apply colimit.hom_ext
    intro j
    simp only [Category.assoc, colimitToBiproduct, colimit.ι_desc_assoc, Category.comp_id]
    change natTransApp B j ≫ biproductToColimit B k n = colimit.ι (diagram B k n) j
    obtain ⟨X, f, rfl⟩ := j.mk_surjective
    obtain ⟨⟨⟨x⟩, hx⟩⟩ := X
    by_cases hxk : x = k
    · subst x
      by_cases hf : Mono f
      · simp [natTransApp, coconeApp, biproductToColimit, topIso, topHom,
          topArrow, hf, Category.assoc]
        rfl
      · have hleg : natTransApp B (CostructuredArrow.mk f) = 0 := by
          simp [natTransApp, coconeApp, hf]
        rw [hleg, zero_comp]
        symm
        have hf₀ : ¬ Epi f.unop := by
          intro h
          apply hf
          exact (CategoryTheory.unop_epi_iff f).mp h
        cases k with
        | zero =>
          exact (hf₀ (SimplexCategory.epi_iff_surjective.mpr
            (fun j ↦ ⟨0, by
              apply Fin.ext
              have hj : j.val < 1 := by simpa using j.isLt
              have hfj : (f.unop.toOrderHom 0).val < 1 := by
                simpa using (f.unop.toOrderHom 0).isLt
              omega⟩))).elim
        | succ k =>
          obtain ⟨i, g, hg⟩ := eq_comp_δ_of_not_surjective f.unop
            (fun hsurj ↦ hf₀ (SimplexCategory.epi_iff_surjective.mpr hsurj))
          let j₀ : CostructuredArrow (SimplexCategory.Truncated.inclusion (k + 1)).op
              (op ⦋n⦌) :=
            CostructuredArrow.mk (Y := op (⟨⦋k⦌, Nat.le_succ k⟩ :
              SimplexCategory.Truncated (k + 1))) g.op
          let d₀ : op (top (k + 1)) ⟶
              op (⟨⦋k⦌, Nat.le_succ k⟩ : SimplexCategory.Truncated (k + 1)) :=
            (ObjectProperty.homMk (SimplexCategory.δ i)).op
          let d : (CostructuredArrow.mk f).left ⟶ j₀.left :=
            eqToHom (by rfl) ≫ d₀
          let φ : CostructuredArrow.mk f ⟶ j₀ :=
            CostructuredArrow.homMk d (by
              change (SimplexCategory.Truncated.inclusion (k + 1)).op.map d ≫ g.op = f
              simp [d, d₀]
              rw [← op_comp, ← hg, Quiver.Hom.op_unop])
          have hs : (diagram B (k + 1) n).map φ = 0 := by
            simp [diagram, concentrated, concentrated.raw.map, φ, d, j₀]
          have hw := colimit.w (diagram B (k + 1) n) φ
          rw [hs, zero_comp] at hw
          exact hw.symm
    · have hz : IsZero ((diagram B k n).obj (CostructuredArrow.mk f)) := by
        change IsZero (if x = k then B else ⊥_ A)
        rw [if_neg hxk]
        exact initialIsInitial.isZero
      exact hz.eq_of_src _ _

/-- The inverse skeleton colimit comparison followed by the comparison is the identity. -/
private theorem colimitIso.inv_hom_id (B : A) (k n : ℕ)
    [HasColimit (diagram B k n)]
    [HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B)] :
    biproductToColimit B k n ≫ colimitToBiproduct B k n =
      𝟙 (⨁ fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B) := sorry

/-- The pointwise skeleton colimit is explicitly isomorphic to the biproduct indexed by
epimorphisms `[n] ⟶ [k]`. -/
private noncomputable def colimitIso (B : A) (k n : ℕ)
    [HasColimit (diagram B k n)]
    [HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B)] :
    colimit (diagram B k n) ≅ ⨁ fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B where
  hom := colimitToBiproduct B k n
  inv := biproductToColimit B k n
  hom_inv_id := colimitIso.hom_inv_id B k n
  inv_hom_id := colimitIso.inv_hom_id B k n

end Internal

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- Evaluate the private pointwise colimit comparison used by the public decomposition. -/
private noncomputable def buildIso (B : A) (k n : ℕ)
    [HasColimit (skeleton.Internal.diagram B k n)]
    [HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B)] :
    colimit (skeleton.Internal.diagram B k n) ≅
      ⨁ fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B :=
  Internal.colimitIso B k n

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- The explicit degree-`n` biproduct decomposition of the skeleton of `concentrated B k`. -/
@[stacks 0190 "degreewise skeleton biproduct decomposition"]
noncomputable def iso (B : A) (k n : ℕ)
    [(concentrated B k).HasPointwiseSkeleton]
    [HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B)] :
    (concentrated B k).skeleton.obj (op ⦋n⦌) ≅
      ⨁ fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B :=
  ((SimplexCategory.Truncated.inclusion k).op.leftKanExtensionObjIsoColimit
      (concentrated B k) (op ⦋n⦌)).trans (buildIso B k n)

/-- Under `biproduct.iso`, `skeleton.ι B f` is the canonical inclusion of the `f`-summand. -/
@[reassoc (attr := simp), stacks 0190 "skeleton biproduct inclusion formula"]
theorem ι_iso_hom (B : A) {k n : ℕ}
    [(concentrated B k).HasPointwiseSkeleton]
    [HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B)] (f : EpiHom ⦋n⦌ ⦋k⦌) :
    skeleton.ι B f ≫ (iso B k n).hom =
      Limits.biproduct.ι (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B) f := sorry

/-- The inverse skeleton biproduct comparison recovers each canonical summand inclusion. -/
@[reassoc (attr := simp), stacks 0190 "inverse skeleton biproduct inclusion formula"]
theorem ι_iso_inv (B : A) {k n : ℕ}
    [(concentrated B k).HasPointwiseSkeleton]
    [HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B)] (f : EpiHom ⦋n⦌ ⦋k⦌) :
    Limits.biproduct.ι (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ B) f ≫ (iso B k n).inv =
      skeleton.ι B f := by
  rw [← ι_iso_hom B f, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The objectwise skeleton biproduct comparisons are natural in the coefficient object. -/
@[stacks 0190 "concentrated skeleton biproduct naturality"]
theorem iso.hom_naturality (k n : ℕ)
    [∀ X : A, HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ X)]
    [SimplicialObject.Truncated.HasPointwiseSkeletons A k]
    {B D : A} (f : B ⟶ D) :
    (skeleton.degree.functor (A := A) k n).map f ≫ (iso D k n).hom =
      (iso B k n).hom ≫
        (Limits.biproduct.diagonal (C := A) (EpiHom ⦋n⦌ ⦋k⦌)).map f := sorry

/-- The inverse skeleton biproduct comparison is natural in the coefficient object. -/
@[reassoc (attr := simp), stacks 0190 "inverse concentrated skeleton biproduct naturality"]
theorem iso.inv_naturality (k n : ℕ)
    [∀ X : A, HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ X)]
    [SimplicialObject.Truncated.HasPointwiseSkeletons A k]
    {B D : A} (f : B ⟶ D) :
    (Limits.biproduct.diagonal (C := A) (EpiHom ⦋n⦌ ⦋k⦌)).map f ≫ (iso D k n).inv =
      (iso B k n).inv ≫ (skeleton.degree.functor (A := A) k n).map f := sorry

/-- In a fixed simplicial degree, the skeleton of the concentrated-object functor is naturally
isomorphic to the biproduct of its coefficient summands. -/
@[stacks 0190 "natural concentrated skeleton biproduct decomposition"]
noncomputable def natIso (k n : ℕ)
    [∀ X : A, HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ X)]
    [SimplicialObject.Truncated.HasPointwiseSkeletons A k] :
    skeleton.degree.functor (A := A) k n ≅
      Limits.biproduct.diagonal (C := A) (EpiHom ⦋n⦌ ⦋k⦌) :=
  NatIso.ofComponents (fun B ↦ iso B k n)
    (fun f ↦ iso.hom_naturality k n f)

/-- A component of the natural skeleton decomposition is the objectwise biproduct comparison. -/
@[simp, stacks 0190 "natural skeleton decomposition component"]
theorem natIso.app (k n : ℕ)
    [∀ X : A, HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ X)]
    [SimplicialObject.Truncated.HasPointwiseSkeletons A k] (B : A) :
    (natIso (A := A) k n).app B = iso B k n := rfl

/-- The forward component of the natural skeleton decomposition is the objectwise comparison. -/
@[simp, stacks 0190 "natural skeleton decomposition forward component"]
theorem natIso.hom_app (k n : ℕ)
    [∀ X : A, HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ X)]
    [SimplicialObject.Truncated.HasPointwiseSkeletons A k] (B : A) :
    (natIso (A := A) k n).hom.app B = (iso B k n).hom := rfl

/-- The inverse component of the natural skeleton decomposition is the inverse objectwise
comparison. -/
@[simp, stacks 0190 "natural skeleton decomposition inverse component"]
theorem natIso.inv_app (k n : ℕ)
    [∀ X : A, HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ X)]
    [SimplicialObject.Truncated.HasPointwiseSkeletons A k] (B : A) :
    (natIso (A := A) k n).inv.app B = (iso B k n).inv := rfl

/-- The natural skeleton decomposition carries each canonical summand map to the corresponding
coefficient inclusion. -/
@[simp, stacks 0190 "natural skeleton decomposition on summands"]
theorem natIso.ι_hom {k n : ℕ}
    [∀ X : A, HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ X)]
    [SimplicialObject.Truncated.HasPointwiseSkeletons A k]
    (a : EpiHom ⦋n⦌ ⦋k⦌) :
    skeleton.degree.ι (A := A) a ≫ (natIso (A := A) k n).hom =
      Limits.biproduct.diagonal.ι (C := A) a := by
  ext B
  exact ι_iso_hom B a

/-- The inverse natural skeleton decomposition carries each coefficient inclusion back to the
canonical skeleton summand map. -/
@[simp, stacks 0190 "inverse natural skeleton decomposition on summands"]
theorem natIso.ι_inv {k n : ℕ}
    [∀ X : A, HasBiproduct (fun _ : EpiHom ⦋n⦌ ⦋k⦌ ↦ X)]
    [SimplicialObject.Truncated.HasPointwiseSkeletons A k]
    (a : EpiHom ⦋n⦌ ⦋k⦌) :
    Limits.biproduct.diagonal.ι (C := A) a ≫ (natIso (A := A) k n).inv =
      skeleton.degree.ι (A := A) a := by
  ext B
  exact ι_iso_inv B a

end concentrated.skeleton.biproduct

end CategoryTheory.SimplicialObject.Truncated
