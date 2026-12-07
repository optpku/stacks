module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Single.KanExtension.Coskeleton
public import ReasLib.AlgebraicTopology.SimplexCategory.EpiMono.Biproduct
public import ReasLib.CategoryTheory.Limits.Shapes.Biproducts.Diagonal

/-!
# Biproduct model for the coskeleton of a concentrated truncated simplicial object

This leaf identifies each pointwise coskeleton limit with the biproduct indexed by monic simplex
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

namespace concentrated.coskeleton.biproduct

variable [HasZeroObject A] [HasZeroMorphisms A]

namespace Internal

open coskeleton.Internal

/-- The top-degree cone leg out of the biproduct of monic maps `[k] ⟶ [n]`; it is zero when the
associated map is not monic. -/
private noncomputable def coneApp (B : A) {k n : ℕ}
    [HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B)]
    (j : StructuredArrow (op ⦋n⦌) (SimplexCategory.Truncated.inclusion k).op)
    (hX : j.right.unop.1.len = k) :
    (⨁ fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B) ⟶ (diagram B k n).obj j :=
  @dite _ (Mono (eqToHom (SimplexCategory.ext hX).symm ≫ j.hom.unop))
    (Classical.propDecidable _)
    (fun hf ↦
      Limits.biproduct.π (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B)
          ⟨eqToHom (SimplexCategory.ext hX).symm ≫ j.hom.unop, hf⟩ ≫
        eqToHom (if_pos hX).symm)
    (fun _ ↦ 0)

/-- The raw component used to assemble the explicit biproduct-valued coskeleton cone. -/
private noncomputable def natTransApp (B : A) {k n : ℕ}
    [HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B)]
    (j : StructuredArrow (op ⦋n⦌) (SimplexCategory.Truncated.inclusion k).op) :
    (⨁ fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B) ⟶ (diagram B k n).obj j :=
  if hX : j.right.unop.1.len = k then coneApp B j hX else 0

/-- The raw coskeleton cone components `natTransApp B` are natural in the structured arrow. -/
private theorem natTrans_naturality (B : A) {k n : ℕ}
    [HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B)]
    {j j' : StructuredArrow (op ⦋n⦌) (SimplexCategory.Truncated.inclusion k).op}
    (φ : j ⟶ j') :
    ((Functor.const _).obj (⨁ fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B)).map φ ≫
        natTransApp B j' =
      natTransApp B j ≫ (diagram B k n).map φ := by
  set_option backward.isDefEq.respectTransparency false in
    classical
    obtain ⟨X, f, rfl⟩ := j.mk_surjective
    obtain ⟨Y, g, rfl⟩ := j'.mk_surjective
    obtain ⟨⟨⟨x⟩, hx⟩⟩ := X
    obtain ⟨⟨⟨y⟩, hy⟩⟩ := Y
    have hw : φ.right.unop.hom ≫ f.unop = g.unop := by
      simpa using congrArg Quiver.Hom.unop φ.w
    by_cases hyk : y = k
    · subst y
      by_cases hxk : x = k
      · subst x
        by_cases hφ : φ.right.unop.hom = 𝟙 ⦋k⦌
        · have hw' : 𝟙 ⦋k⦌ ≫ f.unop = g.unop :=
            (congrArg (fun a : ⦋k⦌ ⟶ ⦋k⦌ ↦ a ≫ f.unop) hφ).symm.trans hw
          have hfg : f = g := Quiver.Hom.unop_inj
            ((Category.id_comp f.unop).symm.trans hw')
          subst g
          simp [diagram, concentrated, concentrated.raw.map,
            concentrated.raw.topEndomorphism, hφ]
          exact (Category.id_comp _).trans (Category.comp_id _).symm
        · have hg : ¬ Mono g.unop := by
            intro hg
            haveI := hg
            haveI : Mono (φ.right.unop.hom ≫ f.unop) := by rwa [hw]
            haveI : Mono φ.right.unop.hom := mono_of_mono _ f.unop
            exact hφ (SimplexCategory.eq_id_of_mono _)
          simp [natTransApp, coneApp, diagram, concentrated, concentrated.raw.map,
            concentrated.raw.topEndomorphism, hφ, hg]
      · have hg : ¬ Mono g.unop := by
          intro hg
          haveI := hg
          haveI : Mono (φ.right.unop.hom ≫ f.unop) := by rwa [hw]
          haveI : Mono φ.right.unop.hom := mono_of_mono _ f.unop
          exact hxk (Nat.le_antisymm hx (SimplexCategory.len_le_of_mono φ.right.unop.hom))
        simp [natTransApp, coneApp, diagram, concentrated, concentrated.raw.map, hxk, hg]
    · have hz : IsZero ((diagram B k n).obj (StructuredArrow.mk g)) := by
        change IsZero (if y = k then B else ⊥_ A)
        rw [if_neg hyk]
        exact initialIsInitial.isZero
      exact hz.eq_of_tgt _ _

/-- The natural transformation underlying the explicit biproduct-valued coskeleton cone. -/
private noncomputable def natTrans (B : A) (k n : ℕ)
    [HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B)] :
    (Functor.const _).obj (⨁ fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B) ⟶ diagram B k n where
  app := natTransApp B
  naturality _ _ φ := natTrans_naturality B φ

/-- A component of the coskeleton cone natural transformation is its explicit raw component. -/
@[simp]
private theorem natTrans.app (B : A) {k n : ℕ}
    [HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B)]
    (j : StructuredArrow (op ⦋n⦌) (SimplexCategory.Truncated.inclusion k).op) :
    (natTrans B k n).app j = natTransApp B j := rfl

/-- An explicit biproduct-valued cone on the pointwise coskeleton diagram. A leg is zero away
from top degree or when its associated map `[k] ⟶ [n]` is not monic. -/
private noncomputable def cone (B : A) (k n : ℕ)
    [HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B)] : Cone (diagram B k n) where
  pt := ⨁ fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B
  π := natTrans B k n

/-- The comparison from the pointwise coskeleton limit to its explicit biproduct model. -/
private noncomputable def limitToBiproduct (B : A) (k n : ℕ)
    [HasLimit (diagram B k n)]
    [HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B)] :
    limit (diagram B k n) ⟶ ⨁ fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B :=
  Limits.biproduct.lift fun f ↦
    limit.π (diagram B k n) (topArrow f) ≫ (topIso B k).inv

/-- The comparison from the explicit biproduct model to the pointwise coskeleton limit. -/
private noncomputable def biproductToLimit (B : A) (k n : ℕ)
    [HasLimit (diagram B k n)]
    [HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B)] :
    (⨁ fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B) ⟶ limit (diagram B k n) :=
  limit.lift (diagram B k n) (cone B k n)

/-- The coskeleton limit comparison followed by its inverse is the identity. -/
private theorem limitIso.hom_inv_id (B : A) (k n : ℕ)
    [HasLimit (diagram B k n)]
    [HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B)] :
    limitToBiproduct B k n ≫ biproductToLimit B k n =
      𝟙 (limit (diagram B k n)) := by
  set_option backward.isDefEq.respectTransparency false in
    classical
    apply limit.hom_ext
    intro j
    simp only [Category.assoc, biproductToLimit, limit.lift_π, Category.id_comp]
    change limitToBiproduct B k n ≫ natTransApp B j = limit.π (diagram B k n) j
    obtain ⟨X, f, rfl⟩ := j.mk_surjective
    obtain ⟨⟨⟨x⟩, hx⟩⟩ := X
    by_cases hxk : x = k
    · subst x
      by_cases hf : Mono f.unop
      · simp [natTransApp, coneApp, limitToBiproduct, topIso, topInv, topArrow, hf,
          Category.assoc]
        rfl
      · have hleg : natTransApp B (StructuredArrow.mk f) = 0 := by
          simp [natTransApp, coneApp, hf]
        rw [hleg, comp_zero]
        symm
        cases k with
        | zero =>
          exact (hf (SimplexCategory.mono_iff_injective.mpr
            (fun (a b : Fin 1) _ ↦ Subsingleton.elim a b))).elim
        | succ k =>
          obtain ⟨i, g, hg⟩ := eq_σ_comp_of_not_injective f.unop
            (fun hinj ↦ hf (SimplexCategory.mono_iff_injective.mpr hinj))
          let j₀ : StructuredArrow (op ⦋n⦌)
              (SimplexCategory.Truncated.inclusion (k + 1)).op :=
            StructuredArrow.mk (Y := op (⟨⦋k⦌, Nat.le_succ k⟩ :
              SimplexCategory.Truncated (k + 1))) g.op
          let s : top (k + 1) ⟶
              (⟨⦋k⦌, Nat.le_succ k⟩ : SimplexCategory.Truncated (k + 1)) :=
            SimplexCategory.Truncated.Hom.tr (SimplexCategory.σ i)
          let φ : j₀ ⟶ StructuredArrow.mk f :=
            StructuredArrow.homMk s.op (by
              change g.op ≫ (SimplexCategory.σ i).op = f
              rw [← op_comp, ← hg, Quiver.Hom.op_unop])
          have hs : (diagram B (k + 1) n).map φ = 0 := by
            simp [diagram, concentrated, concentrated.raw.map, φ, s, j₀]
          have hw := limit.w (diagram B (k + 1) n) φ
          rw [hs, comp_zero] at hw
          exact hw.symm
    · have hz : IsZero ((diagram B k n).obj (StructuredArrow.mk f)) := by
        change IsZero (if x = k then B else ⊥_ A)
        rw [if_neg hxk]
        exact initialIsInitial.isZero
      exact hz.eq_of_tgt _ _

/-- The inverse coskeleton limit comparison followed by the comparison is the identity. -/
private theorem limitIso.inv_hom_id (B : A) (k n : ℕ)
    [HasLimit (diagram B k n)]
    [HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B)] :
    biproductToLimit B k n ≫ limitToBiproduct B k n =
      𝟙 (⨁ fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B) := by
  set_option backward.isDefEq.respectTransparency false in
    apply Limits.biproduct.hom_ext
    intro f
    simp only [limitToBiproduct, Category.assoc, Limits.biproduct.lift_π,
      biproductToLimit, limit.lift_π_assoc, Category.id_comp]
    change natTransApp B (topArrow f) ≫ (topIso B k).inv = _
    simp [natTransApp, coneApp, topArrow, topIso, topInv]
    split_ifs with h
    · exact (Category.assoc _ _ _).trans
        ((congrArg (fun g ↦ Limits.biproduct.π
          (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B) f ≫ g)
          (eqToHom_trans _ _)).trans (Category.comp_id _))
    · exact (h (by infer_instance)).elim

/-- The pointwise coskeleton limit is explicitly isomorphic to the biproduct indexed by
monomorphisms `[k] ⟶ [n]`. -/
private noncomputable def limitIso (B : A) (k n : ℕ)
    [HasLimit (diagram B k n)]
    [HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B)] :
    limit (diagram B k n) ≅ ⨁ fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B where
  hom := limitToBiproduct B k n
  inv := biproductToLimit B k n
  hom_inv_id := limitIso.hom_inv_id B k n
  inv_hom_id := limitIso.inv_hom_id B k n

end Internal

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- The hidden limit comparison used to define the public coskeleton biproduct decomposition. -/
private noncomputable def hiddenLimitIso (B : A) (k n : ℕ)
    [HasLimit (coskeleton.Internal.diagram B k n)]
    [HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B)] :
    limit (coskeleton.Internal.diagram B k n) ≅
      ⨁ fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B :=
  Internal.limitIso B k n

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- The explicit degree-`n` biproduct decomposition of the coskeleton of `concentrated B k`. -/
@[stacks 0190 "degreewise coskeleton biproduct decomposition"]
noncomputable def iso (B : A) (k n : ℕ)
    [(concentrated B k).HasPointwiseCoskeleton]
    [HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B)] :
    (concentrated B k).coskeleton.obj (op ⦋n⦌) ≅
      ⨁ fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B :=
  (Functor.RightKanExtension.objIsoLimit
      (SimplexCategory.Truncated.inclusion k).op
      (concentrated B k) (op ⦋n⦌)).trans (hiddenLimitIso B k n)

/-- Under `biproduct.iso`, the canonical projection to the `f`-factor is `coskeleton.π B f`. -/
@[reassoc (attr := simp), stacks 0190 "coskeleton biproduct projection formula"]
theorem iso_hom_π (B : A) {k n : ℕ}
    [(concentrated B k).HasPointwiseCoskeleton]
    [HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B)] (f : MonoHom ⦋k⦌ ⦋n⦌) :
    (iso B k n).hom ≫ Limits.biproduct.π (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B) f =
      coskeleton.π B f := by
  exact (Category.assoc _ _ _).trans
    (congrArg (fun g ↦
      (Functor.RightKanExtension.objIsoLimit
        (SimplexCategory.Truncated.inclusion k).op
        (concentrated B k) (op ⦋n⦌)).hom ≫ g)
      (Limits.biproduct.lift_π
        (fun b ↦ limit.π (coskeleton.Internal.diagram B k n)
          (coskeleton.Internal.topArrow b) ≫ topInv B k) f))

/-- The inverse coskeleton biproduct comparison recovers each canonical factor projection. -/
@[reassoc (attr := simp), stacks 0190 "inverse coskeleton biproduct projection formula"]
theorem iso_inv_π (B : A) {k n : ℕ}
    [(concentrated B k).HasPointwiseCoskeleton]
    [HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B)] (f : MonoHom ⦋k⦌ ⦋n⦌) :
    (iso B k n).inv ≫ coskeleton.π B f =
      Limits.biproduct.π (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ B) f := by
  rw [← iso_hom_π B f, Iso.inv_hom_id_assoc]

/-- The objectwise coskeleton biproduct comparisons are natural in the coefficient object. -/
@[stacks 0190 "concentrated coskeleton biproduct naturality"]
theorem iso.hom_naturality (k n : ℕ)
    [∀ X : A, HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ X)]
    [SimplicialObject.Truncated.HasPointwiseCoskeletons A k]
    {B D : A} (f : B ⟶ D) :
    (coskeleton.degree.functor (A := A) k n).map f ≫ (iso D k n).hom =
      (iso B k n).hom ≫
        (Limits.biproduct.diagonal (C := A) (MonoHom ⦋k⦌ ⦋n⦌)).map f := by
  set_option backward.isDefEq.respectTransparency false in
    apply Limits.biproduct.hom_ext
    intro b
    dsimp only [Limits.biproduct.diagonal]
    simp only [Category.assoc, iso_hom_π, Limits.biproduct.map_π,
      iso_hom_π_assoc, coskeleton.degree.π_naturality]

/-- The inverse coskeleton biproduct comparison is natural in the coefficient object. -/
@[reassoc (attr := simp), stacks 0190 "inverse concentrated coskeleton biproduct naturality"]
theorem iso.inv_naturality (k n : ℕ)
    [∀ X : A, HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ X)]
    [SimplicialObject.Truncated.HasPointwiseCoskeletons A k]
    {B D : A} (f : B ⟶ D) :
    (Limits.biproduct.diagonal (C := A) (MonoHom ⦋k⦌ ⦋n⦌)).map f ≫ (iso D k n).inv =
      (iso B k n).inv ≫ (coskeleton.degree.functor (A := A) k n).map f := by
  set_option backward.isDefEq.respectTransparency false in
    apply (cancel_mono (iso D k n).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, iso.hom_naturality, Iso.inv_hom_id_assoc]

/-- In a fixed simplicial degree, the coskeleton of the concentrated-object functor is naturally
isomorphic to the biproduct of its coefficient factors. -/
@[stacks 0190 "natural concentrated coskeleton biproduct decomposition"]
noncomputable def natIso (k n : ℕ)
    [∀ X : A, HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ X)]
    [SimplicialObject.Truncated.HasPointwiseCoskeletons A k] :
    coskeleton.degree.functor (A := A) k n ≅
      Limits.biproduct.diagonal (C := A) (MonoHom ⦋k⦌ ⦋n⦌) :=
  NatIso.ofComponents (fun B ↦ iso B k n)
    (fun f ↦ iso.hom_naturality k n f)

/-- A component of the natural coskeleton decomposition is the objectwise biproduct comparison. -/
@[simp, stacks 0190 "natural coskeleton decomposition component"]
theorem natIso.app (k n : ℕ)
    [∀ X : A, HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ X)]
    [SimplicialObject.Truncated.HasPointwiseCoskeletons A k] (B : A) :
    (natIso (A := A) k n).app B = iso B k n := by
  apply Iso.ext
  rfl

/-- The forward component of the natural coskeleton decomposition is the objectwise comparison. -/
@[simp, stacks 0190 "natural coskeleton decomposition forward component"]
theorem natIso.hom_app (k n : ℕ)
    [∀ X : A, HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ X)]
    [SimplicialObject.Truncated.HasPointwiseCoskeletons A k] (B : A) :
    (natIso (A := A) k n).hom.app B = (iso B k n).hom := rfl

/-- The inverse component of the natural coskeleton decomposition is the inverse objectwise
comparison. -/
@[simp, stacks 0190 "natural coskeleton decomposition inverse component"]
theorem natIso.inv_app (k n : ℕ)
    [∀ X : A, HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ X)]
    [SimplicialObject.Truncated.HasPointwiseCoskeletons A k] (B : A) :
    (natIso (A := A) k n).inv.app B = (iso B k n).inv := rfl

/-- The natural coskeleton decomposition carries each canonical factor map to the corresponding
coefficient projection. -/
@[simp, stacks 0190 "natural coskeleton decomposition on factors"]
theorem natIso.hom_π {k n : ℕ}
    [∀ X : A, HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ X)]
    [SimplicialObject.Truncated.HasPointwiseCoskeletons A k]
    (b : MonoHom ⦋k⦌ ⦋n⦌) :
    (natIso (A := A) k n).hom ≫ Limits.biproduct.diagonal.π (C := A) b =
      coskeleton.degree.π (A := A) b := by
  ext B
  exact iso_hom_π B b

/-- The inverse natural coskeleton decomposition carries each coefficient projection back to the
canonical coskeleton factor map. -/
@[simp, stacks 0190 "inverse natural coskeleton decomposition on factors"]
theorem natIso.inv_π {k n : ℕ}
    [∀ X : A, HasBiproduct (fun _ : MonoHom ⦋k⦌ ⦋n⦌ ↦ X)]
    [SimplicialObject.Truncated.HasPointwiseCoskeletons A k]
    (b : MonoHom ⦋k⦌ ⦋n⦌) :
    (natIso (A := A) k n).inv ≫ coskeleton.degree.π (A := A) b =
      Limits.biproduct.diagonal.π (C := A) b := by
  ext B
  exact iso_inv_π B b

end concentrated.coskeleton.biproduct

end CategoryTheory.SimplicialObject.Truncated
