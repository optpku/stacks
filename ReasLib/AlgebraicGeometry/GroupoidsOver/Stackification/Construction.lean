module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Stackification.HomSize
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.Canonical
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.IndexedFunctor.Basic
public import Mathlib.CategoryTheory.EssentiallySmall

/-!
# Stackification with the original scheme Hom universe

Actual local plus codes and an actual small fppf refinement supply the Hom
shrink equivalences. The total objects and the maps to the base are retained.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Functor.StackificationConstruction
open scoped CategoryTheory.Bicategory

noncomputable section

universe u uA vA wA uB vB

namespace AlgebraicGeometry.GroupoidsOver.Stackification

variable {S : Scheme.{u}} {X : Type (u + 1)} [Category.{u} X]
variable (p : X ⥤ Over S) (χ : p.Cleavage)

/-- The concrete large realization before replacing its Hom types by their actual codes. -/
abbrev largeTotal :=
  Pseudofunctor.CoGrothendieck
    (completedPresheaf (Scheme.fppfTopology.over S) p χ).toPseudofunctor'

/-- The actual small code of a total arrow includes its base arrow and its
completion-fibre arrow, encoded by the specified small product construction. -/
def TotalHomCode (a b : largeTotal p χ) : Type u :=
  letI : ∀ f : a.base ⟶ b.base, Small.{u} (a.fiber ⟶
      ((completedPresheaf (Scheme.fppfTopology.over S) p χ).toPseudofunctor'.map
        f.op.toLoc).toFunctor.obj b.fiber) := fun f ↦ completionHomSmall p χ a.fiber _
  Σ f : a.base ⟶ b.base,
    Shrink.{u} (a.fiber ⟶
      ((completedPresheaf (Scheme.fppfTopology.over S) p χ).toPseudofunctor'.map
        f.op.toLoc).toFunctor.obj b.fiber)

/-- Encode both actual fields of a co-Grothendieck arrow. -/
def encodeTotalHom {a b : largeTotal p χ} (φ : a ⟶ b) : TotalHomCode p χ a b :=
  letI : Small.{u} (a.fiber ⟶
      ((completedPresheaf (Scheme.fppfTopology.over S) p χ).toPseudofunctor'.map
        φ.base.op.toLoc).toFunctor.obj b.fiber) := completionHomSmall p χ a.fiber _
  ⟨φ.base, (equivShrink _) φ.fiber⟩

/-- The base and fibre fields, together with their actual shrink equivalences,
determine the original arrow. -/
theorem encodeTotalHom_injective (a b : largeTotal p χ) :
    Function.Injective (encodeTotalHom p χ (a := a) (b := b)) := by
  rintro ⟨f, φ⟩ ⟨g, ψ⟩ h
  have hbase : f = g := congrArg Sigma.fst h
  subst g
  letI : Small.{u} (a.fiber ⟶
      ((completedPresheaf (Scheme.fppfTopology.over S) p χ).toPseudofunctor'.map
        f.op.toLoc).toFunctor.obj b.fiber) := completionHomSmall p χ a.fiber _
  have hfiber : φ = ψ := (equivShrink _).injective (eq_of_heq (Sigma.mk.inj h).2)
  cases hfiber
  rfl

/-- Every total Hom type has the supplied actual original-universe code. -/
instance totalLocallySmall : LocallySmall.{u} (largeTotal p χ) where
  hom_small a b := small_of_injective (encodeTotalHom_injective p χ a b)

/-- The native category with the same objects and actual small Hom models. -/
def smallTotal := ShrinkHoms (largeTotal p χ)

instance smallCategory : Category.{u} (smallTotal p χ) :=
  inferInstanceAs (Category.{u} (ShrinkHoms (largeTotal p χ)))

/-- The projection after the native Hom shrink is still the original projection on objects. -/
def smallProjection : smallTotal p χ ⥤ Over S :=
  (ShrinkHoms.equivalence.{u} (largeTotal p χ)).inverse ⋙
    targetProjection (Scheme.fppfTopology.over S) p χ

/-- Decoding an encoded total arrow recovers that same arrow. -/
theorem shrink_inverse_map {a b : largeTotal p χ} (φ : a ⟶ b) :
    (ShrinkHoms.equivalence.{u} (largeTotal p χ)).inverse.map
      ((ShrinkHoms.equivalence.{u} (largeTotal p χ)).functor.map φ) = φ := by
  exact (equivShrink _).symm_apply_apply φ

private theorem shrink_comp_inverse (A : Type uA) [Category.{vA} A] [LocallySmall.{wA} A] :
    (ShrinkHoms.equivalence.{wA} A).functor ⋙
      (ShrinkHoms.equivalence.{wA} A).inverse = 𝟭 A := by
  refine CategoryTheory.Functor.ext (h_obj := fun _ ↦ rfl) ?_
  intro a b φ
  change (equivShrink _).symm (equivShrink _ φ) = 𝟙 _ ≫ φ ≫ 𝟙 _
  simp only [Equiv.symm_apply_apply, Category.id_comp, Category.comp_id]

/-- The actual Hom shrink functor is based over the original site. -/
def shrinkBased :
    BasedCategory.ofFunctor (targetProjection (Scheme.fppfTopology.over S) p χ) ⥤ᵇ
      BasedCategory.ofFunctor (smallProjection p χ) :=
  BasedFunctor.ofFunctor (ShrinkHoms.equivalence.{u} (largeTotal p χ)).functor (by
    change (ShrinkHoms.equivalence.{u} (largeTotal p χ)).functor ⋙
      ((ShrinkHoms.equivalence.{u} (largeTotal p χ)).inverse ⋙
        targetProjection (Scheme.fppfTopology.over S) p χ) = _
    rw [← CategoryTheory.Functor.assoc, shrink_comp_inverse]
    exact CategoryTheory.Functor.id_comp _)

/-- The inverse Hom shrink retains every original arrow and base lift. -/
theorem inverse_isHomLift {R T : Over S} {a b : smallTotal p χ}
    (f : R ⟶ T) (φ : a ⟶ b) (hφ : (smallProjection p χ).IsHomLift f φ) :
    (targetProjection (Scheme.fppfTopology.over S) p χ).IsHomLift f
      ((ShrinkHoms.equivalence.{u} (largeTotal p χ)).inverse.map φ) := by
  cases hφ
  exact .map _

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A supplied actual strong certificate is transported with its actual
factor map, then encoded by the native Hom shrink equivalence. -/
theorem shrinkStrong {R T : Over S} {a b : largeTotal p χ} (f : R ⟶ T) (φ : a ⟶ b)
    (hφ : (targetProjection (Scheme.fppfTopology.over S) p χ).IsStronglyCartesian f φ) :
    (smallProjection p χ).IsStronglyCartesian f
      ((ShrinkHoms.equivalence.{u} (largeTotal p χ)).functor.map φ) where
  toIsHomLift := by
    cases hφ.toIsHomLift
    have hmap : (smallProjection p χ).map
        ((ShrinkHoms.equivalence.{u} (largeTotal p χ)).functor.map φ) =
        (targetProjection (Scheme.fppfTopology.over S) p χ).map φ := by
      change (targetProjection (Scheme.fppfTopology.over S) p χ).map
          ((ShrinkHoms.equivalence.{u} (largeTotal p χ)).inverse.map
            ((ShrinkHoms.equivalence.{u} (largeTotal p χ)).functor.map φ)) = _
      exact congrArg (fun ψ : a ⟶ b ↦ (targetProjection (Scheme.fppfTopology.over S) p χ).map ψ)
        (shrink_inverse_map p χ φ)
    exact hmap ▸ Functor.IsHomLift.map _
  universal_property' := by
    intro z g τ hτ
    let e := ShrinkHoms.equivalence.{u} (largeTotal p χ)
    let raw := e.inverse.map τ
    have rawLift : (targetProjection (Scheme.fppfTopology.over S) p χ).IsHomLift (g ≫ f) raw :=
      inverse_isHomLift p χ (g ≫ f) τ hτ
    let factor := @Functor.IsStronglyCartesian.map (Over S) (largeTotal p χ) _ _
      (targetProjection (Scheme.fppfTopology.over S) p χ) R T a b f φ hφ
      _ (e.inverse.obj z) g (g ≫ f) rfl raw rawLift
    have factorLift : (targetProjection (Scheme.fppfTopology.over S) p χ).IsHomLift g factor :=
      @Functor.IsStronglyCartesian.map_isHomLift (Over S) (largeTotal p χ) _ _
        (targetProjection (Scheme.fppfTopology.over S) p χ) R T a b f φ hφ
        _ (e.inverse.obj z) g (g ≫ f) rfl raw rawLift
    have factorFac : factor ≫ φ = raw :=
      @Functor.IsStronglyCartesian.fac (Over S) (largeTotal p χ) _ _
        (targetProjection (Scheme.fppfTopology.over S) p χ) R T a b f φ hφ
        _ (e.inverse.obj z) g (g ≫ f) rfl raw rawLift
    refine ⟨e.functor.map factor, ⟨?_, ?_⟩, ?_⟩
    · letI : (BasedCategory.ofFunctor
          (targetProjection (Scheme.fppfTopology.over S) p χ)).p.IsHomLift g factor := factorLift
      exact (shrinkBased p χ).preserves_isHomLift g factor
    · change e.functor.map factor ≫ e.functor.map φ = τ
      rw [← e.functor.map_comp, factorFac]
      change (equivShrink _ ((equivShrink _).symm τ)) = τ
      exact (equivShrink _).apply_symm_apply τ
    · intro ψ hψ
      apply e.inverse.map_injective
      have ψLift := inverse_isHomLift p χ g ψ hψ.1
      have ψFac : e.inverse.map ψ ≫ φ = raw := by
        have h := congrArg e.inverse.map hψ.2
        rw [e.inverse.map_comp] at h
        change e.inverse.map ψ ≫ e.inverse.map (e.functor.map φ) = raw at h
        rw [shrink_inverse_map p χ φ] at h
        exact h
      change e.inverse.map ψ = e.inverse.map (e.functor.map factor)
      rw [shrink_inverse_map p χ factor]
      exact @Functor.IsStronglyCartesian.map_uniq (Over S) (largeTotal p χ) _ _
        (targetProjection (Scheme.fppfTopology.over S) p χ) R T a b f φ hφ
        _ (e.inverse.obj z) g (g ≫ f) rfl raw rawLift (e.inverse.map ψ) ψLift ψFac

/-- The native Hom shrink functor preserves actual strong Cartesian lifts. -/
def shrinkCartesian :
    CartesianBasedFunctor (targetProjection (Scheme.fppfTopology.over S) p χ)
      (smallProjection p χ) :=
  CartesianBasedFunctor.ofBasedFunctor (shrinkBased p χ) (by
    intro a b φ hφ
    change (smallProjection p χ).IsStronglyCartesian
      ((smallProjection p χ).map ((ShrinkHoms.equivalence.{u} (largeTotal p χ)).functor.map φ))
      ((ShrinkHoms.equivalence.{u} (largeTotal p χ)).functor.map φ)
    have hbase : (smallProjection p χ).map
        ((ShrinkHoms.equivalence.{u} (largeTotal p χ)).functor.map φ) =
        (targetProjection (Scheme.fppfTopology.over S) p χ).map φ := by
      change (targetProjection (Scheme.fppfTopology.over S) p χ).map
          ((ShrinkHoms.equivalence.{u} (largeTotal p χ)).inverse.map
            ((ShrinkHoms.equivalence.{u} (largeTotal p χ)).functor.map φ)) = _
      exact congrArg (fun ψ : a ⟶ b ↦ (targetProjection (Scheme.fppfTopology.over S) p χ).map ψ)
        (shrink_inverse_map p χ φ)
    exact hbase.symm ▸ shrinkStrong p χ
      ((targetProjection (Scheme.fppfTopology.over S) p χ).map φ) φ hφ)

/-- The actual lifts are original lifts, encoded by the native Hom equivalence. -/
instance smallIsFibered : (smallProjection p χ).IsFibered := by
  apply Functor.IsFibered.of_exists_isStronglyCartesian
  intro b R f
  let e := ShrinkHoms.equivalence.{u} (largeTotal p χ)
  let l := (Functor.Cleavage.ofIsFibered
    (targetProjection (Scheme.fppfTopology.over S) p χ)).lift (x := e.inverse.obj b) f
  exact ⟨e.functor.obj l.source, e.functor.map l.hom, shrinkStrong p χ f l.hom l.isStronglyCartesian⟩

/-- Applying both actual Hom equivalences recovers the original small arrow. -/
theorem shrink_map_inverse {a b : smallTotal p χ} (φ : a ⟶ b) :
    (ShrinkHoms.equivalence.{u} (largeTotal p χ)).functor.map
      ((ShrinkHoms.equivalence.{u} (largeTotal p χ)).inverse.map φ) = φ := by
  exact (equivShrink _).apply_symm_apply φ

/-- Every small target arrow has the actual factor supplied by the original
groupoid target and then encoded by the native Hom equivalence. -/
theorem smallArrowStrong (hG : Functor.IsFibered.InGroupoids p)
    {a b : smallTotal p χ} (φ : a ⟶ b) :
    (smallProjection p χ).IsStronglyCartesian ((smallProjection p χ).map φ) φ := by
  let e := ShrinkHoms.equivalence.{u} (largeTotal p χ)
  let raw := e.inverse.map φ
  have rawLift : (targetProjection (Scheme.fppfTopology.over S) p χ).IsHomLift
      ((smallProjection p χ).map φ) raw := .map _
  let strong := originalStrong (targetProjection (Scheme.fppfTopology.over S) p χ)
    (targetInGroupoids (Scheme.fppfTopology.over S) p χ hG) _ raw rawLift
  have result := shrinkStrong p χ ((smallProjection p χ).map φ) raw strong
  rw [shrink_map_inverse] at result
  exact result

/-- Fibredness and the actual strong factors give the original-universe target groupoid fibration. -/
instance smallInGroupoids [hG : Functor.IsFibered.InGroupoids p] :
    Functor.IsFibered.InGroupoids (smallProjection p χ) where
  toIsFibered := smallIsFibered p χ
  all_isCartesian φ :=
    @Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian _ _ _ _
      (smallProjection p χ) _ _ _ _ ((smallProjection p χ).map φ) φ
      (smallArrowStrong p χ hG φ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restrict the native Hom-shrink equivalence to a fibre, without unfolding
any particular total category or its smallness certificate. -/
def shrinkFiberEquivalence (A : Type uA) [Category.{vA} A] [LocallySmall.{wA} A]
    {B : Type uB} [Category.{vB} B] (q : A ⥤ B) (U : B) :
    q.Fiber U ≌ ((ShrinkHoms.equivalence.{wA} A).inverse ⋙ q).Fiber U where
  functor := (BasedFunctor.ofFunctor (ShrinkHoms.equivalence.{wA} A).functor (by
    change (ShrinkHoms.equivalence.{wA} A).functor ⋙
      ((ShrinkHoms.equivalence.{wA} A).inverse ⋙ q) = q
    rw [← Functor.assoc, shrink_comp_inverse]
    exact Functor.id_comp q)).fiberFunctor U
  inverse := (BasedFunctor.ofFunctor (ShrinkHoms.equivalence.{wA} A).inverse (by rfl)).fiberFunctor U
  unitIso := NatIso.ofComponents (fun _ ↦ eqToIso (Subtype.ext rfl)) (by
    intro a b φ
    apply Subtype.ext
    change φ.1 ≫ 𝟙 _ = 𝟙 _ ≫
      (ShrinkHoms.equivalence.{wA} A).inverse.map
        ((ShrinkHoms.equivalence.{wA} A).functor.map φ.1)
    change φ.1 ≫ 𝟙 _ = 𝟙 _ ≫ (equivShrink _).symm (equivShrink _ φ.1)
    simp only [Equiv.symm_apply_apply, Category.id_comp, Category.comp_id])
  counitIso := NatIso.ofComponents (fun _ ↦ eqToIso (Subtype.ext rfl)) (by
    intro a b φ
    apply Subtype.ext
    change (ShrinkHoms.equivalence.{wA} A).functor.map
      ((ShrinkHoms.equivalence.{wA} A).inverse.map φ.1) ≫ 𝟙 _ = 𝟙 _ ≫ φ.1
    change equivShrink _ ((equivShrink _).symm φ.1) ≫ 𝟙 _ = 𝟙 _ ≫ φ.1
    simp only [Equiv.apply_symm_apply, Category.id_comp, Category.comp_id])
  functor_unitIso_comp := by
    intro a
    apply Subtype.ext
    change (ShrinkHoms.equivalence.{wA} A).functor.map (𝟙 a.1) ≫
      𝟙 ((ShrinkHoms.equivalence.{wA} A).functor.obj a.1) =
      𝟙 ((ShrinkHoms.equivalence.{wA} A).functor.obj a.1)
    exact (congrArg (fun f ↦ f ≫ 𝟙 _)
      ((ShrinkHoms.equivalence.{wA} A).functor.map_id a.1)).trans (Category.id_comp _)

set_option maxHeartbeats 1000000 in
/-- Both directions on the standard fibres are the actual native Hom equivalences. -/
def smallFiberEquivalence (U : Over S) :
    (targetProjection (Scheme.fppfTopology.over S) p χ).Fiber U ≌ (smallProjection p χ).Fiber U :=
  shrinkFiberEquivalence (largeTotal p χ)
    (targetProjection (Scheme.fppfTopology.over S) p χ) U

universe uC vC uF vF uG vG uH vH

private theorem indexed_compNaturality_hom_app
    {C : Type uC} [Category.{vC} C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vF, uF}}
    {G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vG, uG}}
    {L : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vH, uH}}
    (H : Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor (𝟭 C) F G)
    (K : Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor (𝟭 C) G L)
    {U V : C} (f : V ⟶ U) (x : F.obj (.mk (op U))) :
    (Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.compNaturality H K f).hom.app x =
      (K.app V).map ((H.naturality f).hom.app x) ≫
        (K.naturality f).hom.app ((H.app U).obj x) := by
  change (𝟙 _ ≫ (K.app V).map ((H.naturality f).hom.app x) ≫
    𝟙 _ ≫ (K.naturality f).hom.app ((H.app U).obj x) ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

private theorem indexed_comp_id
    {C : Type uC} [Category.{vC} C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vF, uF}}
    {G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vG, uG}}
    {L : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vH, uH}}
    (H : Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor (𝟭 C) F G)
    (K : Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor (𝟭 C) G L)
    (U : C) (x : F.obj (.mk (op U))) :
    (H.app U ⋙ K.app U).map ((F.mapIdOp U).inv.toNatTrans.app x) ≫
        ((K.app U).map ((H.naturality (𝟙 U)).hom.app x) ≫
          (K.naturality (𝟙 U)).hom.app ((H.app U).obj x)) =
      (L.mapIdOp' U (𝟙 U) rfl).inv.toNatTrans.app ((H.app U ⋙ K.app U).obj x) := by
  have h := Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.comp_naturality_id H K U x
  simp only [indexed_compNaturality_hom_app, Functor.comp_map, Functor.id_obj, Functor.id_map] at h
  exact h

private theorem indexed_comp_comp
    {C : Type uC} [Category.{vC} C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vF, uF}}
    {G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vG, uG}}
    {L : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vH, uH}}
    (H : Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor (𝟭 C) F G)
    (K : Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor (𝟭 C) G L)
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : F.obj (.mk (op U))) :
    ((K.app W).map ((H.naturality (g ≫ f)).hom.app x) ≫
        (K.naturality (g ≫ f)).hom.app ((H.app U).obj x)) ≫
        (L.mapCompOp' f g (g ≫ f) rfl).hom.toNatTrans.app ((H.app U ⋙ K.app U).obj x) =
      (H.app W ⋙ K.app W).map ((F.mapCompOp f g).hom.toNatTrans.app x) ≫
        ((K.app W).map ((H.naturality g).hom.app ((F.map f.op.toLoc).toFunctor.obj x)) ≫
          (K.naturality g).hom.app ((H.app V).obj ((F.map f.op.toLoc).toFunctor.obj x))) ≫
        (L.map g.op.toLoc).toFunctor.map
          ((K.app V).map ((H.naturality f).hom.app x) ≫
            (K.naturality f).hom.app ((H.app U).obj x)) := by
  have h := Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.comp_naturality_comp H K f g x
  simp only [indexed_compNaturality_hom_app, Functor.comp_map, Functor.id_obj, Functor.id_map] at h
  exact h

set_option maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The completed fibres map to the standard small target fibres with the
actual two Cartesian-lift comparisons at every restriction. -/
def smallFibresIndexed : Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor
    (𝟭 (Over S))
    (completedPresheaf (Scheme.fppfTopology.over S) p χ).toPseudofunctor'
    (Functor.fiberPseudofunctor (smallProjection p χ)) where
  app U :=
    Pseudofunctor.CoGrothendieck.standardFiber
      (completedPresheaf (Scheme.fppfTopology.over S) p χ).toPseudofunctor' U ⋙
      (smallFiberEquivalence p χ U).functor
  naturality f := NatIso.ofComponents (fun x ↦
    ((smallFiberEquivalence p χ _).functor.mapIso
      (Pseudofunctor.CoGrothendieck.restrictionIso
        (completedPresheaf (Scheme.fppfTopology.over S) p χ).toPseudofunctor' f x)) ≪≫
      (CartesianBasedFunctor.Reindex.mapIso (shrinkCartesian p χ)
        (Functor.Cleavage.ofIsFibered (targetProjection (Scheme.fppfTopology.over S) p χ))
        (Functor.Cleavage.ofIsFibered (smallProjection p χ)) f
        ((Pseudofunctor.CoGrothendieck.standardFiber
          (completedPresheaf (Scheme.fppfTopology.over S) p χ).toPseudofunctor' _).obj x)).symm)
    (by
      intro x y φ
      let F := (completedPresheaf (Scheme.fppfTopology.over S) p χ).toPseudofunctor'
      let K := shrinkCartesian p χ
      exact ((Functor.isoWhiskerRight
        ((Pseudofunctor.CoGrothendieck.standardFibersIndexed F).naturality f)
        (smallFiberEquivalence p χ _).functor ≪≫
        Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.standardFiber F _)
          (CartesianBasedFunctor.Reindex.natIso K
            (Functor.Cleavage.ofIsFibered (targetProjection (Scheme.fppfTopology.over S) p χ))
            (Functor.Cleavage.ofIsFibered (smallProjection p χ)) f).symm).hom.naturality φ))
  naturality_id U x := by
    let F := (completedPresheaf (Scheme.fppfTopology.over S) p χ).toPseudofunctor'
    let H := Pseudofunctor.CoGrothendieck.standardFibersIndexed F
    let K := CartesianBasedFunctor.Indexed.explicit.functor (shrinkCartesian p χ)
      (Functor.Cleavage.ofIsFibered (targetProjection (Scheme.fppfTopology.over S) p χ))
      (Functor.Cleavage.ofIsFibered (smallProjection p χ))
    exact indexed_comp_id H K U x
  naturality_comp f g x := by
    let F := (completedPresheaf (Scheme.fppfTopology.over S) p χ).toPseudofunctor'
    let H := Pseudofunctor.CoGrothendieck.standardFibersIndexed F
    let K := CartesianBasedFunctor.Indexed.explicit.functor (shrinkCartesian p χ)
      (Functor.Cleavage.ofIsFibered (targetProjection (Scheme.fppfTopology.over S) p χ))
      (Functor.Cleavage.ofIsFibered (smallProjection p χ))
    exact indexed_comp_comp H K f g x

/-- The component equivalences retain the implemented native realization and Hom shrink inverses. -/
theorem smallFibresEquivalences (U : Over S) :
    ((smallFibresIndexed p χ).app U).IsEquivalence := by
  let F := (completedPresheaf (Scheme.fppfTopology.over S) p χ).toPseudofunctor'
  letI : (Pseudofunctor.CoGrothendieck.standardFiber F U).IsEquivalence :=
    Pseudofunctor.CoGrothendieck.standardFibersEquivalences F U
  exact inferInstanceAs
    (Pseudofunctor.CoGrothendieck.standardFiber F U ⋙ (smallFiberEquivalence p χ U).functor).IsEquivalence

/-- Stack descent is transported through actual component equivalences and actual glue objects. -/
theorem smallIsStack : IsStack.OnSite (Scheme.fppfTopology.over S) (smallProjection p χ) where
  toIsFibered := smallIsFibered p χ
  toIsStack := Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.isStackOfEquivalences
    (smallFibresIndexed p χ) (smallFibresEquivalences p χ) (Scheme.fppfTopology.over S)
    (DescentCompletion.ObjectGluing.isStack (Scheme.fppfTopology.over S)
      (localFibers (Scheme.fppfTopology.over S) p χ)
      (Localized.isPrestack (Scheme.fppfTopology.over S) p χ
        (localCleavage (Scheme.fppfTopology.over S) p χ)))

/-- The concrete original-universe stack-in-groupoids target. -/
def smallTarget [Functor.IsFibered.InGroupoids p] :
    StackOver.Groupoids.{u + 1, u, u + 1, u} (Scheme.fppfTopology.over S) :=
  StackOver.Groupoids.mk (FiberedCategoryOver.Groupoids.ofFunctor (smallProjection p χ))
    (smallIsStack p χ)

/-- The original comparison followed by the actual Hom shrink functor. -/
def smallComparison [Functor.IsFibered.InGroupoids p] :
    CartesianBasedFunctor p (smallTarget p χ).p :=
  (comparison (Scheme.fppfTopology.over S) p χ).comp (shrinkCartesian p χ)

end AlgebraicGeometry.GroupoidsOver.Stackification
