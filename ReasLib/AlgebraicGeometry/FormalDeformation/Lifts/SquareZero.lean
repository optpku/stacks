module

public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Kernel
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZeroPullback
public import ReasLib.AlgebraicGeometry.FormalDeformation.DeformationCategory
public import ReasLib.CategoryTheory.Fibered.Lifts.Pushforward
public import ReasLib.AlgebraicGeometry.FormalDeformation.SelfPullback

/-!
# Comparison of lifts over a square-zero pullback
-/

@[expose] public section

open scoped Module.CommOpposite

open CategoryTheory IsLocalRing
open Functor Fiber ArtinianLocalAlgCat

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]
variable {p : F ⥤ ArtinianLocalAlgCat Λ k}

namespace CategoryTheory.Functor

variable {A' A : ArtinianLocalAlgCat Λ k}

/-- Postcompose a lift of `x` to `A' ×_k k[I]` with a residue pushforward `x ⟶ x0`, obtaining
a lift of `x0` along `A' ×_k k[I] ⟶ k[I] ⟶ k`. -/
noncomputable def ObjectLift.compSquareZeroResidue
    {I : Type u} [AddCommGroup I] [Module k I] [Module.Finite k I]
    {f : A' ⟶ A} {x : p.Fiber A} {x0 : p.Fiber (residue Λ k)}
    (φ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) φ]
    (a : ObjectLift p (squareZeroPullbackToBase A' I f) x) :
    ObjectLift p (squareZeroPullbackSndToResidue A' I) x0 :=
  ⟨Over.mk (a.hom ≫ φ), by
    haveI := a.property
    have h := IsHomLift.comp p (squareZeroPullbackToBase A' I f) (toResidue A) a.hom φ
    exact hom_toResidue_eq _ (squareZeroPullbackSndToResidue A' I) ▸ h⟩

set_option backward.isDefEq.respectTransparency false in
/-- Composing with the residue arrow preserves isomorphisms of lifts. -/
theorem ObjectLift.compSquareZeroResidue_preserves_iso
    {I : Type u} [AddCommGroup I] [Module k I] [Module.Finite k I]
    {f : A' ⟶ A} {x : p.Fiber A} {x0 : p.Fiber (residue Λ k)}
    (φ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) φ] [IsFibered.InGroupoids p.op]
    {a b : ObjectLift p (squareZeroPullbackToBase A' I f) x}
    (h : IsIsomorphic a b) :
    IsIsomorphic (ObjectLift.compSquareZeroResidue φ a)
      (ObjectLift.compSquareZeroResidue φ b) := by
  obtain ⟨e⟩ := h
  let η : ObjectLift.compSquareZeroResidue φ a ⟶ ObjectLift.compSquareZeroResidue φ b :=
    ObjectLift.homMk e.hom.val (by
      change e.hom.val.val ≫ (b.hom ≫ φ) = a.hom ≫ φ
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (fun t : a.left ⟶ x.val => t ≫ φ) e.hom.property))
  exact ⟨asIso η⟩

/-- A residue pushforward induces a comparison from lifts over the square-zero pullback
to pairs of lifts over the extension and its kernel's square-zero algebra. -/
noncomputable def liftsSquareZeroPullback [IsDeformationCategory p]
    (f : A' ⟶ A) (hf : Function.Surjective f.hom)
    (h_ann : maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥)
    (x : p.Fiber A) {x0 : p.Fiber (residue Λ k)}
    (φ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) φ] [p.IsStronglyCocartesian (toResidue A) φ] :
    lifts p (squareZeroPullbackToBase A' (kerModule f h_ann) f) x →
      lifts p f x × lifts p (squareZeroToResidue Λ k (kerModule f h_ann)) x0 :=
  let I := kerModule f h_ann
  Quotient.lift
    (fun a ↦
      (Quotient.mk'' (ObjectLift.pushforwardAlong (Functor.Cleavage.ofIsFibered p.op) (squareZeroPullbackFst A' I) f a),
        Quotient.mk'' (ObjectLift.pushforwardAlong (Functor.Cleavage.ofIsFibered p.op) (squareZeroPullbackSnd A' I)
          (squareZeroToResidue Λ k I) (ObjectLift.compSquareZeroResidue φ a))))
    (by
      intro a b h
      apply Prod.ext
      · exact ObjectLift.pushforwardAlong_class_eq (Functor.Cleavage.ofIsFibered p.op)
          (squareZeroPullbackFst A' I) f h
      · exact ObjectLift.pushforwardAlong_class_eq (Functor.Cleavage.ofIsFibered p.op)
          (squareZeroPullbackSnd A' I) (squareZeroToResidue Λ k I)
          (ObjectLift.compSquareZeroResidue_preserves_iso φ h))

set_option backward.isDefEq.respectTransparency false in
/-- The square-zero pullback comparison of lift classes is a bijection. -/
theorem liftsSquareZeroPullback_bijective [IsDeformationCategory p]
    (f : A' ⟶ A) (hf : Function.Surjective f.hom)
    (h_ann : maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥)
    (x : p.Fiber A) {x0 : p.Fiber (residue Λ k)}
    (φ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) φ] [p.IsStronglyCocartesian (toResidue A) φ] :
    Function.Bijective (liftsSquareZeroPullback f hf h_ann x φ) := by
  let I := kerModule f h_ann
  let P := squareZeroPullback A' I
  let u := squareZeroPullbackFst A' I
  let v := squareZeroPullbackSnd A' I
  let g := squareZeroToResidue Λ k I
  let χ := Functor.Cleavage.ofIsFibered p.op
  have hP := isPullback_squareZeroPullback A' I
  have liftResidue (a : ObjectLift p f x) : p.IsHomLift (toResidue A') (a.hom ≫ φ) := by
    haveI := a.property
    exact hom_toResidue_eq _ (toResidue A') ▸ IsHomLift.comp p f (toResidue A) a.hom φ
  constructor
  · intro c d
    change Quotient (isIsomorphicSetoid (ObjectLift p (u ≫ f) x)) at c d
    refine Quotient.inductionOn₂ c d ?_
    intro c d equality
    let c1 := ObjectLift.pushforwardAlong χ u f c
    let c2 := ObjectLift.pushforwardAlong χ v g (ObjectLift.compSquareZeroResidue φ c)
    let d1 := ObjectLift.pushforwardAlong χ u f d
    let d2 := ObjectLift.pushforwardAlong χ v g (ObjectLift.compSquareZeroResidue φ d)
    change ((Quotient.mk'' c1 : lifts p f x), (Quotient.mk'' c2 : lifts p g x0)) =
      ((Quotient.mk'' d1 : lifts p f x), (Quotient.mk'' d2 : lifts p g x0)) at equality
    obtain ⟨h1, h2⟩ := Prod.mk.inj equality
    obtain ⟨e1⟩ := @Quotient.exact (ObjectLift p f x) (isIsomorphicSetoid _) c1 d1 h1
    obtain ⟨e2⟩ := @Quotient.exact (ObjectLift p g x0) (isIsomorphicSetoid _) c2 d2 h2
    obtain ⟨ι1, hι1, wι1⟩ := ObjectLift.pushforwardAlong_exists_hom χ u f c
    obtain ⟨ι2, hι2, wι2⟩ := ObjectLift.pushforwardAlong_exists_hom χ v g
      (ObjectLift.compSquareZeroResidue φ c)
    obtain ⟨κ1, hκ1, wκ1⟩ := ObjectLift.pushforwardAlong_exists_hom χ u f d
    obtain ⟨κ2, hκ2, wκ2⟩ := ObjectLift.pushforwardAlong_exists_hom χ v g
      (ObjectLift.compSquareZeroResidue φ d)
    let γ1 : c1.left ⟶ d1.left := e1.hom.val.val
    let γ2 : c2.left ⟶ d2.left := e2.hom.val.val
    letI hg1 : p.IsHomLift (𝟙 A') γ1 := e1.hom.val.property
    letI hg2 : p.IsHomLift (𝟙 (squareZero Λ k I)) γ2 := e2.hom.val.property
    letI := hι1
    letI := hι2
    letI := hκ1
    letI := hκ2
    let α := ι1 ≫ γ1
    let β := ι2 ≫ γ2
    have hα : p.IsHomLift u α := IsHomLift.comp_lift_id_right p u ι1 γ1
    have hβ : p.IsHomLift v β := IsHomLift.comp_lift_id_right p v ι2 γ2
    have wα : α ≫ d1.hom = c.hom := by
      rw [Category.assoc, show γ1 ≫ d1.hom = c1.hom from e1.hom.property]
      exact wι1
    have wβ : β ≫ d2.hom = c.hom ≫ φ := by
      rw [Category.assoc, show γ2 ≫ d2.hom = c2.hom from e2.hom.property]
      exact wι2
    letI := liftResidue d1
    have hmap : IsPullback (p.map κ1) (p.map κ2) (p.map (d1.hom ≫ φ))
        (p.map d2.hom) := by
      apply hP.of_iso' (eqToIso d.domain.property) (eqToIso d1.domain.property)
        (eqToIso d2.domain.property) (eqToIso x0.property)
      · exact (IsHomLift.commSq p u κ1).w.symm
      · exact (IsHomLift.commSq p v κ2).w.symm
      · exact (IsHomLift.commSq p (toResidue A') (d1.hom ≫ φ)).w.symm
      · exact (IsHomLift.commSq p g d2.hom).w.symm
    have square : IsPullback κ1 κ2 (d1.hom ≫ φ) d2.hom :=
      selfPullback_isPullback_of_map κ1 κ2 (d1.hom ≫ φ) d2.hom
        (by rw [← Category.assoc, wκ1]; exact wκ2.symm) hmap
        (objectLift_image_surjective (squareZeroToResidue_surjective Λ k I) d2)
    let t := square.lift α β (by rw [← Category.assoc, wα, wβ])
    letI := hα
    letI := hβ
    have ht : p.IsHomLift (𝟙 P) t := by
      apply IsHomLift.of_commsq p _ t c.domain.property d.domain.property
      change p.map t ≫ eqToHom d.domain.property = eqToHom c.domain.property
      apply hP.hom_ext
      · calc
          _ = p.map (t ≫ κ1) ≫ eqToHom d1.domain.property := by
            rw [Category.assoc, ← (IsHomLift.commSq p u κ1).w,
              ← Category.assoc, ← p.map_comp]
          _ = p.map α ≫ eqToHom d1.domain.property := by rw [square.lift_fst]
          _ = _ := (IsHomLift.commSq p u α).w
      · calc
          _ = p.map (t ≫ κ2) ≫ eqToHom d2.domain.property := by
            rw [Category.assoc, ← (IsHomLift.commSq p v κ2).w,
              ← Category.assoc, ← p.map_comp]
          _ = p.map β ≫ eqToHom d2.domain.property := by rw [square.lift_snd]
          _ = _ := (IsHomLift.commSq p v β).w
    have wt : t ≫ d.hom = c.hom := by
      calc
        _ = t ≫ κ1 ≫ d1.hom := by rw [wκ1]
        _ = α ≫ d1.hom := by rw [← Category.assoc, square.lift_fst]
        _ = _ := wα
    let η : c ⟶ d := ObjectLift.homMk ⟨t, ht⟩ wt
    letI : IsIso η := @IsGroupoid.all_isIso (ObjectLift p (u ≫ f) x) _ inferInstance _ _ η
    exact Quotient.sound ⟨asIso η⟩
  · intro pair
    rcases pair with ⟨a, b⟩
    change Quotient (isIsomorphicSetoid (ObjectLift p f x)) at a
    change Quotient (isIsomorphicSetoid (ObjectLift p g x0)) at b
    refine Quotient.inductionOn₂ a b ?_
    intro a b
    let a0 : ObjectLift p (toResidue A') x0 := ⟨Over.mk (a.hom ≫ φ), liftResidue a⟩
    obtain ⟨w, ρ1, ρ2, square, _⟩ := HasRimSchlessinger.exists_pullback (p := p)
      a0.hom b.hom (objectLift_image_surjective (squareZeroToResidue_surjective Λ k I) b)
    let g1 := p.map ρ1 ≫ eqToHom a.domain.property
    let g2 := p.map ρ2 ≫ eqToHom b.domain.property
    have commute : g1 ≫ toResidue A' = g2 ≫ g :=
      liftsPullback_lift_comp_eq a0 b ρ1 ρ2 square.w
    let s := hP.lift g1 g2 commute
    have hρ1 : p.IsHomLift (s ≫ u) ρ1 := by
      apply IsHomLift.of_fac' p _ ρ1 rfl a.domain.property
      simp only [eqToHom_refl, Category.id_comp]
      rw [show s ≫ u = g1 from hP.lift_fst g1 g2 commute]
      simp [g1]
    have hρ2 : p.IsHomLift (s ≫ v) ρ2 := by
      apply IsHomLift.of_fac' p _ ρ2 rfl b.domain.property
      simp only [eqToHom_refl, Category.id_comp]
      rw [show s ≫ v = g2 from hP.lift_snd g1 g2 commute]
      simp [g2]
    let raw : ObjectLift p (s ≫ (u ≫ f)) x :=
      ⟨Over.mk (ρ1 ≫ a.hom), by
        letI := hρ1
        exact (Category.assoc s u f) ▸ IsHomLift.comp p (s ≫ u) f ρ1 a.hom⟩
    let c := ObjectLift.pushforwardAlong χ s (u ≫ f) raw
    obtain ⟨ι, hι, wι⟩ := ObjectLift.pushforwardAlong_exists_hom χ s (u ≫ f) raw
    have opLift {R S : ArtinianLocalAlgCat Λ k} {a b : F} {f : R ⟶ S} {ψ : a ⟶ b}
        (hψ : p.IsHomLift f ψ) : p.op.IsHomLift f.op ψ.op := by
      cases hψ
      exact .map _
    have unopLift {R S : (ArtinianLocalAlgCat Λ k)ᵒᵖ} {a b : Fᵒᵖ}
        {f : R ⟶ S} {ψ : a ⟶ b} (hψ : p.op.IsHomLift f ψ) :
        p.IsHomLift f.unop ψ.unop := by
      cases hψ
      exact .map _
    letI := opLift hι
    letI : p.op.IsCartesian s.op ι.op := by
      have cartesian {R S : (ArtinianLocalAlgCat Λ k)ᵒᵖ} {a b : Fᵒᵖ}
          {f : R ⟶ S} {ψ : a ⟶ b} (hψ : p.op.IsHomLift f ψ) :
          p.op.IsCartesian f ψ := by
        cases hψ
        infer_instance
      exact cartesian (opLift hι)
    letI := opLift hρ2
    obtain ⟨βop, ⟨hβop, wβop⟩, _⟩ :=
      IsStronglyCartesian.universal_property p.op s.op ι.op v.op (s ≫ v).op rfl ρ2.op
    let β := βop.unop
    have hβ : p.IsHomLift v β := unopLift hβop
    have wβ : ι ≫ β = ρ2 := congrArg Quiver.Hom.unop wβop
    have wb : β ≫ b.hom = c.hom ≫ φ := by
      letI := hβ
      have hb : p.IsHomLift (v ≫ g) (β ≫ b.hom) := IsHomLift.comp p v g β b.hom
      have hc : p.IsHomLift (v ≫ g) (c.hom ≫ φ) :=
        (ObjectLift.compSquareZeroResidue φ c).property
      letI := opLift hb
      letI := opLift hc
      apply Quiver.Hom.op_inj
      apply IsStronglyCartesian.ext p.op s.op ι.op (v ≫ g).op
      apply Quiver.Hom.unop_inj
      change ι ≫ (β ≫ b.hom) = ι ≫ (c.hom ≫ φ)
      calc
        _ = (ι ≫ β) ≫ b.hom := (Category.assoc _ _ _).symm
        _ = ρ2 ≫ b.hom := congrArg (fun t : w ⟶ b.left => t ≫ b.hom) wβ
        _ = (ρ1 ≫ a.hom) ≫ φ :=
          square.w.symm.trans (Category.assoc ρ1 a.hom φ).symm
        _ = (ι ≫ c.hom) ≫ φ := congrArg (fun t : w ⟶ x.val => t ≫ φ) wι.symm
        _ = _ := Category.assoc _ _ _
    refine ⟨Quotient.mk'' c, Prod.ext ?_ ?_⟩
    · exact ObjectLift.pushforwardAlong_projection_class_eq χ χ s u f (u ≫ f)
        rfl raw a ρ1 hρ1 rfl
    · exact ObjectLift.pushforwardAlong_class_eq_of_hom χ v g
        (ObjectLift.compSquareZeroResidue φ c) b β hβ wb

/-- The first component of `liftsSquareZeroPullback` is pushforward along the first
projection of `A' ×_k k[I]`. -/
theorem liftsSquareZeroPullback_fst [IsDeformationCategory p]
    (f : A' ⟶ A) (hf : Function.Surjective f.hom)
    (h_ann : maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥)
    (x : p.Fiber A) {x0 : p.Fiber (residue Λ k)}
    (φ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) φ] [p.IsStronglyCocartesian (toResidue A) φ]
    (a : ObjectLift p (squareZeroPullbackToBase A' (kerModule f h_ann) f) x) :
    (liftsSquareZeroPullback f hf h_ann x φ (Quotient.mk'' a)).1 =
      Quotient.mk'' (ObjectLift.pushforwardAlong (Functor.Cleavage.ofIsFibered p.op) (squareZeroPullbackFst A' (kerModule f h_ann))
        f a) := rfl

/-- The second component of `liftsSquareZeroPullback` is pushforward along the second
projection of `A' ×_k k[I]`, after composing with the chosen residue pushforward. -/
theorem liftsSquareZeroPullback_snd [IsDeformationCategory p]
    (f : A' ⟶ A) (hf : Function.Surjective f.hom)
    (h_ann : maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥)
    (x : p.Fiber A) {x0 : p.Fiber (residue Λ k)}
    (φ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) φ] [p.IsStronglyCocartesian (toResidue A) φ]
    (a : ObjectLift p (squareZeroPullbackToBase A' (kerModule f h_ann) f) x) :
    (liftsSquareZeroPullback f hf h_ann x φ (Quotient.mk'' a)).2 =
      Quotient.mk'' (ObjectLift.pushforwardAlong (Functor.Cleavage.ofIsFibered p.op)
        (squareZeroPullbackSnd A' (kerModule f h_ann)) (squareZeroToResidue Λ k (kerModule f h_ann))
        (ObjectLift.compSquareZeroResidue φ a)) := rfl

end CategoryTheory.Functor
