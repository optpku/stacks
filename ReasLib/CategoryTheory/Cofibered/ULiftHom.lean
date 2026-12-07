module

public import Mathlib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic

/-!
# Hom-universe lifts of cofibered projections

Hom-universe lifting preserves the property of being cofibered in groupoids.
-/

@[expose] public section

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.Functor

private theorem uliftHom_op_isHomLift_iff
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (p : D ⥤ C) {R S : Cᵒᵖ} {a b : (ULiftHom.{w} D)ᵒᵖ}
    (f : R ⟶ S) (φ : a ⟶ b) :
    ((ULiftHom.down : ULiftHom.{w} D ⥤ D) ⋙ p).op.IsHomLift f φ ↔
      p.op.IsHomLift f ((ULiftHom.down : ULiftHom.{w} D ⥤ D).op.map φ) := by
  let q := ((ULiftHom.down : ULiftHom.{w} D ⥤ D) ⋙ p).op
  let e := (ULiftHom.down : ULiftHom.{w} D ⥤ D).op
  constructor
  · intro h
    exact IsHomLift.of_fac' p.op f (e.map φ)
      (@IsHomLift.domain_eq _ _ _ _ q R S a b f φ h)
      (@IsHomLift.codomain_eq _ _ _ _ q R S a b f φ h)
      (@IsHomLift.fac' _ _ _ _ q R S a b f φ h)
  · intro h
    exact IsHomLift.of_fac' q f φ
      (@IsHomLift.domain_eq _ _ _ _ p.op R S (e.obj a) (e.obj b) f (e.map φ) h)
      (@IsHomLift.codomain_eq _ _ _ _ p.op R S (e.obj a) (e.obj b) f (e.map φ) h)
      (@IsHomLift.fac' _ _ _ _ p.op R S (e.obj a) (e.obj b) f (e.map φ) h)

private theorem uliftHom_op_isCartesian
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (p : D ⥤ C) {R S : Cᵒᵖ} {a b : (ULiftHom.{w} D)ᵒᵖ}
    (f : R ⟶ S) (φ : a ⟶ b)
    [p.op.IsCartesian f ((ULiftHom.down : ULiftHom.{w} D ⥤ D).op.map φ)] :
    ((ULiftHom.down : ULiftHom.{w} D ⥤ D) ⋙ p).op.IsCartesian f φ where
  toIsHomLift := (uliftHom_op_isHomLift_iff p f φ).mpr inferInstance
  universal_property := by
    intro a' φ' hφ'
    letI := (uliftHom_op_isHomLift_iff p f φ').mp inferInstance
    obtain ⟨χ, ⟨hχ, hfac⟩, huniq⟩ :=
      IsCartesian.universal_property (p := p.op) (f := f)
        (φ := (ULiftHom.down : ULiftHom.{w} D ⥤ D).op.map φ)
        ((ULiftHom.down : ULiftHom.{w} D ⥤ D).op.map φ')
    let χ' : a' ⟶ a := Quiver.Hom.op (show a.unop ⟶ a'.unop from ULift.up χ.unop)
    have faithful : (ULiftHom.down : ULiftHom.{w} D ⥤ D).Faithful :=
      (ULiftHom.equiv (C := D)).faithful_inverse
    letI := faithful
    refine ⟨χ', ⟨(uliftHom_op_isHomLift_iff p _ χ').mpr hχ, ?_⟩, ?_⟩
    · apply (ULiftHom.down : ULiftHom.{w} D ⥤ D).op.map_injective
      exact hfac
    · intro ψ hψ
      apply (ULiftHom.down : ULiftHom.{w} D ⥤ D).op.map_injective
      exact huniq _ ⟨(uliftHom_op_isHomLift_iff p _ ψ).mp hψ.1,
        ((ULiftHom.down : ULiftHom.{w} D ⥤ D).op.map_comp ψ φ).symm.trans (congrArg (ULiftHom.down : ULiftHom.{w} D ⥤ D).op.map hψ.2)⟩

private theorem isCartesian_of_all_isCartesian
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (p : D ⥤ C) (h : ∀ {a b : D} (φ : a ⟶ b), p.IsCartesian (p.map φ) φ)
    {R S : C} {a b : D} (f : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift f φ] :
    p.IsCartesian f φ := by
  subst_hom_lift p f φ
  exact h φ

/-- The Hom-universe lift of a projection cofibered in groupoids is cofibered in groupoids. -/
instance uliftHomProjection_op_inGroupoids
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (p : D ⥤ C) [Functor.IsFibered.InGroupoids p.op] :
    Functor.IsFibered.InGroupoids
      (ULiftHom.down ⋙ p : ULiftHom.{w} D ⥤ C).op := by
  let q := (ULiftHom.down ⋙ p : ULiftHom.{w} D ⥤ C).op
  have allCartesian {a b : (ULiftHom.{w} D)ᵒᵖ} (φ : a ⟶ b) :
      q.IsCartesian (q.map φ) φ := by
    let e := (ULiftHom.down : ULiftHom.{w} D ⥤ D).op
    haveI : p.op.IsCartesian (p.op.map (e.map φ)) (e.map φ) :=
      IsFibered.InGroupoids.all_isCartesian _
    exact uliftHom_op_isCartesian p (p.op.map (e.map φ)) φ
  refine
    { exists_isCartesian' := ?_
      comp := ?_
      all_isCartesian := allCartesian }
  · intro a R f
    obtain ⟨b, φ, hφ⟩ := IsPreFibered.exists_isCartesian' (p := p.op) f
    letI := hφ
    let b' := Opposite.op (ULiftHom.objUp b.unop : ULiftHom.{w} D)
    let φ' : b' ⟶ a := Quiver.Hom.op (show a.unop ⟶ b'.unop from ULift.up φ.unop)
    haveI : p.op.IsCartesian f ((ULiftHom.down : ULiftHom.{w} D ⥤ D).op.map φ') := hφ
    exact ⟨b', φ', uliftHom_op_isCartesian p f φ'⟩
  · intro R S T f g a b c φ ψ hφ hψ
    exact isCartesian_of_all_isCartesian q (fun φ ↦ allCartesian φ) (f ≫ g) (φ ≫ ψ)

end CategoryTheory.Functor
