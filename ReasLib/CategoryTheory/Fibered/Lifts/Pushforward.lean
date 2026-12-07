module

public import ReasLib.CategoryTheory.Fibered.Lifts
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Intrinsic

/-!
# Transport of lifts along composable base morphisms
-/

@[expose] public section

open CategoryTheory

universe v₁ u₁ v₂ u₂

namespace CategoryTheory.Functor

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]
variable {p : 𝒳 ⥤ 𝒮}

namespace ObjectLift

/-- Reindex a lift along an equality of base morphisms. -/
def congr {R S : 𝒮} {f g : R ⟶ S} (h : f = g) {x : p.Fiber S}
    (a : ObjectLift p f x) : ObjectLift p g x :=
  ⟨a.val, h ▸ a.property⟩

/-- Reindexing a lift does not change its underlying total morphism. -/
theorem congr_hom {R S : 𝒮} {f g : R ⟶ S} (h : f = g) {x : p.Fiber S}
    (a : ObjectLift p f x) :
    (congr h a).hom = a.hom := by
  rfl

/-- Push a lift along the first base morphism using the explicitly supplied cleavage
of the opposite functor. The target object is the source of the selected cartesian lift;
only the unique factorization through that selected arrow is extracted by choice. -/
noncomputable def pushforwardAlong (χ : p.op.Cleavage)
    {R S T : 𝒮} (u : R ⟶ S) (f : S ⟶ T) {x : p.Fiber T}
    (a : ObjectLift p (u ≫ f) x) : ObjectLift p f x := by
  let u' := eqToHom (IsHomLift.domain_eq p (u ≫ f) a.hom) ≫ u
  let l := χ.lift (x := Opposite.op a.left) u'.op
  letI : p.op.IsStronglyCartesian u'.op l.hom := l.isStronglyCartesian
  have hlift : p.IsHomLift (u' ≫ f) a.hom := by
    simpa only [u', Category.assoc] using
      (inferInstance : p.IsHomLift
        (eqToHom (IsHomLift.domain_eq p (u ≫ f) a.hom) ≫ (u ≫ f)) a.hom)
  have op_lift {R S : 𝒮} {a b : 𝒳} (g : R ⟶ S) (φ : a ⟶ b)
      (h : p.IsHomLift g φ) : p.op.IsHomLift g.op φ.op := by
    cases h
    exact IsHomLift.map (p := p.op) _
  letI : p.op.IsHomLift (u' ≫ f).op a.hom.op := op_lift _ _ hlift
  let m := IsStronglyCartesian.map p.op u'.op l.hom (g := f.op)
      (f' := (u' ≫ f).op) rfl a.hom.op
  have unop_lift {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (g : R ⟶ S) (φ : a ⟶ b)
      (h : p.op.IsHomLift g φ) : p.IsHomLift g.unop φ.unop := by
    cases h
    exact IsHomLift.map (p := p) _
  exact ⟨Over.mk m.unop, unop_lift f.op m (by dsimp [m]; infer_instance)⟩

/-- The selected cocartesian arrow used to transport the domain of a lift. -/
def pushforwardAlongHom (χ : p.op.Cleavage)
    {R S T : 𝒮} (u : R ⟶ S) (f : S ⟶ T) {x : p.Fiber T}
    (a : ObjectLift p (u ≫ f) x) : a.left ⟶ (pushforwardAlong χ u f a).left :=
  (χ.lift (x := Opposite.op a.left) (eqToHom (IsHomLift.domain_eq p (u ≫ f) a.hom) ≫ u).op).hom.unop

/-- The transported lift lies over the second base morphism. -/
theorem pushforwardAlong_spec (χ : p.op.Cleavage)
    {R S T : 𝒮} (u : R ⟶ S) (f : S ⟶ T) {x : p.Fiber T}
    (a : ObjectLift p (u ≫ f) x) :
    p.IsHomLift f (pushforwardAlong χ u f a).hom ∧
      p.obj (pushforwardAlong χ u f a).left = S :=
  ⟨(pushforwardAlong χ u f a).property,
    IsHomLift.domain_eq p f (pushforwardAlong χ u f a).hom⟩

/-- The selected arrow lies over the first base morphism, and its composite with the
transported lift is the original lift. This exposes the full factorization rule. -/
theorem pushforwardAlong_fac (χ : p.op.Cleavage)
    {R S T : 𝒮} (u : R ⟶ S) (f : S ⟶ T) {x : p.Fiber T}
    (a : ObjectLift p (u ≫ f) x) :
    p.IsHomLift u (pushforwardAlongHom χ u f a) ∧
      pushforwardAlongHom χ u f a ≫ (pushforwardAlong χ u f a).hom = a.hom := by
  let u' := eqToHom (IsHomLift.domain_eq p (u ≫ f) a.hom) ≫ u
  let l := χ.lift (x := Opposite.op a.left) u'.op
  letI : p.op.IsStronglyCartesian u'.op l.hom := l.isStronglyCartesian
  have unop_lift {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (g : R ⟶ S) (φ : a ⟶ b)
      (h : p.op.IsHomLift g φ) : p.IsHomLift g.unop φ.unop := by
    cases h
    exact IsHomLift.map (p := p) _
  constructor
  · exact (IsHomLift.lift_eqToHom_comp_iff p u l.hom.unop _).mp
      (unop_lift _ _ (inferInstance : p.op.IsHomLift u'.op l.hom))
  · have hlift : p.IsHomLift (u' ≫ f) a.hom := by
      simpa only [u', Category.assoc] using
        (inferInstance : p.IsHomLift
          (eqToHom (IsHomLift.domain_eq p (u ≫ f) a.hom) ≫ (u ≫ f)) a.hom)
    have op_lift {R S : 𝒮} {a b : 𝒳} (g : R ⟶ S) (φ : a ⟶ b)
        (h : p.IsHomLift g φ) : p.op.IsHomLift g.op φ.op := by
      cases h
      exact IsHomLift.map (p := p.op) _
    letI : p.op.IsHomLift (u' ≫ f).op a.hom.op := op_lift _ _ hlift
    change (IsStronglyCartesian.map p.op u'.op l.hom (g := f.op)
      (f' := (u' ≫ f).op) rfl a.hom.op ≫ l.hom).unop = a.hom
    exact congrArg Quiver.Hom.unop
      (IsStronglyCartesian.fac p.op u'.op l.hom (g := f.op)
        (f' := (u' ≫ f).op) rfl a.hom.op)


set_option backward.isDefEq.respectTransparency false in
/-- Changing the supplied cleavage does not change the isomorphism class of the
transported lift. Concrete transported objects still retain their explicit cleavage. -/
theorem pushforwardAlong_independent [IsFibered.InGroupoids p.op]
    (χ ψ : p.op.Cleavage) {R S T : 𝒮} (u : R ⟶ S) (f : S ⟶ T)
    {x : p.Fiber T} (a : ObjectLift p (u ≫ f) x) :
    (Quotient.mk'' (pushforwardAlong χ u f a) : lifts p f x) =
      Quotient.mk'' (pushforwardAlong ψ u f a) := by
  have op_lift {R S : 𝒮} {a b : 𝒳} (g : R ⟶ S) (φ : a ⟶ b)
      (h : p.IsHomLift g φ) : p.op.IsHomLift g.op φ.op := by
    cases h
    exact IsHomLift.map (p := p.op) _
  have unop_lift {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (g : R ⟶ S) (φ : a ⟶ b)
      (h : p.op.IsHomLift g φ) : p.IsHomLift g.unop φ.unop := by
    cases h
    exact IsHomLift.map (p := p) _
  let b := pushforwardAlong χ u f a
  let c := pushforwardAlong ψ u f a
  let ι := pushforwardAlongHom χ u f a
  let κ := pushforwardAlongHom ψ u f a
  obtain ⟨hι, wι⟩ := pushforwardAlong_fac χ u f a
  obtain ⟨hκ, wκ⟩ := pushforwardAlong_fac ψ u f a
  letI := op_lift u ι hι
  letI : p.op.IsCartesian u.op ι.op := by
    have cartesian {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (g : R ⟶ S) (φ : a ⟶ b)
        (h : p.op.IsHomLift g φ) : p.op.IsCartesian g φ := by
      cases h
      infer_instance
    exact cartesian _ _ inferInstance
  letI := op_lift u κ hκ
  obtain ⟨τ, ⟨hτ, wτ⟩, _⟩ :=
    IsStronglyCartesian.universal_property p.op u.op ι.op (𝟙 S).op u.op
      (by simp) κ.op
  let δ := τ.unop
  letI : p.IsHomLift (𝟙 S) δ := unop_lift _ _ hτ
  have wδ : ι ≫ δ = κ := congrArg Quiver.Hom.unop wτ
  letI : p.IsHomLift f c.hom := c.property
  letI : p.IsHomLift f b.hom := b.property
  letI : p.IsHomLift f (δ ≫ c.hom) :=
    IsHomLift.comp_lift_id_left p f c.hom δ
  letI := op_lift f (δ ≫ c.hom) inferInstance
  letI := op_lift f b.hom inferInstance
  have w : δ ≫ c.hom = b.hom := by
    apply Quiver.Hom.op_inj
    apply IsStronglyCartesian.ext p.op u.op ι.op f.op
    apply Quiver.Hom.unop_inj
    change ι ≫ (δ ≫ c.hom) = ι ≫ b.hom
    rw [← Category.assoc, wδ, wκ, wι]
  let η : b ⟶ c := homMk ⟨δ, (show p.IsHomLift (𝟙 S) δ from inferInstance)⟩ w
  letI : IsIso (p.map δ) := by
    rw [IsHomLift.fac' p (𝟙 S) δ]
    infer_instance
  letI : p.op.IsCartesian (p.op.map δ.op) δ.op :=
    IsFibered.InGroupoids.all_isCartesian δ.op
  letI : IsIso (p.op.map δ.op) := by
    change IsIso (p.map δ).op
    infer_instance
  letI : IsIso δ.op :=
    IsStronglyCartesian.isIso_of_base_isIso p.op (p.op.map δ.op) δ.op
  letI : IsIso δ := isIso_of_op δ
  have winv : CategoryTheory.inv δ ≫ b.hom = c.hom := by
    apply (cancel_epi δ).mp
    simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    exact w.symm
  have hinv : p.IsHomLift (𝟙 S) (CategoryTheory.inv δ) := inferInstance
  let θ : c ⟶ b := homMk ⟨CategoryTheory.inv δ, hinv⟩ winv
  apply Quotient.sound
  refine ⟨{ hom := η, inv := θ, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · apply Subtype.ext
    apply Subtype.ext
    exact IsIso.hom_inv_id δ
  · apply Subtype.ext
    apply Subtype.ext
    exact IsIso.inv_hom_id δ

end ObjectLift

end CategoryTheory.Functor
