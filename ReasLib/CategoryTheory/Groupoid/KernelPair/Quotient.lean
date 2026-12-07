module

public import ReasLib.CategoryTheory.Groupoid.KernelPair
public import ReasLib.CategoryTheory.Groupoid.Quotient
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import ReasLib.CategoryTheory.Cofibered.Pushforward
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Canonical morphisms from kernel-pair quotients

A morphism from a set-valued functor to a category cofibered in groupoids induces
a fully faithful morphism from its kernel-pair quotient. This morphism is an
equivalence exactly when the original morphism is essentially surjective.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

noncomputable section

universe u v w

namespace CategoryTheory.GroupoidInFunctors

variable {C : Type u} [Category.{v} C]
variable {U : C ⥤ Type (max v w)}
variable {F : CofiberedCategoryOver.Groupoids.{u, v, max u (max v w), v} C}

/-- The canonical image of a quotient arrow is the image lift over its base morphism,
followed by endpoint transports and the inverse kernel-pair isomorphism. -/
def quotientMapHom (f : Functor.ofTypeValued U ⟶ F)
    {p q : (ofMorphism f).quotient.total} (φ : p ⟶ q) :
    imageObj f p.base p.fiber ⟶ imageObj f q.base q.fiber :=
  let a : PointHom (ofMorphism f) q.base ((ofMorphism f).U.map φ.base p.fiber) q.fiber :=
    φ.fiber
  imageLift f φ.base p.fiber ≫
    eqToHom (congrArg (imageObj f q.base) a.source.symm) ≫
    a.arrow.inv ≫
    eqToHom (congrArg (imageObj f q.base) a.target)

private theorem quotientMapHom_isHomLift (f : Functor.ofTypeValued U ⟶ F)
    {p q : (ofMorphism f).quotient.total} (φ : p ⟶ q) :
    F.p.IsHomLift φ.base (quotientMapHom f φ) := by
  cases p with
  | mk T x =>
    cases q with
    | mk T' y =>
      change U.obj T at x
      change U.obj T' at y
      letI : F.p.IsHomLift φ.base (imageLift f φ.base x) :=
        imageLift_isHomLift f φ.base x
      have hinv : F.p.IsHomLift (𝟙 T') φ.fiber.arrow.inv := by
        simpa using φ.fiber.arrow.inv_isHomLift
      letI := hinv
      have hsource : F.p.IsHomLift (𝟙 T')
          (eqToHom (congrArg (imageObj f T') φ.fiber.source.symm)) := by
        simpa using IsHomLift.eqToHom_domain_lift_id
          (congrArg (imageObj f T') φ.fiber.source.symm)
          (imageObj_base f T' (U.map φ.base x))
      letI := hsource
      have htarget : F.p.IsHomLift (𝟙 T')
          (eqToHom (congrArg (imageObj f T') φ.fiber.target)) := by
        simpa using IsHomLift.eqToHom_codomain_lift_id
          (congrArg (imageObj f T') φ.fiber.target) (imageObj_base f T' y)
      letI := htarget
      have h₁ : F.p.IsHomLift (𝟙 T')
          (eqToHom (congrArg (imageObj f T') φ.fiber.source.symm) ≫ φ.fiber.arrow.inv) :=
        @IsHomLift.comp_of_lift_id _ _ _ _ F.p T' _ _ _
          (eqToHom (congrArg (imageObj f T') φ.fiber.source.symm)) φ.fiber.arrow.inv
          hsource hinv
      letI := h₁
      have h₂ : F.p.IsHomLift (𝟙 T')
          (eqToHom (congrArg (imageObj f T') φ.fiber.source.symm) ≫ φ.fiber.arrow.inv ≫
            eqToHom (congrArg (imageObj f T') φ.fiber.target)) := by
        simpa only [Category.assoc] using
          (@IsHomLift.comp_of_lift_id _ _ _ _ F.p T' _ _ _
            (eqToHom (congrArg (imageObj f T') φ.fiber.source.symm) ≫ φ.fiber.arrow.inv)
            (eqToHom (congrArg (imageObj f T') φ.fiber.target)) h₁ htarget)
      letI := h₂
      exact @IsHomLift.comp_lift_id_right' _ _ _ _ F.p _ _ _ _ _ φ.base
        (imageLift f φ.base x) (imageLift_isHomLift f φ.base x) T'
        (eqToHom (congrArg (imageObj f T') φ.fiber.source.symm) ≫ φ.fiber.arrow.inv ≫
          eqToHom (congrArg (imageObj f T') φ.fiber.target)) h₂

/-- The canonical arrow action on the kernel-pair quotient preserves identities. -/
theorem quotientMapHom_id (f : Functor.ofTypeValued U ⟶ F)
    (p : (ofMorphism f).quotient.total) :
    quotientMapHom f (𝟙 p) = 𝟙 (imageObj f p.base p.fiber) := sorry

/-- The canonical total functor from the kernel-pair quotient sends each element to its
image and each arrow to the image lift followed by the inverse kernel-pair isomorphism. -/
def quotientMapFunctor (f : Functor.ofTypeValued U ⟶ F) :
    (ofMorphism f).quotient.total ⥤ F.total where
  obj p := imageObj f p.base p.fiber
  map φ := quotientMapHom f φ
  map_id := quotientMapHom_id f
  map_comp := sorry

/-- The canonical total functor from the kernel-pair quotient commutes with the
projections to the base category. -/
theorem quotientMapFunctor_w (f : Functor.ofTypeValued U ⟶ F) :
    quotientMapFunctor f ⋙ F.toBasedCategory.p =
      (ofMorphism f).quotient.toBasedCategory.p := by
  fapply Functor.ext
  · intro p
    exact imageObj_base f p.base p.fiber
  · intro p q φ
    letI := quotientMapHom_isHomLift f φ
    change F.p.map (quotientMapHom f φ) =
      eqToHom (imageObj_base f p.base p.fiber) ≫ φ.base ≫
        eqToHom (imageObj_base f q.base q.fiber).symm
    rw [IsHomLift.fac' F.p φ.base (quotientMapHom f φ)]

/-- A morphism from a set-valued functor to a cofibered groupoid category induces a
canonical morphism over the base from its kernel-pair quotient. -/
def quotientMap (f : Functor.ofTypeValued U ⟶ F) :
    (ofMorphism f).quotient.toBasedCategory ⥤ᵇ F.toBasedCategory where
  toFunctor := quotientMapFunctor f
  w := quotientMapFunctor_w f

/-- On objects, the canonical quotient morphism sends an element to its image. -/
theorem quotientMap_obj (f : Functor.ofTypeValued U ⟶ F) (T : C) (x : U.obj T) :
    (quotientMap f).obj ⟨T, x⟩ = imageObj f T x := by
  rfl

/-- On arrows, the canonical quotient morphism agrees with the image lift and
kernel-pair isomorphism construction. -/
theorem quotientMap_map (f : Functor.ofTypeValued U ⟶ F)
    {p q : (ofMorphism f).quotient.total} (φ : p ⟶ q) :
    (quotientMap f).map φ = quotientMapHom f φ := rfl

/-- The canonical morphism from a kernel-pair quotient is full. -/
instance quotientMap_full (f : Functor.ofTypeValued U ⟶ F) :
    (quotientMap f).Full := by
  constructor
  intro p q α
  cases p with
  | mk T x =>
    cases q with
    | mk T' y =>
      change U.obj T at x
      change U.obj T' at y
      change imageObj f T x ⟶ imageObj f T' y at α
      let b : T ⟶ T' :=
        eqToHom (imageObj_base f T x).symm ≫ F.p.map α ≫ eqToHom (imageObj_base f T' y)
      have hα : F.p.IsHomLift b α := by
        apply IsHomLift.of_fac' F.p b α (imageObj_base f T x) (imageObj_base f T' y)
        simp [b, Category.assoc]
      let lift := imageLift f b x
      have hlift : F.p.IsHomLift b lift := imageLift_isHomLift f b x
      letI := hlift
      letI := hα
      obtain ⟨τ, hτ, hτfac, hτiso⟩ :=
        (Functor.pushforward_unique (p := F.p) b lift α).exists
      letI := hτ
      letI := hτiso
      have hτinv : F.p.IsHomLift (𝟙 T') (inv τ) :=
        IsHomLift.lift_id_inv_isIso F.p T' τ
      let a : Arrow f T' := {
        left := y
        right := U.map b x
        hom := inv τ
        inv := τ
        hom_inv_id := by simp
        inv_hom_id := by simp
        hom_isHomLift := hτinv
        inv_isHomLift := hτ }
      let ψ : (⟨T, x⟩ : (ofMorphism f).quotient.total) ⟶
          (⟨T', y⟩ : (ofMorphism f).quotient.total) :=
        { base := b
          fiber := { arrow := a, source := rfl, target := rfl } }
      refine ⟨ψ, ?_⟩
      change quotientMapHom f ψ = α
      rw [← hτfac]
      have hsrc :
          congrArg (imageObj f T') ψ.fiber.source.symm =
            (rfl : imageObj f T' (U.map b x) = imageObj f T' (U.map b x)) := by
        apply Subsingleton.elim
      dsimp [quotientMapHom, ψ, lift]
      simp [a, hsrc]
      change imageLift f b x ≫ 𝟙 (imageObj f T' (U.map b x)) ≫ τ =
        imageLift f b x ≫ τ
      simp

/-- The canonical morphism from a kernel-pair quotient is faithful. -/
instance quotientMap_faithful (f : Functor.ofTypeValued U ⟶ F) :
    (quotientMap f).Faithful := sorry

/-- The canonical morphism from a kernel-pair quotient is an equivalence over the base
whenever the original morphism is essentially surjective. -/
instance quotientMap_isEquivalence (f : Functor.ofTypeValued U ⟶ F)
    [(CofiberedCategoryOver.Groupoids.toBasedFunctor f).EssSurj] :
    BasedFunctor.IsEquivalence (quotientMap f) := sorry

/-- The canonical morphism from a kernel-pair quotient is fully faithful. -/
theorem quotientMap_fullyFaithful (f : Functor.ofTypeValued U ⟶ F) :
    Nonempty (quotientMap f).FullyFaithful := by
  exact ⟨Functor.FullyFaithful.ofFullyFaithful (F := (quotientMap f).toFunctor)⟩

/-- The canonical morphism from a kernel-pair quotient is an equivalence over the base
if and only if the original morphism is essentially surjective. -/
theorem quotientMap_isEquivalence_iff (f : Functor.ofTypeValued U ⟶ F) :
    BasedFunctor.IsEquivalence (quotientMap f) ↔
      (CofiberedCategoryOver.Groupoids.toBasedFunctor f).EssSurj := sorry

end CategoryTheory.GroupoidInFunctors
