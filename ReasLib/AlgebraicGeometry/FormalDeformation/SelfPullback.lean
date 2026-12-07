module
public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.Lifts
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Coimage
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.CospanPullback
public import ReasLib.CategoryTheory.Fibered.Lifts.Pushforward

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.RingTheory.LocalRing.Pullback
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal

/-!
# Self fibre products in `ArtinianLocalAlgCat`

The fibre product `A' ×_A A'` of a morphism `f : A' ⟶ A` with itself is the algebra
pullback of `f.hom` along itself, bundled as an object of `C_Λ`.
It specializes the cospan pullback using the identity of `A'`: the diagonal splits
the first projection, so no surjectivity assumption on `f` is needed.
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

variable {A A' : ArtinianLocalAlgCat Λ k}

/-- The algebra pullback underlying the self fibre product. -/
abbrev selfPullbackSubalgebra (f : A' ⟶ A) :
    @Subalgebra Λ (A'.carrier × A'.carrier) _ _
      (@Prod.algebra Λ A'.carrier A'.carrier _ _ A'.algebra _ A'.algebra) :=
  @AlgHom.pullback Λ A'.carrier A'.carrier A.carrier
    _ _ A'.algebra _ A'.algebra _ A.algebra f.hom f.hom

/-- The residue-field algebra structure on the self fibre product. -/
abbrev selfPullbackResidueFieldAlgebra (f : A' ⟶ A) :
    Algebra Λ (ResidueField (selfPullbackSubalgebra f)) :=
  @ResidueField.algebra (selfPullbackSubalgebra f)
    _ (instIsLocalRing_cospanPullback f f) Λ inferInstance
    (@Subalgebra.algebra Λ (A'.carrier × A'.carrier) _ _
      (@Prod.algebra Λ A'.carrier A'.carrier _ _ A'.algebra _ A'.algebra)
      (selfPullbackSubalgebra f))

/-- The diagonal algebra map `A' → A' ×_A A'`, sending `a` to `(a, a)`. -/
noncomputable def selfPullbackDiagonalHom (f : A' ⟶ A) :
    @AlgHom Λ A'.carrier
      (@AlgHom.pullback Λ A'.carrier A'.carrier A.carrier
        _ _ A'.algebra _ A'.algebra _ A.algebra f.hom f.hom)
      _ _ _ A'.algebra
      (@Subalgebra.algebra Λ (A'.carrier × A'.carrier) _ _
        (@Prod.algebra Λ A'.carrier A'.carrier _ _ A'.algebra _ A'.algebra)
        (@AlgHom.pullback Λ A'.carrier A'.carrier A.carrier
          _ _ A'.algebra _ A'.algebra _ A.algebra f.hom f.hom)) :=
  @AlgHom.codRestrict Λ A'.carrier (A'.carrier × A'.carrier)
    _ _ A'.algebra _
      (@Prod.algebra Λ A'.carrier A'.carrier _ _ A'.algebra _ A'.algebra)
    (@AlgHom.prod Λ A'.carrier A'.carrier A'.carrier
      _ _ A'.algebra _ A'.algebra _ A'.algebra
      (@AlgHom.id Λ A'.carrier _ _ A'.algebra)
      (@AlgHom.id Λ A'.carrier _ _ A'.algebra))
    (@AlgHom.pullback Λ A'.carrier A'.carrier A.carrier
      _ _ A'.algebra _ A'.algebra _ A.algebra f.hom f.hom) (fun _ ↦ rfl)

/-- The diagonal algebra map of `A' ×_A A'` is local. -/
instance instIsLocalHom_selfPullbackDiagonalHom (f : A' ⟶ A) :
    IsLocalHom (selfPullbackDiagonalHom f) :=
  ⟨fun a ha ↦ ha.map (AlgHom.pullbackFst f.hom f.hom)⟩

/-- Residue-field identification of `A' ×_A A'` with `k`, via the first projection
and the residue identification of `A'`. This is the cospan identification for the
identity comparison `A' ⟶ A'`, whose section is the diagonal. -/
noncomputable def selfPullbackResidueFieldIso (f : A' ⟶ A) :
    @AlgEquiv Λ (ResidueField (selfPullbackSubalgebra f)) k _ _ _
      (selfPullbackResidueFieldAlgebra f) inferInstance :=
  cospanPullbackResidueFieldIso f f (𝟙 A') (Category.id_comp f)

/-- The fibre product `A' ×_A A'`, viewed as an object of `ArtinianLocalAlgCat`. -/
noncomputable def selfPullback (f : A' ⟶ A) : ArtinianLocalAlgCat Λ k :=
  cospanPullback f f (𝟙 A') (Category.id_comp f)

/-- The bundled self fibre product has the algebra-pullback carrier. -/
theorem selfPullback_carrier (f : A' ⟶ A) :
    (selfPullback f).carrier =
      ((@AlgHom.pullback Λ A'.carrier A'.carrier A.carrier
        _ _ A'.algebra _ A'.algebra _ A.algebra f.hom f.hom) : Type u) := rfl

/-- The first projection `A' ×_A A' ⟶ A'`. -/
noncomputable def selfPullbackFst (f : A' ⟶ A) : selfPullback f ⟶ A' :=
  Hom.of
    (@AlgHom.pullbackFst Λ A'.carrier A'.carrier A.carrier
      _ _ A'.algebra _ A'.algebra _ A.algebra f.hom f.hom)
    (instIsLocalHom_cospanPullbackFst f f) rfl

/-- The second projection `A' ×_A A' ⟶ A'`. -/
noncomputable def selfPullbackSnd (f : A' ⟶ A) : selfPullback f ⟶ A' :=
  Hom.of
    (@AlgHom.pullbackSnd Λ A'.carrier A'.carrier A.carrier
      _ _ A'.algebra _ A'.algebra _ A.algebra f.hom f.hom)
    (instIsLocalHom_cospanPullbackSnd f f) (by
      exact (pullbackResidueFieldHom_eq_snd f f).symm)

/-- The composite `A' ×_A A' ⟶ A` of either projection with `f`. -/
noncomputable def selfPullbackToBase (f : A' ⟶ A) : selfPullback f ⟶ A :=
  selfPullbackFst f ≫ f

/-- The diagonal section `A' ⟶ A' ×_A A'` of the two projections. -/
noncomputable def selfPullbackDiagonal (f : A' ⟶ A) : A' ⟶ selfPullback f :=
  Hom.of (selfPullbackDiagonalHom f) (instIsLocalHom_selfPullbackDiagonalHom f) (by
    apply AlgHom.ext
    intro x
    obtain ⟨a, rfl⟩ := residue_surjective x
    rfl)

/-- The induced map into `A' ×_A A'` from a pair of maps to `A'` that agree after `f`. -/
noncomputable def selfPullbackLift {B : ArtinianLocalAlgCat Λ k} (f : A' ⟶ A)
    (g₁ g₂ : B ⟶ A') (h : g₁ ≫ f = g₂ ≫ f) : B ⟶ selfPullback f :=
  Hom.of
    (@AlgHom.codRestrict Λ B.carrier (A'.carrier × A'.carrier)
      _ _ B.algebra _
        (@Prod.algebra Λ A'.carrier A'.carrier _ _ A'.algebra _ A'.algebra)
      (@AlgHom.prod Λ B.carrier A'.carrier A'.carrier
        _ _ B.algebra _ A'.algebra _ A'.algebra g₁.hom g₂.hom)
      (@AlgHom.pullback Λ A'.carrier A'.carrier A.carrier
        _ _ A'.algebra _ A'.algebra _ A.algebra f.hom f.hom) (by
          intro b
          exact congrArg (fun q : B ⟶ A ↦ q.hom b) h))
    ⟨fun b hb ↦ g₁.isLocalHom.map_nonunit b
      (hb.map (AlgHom.pullbackFst f.hom f.hom))⟩ (by
      apply AlgHom.ext
      intro x
      obtain ⟨b, rfl⟩ := residue_surjective x
      exact DFunLike.congr_fun (Hom.residue_compat g₁) (residue _ b))

/-- The underlying algebra map of `selfPullbackFst` is the first algebra projection. -/
theorem selfPullbackFst_hom (f : A' ⟶ A) :
    (selfPullbackFst f).hom =
      @AlgHom.pullbackFst Λ A'.carrier A'.carrier A.carrier
        _ _ A'.algebra _ A'.algebra _ A.algebra f.hom f.hom := rfl

/-- The underlying algebra map of `selfPullbackSnd` is the second algebra projection. -/
theorem selfPullbackSnd_hom (f : A' ⟶ A) :
    (selfPullbackSnd f).hom =
      @AlgHom.pullbackSnd Λ A'.carrier A'.carrier A.carrier
        _ _ A'.algebra _ A'.algebra _ A.algebra f.hom f.hom := rfl

/-- The map to the base is the first projection followed by `f`. -/
theorem selfPullbackToBase_eq (f : A' ⟶ A) :
    selfPullbackToBase f = selfPullbackFst f ≫ f := rfl

/-- The two projections of `A' ×_A A'` agree after composing with `f`. -/
theorem selfPullbackFst_comp_eq_snd_comp (f : A' ⟶ A) :
    selfPullbackFst f ≫ f = selfPullbackSnd f ≫ f := by
  apply hom_ext
  exact AlgHom.ext fun z ↦ z.property

/-- The second projection followed by `f` is the map from the self fibre product to the base. -/
theorem selfPullbackSnd_comp_eq_toBase (f : A' ⟶ A) :
    selfPullbackSnd f ≫ f = selfPullbackToBase f :=
  (selfPullbackFst_comp_eq_snd_comp f).symm

/-- The diagonal is a section of the first projection. -/
theorem selfPullbackDiagonal_comp_fst (f : A' ⟶ A) :
    selfPullbackDiagonal f ≫ selfPullbackFst f = 𝟙 A' := by
  apply hom_ext
  exact AlgHom.ext fun _ ↦ rfl

/-- The diagonal is a section of the second projection. -/
theorem selfPullbackDiagonal_comp_snd (f : A' ⟶ A) :
    selfPullbackDiagonal f ≫ selfPullbackSnd f = 𝟙 A' := by
  apply hom_ext
  exact AlgHom.ext fun _ ↦ rfl

/-- The induced lift projects to the first given map. -/
theorem selfPullbackLift_comp_fst {B : ArtinianLocalAlgCat Λ k} (f : A' ⟶ A)
    (g₁ g₂ : B ⟶ A') (h : g₁ ≫ f = g₂ ≫ f) :
    selfPullbackLift f g₁ g₂ h ≫ selfPullbackFst f = g₁ := by
  apply hom_ext
  apply AlgHom.ext
  intro b
  rfl

/-- The induced lift projects to the second given map. -/
theorem selfPullbackLift_comp_snd {B : ArtinianLocalAlgCat Λ k} (f : A' ⟶ A)
    (g₁ g₂ : B ⟶ A') (h : g₁ ≫ f = g₂ ≫ f) :
    selfPullbackLift f g₁ g₂ h ≫ selfPullbackSnd f = g₂ := by
  apply hom_ext
  apply AlgHom.ext
  intro b
  rfl

/-- The self-cospan square is a pullback in `ArtinianLocalAlgCat`. -/
theorem isPullback_selfPullback (f : A' ⟶ A) :
    IsPullback (selfPullbackFst f) (selfPullbackSnd f) f f := by
  apply IsPullback.of_isLimit (c := Limits.PullbackCone.mk
    (selfPullbackFst f) (selfPullbackSnd f) (selfPullbackFst_comp_eq_snd_comp f))
  apply Limits.PullbackCone.IsLimit.mk (selfPullbackFst_comp_eq_snd_comp f)
    (fun s ↦ selfPullbackLift f s.fst s.snd s.condition)
  · intro s
    exact selfPullbackLift_comp_fst f s.fst s.snd s.condition
  · intro s
    exact selfPullbackLift_comp_snd f s.fst s.snd s.condition
  · intro s m hm₁ hm₂
    apply hom_ext
    apply AlgHom.ext
    intro b
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun q ↦ q.hom b) hm₁
    · exact congrArg (fun q ↦ q.hom b) hm₂

/-- The self fibre product is a pullback cone for `f, f`, and its map to the base is
the composite of the first projection with `f`. -/
theorem selfPullback_spec (f : A' ⟶ A) :
    IsPullback (selfPullbackFst f) (selfPullbackSnd f) f f ∧
      selfPullbackToBase f = selfPullbackFst f ≫ f :=
  ⟨isPullback_selfPullback f, rfl⟩

end ArtinianLocalAlgCat
open CategoryTheory
open Functor Fiber ArtinianLocalAlgCat

universe v w

variable {F : Type v} [Category.{w} F]
variable {p : F ⥤ ArtinianLocalAlgCat Λ k}

namespace CategoryTheory.Functor

section LiftTransport

variable {C : Type*} {D : Type*} [Category C] [Category D]
    {q : D ⥤ C} [IsFibered.InGroupoids q.op]

omit [IsFibered.InGroupoids q.op] in
private theorem transport_op_lift {R S : C} {a b : D} (u : R ⟶ S) (φ : a ⟶ b)
    (h : q.IsHomLift u φ) : q.op.IsHomLift u.op φ.op := by
  cases h
  exact IsHomLift.map (p := q.op) _

omit [IsFibered.InGroupoids q.op] in
private theorem transport_unop_lift {R S : Cᵒᵖ} {a b : Dᵒᵖ} (u : R ⟶ S)
    (φ : a ⟶ b) (h : q.op.IsHomLift u φ) : q.IsHomLift u.unop φ.unop := by
  cases h
  exact IsHomLift.map (p := q) _

private theorem transport_cartesian {R S : Cᵒᵖ} {a b : Dᵒᵖ} (u : R ⟶ S)
    (φ : a ⟶ b) (h : q.op.IsHomLift u φ) : q.op.IsCartesian u φ := by
  cases h
  infer_instance

private theorem transport_isIso {a b : D} (φ : a ⟶ b) [IsIso (q.map φ)] :
    IsIso φ := by
  letI : q.op.IsCartesian (q.op.map φ.op) φ.op :=
    IsFibered.InGroupoids.all_isCartesian φ.op
  letI : IsIso (q.op.map φ.op) := by
    change IsIso (q.map φ).op
    infer_instance
  letI : IsIso φ.op :=
    IsStronglyCartesian.isIso_of_base_isIso q.op (q.op.map φ.op) φ.op
  exact isIso_of_op φ

set_option backward.isDefEq.respectTransparency false in
private theorem transport_lift_isIso {R S : C} {f : R ⟶ S} {x : q.Fiber S}
    {a b : ObjectLift q f x} (η : a ⟶ b) : IsIso η := by
  let γ : a.left ⟶ b.left := η.val.val
  letI hγ : q.IsHomLift (𝟙 R) γ := η.val.property
  letI : IsIso (q.map γ) := by
    rw [IsHomLift.fac' q (𝟙 R) γ]
    infer_instance
  letI : IsIso γ := transport_isIso (q := q) γ
  have w : CategoryTheory.inv γ ≫ a.hom = b.hom := by
    apply (cancel_epi γ).mp
    simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    exact η.property.symm
  let δ : b ⟶ a := ObjectLift.homMk ⟨CategoryTheory.inv γ, inferInstance⟩ w
  refine ⟨⟨δ, ?_, ?_⟩⟩
  · apply Subtype.ext
    apply Subtype.ext
    exact IsIso.hom_inv_id γ
  · apply Subtype.ext
    apply Subtype.ext
    exact IsIso.inv_hom_id γ

private theorem transport_factor {R S T : C} {a b c : D}
    (u : R ⟶ S) (f : S ⟶ T) (α : a ⟶ b) (β : a ⟶ c)
    (hα : q.IsHomLift u α) (hβ : q.IsHomLift (u ≫ f) β) :
    ∃ χ : b ⟶ c, q.IsHomLift f χ ∧ α ≫ χ = β := by
  letI := transport_op_lift u α hα
  letI := transport_op_lift (u ≫ f) β hβ
  letI := transport_cartesian (q := q) u.op α.op inferInstance
  obtain ⟨χ, ⟨hχ, hfac⟩, _⟩ :=
    IsStronglyCartesian.universal_property q.op u.op α.op f.op (u ≫ f).op rfl β.op
  exact ⟨χ.unop, transport_unop_lift _ _ hχ, congrArg Quiver.Hom.unop hfac⟩

private theorem transport_ext {R S T : C} {a b c : D}
    (u : R ⟶ S) (f : S ⟶ T) (α : a ⟶ b) (χ ψ : b ⟶ c)
    (hα : q.IsHomLift u α) (hχ : q.IsHomLift f χ) (hψ : q.IsHomLift f ψ)
    (h : α ≫ χ = α ≫ ψ) : χ = ψ := by
  letI := transport_op_lift u α hα
  letI := transport_op_lift f χ hχ
  letI := transport_op_lift f ψ hψ
  letI := transport_cartesian (q := q) u.op α.op inferInstance
  exact Quiver.Hom.op_inj (IsStronglyCartesian.ext q.op u.op α.op f.op
    (congrArg Quiver.Hom.op h))

/-- The chosen pushforward comes with an arrow over the first base map,
whose composite with the transported lift is the original lift. -/
theorem ObjectLift.pushforwardAlong_exists_hom (χ : q.op.Cleavage) {R S T : C}
    (u : R ⟶ S) (f : S ⟶ T) {x : q.Fiber T} (a : ObjectLift q (u ≫ f) x) :
    ∃ ι : a.left ⟶ (ObjectLift.pushforwardAlong χ u f a).left,
      q.IsHomLift u ι ∧ ι ≫ (ObjectLift.pushforwardAlong χ u f a).hom = a.hom :=
  ⟨ObjectLift.pushforwardAlongHom χ u f a, ObjectLift.pushforwardAlong_fac χ u f a⟩

/-- A commuting arrow over the first base map identifies the target lift
with the pushforward, independently of the chosen cocartesian arrow. -/
theorem ObjectLift.pushforwardAlong_class_eq_of_hom (cleavage : q.op.Cleavage) {R S T : C}
    (u : R ⟶ S) (f : S ⟶ T) {x : q.Fiber T}
    (a : ObjectLift q (u ≫ f) x) (b : ObjectLift q f x)
    (α : a.left ⟶ b.left) (hα : q.IsHomLift u α) (w : α ≫ b.hom = a.hom) :
    (Quotient.mk'' (ObjectLift.pushforwardAlong cleavage u f a) : lifts q f x) =
      Quotient.mk'' b := by
  obtain ⟨ι, hι, wι⟩ := ObjectLift.pushforwardAlong_exists_hom cleavage u f a
  obtain ⟨χ, hχ, wχ⟩ := transport_factor u (𝟙 S) ι α hι (by simpa using hα)
  letI : q.IsHomLift (𝟙 S) χ := hχ
  letI : q.IsHomLift f b.hom := b.property
  have w' : χ ≫ b.hom = (ObjectLift.pushforwardAlong cleavage u f a).hom :=
    transport_ext u f ι (χ ≫ b.hom) (ObjectLift.pushforwardAlong cleavage u f a).hom hι
      (IsHomLift.comp_lift_id_left q f b.hom χ)
      (ObjectLift.pushforwardAlong cleavage u f a).property (by
        rw [← Category.assoc, wχ, w, wι])
  let η : ObjectLift.pushforwardAlong cleavage u f a ⟶ b := ObjectLift.homMk ⟨χ, hχ⟩ w'
  letI : IsIso η := transport_lift_isIso η
  apply Quotient.sound
  exact (show Nonempty (ObjectLift.pushforwardAlong cleavage u f a ≅ b) from ⟨asIso η⟩)

set_option backward.isDefEq.respectTransparency false in
/-- A projection of a pushforward recovers any lift admitting the expected
commuting arrow from the original source. -/
theorem ObjectLift.pushforwardAlong_projection_class_eq (χ ψ : q.op.Cleavage) {R S T U : C}
    (u : R ⟶ S) (v : S ⟶ T) (f : T ⟶ U) (g : S ⟶ U) (e : g = v ≫ f)
    {x : q.Fiber U} (a : ObjectLift q (u ≫ g) x) (b : ObjectLift q f x)
    (α : a.left ⟶ b.left) (hα : q.IsHomLift (u ≫ v) α)
    (w : α ≫ b.hom = a.hom) :
    (Quotient.mk'' (ObjectLift.pushforwardAlong ψ v f
      (ObjectLift.congr e (ObjectLift.pushforwardAlong χ u g a))) : lifts q f x) =
        Quotient.mk'' b := by
  obtain ⟨ι, hι, wι⟩ := ObjectLift.pushforwardAlong_exists_hom χ u g a
  obtain ⟨β, hβ, wβ⟩ := transport_factor u v ι α hι hα
  apply ObjectLift.pushforwardAlong_class_eq_of_hom ψ v f _ b β hβ
  change β ≫ b.hom = (ObjectLift.pushforwardAlong χ u g a).hom
  exact transport_ext u g ι (β ≫ b.hom) _ hι (by
    letI : q.IsHomLift v β := hβ
    letI : q.IsHomLift f b.hom := b.property
    exact e.symm ▸ IsHomLift.comp q v f β b.hom)
    (ObjectLift.pushforwardAlong χ u g a).property (by
      rw [← Category.assoc, wβ, w, wι])

set_option backward.isDefEq.respectTransparency false in
/-- Pushforward is well defined on isomorphism classes of lifts. -/
theorem ObjectLift.pushforwardAlong_class_eq (χ : q.op.Cleavage) {R S T : C}
    (u : R ⟶ S) (f : S ⟶ T) {x : q.Fiber T}
    {a b : ObjectLift q (u ≫ f) x} (h : IsIsomorphic a b) :
    (Quotient.mk'' (ObjectLift.pushforwardAlong χ u f a) : lifts q f x) =
      Quotient.mk'' (ObjectLift.pushforwardAlong χ u f b) := by
  obtain ⟨e⟩ := h
  obtain ⟨ι, hι, wι⟩ := ObjectLift.pushforwardAlong_exists_hom χ u f b
  let γ : a.left ⟶ b.left := e.hom.val.val
  letI hγ : q.IsHomLift (𝟙 R) γ := e.hom.val.property
  letI hi : q.IsHomLift u ι := hι
  apply ObjectLift.pushforwardAlong_class_eq_of_hom χ u f a
    (ObjectLift.pushforwardAlong χ u f b) (γ ≫ ι)
    (IsHomLift.comp_lift_id_left q u ι γ)
  rw [Category.assoc, wι]
  exact e.hom.property

omit [IsFibered.InGroupoids q.op] in
/-- Reindexing preserves isomorphisms of lifts. -/
theorem ObjectLift.congr_isIsomorphic {R S : C} {f g : R ⟶ S} (h : f = g)
    {x : q.Fiber S} {a b : ObjectLift q f x} (hab : IsIsomorphic a b) :
    IsIsomorphic (ObjectLift.congr h a) (ObjectLift.congr h b) := by
  subst g
  exact hab

end LiftTransport

variable {A A' : ArtinianLocalAlgCat Λ k}

/-- Under (RS), a square above a pullback square with a surjective second leg
is itself a pullback square. -/
theorem selfPullback_isPullback_of_map [HasRimSchlessinger p]
    {y x1 x2 x : F} (α : y ⟶ x1) (β : y ⟶ x2) (f1 : x1 ⟶ x) (f2 : x2 ⟶ x)
    (w : α ≫ f1 = β ≫ f2)
    (hmap : IsPullback (p.map α) (p.map β) (p.map f1) (p.map f2))
    (hf2 : Function.Surjective (p.map f2).hom) : IsPullback α β f1 f2 := by
  obtain ⟨z, ρ1, ρ2, hz, hpz⟩ := HasRimSchlessinger.exists_pullback f1 f2 hf2
  let t := hz.lift α β w
  have ht : p.map t = (hmap.isoIsPullback _ _ hpz).hom := by
    apply hpz.hom_ext
    · simp only [← p.map_comp, t, IsPullback.lift_fst,
        IsPullback.isoIsPullback_hom_fst]
    · simp only [← p.map_comp, t, IsPullback.lift_snd,
        IsPullback.isoIsPullback_hom_snd]
  letI : IsIso (p.map t) := ht ▸ inferInstance
  letI : IsIso t := transport_isIso (q := p) t
  exact hz.of_iso' (asIso t) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [t]) (by simp [t]) (by simp) (by simp)

private theorem selfPullback_lift_square [HasRimSchlessinger p]
    {f : A' ⟶ A} (hf : Function.Surjective f.hom) {x : p.Fiber A}
    (c : ObjectLift p (selfPullbackToBase f) x) (a b : ObjectLift p f x)
    (α : c.left ⟶ a.left) (β : c.left ⟶ b.left)
    (hα : p.IsHomLift (selfPullbackFst f) α)
    (hβ : p.IsHomLift (selfPullbackSnd f) β)
    (wα : α ≫ a.hom = c.hom) (wβ : β ≫ b.hom = c.hom) :
    IsPullback α β a.hom b.hom := by
  letI := hα
  letI := hβ
  have hmap : IsPullback (p.map α) (p.map β) (p.map a.hom) (p.map b.hom) := by
    apply (isPullback_selfPullback f).of_iso'
      (eqToIso (IsHomLift.domain_eq p (selfPullbackToBase f) c.hom))
      (eqToIso (IsHomLift.domain_eq p f a.hom))
      (eqToIso (IsHomLift.domain_eq p f b.hom)) (eqToIso x.property)
    · exact (IsHomLift.commSq p (selfPullbackFst f) α).w.symm
    · exact (IsHomLift.commSq p (selfPullbackSnd f) β).w.symm
    · exact (IsHomLift.commSq p f a.hom).w.symm
    · exact (IsHomLift.commSq p f b.hom).w.symm
  exact selfPullback_isPullback_of_map α β a.hom b.hom
    (wα.trans wβ.symm) hmap (objectLift_image_surjective hf b)

/-- The inverse comparison sending a lift to `A' ×_A A'` to the pair of its
pushforwards along the two projections. -/
noncomputable def liftsSelfPullbackToProd [IsFibered.InGroupoids p.op]
    (f : A' ⟶ A) (x : p.Fiber A) :
    lifts p (selfPullbackToBase f) x → lifts p f x × lifts p f x :=
  Quotient.lift
    (fun a ↦
      (Quotient.mk'' (ObjectLift.pushforwardAlong (Cleavage.ofIsFibered p.op) (selfPullbackFst f) f a),
        Quotient.mk''
          (ObjectLift.pushforwardAlong (Cleavage.ofIsFibered p.op) (selfPullbackSnd f) f
            (ObjectLift.congr (selfPullbackSnd_comp_eq_toBase f).symm a))))
    (by
      intro a b h
      apply Prod.ext
      · exact ObjectLift.pushforwardAlong_class_eq (Cleavage.ofIsFibered p.op) (selfPullbackFst f) f h
      · apply ObjectLift.pushforwardAlong_class_eq (Cleavage.ofIsFibered p.op) (selfPullbackSnd f) f
        exact ObjectLift.congr_isIsomorphic _ h)

/-- On a represented class, `liftsSelfPullbackToProd` is the pair of projection
pushforwards. -/
theorem liftsSelfPullbackToProd_mk [IsFibered.InGroupoids p.op]
    (f : A' ⟶ A) (x : p.Fiber A) (a : ObjectLift p (selfPullbackToBase f) x) :
    liftsSelfPullbackToProd f x (Quotient.mk'' a) =
      (Quotient.mk'' (ObjectLift.pushforwardAlong (Cleavage.ofIsFibered p.op) (selfPullbackFst f) f a),
        Quotient.mk''
          (ObjectLift.pushforwardAlong (Cleavage.ofIsFibered p.op) (selfPullbackSnd f) f
            (ObjectLift.congr (selfPullbackSnd_comp_eq_toBase f).symm a))) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Under (RS), a lift class is determined by its two projection classes. -/
theorem liftsSelfPullbackToProd_injective [HasRimSchlessinger p]
    (f : A' ⟶ A) (hf : Function.Surjective f.hom) (x : p.Fiber A) :
    Function.Injective (liftsSelfPullbackToProd f x) := by
  intro c d
  change Quotient (isIsomorphicSetoid (ObjectLift p (selfPullbackToBase f) x)) at c d
  refine Quotient.inductionOn₂ c d ?_
  intro c d h
  let c1 := ObjectLift.pushforwardAlong (Cleavage.ofIsFibered p.op) (selfPullbackFst f) f c
  let c2 := ObjectLift.pushforwardAlong (Cleavage.ofIsFibered p.op) (selfPullbackSnd f) f
    (ObjectLift.congr (selfPullbackSnd_comp_eq_toBase f).symm c)
  let d1 := ObjectLift.pushforwardAlong (Cleavage.ofIsFibered p.op) (selfPullbackFst f) f d
  let d2 := ObjectLift.pushforwardAlong (Cleavage.ofIsFibered p.op) (selfPullbackSnd f) f
    (ObjectLift.congr (selfPullbackSnd_comp_eq_toBase f).symm d)
  change
    ((Quotient.mk'' c1 : lifts p f x), (Quotient.mk'' c2 : lifts p f x)) =
      ((Quotient.mk'' d1 : lifts p f x), (Quotient.mk'' d2 : lifts p f x)) at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨e1⟩ := @Quotient.exact (ObjectLift p f x) (isIsomorphicSetoid _) c1 d1 h1
  obtain ⟨e2⟩ := @Quotient.exact (ObjectLift p f x) (isIsomorphicSetoid _) c2 d2 h2
  obtain ⟨ι1, hι1, wι1⟩ := ObjectLift.pushforwardAlong_exists_hom (Cleavage.ofIsFibered p.op)
    (selfPullbackFst f) f c
  obtain ⟨ι2, hι2, wι2⟩ := ObjectLift.pushforwardAlong_exists_hom (Cleavage.ofIsFibered p.op)
    (selfPullbackSnd f) f (ObjectLift.congr (selfPullbackSnd_comp_eq_toBase f).symm c)
  obtain ⟨κ1, hκ1, wκ1⟩ := ObjectLift.pushforwardAlong_exists_hom (Cleavage.ofIsFibered p.op)
    (selfPullbackFst f) f d
  obtain ⟨κ2, hκ2, wκ2⟩ := ObjectLift.pushforwardAlong_exists_hom (Cleavage.ofIsFibered p.op)
    (selfPullbackSnd f) f (ObjectLift.congr (selfPullbackSnd_comp_eq_toBase f).symm d)
  let γ1 : c1.left ⟶ d1.left := e1.hom.val.val
  let γ2 : c2.left ⟶ d2.left := e2.hom.val.val
  letI hg1 : p.IsHomLift (𝟙 A') γ1 := e1.hom.val.property
  letI hg2 : p.IsHomLift (𝟙 A') γ2 := e2.hom.val.property
  letI hi1 := hι1
  letI hi2 := hι2
  letI hk1 := hκ1
  letI hk2 := hκ2
  let α : c.left ⟶ d1.left := ι1 ≫ γ1
  let β : c.left ⟶ d2.left := ι2 ≫ γ2
  have hα : p.IsHomLift (selfPullbackFst f) α :=
    IsHomLift.comp_lift_id_right p _ ι1 γ1
  have hβ : p.IsHomLift (selfPullbackSnd f) β :=
    IsHomLift.comp_lift_id_right p _ ι2 γ2
  have wγ1 : γ1 ≫ d1.hom = c1.hom := e1.hom.property
  have wγ2 : γ2 ≫ d2.hom = c2.hom := e2.hom.property
  have wα : α ≫ d1.hom = c.hom := by
    calc
      _ = ι1 ≫ (γ1 ≫ d1.hom) := Category.assoc ι1 γ1 d1.hom
      _ = ι1 ≫ c1.hom := congrArg (fun z ↦ ι1 ≫ z) wγ1
      _ = _ := wι1
  have wβ : β ≫ d2.hom = c.hom := by
    calc
      _ = ι2 ≫ (γ2 ≫ d2.hom) := Category.assoc ι2 γ2 d2.hom
      _ = ι2 ≫ c2.hom := congrArg (fun z ↦ ι2 ≫ z) wγ2
      _ = _ := wι2
  have hd := selfPullback_lift_square hf d d1 d2 κ1 κ2 hκ1 hκ2 wκ1 wκ2
  let t := hd.lift α β (wα.trans wβ.symm)
  letI ha : p.IsHomLift (selfPullbackFst f) α := hα
  letI hb : p.IsHomLift (selfPullbackSnd f) β := hβ
  have ht : p.IsHomLift (𝟙 (selfPullback f)) t := by
    apply IsHomLift.of_commsq p _ t
      (IsHomLift.domain_eq p (selfPullbackToBase f) c.hom)
      (IsHomLift.domain_eq p (selfPullbackToBase f) d.hom)
    simp only [Category.comp_id]
    apply (isPullback_selfPullback f).hom_ext
    · calc
        _ = p.map (t ≫ κ1) ≫ eqToHom (IsHomLift.domain_eq p f d1.hom) := by
          rw [Category.assoc, ← (IsHomLift.commSq p (selfPullbackFst f) κ1).w,
            ← Category.assoc, ← p.map_comp]
        _ = p.map α ≫ eqToHom (IsHomLift.domain_eq p f d1.hom) := by
          rw [hd.lift_fst]
        _ = _ := (IsHomLift.commSq p (selfPullbackFst f) α).w
    · calc
        _ = p.map (t ≫ κ2) ≫ eqToHom (IsHomLift.domain_eq p f d2.hom) := by
          rw [Category.assoc, ← (IsHomLift.commSq p (selfPullbackSnd f) κ2).w,
            ← Category.assoc, ← p.map_comp]
        _ = p.map β ≫ eqToHom (IsHomLift.domain_eq p f d2.hom) := by
          rw [hd.lift_snd]
        _ = _ := (IsHomLift.commSq p (selfPullbackSnd f) β).w
  have wt : t ≫ d.hom = c.hom := by
    calc
      _ = t ≫ κ1 ≫ d1.hom := by rw [wκ1]
      _ = α ≫ d1.hom := by rw [← Category.assoc, hd.lift_fst]
      _ = _ := wα
  let η : c ⟶ d := ObjectLift.homMk ⟨t, ht⟩ wt
  letI : IsIso η := transport_lift_isIso η
  apply Quotient.sound
  exact (show Nonempty (c ≅ d) from ⟨asIso η⟩)

/-- A lift along a surjection in `ArtinianLocalAlgCat` has surjective image under `p`. -/
theorem ObjectLift.map_hom_surjective {f : A' ⟶ A} (hf : Function.Surjective f.hom)
    {x : p.Fiber A} (a : ObjectLift p f x) :
    Function.Surjective (p.map a.hom).hom := by
  have aux {A B : ArtinianLocalAlgCat Λ k} {a b : F}
      (f : A ⟶ B) (φ : a ⟶ b) (hφ : p.IsHomLift f φ)
      (hf : Function.Surjective f.hom) : Function.Surjective (p.map φ).hom := by
    cases hφ
    exact hf
  exact aux f a.hom a.property hf

/-- The Rim-Schlessinger pairing of two lifts of `x` along `f` to a lift along
`A' ×_A A' ⟶ A`. -/
noncomputable def liftsSelfPullbackPair [HasRimSchlessinger p] (χ : p.op.Cleavage)
    {f : A' ⟶ A} (hf : Function.Surjective f.hom) {x : p.Fiber A}
    (a b : ObjectLift p f x) : ObjectLift p (selfPullbackToBase f) x :=
  let h := (inferInstance : HasRimSchlessinger p).exists_pullback a.hom b.hom
    (ObjectLift.map_hom_surjective hf b)
  let w := Classical.choose h
  let π1 := Classical.choose (Classical.choose_spec h)
  let π2 := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let hPB := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).1
  let g1 : p.obj w ⟶ A' := p.map π1 ≫ eqToHom (IsHomLift.domain_eq p f a.hom)
  let g2 : p.obj w ⟶ A' := p.map π2 ≫ eqToHom (IsHomLift.domain_eq p f b.hom)
  ObjectLift.pushforwardAlong χ
    (selfPullbackLift f g1 g2 (liftsPullback_lift_comp_eq a b π1 π2 hPB.w))
    (selfPullbackToBase f) ⟨Over.mk (π1 ≫ a.hom), by
      let s := selfPullbackLift f g1 g2 (liftsPullback_lift_comp_eq a b π1 π2 hPB.w)
      letI : p.IsHomLift (s ≫ selfPullbackFst f) π1 := by
        apply IsHomLift.of_fac' p _ π1 rfl (IsHomLift.domain_eq p f a.hom)
        simp only [eqToHom_refl, Category.id_comp, s, selfPullbackLift_comp_fst,
          g1, Category.assoc, eqToHom_trans, Category.comp_id]
      exact (Category.assoc s (selfPullbackFst f) f) ▸
        (inferInstance : p.IsHomLift ((s ≫ selfPullbackFst f) ≫ f) (π1 ≫ a.hom))⟩

/-- The two projection classes of the Rim-Schlessinger pairing are the original
classes of the paired lifts. -/
theorem liftsSelfPullbackPair_spec [HasRimSchlessinger p] (χ : p.op.Cleavage)
    {f : A' ⟶ A} (hf : Function.Surjective f.hom) {x : p.Fiber A}
    (a b : ObjectLift p f x) :
    (liftsSelfPullbackToProd f x (Quotient.mk'' (liftsSelfPullbackPair χ hf a b))).1 =
        Quotient.mk'' a ∧
      (liftsSelfPullbackToProd f x (Quotient.mk'' (liftsSelfPullbackPair χ hf a b))).2 =
        Quotient.mk'' b := by
  let h := (inferInstance : HasRimSchlessinger p).exists_pullback a.hom b.hom
    (ObjectLift.map_hom_surjective hf b)
  let w := Classical.choose h
  let π1 := Classical.choose (Classical.choose_spec h)
  let π2 := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let hPB := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).1
  let g1 : p.obj w ⟶ A' := p.map π1 ≫ eqToHom (IsHomLift.domain_eq p f a.hom)
  let g2 : p.obj w ⟶ A' := p.map π2 ≫ eqToHom (IsHomLift.domain_eq p f b.hom)
  let s := selfPullbackLift f g1 g2 (liftsPullback_lift_comp_eq a b π1 π2 hPB.w)
  have hπ1 : p.IsHomLift (s ≫ selfPullbackFst f) π1 := by
    apply IsHomLift.of_fac' p _ π1 rfl (IsHomLift.domain_eq p f a.hom)
    simp only [eqToHom_refl, Category.id_comp, s, selfPullbackLift_comp_fst,
      g1, Category.assoc, eqToHom_trans, Category.comp_id]
  have hπ2 : p.IsHomLift (s ≫ selfPullbackSnd f) π2 := by
    apply IsHomLift.of_fac' p _ π2 rfl (IsHomLift.domain_eq p f b.hom)
    simp only [eqToHom_refl, Category.id_comp, s, selfPullbackLift_comp_snd,
      g2, Category.assoc, eqToHom_trans, Category.comp_id]
  let raw : ObjectLift p (s ≫ selfPullbackToBase f) x :=
    ⟨Over.mk (π1 ≫ a.hom), by
      letI := hπ1
      exact (Category.assoc s (selfPullbackFst f) f) ▸
        (inferInstance : p.IsHomLift ((s ≫ selfPullbackFst f) ≫ f) (π1 ≫ a.hom))⟩
  change
    (Quotient.mk'' (ObjectLift.pushforwardAlong (Cleavage.ofIsFibered p.op) (selfPullbackFst f) f
      (ObjectLift.pushforwardAlong χ s (selfPullbackToBase f) raw)) : lifts p f x) =
        Quotient.mk'' a ∧
    (Quotient.mk'' (ObjectLift.pushforwardAlong (Cleavage.ofIsFibered p.op) (selfPullbackSnd f) f
      (ObjectLift.congr (selfPullbackSnd_comp_eq_toBase f).symm
        (ObjectLift.pushforwardAlong χ s (selfPullbackToBase f) raw))) : lifts p f x) =
        Quotient.mk'' b
  constructor
  · exact ObjectLift.pushforwardAlong_projection_class_eq χ (Cleavage.ofIsFibered p.op) s (selfPullbackFst f) f
      (selfPullbackToBase f) rfl raw a π1 hπ1 rfl
  · exact ObjectLift.pushforwardAlong_projection_class_eq χ (Cleavage.ofIsFibered p.op) s (selfPullbackSnd f) f
      (selfPullbackToBase f) (selfPullbackSnd_comp_eq_toBase f).symm raw b π2 hπ2
      hPB.w.symm

/-- The forward comparison sending a pair of lifts of `x` along `f` to a lift along
`A' ×_A A' ⟶ A`. -/
noncomputable def liftsSelfPullbackFromProd [HasRimSchlessinger p]
    (f : A' ⟶ A) (hf : Function.Surjective f.hom) (x : p.Fiber A) :
    lifts p f x × lifts p f x → lifts p (selfPullbackToBase f) x :=
  fun ab ↦
    Quotient.liftOn₂ ab.1 ab.2
      (fun a b ↦ Quotient.mk'' (liftsSelfPullbackPair (Cleavage.ofIsFibered p.op) hf a b)) (by
        intro a b a' b' ha hb
        apply liftsSelfPullbackToProd_injective f hf x
        apply Prod.ext
        · exact (liftsSelfPullbackPair_spec (Cleavage.ofIsFibered p.op) hf a b).1.trans
            ((Quotient.sound ha).trans (liftsSelfPullbackPair_spec (Cleavage.ofIsFibered p.op) hf a' b').1.symm)
        · exact (liftsSelfPullbackPair_spec (Cleavage.ofIsFibered p.op) hf a b).2.trans
            ((Quotient.sound hb).trans (liftsSelfPullbackPair_spec (Cleavage.ofIsFibered p.op) hf a' b').2.symm))

/-- On represented classes, the forward comparison is the Rim-Schlessinger pairing. -/
theorem liftsSelfPullbackFromProd_mk [HasRimSchlessinger p]
    (f : A' ⟶ A) (hf : Function.Surjective f.hom) (x : p.Fiber A)
    (a b : ObjectLift p f x) :
    liftsSelfPullbackFromProd f hf x (Quotient.mk'' a, Quotient.mk'' b) =
      Quotient.mk'' (liftsSelfPullbackPair (Cleavage.ofIsFibered p.op) hf a b) := rfl

/-- The bijection `Lift(x, A') × Lift(x, A') ≃ Lift(x, A' ×_A A')` on isomorphism
classes of lifts, for a surjection `f : A' ⟶ A` in a category cofibered in groupoids
satisfying (RS). -/
noncomputable def liftsSelfPullbackEquiv [HasRimSchlessinger p]
    (f : A' ⟶ A) (hf : Function.Surjective f.hom) (x : p.Fiber A) :
    lifts p f x × lifts p f x ≃ lifts p (selfPullbackToBase f) x where
  toFun := liftsSelfPullbackFromProd f hf x
  invFun := liftsSelfPullbackToProd f x
  left_inv := by
    rintro ⟨a, b⟩
    refine Quotient.inductionOn₂ a b ?_
    intro a b
    exact Prod.ext (liftsSelfPullbackPair_spec (Cleavage.ofIsFibered p.op) hf a b).1
      (liftsSelfPullbackPair_spec (Cleavage.ofIsFibered p.op) hf a b).2
  right_inv := by
    intro c
    apply liftsSelfPullbackToProd_injective f hf x
    generalize hab : liftsSelfPullbackToProd f x c = ab
    rcases ab with ⟨a, b⟩
    refine Quotient.inductionOn₂ a b ?_
    intro a b
    exact Prod.ext (liftsSelfPullbackPair_spec (Cleavage.ofIsFibered p.op) hf a b).1
      (liftsSelfPullbackPair_spec (Cleavage.ofIsFibered p.op) hf a b).2

/-- The inverse of `liftsSelfPullbackEquiv` is the pair of projection pushforwards. -/
theorem liftsSelfPullbackEquiv_symm_apply [HasRimSchlessinger p]
    (f : A' ⟶ A) (hf : Function.Surjective f.hom) (x : p.Fiber A)
    (c : lifts p (selfPullbackToBase f) x) :
    (liftsSelfPullbackEquiv f hf x).symm c = liftsSelfPullbackToProd f x c := rfl

/-- Applying `liftsSelfPullbackEquiv` and then the projection pairing recovers the
original pair of lift classes. -/
theorem liftsSelfPullbackEquiv_apply_spec [HasRimSchlessinger p]
    (f : A' ⟶ A) (hf : Function.Surjective f.hom) (x : p.Fiber A)
    (ab : lifts p f x × lifts p f x) :
    liftsSelfPullbackToProd f x (liftsSelfPullbackEquiv f hf x ab) = ab :=
  (liftsSelfPullbackEquiv f hf x).left_inv ab

end CategoryTheory.Functor
