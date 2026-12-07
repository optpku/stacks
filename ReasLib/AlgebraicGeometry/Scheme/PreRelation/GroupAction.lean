module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Limits.Over
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation
public import ReasLib.AlgebraicGeometry.Scheme.EtaleEquivalenceRelation

/-!
# Coproduct relations from abstract group automorphisms

This module records the pre-relation `R = ∐_G U` associated to a homomorphism
`G →* Aut U` of an abstract group into automorphisms of a scheme `U` over `S`,
together with the residue-field freeness hypothesis used to obtain an étale
equivalence relation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PreRelation

/-- The coproduct `R = ∐_{g : G} U` of copies of `U` indexed by `G`, taken in `Over S`. -/
def relationOver {S : Scheme.{u}} (U : Over S) (G : Type u) : Over S :=
  ∐ fun _ : G ↦ U

/-- The relation object is the coproduct of copies of `U` indexed by `G`. -/
theorem relationOver_eq {S : Scheme.{u}} (U : Over S) (G : Type u) :
    relationOver U G = ∐ fun _ : G ↦ U := rfl

/-- The morphism `j : R ⟶ U ⨯ U` sending the `g`-summand by `(g(x), x)`, i.e. the
product lift of `(ρ g).hom` and `𝟙 U`. -/
def relationHom {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) : relationOver U G ⟶ U ⨯ U :=
  Sigma.desc fun g ↦ prod.lift (ρ g).hom (𝟙 U)

/-- The defining map of the relation is the coproduct fold of the graphs
`(ρ g).hom, 𝟙 U`. -/
theorem relationHom_eq {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) :
    relationHom ρ = Sigma.desc fun g ↦ prod.lift (ρ g).hom (𝟙 U) := rfl

/-- On the `g`-summand, `j` is the pair `((ρ g).hom, 𝟙 U)`. -/
theorem relationHom_ι {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) (g : G) :
    Sigma.ι (fun _ : G ↦ U) g ≫ relationHom ρ = prod.lift (ρ g).hom (𝟙 U) := by
  exact Sigma.ι_desc _ _

/-- The pre-relation on `U` over `S` with source `R = ∐_G U` and defining map
`j : R ⟶ U ⨯ U`, `(g, x) ↦ (g(x), x)`. -/
def ofAut {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) : PreRelation U :=
  ofHom (relationHom ρ)

/-- The defining arrow of `ofAut ρ` is `relationHom ρ`. -/
theorem ofAut_hom {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) : (ofAut ρ).hom = relationHom ρ := rfl

/-- The first projection of `ofAut ρ`, restricted to the `g`-summand, is the
automorphism `(ρ g).hom`. -/
theorem ofAut_t_ι {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) (g : G) :
    Sigma.ι (fun _ : G ↦ U) g ≫ (ofAut ρ).t = (ρ g).hom := by
  change Sigma.ι (fun _ : G ↦ U) g ≫ relationHom ρ ≫ prod.fst = _
  rw [← Category.assoc, relationHom_ι, prod.lift_fst]

/-- The second projection of `ofAut ρ`, restricted to the `g`-summand, is the
identity on `U`. -/
theorem ofAut_s_ι {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) (g : G) :
    Sigma.ι (fun _ : G ↦ U) g ≫ (ofAut ρ).s = 𝟙 U := by
  change Sigma.ι (fun _ : G ↦ U) g ≫ relationHom ρ ≫ prod.snd = _
  rw [← Category.assoc, relationHom_ι, prod.lift_snd]

/-- The endomorphism of `κ(u)` induced by an automorphism that fixes the point `u`. -/
def residueFieldAut {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) (g : G) {u : U.left} (hu : (ρ g).hom.left u = u) :
    U.left.residueField u ⟶ U.left.residueField u :=
  (U.left.residueFieldCongr hu.symm).hom ≫ (ρ g).hom.left.residueFieldMap u

/-- The induced residue-field map is the composite of `residueFieldCongr` along the
fixed-point identification with `residueFieldMap`. -/
theorem residueFieldAut_eq {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) (g : G) {u : U.left} (hu : (ρ g).hom.left u = u) :
    residueFieldAut ρ g hu =
      (U.left.residueFieldCongr hu.symm).hom ≫
        (ρ g).hom.left.residueFieldMap u := rfl

/-- The identity element of `G` acts by the identity automorphism of `U` over `S`. -/
theorem ofAut_one_hom {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) : (ρ 1).hom = 𝟙 U := by
  rw [map_one]
  rfl

/-- The identity automorphism of `U` over `S` fixes every point of `U`. -/
theorem ofAut_one_left_apply {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) (u : U.left) : (ρ 1).hom.left u = u := by
  rw [ofAut_one_hom]
  rfl

/-- The identity element induces the identity on every residue field. -/
theorem residueFieldAut_one {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) (u : U.left) :
    residueFieldAut ρ 1 (ofAut_one_left_apply ρ u) = 𝟙 (U.left.residueField u) := by
  have h : (ρ 1).hom.left = 𝟙 U.left :=
    congrArg (fun f : U ⟶ U ↦ f.left) (ofAut_one_hom ρ)
  unfold residueFieldAut
  rw [Scheme.Hom.residueFieldMap_congr h]
  simp

/-- An action is residue-field free if every non-identity element fixing a point of `U`
induces a nontrivial automorphism of its residue field. -/
@[mk_iff]
class IsResidueFieldFree {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) : Prop where
  /-- A non-identity group element fixing `u` acts nontrivially on `κ(u)`. -/
  residueFieldAut_ne_id :
    ∀ (u : U.left) (g : G), g ≠ 1 → ∀ (hu : (ρ g).hom.left u = u),
      residueFieldAut ρ g hu ≠ 𝟙 (U.left.residueField u)

/-- A homomorphism from a subsingleton group is residue-field free, since no
non-identity element exists. -/
instance instIsResidueFieldFree_subsingleton {S : Scheme.{u}} {U : Over S}
    {G : Type u} [Group G] [Subsingleton G] (ρ : G →* Aut U) :
    IsResidueFieldFree ρ where
  residueFieldAut_ne_id _ g hg _ := (hg (Subsingleton.elim g 1)).elim

/-- The first projection of `ofAut ρ` is étale, as a coproduct of isomorphisms. -/
instance instEtale_t_ofAut {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) : Etale (ofAut ρ).t.left := by
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @Etale)
    (sigmaComparison (Over.forget S) (fun _ : G ↦ U)) (ofAut ρ).t.left).mp
  have h : sigmaComparison (Over.forget S) (fun _ : G ↦ U) ≫ (ofAut ρ).t.left =
      Sigma.desc (fun g : G ↦ (Sigma.ι (fun _ : G ↦ U) g ≫ (ofAut ρ).t).left) := by
    apply Sigma.hom_ext
    intro g
    rw [ι_comp_sigmaComparison_assoc]
    exact (Sigma.ι_desc
      (fun g : G ↦ (Sigma.ι (fun _ : G ↦ U) g ≫ (ofAut ρ).t).left) g).symm
  rw [h]
  apply IsZariskiLocalAtSource.sigmaDesc
  intro g
  rw [ofAut_t_ι]
  infer_instance

/-- The second projection of `ofAut ρ` is étale, as a coproduct of identities. -/
instance instEtale_s_ofAut {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) : Etale (ofAut ρ).s.left := by
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @Etale)
    (sigmaComparison (Over.forget S) (fun _ : G ↦ U)) (ofAut ρ).s.left).mp
  have h : sigmaComparison (Over.forget S) (fun _ : G ↦ U) ≫ (ofAut ρ).s.left =
      Sigma.desc (fun g : G ↦ (Sigma.ι (fun _ : G ↦ U) g ≫ (ofAut ρ).s).left) := by
    apply Sigma.hom_ext
    intro g
    rw [ι_comp_sigmaComparison_assoc]
    exact (Sigma.ι_desc
      (fun g : G ↦ (Sigma.ι (fun _ : G ↦ U) g ≫ (ofAut ρ).s).left) g).symm
  rw [h]
  apply IsZariskiLocalAtSource.sigmaDesc
  intro g
  rw [ofAut_s_ι]
  infer_instance

/-- The summands of the action relation form an open cover, also after forgetting the base. -/
def relationOverOpenCover {S : Scheme.{u}} (U : Over S) (G : Type u) :
    Scheme.OpenCover.{u} (relationOver U G).left := by
  let e : (∐ fun _ : G ↦ U.left) ≅ (relationOver U G).left :=
    (PreservesCoproduct.iso (Over.forget S) (fun _ : G ↦ U)).symm
  have hi (g : G) : Sigma.ι (fun _ : G ↦ U.left) g ≫ e.hom =
      (Sigma.ι (fun _ : G ↦ U) g).left :=
    ι_comp_sigmaComparison (Over.forget S) (fun _ : G ↦ U) g
  refine Cover.mkOfCovers G (fun _ ↦ U.left)
    (fun g ↦ (Sigma.ι (fun _ : G ↦ U) g).left) ?_ ?_
  · intro x
    obtain ⟨g, y, hy⟩ := (sigmaOpenCover (fun _ : G ↦ U.left)).exists_eq (e.inv x)
    refine ⟨g, y, ?_⟩
    change Sigma.ι (fun _ : G ↦ U.left) g y = e.inv x at hy
    calc
      (Sigma.ι (fun _ : G ↦ U) g).left y =
          e.hom (Sigma.ι (fun _ : G ↦ U.left) g y) := by
        rw [← Scheme.Hom.comp_apply, hi]; rfl
      _ = e.hom (e.inv x) := congrArg (fun z ↦ e.hom z) hy
      _ = x := (Scheme.homeoOfIso e).apply_symm_apply x
  · intro g
    letI : IsOpenImmersion (Sigma.ι (fun _ : G ↦ U.left) g) :=
      (sigmaOpenCover (fun _ : G ↦ U.left)).map_prop g
    rw [← hi]
    infer_instance

/-- Residue-field freeness detects an element fixing a nonempty scheme-valued point. -/
theorem ofAut_eq_one_of_comp_eq {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) [IsResidueFieldFree ρ] {T : Scheme.{u}}
    (f : T ⟶ U.left) (g : G) (h : f ≫ (ρ g).hom.left = f) (x : T) : g = 1 := by
  by_contra hg
  have hu : (ρ g).hom.left (f x) = f x := by
    simpa only [Scheme.Hom.comp_apply] using congrArg (fun k : T ⟶ U.left ↦ k x) h
  apply IsResidueFieldFree.residueFieldAut_ne_id (ρ := ρ) (f x) g hg hu
  letI : Mono (f.residueFieldMap x) :=
    ConcreteCategory.mono_of_injective _ (RingHom.injective _)
  apply (cancel_mono (f.residueFieldMap x)).mp
  dsimp only [residueFieldAut]
  rw [Category.assoc, ← Scheme.residueFieldMap_comp,
    Scheme.Hom.residueFieldMap_congr h]
  simp

/-- Two group elements agreeing on a nonempty scheme-valued point are equal. -/
theorem ofAut_eq_of_comp_eq {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) [IsResidueFieldFree ρ] {T : Scheme.{u}}
    (f : T ⟶ U.left) (g h : G)
    (e : f ≫ (ρ g).hom.left = f ≫ (ρ h).hom.left) (x : T) : g = h := by
  have he : f ≫ (ρ (h⁻¹ * g)).hom.left = f := by
    rw [map_mul]
    change f ≫ (ρ g).hom.left ≫ (ρ h⁻¹).hom.left = f
    rw [← Category.assoc, e, Category.assoc]
    have hi : (ρ h⁻¹).hom = (ρ h).inv := by rw [map_inv]; rfl
    rw [hi, ← Over.comp_left, Iso.hom_inv_id, Over.id_left, Category.comp_id]
  exact (inv_mul_eq_one.mp (ofAut_eq_one_of_comp_eq ρ f (h⁻¹ * g) he x)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The two projections of the action relation are jointly monic on underlying schemes.
The proof uses pullbacks of the summand open cover, so the test scheme need not be connected. -/
theorem jointlyMono_ofAut_left {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) [IsResidueFieldFree ρ] :
    JointlyMono₂ (ofAut ρ).t.left (ofAut ρ).s.left := by
  have ht (g : G) : (Sigma.ι (fun _ : G ↦ U) g).left ≫ (ofAut ρ).t.left =
      (ρ g).hom.left := congrArg (fun k ↦ k.left) (ofAut_t_ι ρ g)
  have hs (g : G) : (Sigma.ι (fun _ : G ↦ U) g).left ≫ (ofAut ρ).s.left =
      𝟙 U.left := congrArg (fun k ↦ k.left) (ofAut_s_ι ρ g)
  let 𝒞 := relationOverOpenCover U G
  refine ⟨fun {T} f k et es ↦ ?_⟩
  apply Cover.hom_ext (𝒞.pullback₁ f)
  intro g
  apply Cover.hom_ext (𝒞.pullback₁ ((𝒞.pullback₁ f).f g ≫ k))
  intro h
  let V := 𝒞.pullback₁ ((𝒞.pullback₁ f).f g ≫ k)
  let a : V.X h ⟶ U.left := V.f h ≫ 𝒞.pullbackHom f g
  let b : V.X h ⟶ U.left := 𝒞.pullbackHom ((𝒞.pullback₁ f).f g ≫ k) h
  have ha : a ≫ (Sigma.ι (fun _ : G ↦ U) g).left =
      V.f h ≫ (𝒞.pullback₁ f).f g ≫ f := by
    change (V.f h ≫ 𝒞.pullbackHom f g) ≫ 𝒞.f g = _
    simp only [Category.assoc, Cover.pullbackHom_map]
  have hb : b ≫ (Sigma.ι (fun _ : G ↦ U) h).left =
      V.f h ≫ (𝒞.pullback₁ f).f g ≫ k := by
    exact 𝒞.pullbackHom_map _ h
  have hab : a = b := by
    calc
      a = (a ≫ (Sigma.ι (fun _ : G ↦ U) g).left) ≫ (ofAut ρ).s.left := by
        rw [Category.assoc, hs, Category.comp_id]
      _ = (b ≫ (Sigma.ι (fun _ : G ↦ U) h).left) ≫ (ofAut ρ).s.left := by
        rw [ha, hb]; simp only [Category.assoc, es]
      _ = b := by rw [Category.assoc, hs, Category.comp_id]
  cases isEmpty_or_nonempty (V.X h) with
  | inl hV => exact (isInitialOfIsEmpty (X := V.X h)).hom_ext _ _
  | inr hV =>
    obtain ⟨x⟩ := hV
    have egh : a ≫ (ρ g).hom.left = a ≫ (ρ h).hom.left := by
      calc
        _ = (a ≫ (Sigma.ι (fun _ : G ↦ U) g).left) ≫ (ofAut ρ).t.left :=
          ((Category.assoc a (Sigma.ι (fun _ : G ↦ U) g).left (ofAut ρ).t.left).trans
            (congrArg (fun i ↦ a ≫ i) (ht g))).symm
        _ = (b ≫ (Sigma.ι (fun _ : G ↦ U) h).left) ≫ (ofAut ρ).t.left := by
          rw [ha, hb]; simp only [Category.assoc, et]
        _ = _ := by rw [Category.assoc, ht, hab]
    have egh' := ofAut_eq_of_comp_eq ρ a g h egh x
    have hi : (Sigma.ι (fun _ : G ↦ U) g).left =
        (Sigma.ι (fun _ : G ↦ U) h).left :=
      congrArg (fun q : G ↦ (Sigma.ι (fun _ : G ↦ U) q).left) egh'
    have he : a ≫ (Sigma.ι (fun _ : G ↦ U) g).left =
        b ≫ (Sigma.ι (fun _ : G ↦ U) h).left :=
      congrArg₂ (fun (q : V.X h ⟶ U.left)
        (i : U.left ⟶ (relationOver U G).left) ↦ q ≫ i) hab hi
    simpa only [Category.assoc] using ha.symm.trans (he.trans hb)

set_option backward.isDefEq.respectTransparency false in
/-- Composable arrows in the action relation compose, on arbitrary test schemes over the base. -/
theorem ofAut_exists_comp {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) [IsResidueFieldFree ρ] {T : Over S}
    (r₁ r₂ : T ⟶ (ofAut ρ).left) (h : r₁ ≫ (ofAut ρ).s = r₂ ≫ (ofAut ρ).t) :
    ∃ r : T ⟶ (ofAut ρ).left,
      r ≫ (ofAut ρ).t = r₁ ≫ (ofAut ρ).t ∧
      r ≫ (ofAut ρ).s = r₂ ≫ (ofAut ρ).s := by
  have ht (g : G) : (Sigma.ι (fun _ : G ↦ U) g).left ≫ (ofAut ρ).t.left =
      (ρ g).hom.left := congrArg (fun k ↦ k.left) (ofAut_t_ι ρ g)
  have hs (g : G) : (Sigma.ι (fun _ : G ↦ U) g).left ≫ (ofAut ρ).s.left =
      𝟙 U.left := congrArg (fun k ↦ k.left) (ofAut_s_ι ρ g)
  have hc : r₁.left ≫ (ofAut ρ).s.left = r₂.left ≫ (ofAut ρ).t.left :=
    congrArg (fun k ↦ k.left) h
  let 𝒞 := relationOverOpenCover U G
  let 𝒜 := 𝒞.pullback₁ r₁.left
  let ℬ (g : G) := 𝒞.pullback₁ (𝒜.f g ≫ r₂.left)
  let 𝒱 := 𝒜.bind ℬ
  let a (p : 𝒱.I₀) : 𝒱.X p ⟶ U.left :=
    (ℬ p.1).f p.2 ≫ 𝒞.pullbackHom r₁.left p.1
  let b (p : 𝒱.I₀) : 𝒱.X p ⟶ U.left :=
    𝒞.pullbackHom (𝒜.f p.1 ≫ r₂.left) p.2
  have ha (p : 𝒱.I₀) : a p ≫ (Sigma.ι (fun _ : G ↦ U) p.1).left =
      𝒱.f p ≫ r₁.left := by
    change ((ℬ p.1).f p.2 ≫ 𝒞.pullbackHom r₁.left p.1) ≫ 𝒞.f p.1 =
      ((ℬ p.1).f p.2 ≫ 𝒜.f p.1) ≫ r₁.left
    simp only [Category.assoc, Cover.pullbackHom_map] <;> rfl
  have hb (p : 𝒱.I₀) : b p ≫ (Sigma.ι (fun _ : G ↦ U) p.2).left =
      𝒱.f p ≫ r₂.left := by
    change 𝒞.pullbackHom (𝒜.f p.1 ≫ r₂.left) p.2 ≫ 𝒞.f p.2 =
      ((ℬ p.1).f p.2 ≫ 𝒜.f p.1) ≫ r₂.left
    simpa only [Category.assoc] using
      (𝒞.pullbackHom_map (𝒜.f p.1 ≫ r₂.left) p.2)
  have hab (p : 𝒱.I₀) : a p = b p ≫ (ρ p.2).hom.left := by
    calc
      a p = (a p ≫ (Sigma.ι (fun _ : G ↦ U) p.1).left) ≫ (ofAut ρ).s.left := by
        rw [Category.assoc, hs, Category.comp_id]
      _ = (b p ≫ (Sigma.ι (fun _ : G ↦ U) p.2).left) ≫ (ofAut ρ).t.left := by
        rw [ha, hb]; simp only [Category.assoc, hc]
      _ = _ := by rw [Category.assoc, ht]
  let m (p : 𝒱.I₀) : 𝒱.X p ⟶ (relationOver U G).left :=
    b p ≫ (Sigma.ι (fun _ : G ↦ U) (@Mul.mul G inferInstance p.1 p.2)).left
  have hmt (p : 𝒱.I₀) : m p ≫ (ofAut ρ).t.left =
      𝒱.f p ≫ r₁.left ≫ (ofAut ρ).t.left := by
    have hmul : (ρ (@Mul.mul G inferInstance p.1 p.2)).hom.left =
        (ρ p.2).hom.left ≫ (ρ p.1).hom.left :=
      congrArg (fun q : Aut U ↦ q.hom.left) (map_mul (M := G) (N := Aut U) ρ p.1 p.2)
    calc
      m p ≫ (ofAut ρ).t.left = b p ≫ (ρ (@Mul.mul G inferInstance p.1 p.2)).hom.left := by
        dsimp only [m]
        rw [Category.assoc, ht]
      _ = b p ≫ (ρ p.2).hom.left ≫ (ρ p.1).hom.left :=
        congrArg (fun q ↦ b p ≫ q) hmul
      _ = a p ≫ (ρ p.1).hom.left := by rw [← Category.assoc, ← hab]
      _ = (a p ≫ (Sigma.ι (fun _ : G ↦ U) p.1).left) ≫ (ofAut ρ).t.left :=
        ((Category.assoc (a p) (Sigma.ι (fun _ : G ↦ U) p.1).left (ofAut ρ).t.left).trans
          (congrArg (fun q ↦ a p ≫ q) (ht p.1))).symm
      _ = (𝒱.f p ≫ r₁.left) ≫ (ofAut ρ).t.left :=
        congrArg (fun q ↦ q ≫ (ofAut ρ).t.left) (ha p)
      _ = _ := Category.assoc _ _ _
  have hms (p : 𝒱.I₀) : m p ≫ (ofAut ρ).s.left =
      𝒱.f p ≫ r₂.left ≫ (ofAut ρ).s.left := by
    dsimp only [m]
    rw [Category.assoc, hs, Category.comp_id, ← Category.assoc, ← hb,
      Category.assoc, hs, Category.comp_id]
  letI := jointlyMono_ofAut_left ρ
  have hm (p q : 𝒱.I₀) : pullback.fst (𝒱.f p) (𝒱.f q) ≫ m p =
      pullback.snd (𝒱.f p) (𝒱.f q) ≫ m q := by
    apply JointlyMono₂.right_cancellation (p₁ := (ofAut ρ).t.left)
      (p₂ := (ofAut ρ).s.left)
    · simp only [Category.assoc, hmt, ← pullback.condition_assoc]
    · simp only [Category.assoc, hms, ← pullback.condition_assoc]
  let r := Cover.glueMorphisms 𝒱 m hm
  have hrt : r ≫ (ofAut ρ).t.left = r₁.left ≫ (ofAut ρ).t.left := by
    apply Cover.hom_ext 𝒱
    intro p
    rw [← Category.assoc, Cover.ι_glueMorphisms, hmt]
  have hrs : r ≫ (ofAut ρ).s.left = r₂.left ≫ (ofAut ρ).s.left := by
    apply Cover.hom_ext 𝒱
    intro p
    rw [← Category.assoc, Cover.ι_glueMorphisms, hms]
  have hw : r ≫ (ofAut ρ).left.hom = T.hom := by
    rw [← Over.w (ofAut ρ).s, ← Category.assoc, hrs, Category.assoc, Over.w, Over.w]
  refine ⟨Over.homMk r hw, ?_, ?_⟩
  · exact Over.OverMorphism.ext hrt
  · exact Over.OverMorphism.ext hrs

set_option backward.isDefEq.respectTransparency false in
/-- A residue-field free action defines an étale equivalence
relation on `U` over `S`. -/
instance instIsEtaleEquivalenceRelation_ofAut {S : Scheme.{u}} {U : Over S}
    {G : Type u} [Group G] (ρ : G →* Aut U) [IsResidueFieldFree ρ] :
    (ofAut ρ).IsEtaleEquivalenceRelation := by
  obtain ⟨m, hmt, hms⟩ := ofAut_exists_comp ρ
    (pullback.fst (ofAut ρ).s (ofAut ρ).t)
    (pullback.snd (ofAut ρ).s (ofAut ρ).t) pullback.condition
  letI := jointlyMono_ofAut_left ρ
  refine ⟨⟨⟨{
    right_cancellation := ?_
    r := Sigma.ι (fun _ : G ↦ U) 1
    reflexivity₁ := by rw [ofAut_t_ι, ofAut_one_hom]
    reflexivity₂ := ofAut_s_ι ρ 1
    s := Sigma.desc fun g ↦ (ρ g).hom ≫ Sigma.ι (fun _ : G ↦ U) g⁻¹
    symmetry₁ := ?_
    symmetry₂ := ?_
    c := pullback.cone (ofAut ρ).s (ofAut ρ).t
    isLimit := pullback.isLimit (ofAut ρ).s (ofAut ρ).t
    t := m
    transitivity₁ := hmt
    transitivity₂ := hms
  }⟩⟩, inferInstance, inferInstance⟩
  · intro T f k ht hs
    apply Over.OverMorphism.ext
    exact JointlyMono₂.right_cancellation f.left k.left
      (congrArg (fun q ↦ q.left) ht) (congrArg (fun q ↦ q.left) hs)
  · apply Sigma.hom_ext
    intro g
    simp only [Sigma.ι_desc_assoc, Category.assoc, ofAut_t_ι, ofAut_s_ι, map_inv]
    exact (ρ g).hom_inv_id
  · apply Sigma.hom_ext
    intro g
    simp only [Sigma.ι_desc_assoc, Category.assoc, ofAut_s_ι, ofAut_t_ι, Category.comp_id]

end AlgebraicGeometry.Scheme.PreRelation
