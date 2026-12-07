module

public import Mathlib.CategoryTheory.Filtered.Final
public import ReasLib.CategoryTheory.MorphismProperty.Localization.Triangulated.DenominatorTriangle.Rotation

/-!
# Filtered triangle-denominator categories

For a saturated multiplicative system compatible with the triangulation, the denominator
category under a distinguished triangle is filtered.  Each of its three vertex projections is
final.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.MorphismProperty.TriangleDenominator

variable {C : Type u} [Category.{v} C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable (W : MorphismProperty C) (T : Triangle C)

/-- If `W` contains identities, a distinguished source triangle has a canonical object in its
triangle-denominator category. -/
theorem nonempty [W.ContainsIdentities] (hT : T ∈ distTriang C) :
    Nonempty (TriangleDenominator W T) :=
  ⟨identity W T hT⟩

section Refinements

variable [W.HasLeftCalculusOfFractions] [W.IsCompatibleWithTriangulation]

/-- MS2 and MS6 extend any first-vertex denominator to a denominator of triangles.
The factorization records the prescribed denominator, rather than just existence of a target. -/
theorem exists_extension₁ (hT : T ∈ distTriang C) {X : C}
    (s : T.obj₁ ⟶ X) (hs : W s) :
    ∃ (U : TriangleDenominator W T) (a : X ⟶ U.obj.right.obj₁),
      s ≫ a = U.obj.hom.hom₁ := by
  obtain ⟨q, hq⟩ := (RightFraction.mk s hs T.mor₁).exists_leftFraction
  obtain ⟨Z, g, h, hD⟩ := distinguished_cocone_triangle q.f
  let D := Triangle.mk q.f g h
  have hD' : D ∈ distTriang C := hD
  obtain ⟨c, hc, h₂, h₃⟩ := compatible_with_triangulation T D hT hD'
    s q.s hs q.hs hq
  let φ : T ⟶ D := Triangle.homMk _ _ s q.s c hq h₂ h₃
  refine ⟨mk W T (CategoryTheory.Under.mk φ) hD' hs q.hs hc, 𝟙 X, ?_⟩
  exact Category.comp_id s

/-- An extension of the first vertex of a target triangle can be composed with the
structural denominator. This is the stage-refinement step used in 05R9. -/
theorem exists_postcomp₁ (U : TriangleDenominator W T) {X : C}
    (s : U.obj.right.obj₁ ⟶ X) (hs : W s) :
    ∃ (V : TriangleDenominator W T) (t : U ⟶ V) (a : X ⟶ V.obj.right.obj₁),
      s ≫ a = t.hom.right.hom₁ := by
  obtain ⟨D, a, ha⟩ := exists_extension₁ W U.obj.right U.property.1 s hs
  let V : TriangleDenominator W T :=
    mk W T (CategoryTheory.Under.mk (U.obj.hom ≫ D.obj.hom)) D.property.1
      (W.comp_mem _ _ U.property.2.1 D.property.2.1)
      (W.comp_mem _ _ U.property.2.2.1 D.property.2.2.1)
      (W.comp_mem _ _ U.property.2.2.2 D.property.2.2.2)
  exact ⟨V, ObjectProperty.homMk (CategoryTheory.Under.homMk D.obj.hom rfl), a, ha⟩

variable [W.RespectsIso]

/-- Rotation transports the stage-refinement step to the second vertex. -/
theorem exists_postcomp₂ (U : TriangleDenominator W T) {X : C}
    (s : U.obj.right.obj₂ ⟶ X) (hs : W s) :
    ∃ (V : TriangleDenominator W T) (t : U ⟶ V) (a : X ⟶ V.obj.right.obj₂),
      s ≫ a = t.hom.right.hom₂ := by
  let E := rotationEquivalence W T
  obtain ⟨V, t, a, ha⟩ := exists_postcomp₁ W T.rotate (E.functor.obj U) s hs
  let e := E.counitIso.app V
  let t' : U ⟶ E.inverse.obj V := E.functor.preimage (t ≫ e.inv)
  have ht' : E.functor.map t' = t ≫ e.inv := E.functor.map_preimage _
  refine ⟨E.inverse.obj V, t', a ≫ e.inv.hom.right.hom₁, ?_⟩
  change s ≫ (a ≫ e.inv.hom.right.hom₁) = (E.functor.map t').hom.right.hom₁
  rw [ht']
  change s ≫ (a ≫ e.inv.hom.right.hom₁) =
    t.hom.right.hom₁ ≫ e.inv.hom.right.hom₁
  rw [← ha, Category.assoc]
  rfl

/-- Rotation transports the stage-refinement step to the third vertex. -/
theorem exists_postcomp₃ (U : TriangleDenominator W T) {X : C}
    (s : U.obj.right.obj₃ ⟶ X) (hs : W s) :
    ∃ (V : TriangleDenominator W T) (t : U ⟶ V) (a : X ⟶ V.obj.right.obj₃),
      s ≫ a = t.hom.right.hom₃ := by
  let E := rotationEquivalence W T
  obtain ⟨V, t, a, ha⟩ := exists_postcomp₂ W T.rotate (E.functor.obj U) s hs
  let e := E.counitIso.app V
  let t' : U ⟶ E.inverse.obj V := E.functor.preimage (t ≫ e.inv)
  have ht' : E.functor.map t' = t ≫ e.inv := E.functor.map_preimage _
  refine ⟨E.inverse.obj V, t', a ≫ e.inv.hom.right.hom₂, ?_⟩
  change s ≫ (a ≫ e.inv.hom.right.hom₂) = (E.functor.map t').hom.right.hom₂
  rw [ht']
  change s ≫ (a ≫ e.inv.hom.right.hom₂) =
    t.hom.right.hom₂ ≫ e.inv.hom.right.hom₂
  rw [← ha, Category.assoc]
  rfl

omit [W.RespectsIso] in
/-- MS3, followed by the MS2/MS6 extension, equalizes a pair of first-vertex maps
which agree after precomposition by a denominator. -/
theorem exists_equalizing_postcomp₁ (U : TriangleDenominator W T)
    {X X' : C} (f g : X ⟶ U.obj.right.obj₁) (s : X' ⟶ X) (hs : W s)
    (h : s ≫ f = s ≫ g) :
    ∃ (V : TriangleDenominator W T) (t : U ⟶ V),
      f ≫ t.hom.right.hom₁ = g ≫ t.hom.right.hom₁ := by
  obtain ⟨Y, s', hs', hfg⟩ := HasLeftCalculusOfFractions.ext f g s hs h
  obtain ⟨V, t, a, ha⟩ := exists_postcomp₁ W T U s' hs'
  refine ⟨V, t, ?_⟩
  rw [← ha, ← Category.assoc, ← Category.assoc, hfg]

/-- MS3 equalization at vertex ₂, using the rotated stage-refinement step. -/
theorem exists_equalizing_postcomp₂ (U : TriangleDenominator W T)
    {X X' : C} (f g : X ⟶ U.obj.right.obj₂) (s : X' ⟶ X) (hs : W s)
    (h : s ≫ f = s ≫ g) :
    ∃ (V : TriangleDenominator W T) (t : U ⟶ V),
      f ≫ t.hom.right.hom₂ = g ≫ t.hom.right.hom₂ := by
  obtain ⟨Y, s', hs', hfg⟩ := HasLeftCalculusOfFractions.ext f g s hs h
  obtain ⟨V, t, a, ha⟩ := exists_postcomp₂ W T U s' hs'
  refine ⟨V, t, ?_⟩
  rw [← ha, ← Category.assoc, ← Category.assoc, hfg]

/-- MS3 equalization at vertex ₃, using the rotated stage-refinement step. -/
theorem exists_equalizing_postcomp₃ (U : TriangleDenominator W T)
    {X X' : C} (f g : X ⟶ U.obj.right.obj₃) (s : X' ⟶ X) (hs : W s)
    (h : s ≫ f = s ≫ g) :
    ∃ (V : TriangleDenominator W T) (t : U ⟶ V),
      f ≫ t.hom.right.hom₃ = g ≫ t.hom.right.hom₃ := by
  obtain ⟨Y, s', hs', hfg⟩ := HasLeftCalculusOfFractions.ext f g s hs h
  obtain ⟨V, t, a, ha⟩ := exists_postcomp₃ W T U s' hs'
  refine ⟨V, t, ?_⟩
  rw [← ha, ← Category.assoc, ← Category.assoc, hfg]

set_option backward.isDefEq.respectTransparency false in
/-- The first-vertex refinement also equalizes maps into its shift. The unshifted
refinement is transported along the unit and counit of the shift equivalence. -/
theorem exists_equalizing_postcomp_shift₁ (U : TriangleDenominator W T)
    {X X' : C} (f g : X ⟶ U.obj.right.obj₁⟦(1 : ℤ)⟧)
    (s : X' ⟶ X) (hs : W s) (h : s ≫ f = s ≫ g) :
    ∃ (V : TriangleDenominator W T) (t : U ⟶ V),
      f ≫ t.hom.right.hom₁⟦(1 : ℤ)⟧' = g ≫ t.hom.right.hom₁⟦(1 : ℤ)⟧' := by
  obtain ⟨Y, s', hs', hfg⟩ := HasLeftCalculusOfFractions.ext f g s hs h
  let E := shiftEquiv C (1 : ℤ)
  let q : U.obj.right.obj₁ ⟶ E.inverse.obj Y :=
    E.unit.app U.obj.right.obj₁ ≫ E.inverse.map s'
  have hq : W q := W.comp_mem _ _ (W.of_isIso _) (W.shift hs' (-1 : ℤ))
  obtain ⟨V, t, a, ha⟩ := exists_postcomp₁ W T U q hq
  have hqmap : E.functor.map q = s' ≫ E.counitInv.app Y := by
    dsimp [q]
    rw [E.functor.map_comp, E.fun_inv_map]
    simp only [← Category.assoc, E.functor_unit_comp, Category.id_comp]
  refine ⟨V, t, ?_⟩
  rw [← ha, Functor.map_comp]
  change f ≫ (E.functor.map q ≫ a⟦(1 : ℤ)⟧') =
    g ≫ (E.functor.map q ≫ a⟦(1 : ℤ)⟧')
  rw [hqmap]
  simp only [← Category.assoc, hfg]

omit [W.RespectsIso] in
/-- MS2 gives a common denominator at vertex ₁; the triangle extension makes it
into a refinement of the second triangle. -/
theorem exists_factorization₁ (U V : TriangleDenominator W T) :
    ∃ (V' : TriangleDenominator W T) (_ : V ⟶ V')
      (a : U.obj.right.obj₁ ⟶ V'.obj.right.obj₁),
      U.obj.hom.hom₁ ≫ a = V'.obj.hom.hom₁ := by
  obtain ⟨q, hq⟩ :=
    (RightFraction.mk U.obj.hom.hom₁ U.property.2.1 V.obj.hom.hom₁).exists_leftFraction
  obtain ⟨V', t, a, ha⟩ := exists_postcomp₁ W T V q.s q.hs
  have ht := congrArg (fun f => f.hom₁) (CategoryTheory.Under.w t.hom)
  change V.obj.hom.hom₁ ≫ t.hom.right.hom₁ = V'.obj.hom.hom₁ at ht
  refine ⟨V', t, q.f ≫ a, ?_⟩
  rw [← Category.assoc, ← hq, Category.assoc, ha, ht]

/-- MS2 gives a common denominator at vertex ₂; the triangle extension makes it
into a refinement of the second triangle. -/
theorem exists_factorization₂ (U V : TriangleDenominator W T) :
    ∃ (V' : TriangleDenominator W T) (_ : V ⟶ V')
      (a : U.obj.right.obj₂ ⟶ V'.obj.right.obj₂),
      U.obj.hom.hom₂ ≫ a = V'.obj.hom.hom₂ := by
  obtain ⟨q, hq⟩ :=
    (RightFraction.mk U.obj.hom.hom₂ U.property.2.2.1 V.obj.hom.hom₂).exists_leftFraction
  obtain ⟨V', t, a, ha⟩ := exists_postcomp₂ W T V q.s q.hs
  have ht := congrArg (fun f => f.hom₂) (CategoryTheory.Under.w t.hom)
  change V.obj.hom.hom₂ ≫ t.hom.right.hom₂ = V'.obj.hom.hom₂ at ht
  refine ⟨V', t, q.f ≫ a, ?_⟩
  rw [← Category.assoc, ← hq, Category.assoc, ha, ht]

/-- MS2 gives a common denominator at vertex ₃; the triangle extension makes it
into a refinement of the second triangle. -/
theorem exists_factorization₃ (U V : TriangleDenominator W T) :
    ∃ (V' : TriangleDenominator W T) (_ : V ⟶ V')
      (a : U.obj.right.obj₃ ⟶ V'.obj.right.obj₃),
      U.obj.hom.hom₃ ≫ a = V'.obj.hom.hom₃ := by
  obtain ⟨q, hq⟩ :=
    (RightFraction.mk U.obj.hom.hom₃ U.property.2.2.2 V.obj.hom.hom₃).exists_leftFraction
  obtain ⟨V', t, a, ha⟩ := exists_postcomp₃ W T V q.s q.hs
  have ht := congrArg (fun f => f.hom₃) (CategoryTheory.Under.w t.hom)
  change V.obj.hom.hom₃ ≫ t.hom.right.hom₃ = V'.obj.hom.hom₃ at ht
  refine ⟨V', t, q.f ≫ a, ?_⟩
  rw [← Category.assoc, ← hq, Category.assoc, ha, ht]

/-- A common refinement admits vertex maps from the other triangle compatible with
all three structural denominators. These maps need not yet commute with triangle differentials. -/
theorem exists_vertex_maps (U V : TriangleDenominator W T) :
    ∃ (V' : TriangleDenominator W T) (_ : V ⟶ V')
      (a : U.obj.right.obj₁ ⟶ V'.obj.right.obj₁)
      (b : U.obj.right.obj₂ ⟶ V'.obj.right.obj₂)
      (c : U.obj.right.obj₃ ⟶ V'.obj.right.obj₃),
      U.obj.hom.hom₁ ≫ a = V'.obj.hom.hom₁ ∧
      U.obj.hom.hom₂ ≫ b = V'.obj.hom.hom₂ ∧
      U.obj.hom.hom₃ ≫ c = V'.obj.hom.hom₃ := by
  obtain ⟨V₁, t₁, a, ha⟩ := exists_factorization₁ W T U V
  obtain ⟨V₂, t₂, b, hb⟩ := exists_factorization₂ W T U V₁
  obtain ⟨V₃, t₃, c, hc⟩ := exists_factorization₃ W T U V₂
  refine ⟨V₃, t₁ ≫ t₂ ≫ t₃, a ≫ t₂.hom.right.hom₁ ≫ t₃.hom.right.hom₁,
    b ≫ t₃.hom.right.hom₂, c, ?_, ?_, hc⟩
  · rw [← Category.assoc, ← Category.assoc, ha]
    have h₂ := congrArg (fun f => f.hom₁) (CategoryTheory.Under.w t₂.hom)
    have h₃ := congrArg (fun f => f.hom₁) (CategoryTheory.Under.w t₃.hom)
    change V₁.obj.hom.hom₁ ≫ t₂.hom.right.hom₁ = V₂.obj.hom.hom₁ at h₂
    change V₂.obj.hom.hom₁ ≫ t₃.hom.right.hom₁ = V₃.obj.hom.hom₁ at h₃
    rw [h₂, h₃]
  · rw [← Category.assoc, hb]
    exact congrArg (fun f => f.hom₂) (CategoryTheory.Under.w t₃.hom)

omit [Limits.HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Preadditive C] in
/-- A commuting first square remains commuting after a morphism of target triangles. -/
private theorem comm₁_postcomp {A B D : Triangle C}
    (a : A.obj₁ ⟶ B.obj₁) (b : A.obj₂ ⟶ B.obj₂)
    (h : A.mor₁ ≫ b = a ≫ B.mor₁) (t : B ⟶ D) :
    A.mor₁ ≫ (b ≫ t.hom₂) = (a ≫ t.hom₁) ≫ D.mor₁ := by
  rw [← Category.assoc, h, Category.assoc, t.comm₁, Category.assoc]

omit [Limits.HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Preadditive C] in
/-- A commuting second square remains commuting after a morphism of target triangles. -/
private theorem comm₂_postcomp {A B D : Triangle C}
    (b : A.obj₂ ⟶ B.obj₂) (c : A.obj₃ ⟶ B.obj₃)
    (h : A.mor₂ ≫ c = b ≫ B.mor₂) (t : B ⟶ D) :
    A.mor₂ ≫ (c ≫ t.hom₃) = (b ≫ t.hom₂) ≫ D.mor₂ := by
  rw [← Category.assoc, h, Category.assoc, t.comm₂, Category.assoc]

/-- The three vertex maps in a common stage become a triangle morphism after
three MS3 refinements, one for each naturality square. -/
theorem exists_common_target (U V : TriangleDenominator W T) :
    ∃ (D : TriangleDenominator W T) (_ : U ⟶ D) (_ : V ⟶ D), True := by
  obtain ⟨V₀, t₀, a, b, c, ha, hb, hc⟩ := exists_vertex_maps W T U V
  have h₁ : U.obj.hom.hom₁ ≫ (U.obj.right.mor₁ ≫ b) =
      U.obj.hom.hom₁ ≫ (a ≫ V₀.obj.right.mor₁) := by
    calc
      _ = T.mor₁ ≫ (U.obj.hom.hom₂ ≫ b) := by
        rw [← Category.assoc, ← U.obj.hom.comm₁, Category.assoc]
      _ = T.mor₁ ≫ V₀.obj.hom.hom₂ := by rw [hb]
      _ = V₀.obj.hom.hom₁ ≫ V₀.obj.right.mor₁ := V₀.obj.hom.comm₁
      _ = _ := by rw [← Category.assoc, ha]
  obtain ⟨V₁, t₁, ht₁⟩ := exists_equalizing_postcomp₂ W T V₀
    (U.obj.right.mor₁ ≫ b) (a ≫ V₀.obj.right.mor₁) U.obj.hom.hom₁ U.property.2.1 h₁
  let a₁ := a ≫ t₁.hom.right.hom₁
  let b₁ := b ≫ t₁.hom.right.hom₂
  let c₁ := c ≫ t₁.hom.right.hom₃
  have ha₁ : U.obj.hom.hom₁ ≫ a₁ = V₁.obj.hom.hom₁ := by
    rw [show a₁ = a ≫ t₁.hom.right.hom₁ from rfl, ← Category.assoc, ha]
    exact congrArg (fun f => f.hom₁) (CategoryTheory.Under.w t₁.hom)
  have hb₁ : U.obj.hom.hom₂ ≫ b₁ = V₁.obj.hom.hom₂ := by
    rw [show b₁ = b ≫ t₁.hom.right.hom₂ from rfl, ← Category.assoc, hb]
    exact congrArg (fun f => f.hom₂) (CategoryTheory.Under.w t₁.hom)
  have hc₁ : U.obj.hom.hom₃ ≫ c₁ = V₁.obj.hom.hom₃ := by
    rw [show c₁ = c ≫ t₁.hom.right.hom₃ from rfl, ← Category.assoc, hc]
    exact congrArg (fun f => f.hom₃) (CategoryTheory.Under.w t₁.hom)
  have k₁ : U.obj.right.mor₁ ≫ b₁ = a₁ ≫ V₁.obj.right.mor₁ := by
    dsimp [a₁, b₁]
    rw [← Category.assoc, ht₁, Category.assoc, t₁.hom.right.comm₁, Category.assoc]
  have h₂ : U.obj.hom.hom₂ ≫ (U.obj.right.mor₂ ≫ c₁) =
      U.obj.hom.hom₂ ≫ (b₁ ≫ V₁.obj.right.mor₂) := by
    calc
      _ = T.mor₂ ≫ (U.obj.hom.hom₃ ≫ c₁) := by
        rw [← Category.assoc, ← U.obj.hom.comm₂, Category.assoc]
      _ = T.mor₂ ≫ V₁.obj.hom.hom₃ := by rw [hc₁]
      _ = V₁.obj.hom.hom₂ ≫ V₁.obj.right.mor₂ := V₁.obj.hom.comm₂
      _ = _ := by rw [← Category.assoc, hb₁]
  obtain ⟨V₂, t₂, ht₂⟩ := exists_equalizing_postcomp₃ W T V₁
    (U.obj.right.mor₂ ≫ c₁) (b₁ ≫ V₁.obj.right.mor₂) U.obj.hom.hom₂ U.property.2.2.1 h₂
  let a₂ := a₁ ≫ t₂.hom.right.hom₁
  let b₂ := b₁ ≫ t₂.hom.right.hom₂
  let c₂ := c₁ ≫ t₂.hom.right.hom₃
  have ha₂ : U.obj.hom.hom₁ ≫ a₂ = V₂.obj.hom.hom₁ := by
    rw [show a₂ = a₁ ≫ t₂.hom.right.hom₁ from rfl, ← Category.assoc, ha₁]
    exact congrArg (fun f => f.hom₁) (CategoryTheory.Under.w t₂.hom)
  have hb₂ : U.obj.hom.hom₂ ≫ b₂ = V₂.obj.hom.hom₂ := by
    rw [show b₂ = b₁ ≫ t₂.hom.right.hom₂ from rfl, ← Category.assoc, hb₁]
    exact congrArg (fun f => f.hom₂) (CategoryTheory.Under.w t₂.hom)
  have hc₂ : U.obj.hom.hom₃ ≫ c₂ = V₂.obj.hom.hom₃ := by
    rw [show c₂ = c₁ ≫ t₂.hom.right.hom₃ from rfl, ← Category.assoc, hc₁]
    exact congrArg (fun f => f.hom₃) (CategoryTheory.Under.w t₂.hom)
  have k₁' : U.obj.right.mor₁ ≫ b₂ = a₂ ≫ V₂.obj.right.mor₁ :=
    comm₁_postcomp a₁ b₁ k₁ t₂.hom.right
  have k₂ : U.obj.right.mor₂ ≫ c₂ = b₂ ≫ V₂.obj.right.mor₂ := by
    dsimp [b₂, c₂]
    rw [← Category.assoc, ht₂, Category.assoc, t₂.hom.right.comm₂, Category.assoc]
    simp only [b₁, Category.assoc]
  have h₃ : U.obj.hom.hom₃ ≫ (U.obj.right.mor₃ ≫ a₂⟦(1 : ℤ)⟧') =
      U.obj.hom.hom₃ ≫ (c₂ ≫ V₂.obj.right.mor₃) := by
    calc
      _ = T.mor₃ ≫ (U.obj.hom.hom₁⟦(1 : ℤ)⟧' ≫ a₂⟦(1 : ℤ)⟧') := by
        rw [← Category.assoc, ← U.obj.hom.comm₃, Category.assoc]
      _ = T.mor₃ ≫ V₂.obj.hom.hom₁⟦(1 : ℤ)⟧' := by rw [← Functor.map_comp, ha₂]
      _ = V₂.obj.hom.hom₃ ≫ V₂.obj.right.mor₃ := V₂.obj.hom.comm₃
      _ = _ := by rw [← Category.assoc, hc₂]
  obtain ⟨V₃, t₃, ht₃⟩ := exists_equalizing_postcomp_shift₁ W T V₂
    (U.obj.right.mor₃ ≫ a₂⟦(1 : ℤ)⟧') (c₂ ≫ V₂.obj.right.mor₃)
    U.obj.hom.hom₃ U.property.2.2.2 h₃
  let φ : U.obj.right ⟶ V₃.obj.right := Triangle.homMk _ _
    (a₂ ≫ t₃.hom.right.hom₁) (b₂ ≫ t₃.hom.right.hom₂) (c₂ ≫ t₃.hom.right.hom₃)
    (comm₁_postcomp a₂ b₂ k₁' t₃.hom.right)
    (comm₂_postcomp b₂ c₂ k₂ t₃.hom.right) (by
      rw [Functor.map_comp, ← Category.assoc, ht₃, Category.assoc,
        t₃.hom.right.comm₃, Category.assoc]
      simp only [c₂, Category.assoc])
  have hφ : U.obj.hom ≫ φ = V₃.obj.hom := by
    apply Triangle.hom_ext
    · change U.obj.hom.hom₁ ≫ (a₂ ≫ t₃.hom.right.hom₁) = V₃.obj.hom.hom₁
      rw [← Category.assoc, ha₂]
      exact congrArg (fun f => f.hom₁) (CategoryTheory.Under.w t₃.hom)
    · change U.obj.hom.hom₂ ≫ (b₂ ≫ t₃.hom.right.hom₂) = V₃.obj.hom.hom₂
      rw [← Category.assoc, hb₂]
      exact congrArg (fun f => f.hom₂) (CategoryTheory.Under.w t₃.hom)
    · change U.obj.hom.hom₃ ≫ (c₂ ≫ t₃.hom.right.hom₃) = V₃.obj.hom.hom₃
      rw [← Category.assoc, hc₂]
      exact congrArg (fun f => f.hom₃) (CategoryTheory.Under.w t₃.hom)
  exact ⟨V₃, ObjectProperty.homMk (CategoryTheory.Under.homMk φ hφ),
    t₀ ≫ t₁ ≫ t₂ ≫ t₃, trivial⟩

/-- Parallel triangle-denominator morphisms are equalized by successive MS3
refinements of their three components. -/
theorem exists_coequalizer {U V : TriangleDenominator W T} (f g : U ⟶ V) :
    ∃ (D : TriangleDenominator W T) (t : V ⟶ D), f ≫ t = g ≫ t := by
  have h₁ : U.obj.hom.hom₁ ≫ f.hom.right.hom₁ =
      U.obj.hom.hom₁ ≫ g.hom.right.hom₁ := by
    exact (congrArg (fun h => h.hom₁) (CategoryTheory.Under.w f.hom)).trans
      (congrArg (fun h => h.hom₁) (CategoryTheory.Under.w g.hom)).symm
  obtain ⟨V₁, t₁, ht₁⟩ := exists_equalizing_postcomp₁ W T V
    f.hom.right.hom₁ g.hom.right.hom₁ U.obj.hom.hom₁ U.property.2.1 h₁
  have h₂ : U.obj.hom.hom₂ ≫ (f ≫ t₁).hom.right.hom₂ =
      U.obj.hom.hom₂ ≫ (g ≫ t₁).hom.right.hom₂ := by
    exact (congrArg (fun h => h.hom₂) (CategoryTheory.Under.w (f ≫ t₁).hom)).trans
      (congrArg (fun h => h.hom₂) (CategoryTheory.Under.w (g ≫ t₁).hom)).symm
  obtain ⟨V₂, t₂, ht₂⟩ := exists_equalizing_postcomp₂ W T V₁
    (f ≫ t₁).hom.right.hom₂ (g ≫ t₁).hom.right.hom₂ U.obj.hom.hom₂ U.property.2.2.1 h₂
  have h₃ : U.obj.hom.hom₃ ≫ (f ≫ t₁ ≫ t₂).hom.right.hom₃ =
      U.obj.hom.hom₃ ≫ (g ≫ t₁ ≫ t₂).hom.right.hom₃ := by
    exact (congrArg (fun h => h.hom₃) (CategoryTheory.Under.w (f ≫ t₁ ≫ t₂).hom)).trans
      (congrArg (fun h => h.hom₃) (CategoryTheory.Under.w (g ≫ t₁ ≫ t₂).hom)).symm
  obtain ⟨V₃, t₃, ht₃⟩ := exists_equalizing_postcomp₃ W T V₂
    (f ≫ t₁ ≫ t₂).hom.right.hom₃ (g ≫ t₁ ≫ t₂).hom.right.hom₃
    U.obj.hom.hom₃ U.property.2.2.2 h₃
  refine ⟨V₃, t₁ ≫ t₂ ≫ t₃, ?_⟩
  apply ObjectProperty.hom_ext
  apply CategoryTheory.Under.UnderMorphism.ext
  apply Triangle.hom_ext
  · change f.hom.right.hom₁ ≫ (t₁.hom.right.hom₁ ≫
        (t₂.hom.right.hom₁ ≫ t₃.hom.right.hom₁)) =
      g.hom.right.hom₁ ≫ (t₁.hom.right.hom₁ ≫ (t₂.hom.right.hom₁ ≫ t₃.hom.right.hom₁))
    simpa only [Category.assoc] using
      congrArg (fun h => h ≫ t₂.hom.right.hom₁ ≫ t₃.hom.right.hom₁) ht₁
  · change (f.hom.right.hom₂ ≫ t₁.hom.right.hom₂) ≫ t₂.hom.right.hom₂ =
        (g.hom.right.hom₂ ≫ t₁.hom.right.hom₂) ≫ t₂.hom.right.hom₂ at ht₂
    change f.hom.right.hom₂ ≫ (t₁.hom.right.hom₂ ≫
        (t₂.hom.right.hom₂ ≫ t₃.hom.right.hom₂)) =
      g.hom.right.hom₂ ≫ (t₁.hom.right.hom₂ ≫ (t₂.hom.right.hom₂ ≫ t₃.hom.right.hom₂))
    simpa only [Category.assoc] using congrArg (fun h => h ≫ t₃.hom.right.hom₂) ht₂
  · simpa only [ObjectProperty.FullSubcategory.comp_hom,
      CategoryTheory.Under.comp_right, comp_hom₃, Category.assoc] using ht₃

end Refinements

variable [W.IsSaturatedMultiplicativeSystem] [W.IsCompatibleWithTriangulation]

/-- Stacks 05R9: the category of denominators under a distinguished triangle is filtered. -/
@[stacks 05R9 "filtered category of denominators under a distinguished triangle"]
theorem isFiltered (hT : T ∈ distTriang C) : IsFiltered (TriangleDenominator W T) where
  nonempty := nonempty W T hT
  cocone_objs := exists_common_target W T
  cocone_maps := fun {_ _} f g => exists_coequalizer W T f g

/-- Stacks 05R9: the first-vertex projection from triangle denominators is final. -/
@[stacks 05R9 "first final projection from triangle denominators"]
theorem projection₁_final (hT : T ∈ distTriang C) : (projection₁ W T).Final := by
  letI := isFiltered W T hT
  apply Functor.final_of_exists_of_isFiltered
  · intro d
    obtain ⟨U, a, ha⟩ := exists_extension₁ W T hT d.hom d.prop
    exact ⟨U, ⟨MorphismProperty.Under.homMk a ha⟩⟩
  · intro d U f g
    obtain ⟨V, t, ht⟩ := exists_equalizing_postcomp₁ W T U f.right g.right
      d.hom d.prop ((MorphismProperty.Under.w f).trans (MorphismProperty.Under.w g).symm)
    exact ⟨V, t, MorphismProperty.Under.Hom.ext ht⟩

/-- Stacks 05R9: the second-vertex projection from triangle denominators is final. -/
@[stacks 05R9 "second final projection from triangle denominators"]
theorem projection₂_final (hT : T ∈ distTriang C) : (projection₂ W T).Final := by
  letI : (projection₁ W T.rotate).Final :=
    projection₁_final W T.rotate (rot_of_distTriang T hT)
  rw [← rotate_comp_projection₁ W T]
  exact Functor.final_equivalence_comp (rotationEquivalence W T).functor (projection₁ W T.rotate)

/-- Stacks 05R9: the third-vertex projection from triangle denominators is final. -/
@[stacks 05R9 "third final projection from triangle denominators"]
theorem projection₃_final (hT : T ∈ distTriang C) : (projection₃ W T).Final := by
  letI : (projection₂ W T.rotate).Final :=
    projection₂_final W T.rotate (rot_of_distTriang T hT)
  rw [← rotate_comp_projection₂ W T]
  exact Functor.final_equivalence_comp (rotationEquivalence W T).functor (projection₂ W T.rotate)

end CategoryTheory.MorphismProperty.TriangleDenominator
