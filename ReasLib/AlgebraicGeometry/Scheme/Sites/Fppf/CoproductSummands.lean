module

public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Products
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.CoproductLocalFactorization

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty
open Functor.relativelyRepresentable

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace SheafCoprodSummand

variable {S : Scheme.{u}} {U : Over S} {I : Type v}
variable {F : I → Sheaf (Scheme.fppfTopology.over S) (Type u)} {c : Cofan F}

/-- An open subscheme with its inherited map to the specified base. -/
abbrev openOver (U : Over S) (W : U.left.Opens) : Over S :=
  Over.mk (W.ι ≫ U.hom)

/-- The inclusion of an open subscheme in the slice over the base. -/
abbrev openι (U : Over S) (W : U.left.Opens) : openOver U W ⟶ U :=
  Over.homMk W.ι

/-- The union of all open subschemes on which the specified section factors through
this summand. This construction chooses neither a representative nor local lifts. -/
def opens (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) : U.left.Opens :=
  sSup {W | ∃ η : yoneda.obj (openOver U W) ⟶ (F i).obj,
    η ≫ (c.inj i).hom = yoneda.map (openι U W) ≫ ξ}

/-- The points where the section locally factors through the specified summand. -/
def points (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) : Set U.left :=
  opens ξ i

/-- The local factorization locus is open by construction. -/
theorem isOpen_points (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) :
    IsOpen (points ξ i) :=
  (opens ξ i).isOpen

/-- The specified open subscheme, without choosing a representing object. -/
def component (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) : Over S :=
  openOver U (opens ξ i)

/-- The specified component inclusion. -/
def inclusion (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) : component ξ i ⟶ U :=
  openι U (opens ξ i)

instance inclusion_isOpenImmersion (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) :
    IsOpenImmersion (inclusion ξ i).left := by
  change IsOpenImmersion (opens ξ i).ι
  infer_instance

@[simp]
theorem range_inclusion (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) :
    Set.range (inclusion ξ i).left = points ξ i :=
  Scheme.Opens.range_ι _

/-- Any local factorization domain lies in the explicitly constructed component. -/
theorem le_opens (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) (W : U.left.Opens)
    (η : yoneda.obj (openOver U W) ⟶ (F i).obj)
    (hη : η ≫ (c.inj i).hom = yoneda.map (openι U W) ≫ ξ) :
    W ≤ opens ξ i :=
  le_sSup ⟨η, hη⟩

/-- Compare the local factorization locus with any given open represented pullback.
The pullback witness occurs only in this property, not in the component data. -/
theorem opens_eq_opensRange_of_isPullback
    (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) {V : Over S}
    (fst : yoneda.obj V ⟶ (F i).obj) (snd : V ⟶ U)
    (h : IsPullback fst (yoneda.map snd) (c.inj i).hom ξ)
    [IsOpenImmersion snd.left] : opens ξ i = snd.left.opensRange := by
  apply le_antisymm
  · apply sSup_le
    rintro W ⟨η, hη⟩ x hx
    let l : openOver U W ⟶ V :=
      yoneda.preimage (h.lift η (yoneda.map (openι U W)) hη)
    have hl : l ≫ snd = openι U W := by
      apply yoneda.map_injective
      simpa only [l, Functor.map_comp, Functor.map_preimage] using
        h.lift_snd η (yoneda.map (openι U W)) hη
    exact ⟨l.left ⟨x, hx⟩, congrArg (fun f : openOver U W ⟶ U ↦
      f.left ⟨x, hx⟩) hl⟩
  · let l : openOver U snd.left.opensRange ⟶ V :=
      Over.homMk snd.left.isoOpensRange.inv (by
        change snd.left.isoOpensRange.inv ≫ V.hom = snd.left.opensRange.ι ≫ U.hom
        rw [← snd.w, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp])
    have hl : l ≫ snd = openι U snd.left.opensRange := by
      ext
      exact Scheme.Hom.isoOpensRange_inv_comp snd.left
    apply le_opens ξ i _ (yoneda.map l ≫ fst)
    rw [Category.assoc, h.w, ← Category.assoc, ← Functor.map_comp, hl]

/-- Both directions of the empty-component test use the actual point locus. -/
theorem isEmpty_component_iff (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) :
    IsEmpty (component ξ i).left ↔ points ξ i = ∅ := by
  rw [← range_inclusion ξ i, Set.range_eq_empty_iff]

/-- If every summand factorization domain is empty, the component is empty. -/
theorem points_eq_empty_iff (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) :
    points ξ i = ∅ ↔ ∀ (W : U.left.Opens)
      (η : yoneda.obj (openOver U W) ⟶ (F i).obj),
      η ≫ (c.inj i).hom = yoneda.map (openι U W) ≫ ξ → W = ⊥ := by
  change (↑(opens ξ i) : Set U.left) = ∅ ↔ _
  rw [← TopologicalSpace.Opens.coe_bot, SetLike.coe_set_eq]
  constructor
  · intro h W η hη
    exact le_bot_iff.mp (h ▸ le_opens ξ i W η hη)
  · intro h
    apply le_bot_iff.mp
    apply sSup_le
    rintro W ⟨η, hη⟩
    exact (h W η hη).le

/-- The empty family covers every empty scheme, also in the slice fppf site. -/
theorem bot_mem_fppfTopology_over (V : Over S) [IsEmpty V.left] :
    (⊥ : Sieve V) ∈ (Scheme.fppfTopology.over S) V := by
  rw [GrothendieckTopology.mem_over_iff, map_bot]
  exact Scheme.bot_mem_grothendieckTopology V.left

/-- The unique section on an empty scheme, from the sheaf axiom for the empty cover.
No coproduct or choice of a summand section is involved. -/
def emptySection (G : Sheaf (Scheme.fppfTopology.over S) (Type u))
    (V : Over S) [IsEmpty V.left] : G.obj.obj (Opposite.op V) :=
  (Types.isTerminalEquivUnique _
    (G.isTerminalOfBotCover V (bot_mem_fppfTopology_over V))).default

/-- Uniqueness is available on any empty test scheme, not just an empty component. -/
theorem eq_emptySection (G : Sheaf (Scheme.fppfTopology.over S) (Type u))
    (V : Over S) [IsEmpty V.left] (x : G.obj.obj (Opposite.op V)) :
    x = emptySection G V :=
  (Types.isTerminalEquivUnique _
    (G.isTerminalOfBotCover V (bot_mem_fppfTopology_over V))).uniq x

/-- Restriction to any empty test scheme has the expected unique value. -/
theorem map_eq_emptySection (G : Sheaf (Scheme.fppfTopology.over S) (Type u))
    {V W : Over S} [IsEmpty V.left] (f : V ⟶ W)
    (x : G.obj.obj (Opposite.op W)) :
    G.obj.map f.op x = emptySection G V :=
  eq_emptySection G V _

/-- Natural transformations preserve the empty section. -/
theorem app_emptySection
    {G H : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (α : G.obj ⟶ H.obj) (V : Over S) [IsEmpty V.left] :
    α.app (Opposite.op V) (emptySection G V) = emptySection H V :=
  eq_emptySection H V _

/-- All actual open-domain lifts of the section into the specified summand.
The lift is part of the index, so no local section is selected from an existence proof. -/
structure LocalFactor (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) where
  domain : U.left.Opens
  section_ : yoneda.obj (openOver U domain) ⟶ (F i).obj
  condition : section_ ≫ (c.inj i).hom = yoneda.map (openι U domain) ≫ ξ

/-- Each actual local lift has a canonical map into the union of its domains. -/
def LocalFactor.arrow {ξ : yoneda.obj U ⟶ c.pt.obj} {i : I}
    (a : LocalFactor ξ i) : openOver U a.domain ⟶ component ξ i :=
  Over.homMk (U.left.homOfLE (le_opens ξ i a.domain a.section_ a.condition)) (by
    change U.left.homOfLE _ ≫ ((opens ξ i).ι ≫ U.hom) = a.domain.ι ≫ U.hom
    rw [← Category.assoc, Scheme.homOfLE_ι])

@[reassoc (attr := simp)]
theorem LocalFactor.arrow_inclusion {ξ : yoneda.obj U ⟶ c.pt.obj} {i : I}
    (a : LocalFactor ξ i) : a.arrow ≫ inclusion ξ i = openι U a.domain := by
  apply Over.OverMorphism.ext
  change U.left.homOfLE (le_opens ξ i a.domain a.section_ a.condition) ≫
    (opens ξ i).ι = a.domain.ι
  exact Scheme.homOfLE_ι _ _

/-- All actual lift domains cover their union, including when that union is empty. -/
theorem localFactor_cover (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) :
    Sieve.ofArrows _ (fun a : LocalFactor ξ i ↦ a.arrow) ∈
      (Scheme.fppfTopology.over S) (component ξ i) := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  apply Precoverage.generate_mem_toGrothendieck
  rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
  constructor
  · intro x
    obtain ⟨W, ⟨η, hη⟩, hx⟩ := TopologicalSpace.Opens.mem_sSup.mp x.2
    refine ⟨⟨W, η, hη⟩, ⟨x.1, hx⟩, ?_⟩
    apply Subtype.ext
    exact Scheme.homOfLE_apply (le_opens ξ i W η hη) ⟨x.1, hx⟩
  · intro a
    change Flat (U.left.homOfLE (le_opens ξ i a.domain a.section_ a.condition)) ∧
      LocallyOfFinitePresentation (U.left.homOfLE (le_opens ξ i a.domain a.section_ a.condition))
    constructor <;> infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Test injectivity against the sheaf of sections on `U × -`. A section on `U`
gives the other summands a constant value, whereas the specified summand maps
by the second projection; restriction along the diagonal distinguishes its sections. -/
theorem inj_injective (hc : IsColimit c) (i : I) (V : Over S) :
    Function.Injective ((c.inj i).hom.app (Opposite.op V)) := by
  classical
  intro x y hxy
  let T := Over.star V ⋙ Over.forget V
  letI : T.IsContinuous (Scheme.fppfTopology.over S) (Scheme.fppfTopology.over S) := by
    exact Functor.isContinuous_comp (Over.star V) (Over.forget V)
      (Scheme.fppfTopology.over S) ((Scheme.fppfTopology.over S).over V)
      (Scheme.fppfTopology.over S)
  let H : Sheaf (Scheme.fppfTopology.over S) (Type u) :=
    ⟨T.op ⋙ (F i).obj, T.op_comp_isSheaf _ _ (F i)⟩
  let a : F i ⟶ H := ⟨{
    app := fun W ↦ (F i).obj.map (prod.snd : V ⨯ W.unop ⟶ W.unop).op
    naturality := fun W Z f ↦ by
      change (F i).obj.map f ≫ (F i).obj.map prod.snd.op =
        (F i).obj.map prod.snd.op ≫ (F i).obj.map (prod.map (𝟙 V) f.unop).op
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      exact (congrArg (fun k : V ⨯ Z.unop ⟶ W.unop ↦ k.op)
        (prod.map_snd (𝟙 V) f.unop)).symm }⟩
  let b (j : I) : F j ⟶ H := ⟨{
    app := fun W ↦ TypeCat.ofHom fun _ ↦
      (F i).obj.map (prod.fst : V ⨯ W.unop ⟶ V).op x
    naturality := fun W Z f ↦ by
      ext z
      change (F i).obj.map (prod.fst : V ⨯ Z.unop ⟶ V).op x =
        (F i).obj.map (prod.map (𝟙 V) f.unop).op
          ((F i).obj.map (prod.fst : V ⨯ W.unop ⟶ V).op x)
      rw [← Functor.map_comp_apply, ← op_comp]
      simp }⟩
  let d := Cofan.mk H (fun j ↦ if hj : j = i then eqToHom (congrArg F hj) ≫ a else b j)
  have ha : c.inj i ≫ hc.desc d = a := by
    simpa [d] using hc.fac d ⟨i⟩
  have he : a.hom.app (Opposite.op V) x = a.hom.app (Opposite.op V) y := by
    have hh := congrArg (fun z ↦ (hc.desc d).hom.app (Opposite.op V) z) hxy
    change ((c.inj i ≫ hc.desc d).hom.app (Opposite.op V)) x =
      ((c.inj i ≫ hc.desc d).hom.app (Opposite.op V)) y at hh
    rwa [ha] at hh
  have hh := congrArg ((F i).obj.map (prod.lift (𝟙 V) (𝟙 V)).op) he
  change (F i).obj.map (prod.lift (𝟙 V) (𝟙 V)).op
      ((F i).obj.map prod.snd.op x) =
    (F i).obj.map (prod.lift (𝟙 V) (𝟙 V)).op ((F i).obj.map prod.snd.op y) at hh
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
    prod.lift_snd] at hh
  simpa only [op_id, (F i).obj.map_id, types_id_apply] using hh

/-- Injectivity of a coproduct inclusion gives extensionality for all test presheaves. -/
theorem inj_hom_ext (hc : IsColimit c) (i : I)
    {P : (Over S)ᵒᵖ ⥤ Type u} {f g : P ⟶ (F i).obj}
    (h : f ≫ (c.inj i).hom = g ≫ (c.inj i).hom) : f = g := by
  ext V x
  apply inj_injective hc i V.unop
  exact congrArg (fun k : P ⟶ c.pt.obj ↦ k.app V x) h

/-- Any two actual lifts agree after restriction to a common test scheme. -/
theorem localFactor_compatible (hc : IsColimit c)
    (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I)
    {V : Over S} {a b : LocalFactor ξ i}
    (f : V ⟶ openOver U a.domain) (g : V ⟶ openOver U b.domain)
    (h : f ≫ a.arrow = g ≫ b.arrow) :
    yoneda.map f ≫ a.section_ = yoneda.map g ≫ b.section_ := by
  apply inj_hom_ext hc i
  rw [Category.assoc, Category.assoc, a.condition, b.condition,
    ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  simpa only [Category.assoc, LocalFactor.arrow_inclusion] using
    congrArg (fun k : V ⟶ component ξ i ↦ k ≫ inclusion ξ i) h

/-- The matching family of actual sections, as maps from a singleton. -/
def localFactorValue (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I)
    (a : LocalFactor ξ i) : PUnit.{u + 1} ⟶ (F i).obj.obj (Opposite.op (openOver U a.domain)) :=
  TypeCat.ofHom fun _ ↦ yonedaEquiv a.section_

/-- Compatibility for the existing sheaf amalgamation operator. -/
theorem localFactorValue_compatible (hc : IsColimit c)
    (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I)
    {V : Over S} {a b : LocalFactor ξ i}
    (f : V ⟶ openOver U a.domain) (g : V ⟶ openOver U b.domain)
    (h : f ≫ a.arrow = g ≫ b.arrow) :
    localFactorValue ξ i a ≫ (F i).obj.map f.op =
      localFactorValue ξ i b ≫ (F i).obj.map g.op := by
  ext x
  change (F i).obj.map f.op (yonedaEquiv a.section_) =
    (F i).obj.map g.op (yonedaEquiv b.section_)
  rw [yonedaEquiv_naturality, yonedaEquiv_naturality,
    localFactor_compatible hc ξ i f g h]

/-- Glue all actual local lifts using the sheaf axiom. The cover and the family
are explicit; no representative or arbitrary comparison isomorphism is chosen. -/
def projection (hc : IsColimit c) (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) :
    yoneda.obj (component ξ i) ⟶ (F i).obj :=
  yonedaEquiv.symm (((F i).property.amalgamateOfArrows
    (fun a : LocalFactor ξ i ↦ a.arrow) (localFactor_cover ξ i)
    (localFactorValue ξ i)
    (fun {_} {_ _} f g h ↦ localFactorValue_compatible hc ξ i f g h)) PUnit.unit)

/-- The glued projection restricts to every actual local lift. -/
theorem projection_restrict (hc : IsColimit c)
    (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) (a : LocalFactor ξ i) :
    yoneda.map a.arrow ≫ projection hc ξ i = a.section_ := by
  apply yonedaEquiv.injective
  rw [← yonedaEquiv_naturality, projection, Equiv.apply_symm_apply]
  change (F i).obj.map a.arrow.op
    (((F i).property.amalgamateOfArrows _ _ _ _) PUnit.unit) = _
  exact ConcreteCategory.congr_hom
    ((F i).property.amalgamateOfArrows_map _ _ _ _ a) PUnit.unit

/-- The projection and the explicit inclusion give the required commutative square. -/
theorem projection_comp_inj (hc : IsColimit c)
    (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) :
    projection hc ξ i ≫ (c.inj i).hom = yoneda.map (inclusion ξ i) ≫ ξ := by
  apply yonedaEquiv.injective
  have h : (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦
      yonedaEquiv (projection hc ξ i ≫ (c.inj i).hom)) =
      (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦
      yonedaEquiv (yoneda.map (inclusion ξ i) ≫ ξ)) := by
    apply c.pt.property.hom_ext_ofArrows
      (fun a : LocalFactor ξ i ↦ a.arrow) (localFactor_cover ξ i)
    intro a
    ext x
    change c.pt.obj.map a.arrow.op (yonedaEquiv _) = c.pt.obj.map a.arrow.op (yonedaEquiv _)
    rw [yonedaEquiv_naturality, yonedaEquiv_naturality,
      ← Category.assoc, projection_restrict, a.condition,
      ← Category.assoc, ← Functor.map_comp, LocalFactor.arrow_inclusion]
  exact ConcreteCategory.congr_hom h PUnit.unit

/-- Uniqueness of the projection also covers empty components. -/
theorem projection_unique (hc : IsColimit c)
    (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I)
    (q : yoneda.obj (component ξ i) ⟶ (F i).obj)
    (hq : q ≫ (c.inj i).hom = yoneda.map (inclusion ξ i) ≫ ξ) :
    q = projection hc ξ i :=
  inj_hom_ext hc i (hq.trans (projection_comp_inj hc ξ i).symm)

/-- On an empty component the glued projection is the unique empty section. -/
theorem projection_eq_emptySection (hc : IsColimit c)
    (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) [IsEmpty (component ξ i).left] :
    yonedaEquiv (projection hc ξ i) = emptySection (F i) (component ξ i) :=
  eq_emptySection _ _ _

/-- A lift along an fppf map descends to its open image. The single covering
map and its matching section are specified, and injectivity proves compatibility. -/
theorem range_le_opens_of_fppf (hc : IsColimit c)
    (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) {V : Over S} (f : V ⟶ U)
    [Flat f.left] [LocallyOfFinitePresentation f.left]
    (η : yoneda.obj V ⟶ (F i).obj)
    (hη : η ≫ (c.inj i).hom = yoneda.map f ≫ ξ) :
    Set.range f.left ⊆ points ξ i := by
  let W : U.left.Opens := ⟨Set.range f.left, f.left.isOpenMap.isOpen_range⟩
  let l₀ : V.left ⟶ W := IsOpenImmersion.lift W.ι f.left (by
    rw [Scheme.Opens.range_ι]
    exact le_rfl)
  have hl₀ : l₀ ≫ W.ι = f.left := IsOpenImmersion.lift_fac _ _ _
  let l : V ⟶ openOver U W := Over.homMk l₀ (by
    change l₀ ≫ (W.ι ≫ U.hom) = V.hom
    rw [← Category.assoc, hl₀, f.w])
  have hl : l ≫ openι U W = f := by
    apply Over.OverMorphism.ext
    exact hl₀
  have hp : IsPullback l₀ (𝟙 V.left) W.ι f.left := by
    apply IsOpenImmersion.isPullback
    · simpa using hl₀.symm
    · rw [Scheme.Hom.opensRange_of_isIso (𝟙 V.left), Scheme.Opens.opensRange_ι]
      apply top_unique
      intro x hx
      change f.left x ∈ Set.range f.left
      exact ⟨x, rfl⟩
  have hcover : Sieve.ofArrows (fun _ : PUnit.{1} ↦ V) (fun _ ↦ l) ∈
      (Scheme.fppfTopology.over S) (openOver U W) := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
    constructor
    · intro w
      obtain ⟨v, hv⟩ := w.2
      refine ⟨PUnit.unit, v, ?_⟩
      apply Subtype.ext
      exact (congrArg (fun k : V.left ⟶ U.left ↦ k v) hl₀).trans hv
    · intro k
      exact ⟨MorphismProperty.of_isPullback hp.flip (inferInstance : Flat f.left),
        MorphismProperty.of_isPullback hp.flip (inferInstance : LocallyOfFinitePresentation f.left)⟩
  let t : PUnit.{1} → (PUnit.{u + 1} ⟶ (F i).obj.obj (Opposite.op V)) :=
    fun _ ↦ TypeCat.ofHom fun _ ↦ yonedaEquiv η
  have ht : ∀ {T : Over S} {a b : PUnit.{1}} (g h : T ⟶ V), g ≫ l = h ≫ l →
      t a ≫ (F i).obj.map g.op = t b ≫ (F i).obj.map h.op := by
    intro T a b g h he
    have he' : g ≫ f = h ≫ f := by
      simpa only [Category.assoc, hl] using
        congrArg (fun k : T ⟶ openOver U W ↦ k ≫ openι U W) he
    have hs : yoneda.map g ≫ η = yoneda.map h ≫ η := by
      apply inj_hom_ext hc i
      rw [Category.assoc, Category.assoc, hη, ← Category.assoc,
        ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, he']
    ext x
    change (F i).obj.map g.op (yonedaEquiv η) = (F i).obj.map h.op (yonedaEquiv η)
    rw [yonedaEquiv_naturality, yonedaEquiv_naturality, hs]
  obtain ⟨z, hz, _⟩ := (F i).property.existsUnique_amalgamation_ofArrows
    (fun _ : PUnit.{1} ↦ l) hcover t (fun {_} {a b} g h he ↦ ht (a := a) (b := b) g h he)
  let ηW : yoneda.obj (openOver U W) ⟶ (F i).obj := yonedaEquiv.symm (z PUnit.unit)
  have hηW : yoneda.map l ≫ ηW = η := by
    apply yonedaEquiv.injective
    rw [← yonedaEquiv_naturality]
    have hh := ConcreteCategory.congr_hom (hz PUnit.unit) PUnit.unit
    change (F i).obj.map l.op (z PUnit.unit) = yonedaEquiv η at hh
    simpa only [ηW, Equiv.apply_symm_apply] using hh
  have he : ηW ≫ (c.inj i).hom = yoneda.map (openι U W) ≫ ξ := by
    apply yonedaEquiv.injective
    have he : (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦
        yonedaEquiv (ηW ≫ (c.inj i).hom)) =
        (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦
        yonedaEquiv (yoneda.map (openι U W) ≫ ξ)) := by
      apply c.pt.property.hom_ext_ofArrows (fun _ : PUnit.{1} ↦ l) hcover
      intro k
      ext x
      change c.pt.obj.map l.op (yonedaEquiv _) = c.pt.obj.map l.op (yonedaEquiv _)
      rw [yonedaEquiv_naturality, yonedaEquiv_naturality, ← Category.assoc,
        hηW, hη, ← Category.assoc, ← Functor.map_comp, hl]
    exact ConcreteCategory.congr_hom he PUnit.unit
  exact le_opens ξ i W ηW he

/-- Any test map equipped with a summand lift has image in the actual component.
A local lift in another summand would give a nonempty intersection of distinct summands. -/
theorem range_le_opens_of_factor (hc : IsColimit c)
    (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) {V : Over S} (f : V ⟶ U)
    (η : yoneda.obj V ⟶ (F i).obj)
    (hη : η ≫ (c.inj i).hom = yoneda.map f ≫ ξ) :
    Set.range f.left ⊆ points ξ i := by
  classical
  rintro _ ⟨v, rfl⟩
  obtain ⟨j, W, g, hg, hgp, ⟨t, ht⟩, w, hw⟩ :=
    SheafCoprodLocal.points_cover hc (yonedaEquiv ξ) (f.left v)
  by_cases hij : i = j
  · subst j
    letI := hg
    letI := hgp
    have hη' : yonedaEquiv.symm t ≫ (c.inj i).hom = yoneda.map g ≫ ξ := by
      apply yonedaEquiv.injective
      rw [← yonedaEquiv_naturality, yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ht
    exact range_le_opens_of_fppf hc ξ i g _ hη' ⟨w, hw⟩
  · let P : Over S := Over.mk (pullback.fst f.left g.left ≫ V.hom)
    let p : P ⟶ V := Over.homMk (pullback.fst f.left g.left)
    let q : P ⟶ W := Over.homMk (pullback.snd f.left g.left) (by
      dsimp [P]
      rw [← f.w, ← g.w, ← Category.assoc, pullback.condition, Category.assoc]
      rfl)
    have hpq : p ≫ f = q ≫ g := by
      apply Over.OverMorphism.ext
      exact pullback.condition
    have he : (c.inj i).hom.app (Opposite.op P) ((F i).obj.map p.op (yonedaEquiv η)) =
        (c.inj j).hom.app (Opposite.op P) ((F j).obj.map q.op t) := by
      have hi : (c.inj i).hom.app (Opposite.op V) (yonedaEquiv η) =
          c.pt.obj.map f.op (yonedaEquiv ξ) := by
        have hh := congrArg yonedaEquiv hη
        rw [← yonedaEquiv_naturality, yonedaEquiv_comp] at hh
        exact hh
      rw [(c.inj i).hom.naturality_apply, (c.inj j).hom.naturality_apply,
        hi, ht, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
        ← op_comp, ← op_comp, hpq]
    letI := SheafCoprodLocal.isEmpty_of_inj_eq hc hij _ _ he
    obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback v w hw.symm
    exact isEmptyElim (show P.left from z)

/-- The actual component and glued projection represent the base change. -/
theorem isPullback (hc : IsColimit c) (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) :
    IsPullback (projection hc ξ i) (yoneda.map (inclusion ξ i)) (c.inj i).hom ξ := by
  apply IsPullback.of_forall_isPullback_app
  intro V
  apply (Types.isPullback_iff _ _ _ _).2
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun k ↦ k.app V) (projection_comp_inj hc ξ i)
  · intro a b hab
    haveI : Mono (inclusion ξ i) := Functor.mono_of_mono_map (Over.forget S) (by
      change Mono (inclusion ξ i).left
      infer_instance)
    exact (cancel_mono (inclusion ξ i)).mp hab.2
  · intro x f hxf
    let η : yoneda.obj V.unop ⟶ (F i).obj := yonedaEquiv.symm x
    have hη : η ≫ (c.inj i).hom = yoneda.map f ≫ ξ := by
      apply yonedaEquiv.injective
      simpa only [η, yonedaEquiv_comp, Equiv.apply_symm_apply,
        yonedaEquiv_yoneda_map] using hxf
    have hr : Set.range f.left ⊆ Set.range (inclusion ξ i).left := by
      rw [range_inclusion]
      exact range_le_opens_of_factor hc ξ i f η hη
    let l₀ := IsOpenImmersion.lift (inclusion ξ i).left f.left hr
    have hl₀ : l₀ ≫ (inclusion ξ i).left = f.left :=
      IsOpenImmersion.lift_fac _ _ _
    let l : V.unop ⟶ component ξ i := Over.homMk l₀ (by
      rw [← (inclusion ξ i).w, ← Category.assoc, hl₀, f.w])
    have hl : l ≫ inclusion ξ i = f := by
      apply Over.OverMorphism.ext
      exact hl₀
    refine ⟨l, ?_, hl⟩
    apply inj_injective hc i V.unop
    change ((projection hc ξ i ≫ (c.inj i).hom).app V) l = (c.inj i).hom.app V x
    rw [projection_comp_inj]
    change ξ.app V (l ≫ inclusion ξ i) = (c.inj i).hom.app V x
    rw [hl]
    exact hxf.symm

end SheafCoprodSummand

/-- Comparison of open-domain factorization with fppf local factorization.
The nontrivial direction descends a lift along an fppf map onto its open image. -/
theorem SheafCoprodSummand.points_eq_localPoints
    {S : Scheme.{u}} {U : Over S} {I : Type v}
    {F : I → Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {c : Cofan F} (hc : IsColimit c) (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) :
    SheafCoprodSummand.points ξ i = SheafCoprodLocal.points (yonedaEquiv ξ) i := by
  ext x
  constructor
  · intro hx
    obtain ⟨W, ⟨η, hη⟩, hxW⟩ := TopologicalSpace.Opens.mem_sSup.mp hx
    refine ⟨SheafCoprodSummand.openOver U W, SheafCoprodSummand.openι U W,
      inferInstanceAs (Flat (Scheme.Opens.ι (X := U.left) W)),
      inferInstanceAs (LocallyOfFinitePresentation (Scheme.Opens.ι (X := U.left) W)),
      ⟨yonedaEquiv η, ?_⟩, ⟨x, hxW⟩, rfl⟩
    have hh := congrArg yonedaEquiv hη
    rw [← yonedaEquiv_naturality, yonedaEquiv_comp] at hh
    exact hh
  · rintro ⟨V, f, hf, hfp, ⟨t, ht⟩, hx⟩
    letI := hf
    letI := hfp
    apply SheafCoprodSummand.range_le_opens_of_fppf hc ξ i f (yonedaEquiv.symm t) _ hx
    apply yonedaEquiv.injective
    rw [← yonedaEquiv_naturality, yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ht

/-- Closedness follows from local factorization and the open complement;
no representative of the final relatively representable morphism is used. -/
theorem SheafCoprodSummand.isClosed_points
    {S : Scheme.{u}} {U : Over S} {I : Type v}
    {F : I → Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {c : Cofan F} (hc : IsColimit c) (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) :
    IsClosed (SheafCoprodSummand.points ξ i) := by
  rw [SheafCoprodSummand.points_eq_localPoints hc ξ i]
  exact SheafCoprodLocal.isClosed_points hc (yonedaEquiv ξ) i

/-- The preserved explicit inclusion has closed image. -/
theorem SheafCoprodSummand.inclusion_isClosedImmersion
    {S : Scheme.{u}} {U : Over S} {I : Type v}
    {F : I → Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {c : Cofan F} (hc : IsColimit c) (ξ : yoneda.obj U ⟶ c.pt.obj) (i : I) :
    IsClosedImmersion (SheafCoprodSummand.inclusion ξ i).left := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [SheafCoprodSummand.range_inclusion]
  exact SheafCoprodSummand.isClosed_points hc ξ i

/-- Over a represented coproduct, the specified glued projection is an isomorphism.
Its inverse, when needed, is the unique inverse of this canonical morphism. -/
theorem SheafCoprodSummand.projection_isIso
    {S : Scheme.{u}} {U : Over S} {I : Type v}
    {F : I → Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {c : Cofan F} (hc : IsColimit c) (e : yoneda.obj U ≅ c.pt.obj) (i : I) :
    IsIso (SheafCoprodSummand.projection hc e.hom i) :=
  (SheafCoprodSummand.isPullback hc e.hom i).isIso_fst_of_isIso

/-- Every inclusion `F i ⟶ ∐ F` into an indexed coproduct of fppf sheaves is representable by
open and closed immersions (the indexed form of Stacks 0F15, as used in 02WP). -/
theorem sheafCoprodInj_isOpenAndClosedImmersion
    {S : Scheme.{u}} {I : Type v}
    {F : I → Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {c : Cofan F} (hc : IsColimit c) (i : I) :
    (over ((@IsOpenImmersion : MorphismProperty Scheme.{u}) ⊓
        (@IsClosedImmersion : MorphismProperty Scheme.{u}))).presheaf (c.inj i).hom := by
  letI : (over ((@IsOpenImmersion : MorphismProperty Scheme.{u}) ⊓
      (@IsClosedImmersion : MorphismProperty Scheme.{u})) (X := S)).RespectsIso := by
    rw [MorphismProperty.over_eq_inverseImage]
    infer_instance
  apply MorphismProperty.relative.of_exists
  intro U ξ
  exact ⟨SheafCoprodSummand.component ξ i, SheafCoprodSummand.projection hc ξ i,
    SheafCoprodSummand.inclusion ξ i, SheafCoprodSummand.isPullback hc ξ i,
    inferInstance, SheafCoprodSummand.inclusion_isClosedImmersion hc ξ i⟩

/-- An indexed coproduct inclusion of fppf sheaves identified with a scheme is
represented by an open and closed immersion. -/
theorem sheafCoprodι_isOpenAndClosedImmersion
    {S : Scheme.{u}} {U : Over S} {I : Type v}
    {F : I → Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {c : Cofan F} (hc : IsColimit c) (e : yoneda.obj U ≅ c.pt.obj) (i : I) :
    (over ((@IsOpenImmersion : MorphismProperty Scheme.{u}) ⊓
        (@IsClosedImmersion : MorphismProperty Scheme.{u}))).presheaf
      ((c.inj i).hom ≫ e.inv) := by
  exact (MorphismProperty.cancel_right_of_respectsIso
    (over ((@IsOpenImmersion : MorphismProperty Scheme.{u}) ⊓
      (@IsClosedImmersion : MorphismProperty Scheme.{u}))).presheaf
    (c.inj i).hom e.inv).2 (sheafCoprodInj_isOpenAndClosedImmersion hc i)

/-- The open and closed summands of a represented indexed coproduct form a
coproduct in the slice over the base scheme. -/
theorem isColimit_sheafCoprod_summands
    {S : Scheme.{u}} {U : Over S} {I : Type v}
    {F : I → Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {c : Cofan F} (hc : IsColimit c) (e : yoneda.obj U ≅ c.pt.obj) :
    Nonempty (IsColimit (Cofan.mk U fun i ↦
      SheafCoprodSummand.inclusion e.hom i)) := by
  let q (i : I) := SheafCoprodSummand.projection hc e.hom i
  haveI (i : I) : IsIso (q i) :=
    SheafCoprodSummand.projection_isIso hc e i
  let d (t : Cofan fun i ↦ SheafCoprodSummand.component e.hom i) : Cofan F :=
    Cofan.mk ((Scheme.fppfTopology.over S).yoneda.obj t.pt)
      (fun i ↦ ⟨inv (q i) ≫ yoneda.map (t.inj i)⟩)
  have hd (t : Cofan fun i ↦ SheafCoprodSummand.component e.hom i) (i : I) :
      (c.inj i).hom ≫ (hc.desc (d t)).hom = inv (q i) ≫ yoneda.map (t.inj i) :=
    congrArg (fun k ↦ k.hom) (hc.fac (d t) ⟨i⟩)
  refine ⟨Cofan.IsColimit.mk _
    (fun t ↦ yoneda.preimage (e.hom ≫ (hc.desc (d t)).hom)) ?_ ?_⟩
  · intro t i
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_preimage]
    change yoneda.map (SheafCoprodSummand.inclusion e.hom i) ≫
      (e.hom ≫ (hc.desc (d t)).hom) = yoneda.map (t.inj i)
    rw [← Category.assoc, ← SheafCoprodSummand.projection_comp_inj hc e.hom i,
      Category.assoc, hd]
    change q i ≫ inv (q i) ≫ _ = _
    simp
  · intro t m hm
    change U ⟶ t.pt at m
    change ∀ i, SheafCoprodSummand.inclusion e.hom i ≫ m = t.inj i at hm
    have he : (⟨e.inv ≫ yoneda.map m⟩ :
        c.pt ⟶ (Scheme.fppfTopology.over S).yoneda.obj t.pt) = hc.desc (d t) := by
      apply Cofan.IsColimit.hom_ext hc
      intro i
      apply Sheaf.hom_ext
      change (c.inj i).hom ≫ (e.inv ≫ yoneda.map m) =
        (c.inj i).hom ≫ (hc.desc (d t)).hom
      rw [hd]
      apply (cancel_epi (q i)).mp
      change SheafCoprodSummand.projection hc e.hom i ≫
        ((c.inj i).hom ≫ (e.inv ≫ yoneda.map m)) =
        q i ≫ (inv (q i) ≫ yoneda.map (t.inj i))
      rw [← Category.assoc, SheafCoprodSummand.projection_comp_inj,
        Category.assoc, Iso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc,
        ← Functor.map_comp, hm i]
    change m = (yoneda.preimage (e.hom ≫ (hc.desc (d t)).hom) : U ⟶ t.pt)
    apply yoneda.map_injective
    rw [Functor.map_preimage, ← he]
    exact (e.hom_inv_id_assoc (yoneda.map m)).symm

/-- Each indexed coproduct inclusion into a represented scheme is relatively
representable. -/
theorem sheafCoprodι_relativelyRepresentable
    {S : Scheme.{u}} {U : Over S} {I : Type v}
    {F : I → Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {c : Cofan F} (hc : IsColimit c) (e : yoneda.obj U ≅ c.pt.obj) (i : I) :
    yoneda.relativelyRepresentable ((c.inj i).hom ≫ e.inv) :=
  (sheafCoprodι_isOpenAndClosedImmersion hc e i).rep

/-- Every summand in an indexed coproduct represented by a scheme is
representable. -/
theorem sheafCoprod_summand_isRepresentable
    {S : Scheme.{u}} {U : Over S} {I : Type v}
    {F : I → Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {c : Cofan F} (hc : IsColimit c) (e : yoneda.obj U ≅ c.pt.obj) (i : I) :
    (F i).obj.IsRepresentable := by
  haveI : IsIso (SheafCoprodSummand.projection hc e.hom i) :=
    SheafCoprodSummand.projection_isIso hc e i
  exact isRepresentable_of_natIso _ (asIso (SheafCoprodSummand.projection hc e.hom i))

/-- A represented pullback of an indexed coproduct inclusion is an open
immersion on schemes. -/
theorem isOpenImmersion_snd_of_isPullback_sheafCoprodι
    {S : Scheme.{u}} {U : Over S} {I : Type v}
    {F : I → Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {c : Cofan F} (hc : IsColimit c) (e : yoneda.obj U ≅ c.pt.obj)
    {V W : Over S} (i : I) (ξ : yoneda.obj V ⟶ yoneda.obj U)
    (fst : yoneda.obj W ⟶ (F i).obj) (snd : W ⟶ V)
    (h : IsPullback fst (yoneda.map snd) ((c.inj i).hom ≫ e.inv) ξ) :
    IsOpenImmersion snd.left :=
  ((sheafCoprodι_isOpenAndClosedImmersion hc e i).property ξ fst snd h).1

/-- A represented pullback of an indexed coproduct inclusion is a closed
immersion on schemes. -/
theorem isClosedImmersion_snd_of_isPullback_sheafCoprodι
    {S : Scheme.{u}} {U : Over S} {I : Type v}
    {F : I → Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {c : Cofan F} (hc : IsColimit c) (e : yoneda.obj U ≅ c.pt.obj)
    {V W : Over S} (i : I) (ξ : yoneda.obj V ⟶ yoneda.obj U)
    (fst : yoneda.obj W ⟶ (F i).obj) (snd : W ⟶ V)
    (h : IsPullback fst (yoneda.map snd) ((c.inj i).hom ≫ e.inv) ξ) :
    IsClosedImmersion snd.left :=
  ((sheafCoprodι_isOpenAndClosedImmersion hc e i).property ξ fst snd h).2

/-- After forgetting the slice over the base scheme, the underlying summands
form a coproduct of the underlying scheme of the represented object. -/
theorem isColimit_forget_sheafCoprod_summands
    {S : Scheme.{u}} {U : Over S} {I : Type v}
    {F : I → Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {c : Cofan F} (hc : IsColimit c) (e : yoneda.obj U ≅ c.pt.obj) :
    Nonempty (IsColimit (Cofan.mk U.left fun i ↦
      (SheafCoprodSummand.inclusion e.hom i).left)) := by
  obtain ⟨h⟩ := isColimit_sheafCoprod_summands hc e
  exact ⟨Cofan.isColimitMapCoconeEquiv (Over.forget S) _ _
    (isColimitOfPreserves (Over.forget S) h)⟩

end AlgebraicGeometry
