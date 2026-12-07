module

public import Mathlib.AlgebraicGeometry.Gluing
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Zariski
public import ReasLib.CategoryTheory.Sites.Family.Covering
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Pullback.Family.FullyFaithful

/-!
# Zariski descent along refinements of families

A same-base refinement of fixed-target scheme families induces an equivalence on descent data
when every fiber is a Zariski covering family. As a consequence, schemes over a base are
equivalent to descent data for any Zariski covering family of that base.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry.Scheme.DescentData.ZariskiGluing

noncomputable section

open CategoryTheory.Limits

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true
attribute [local reducible] Scheme.overPseudofunctor Over.pullback Scheme.DescentData.ofObj
set_option allowUnsafeReducibility false

section Transport

variable {S : Scheme.{u}} {I : Type v} {X : I → Scheme.{u}} {f : ∀ i, X i ⟶ S}
variable (D : Scheme.DescentData X f)

/-- Transport a generalized point of a component using the supplied descent comparison.
The section into the pullback is explicit; no inverse image object is selected. -/
def transport {T : Scheme.{u}} (i j : I) (a : T ⟶ (D.obj i).left)
    (b : T ⟶ X j) (h : a ≫ (D.obj i).hom ≫ f i = b ≫ f j) :
    T ⟶ (D.obj j).left :=
  pullback.lift a (𝟙 T) (by simp) ≫
    (D.hom (b ≫ f j) (a ≫ (D.obj i).hom) b h rfl).left ≫
      pullback.fst (D.obj j).hom b

/-- Transport lies over the prescribed point of the target member. -/
@[reassoc] theorem transport_base {T : Scheme.{u}} (i j : I)
    (a : T ⟶ (D.obj i).left) (b : T ⟶ X j)
    (h : a ≫ (D.obj i).hom ≫ f i = b ≫ f j) :
    transport D i j a b h ≫ (D.obj j).hom = b := by
  have hw : (D.hom (b ≫ f j) (a ≫ (D.obj i).hom) b h rfl).left ≫
      pullback.snd (D.obj j).hom b = pullback.snd (D.obj i).hom (a ≫ (D.obj i).hom) :=
    Over.w (D.hom (b ≫ f j) (a ≫ (D.obj i).hom) b h rfl)
  unfold transport
  rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hw]
  simp

/-- Transport along the identity comparison returns the original generalized point. -/
theorem transport_self {T : Scheme.{u}} (i : I) (a : T ⟶ (D.obj i).left) :
    transport D i i a (a ≫ (D.obj i).hom) (by simp only [Category.assoc]) = a := by
  simp only [transport, Pseudofunctor.DescentData.hom_self]
  change pullback.lift a (𝟙 T) _ ≫ 𝟙 _ ≫ pullback.fst _ _ = a
  simp

/-- Evaluation of transport using any common map to the base. -/
theorem transport_eq_hom {T : Scheme.{u}} (q : T ⟶ S) (i j : I)
    (a : T ⟶ (D.obj i).left) (b : T ⟶ X j)
    (ha : a ≫ (D.obj i).hom ≫ f i = q) (hb : b ≫ f j = q) :
    transport D i j a b (ha.trans hb.symm) =
      pullback.lift a (𝟙 T) (by simp) ≫
        (D.hom q (a ≫ (D.obj i).hom) b ha hb).left ≫ pullback.fst _ _ := by
  cases hb
  rfl

/-- Evaluate transport with a specified source coordinate. -/
theorem transport_eq_hom_of_eq {T : Scheme.{u}} (q : T ⟶ S) (i j : I)
    (a : T ⟶ (D.obj i).left) (a₀ : T ⟶ X i) (b : T ⟶ X j)
    (h₀ : a ≫ (D.obj i).hom = a₀) (ha : a₀ ≫ f i = q) (hb : b ≫ f j = q) :
    transport D i j a b (by rw [← Category.assoc, h₀, ha, hb]) =
      pullback.lift a (𝟙 T) (by simpa using h₀) ≫
        (D.hom q a₀ b ha hb).left ≫ pullback.fst _ _ := by
  subst a₀
  exact transport_eq_hom D q i j a b ha hb

/-- The first coordinate of a descent comparison after change of test scheme. -/
@[reassoc] theorem hom_pull_fst {T T' : Scheme.{u}} (g : T' ⟶ T) (q : T ⟶ S)
    {i j : I} (a : T ⟶ X i) (b : T ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    (D.hom (g ≫ q) (g ≫ a) (g ≫ b) (by simp [ha]) (by simp [hb])).left ≫
        pullback.fst _ _ =
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g)
        (by simp [pullback.condition]) ≫ (D.hom q a b ha hb).left ≫
          pullback.fst _ _ := by
  have h := D.pullHom_hom g q (g ≫ q) rfl a b ha hb (g ≫ a) (g ≫ b) rfl rfl
  rw [← h]
  simp [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, Pseudofunctor.mapComp',
    Scheme.overPseudofunctor, Over.pullbackComp]
  simp only [← Category.assoc]
  congr 2
  apply pullback.hom_ext <;> simp [Category.assoc]

/-- The same change-of-test-scheme formula with specified composite coordinates. -/
theorem hom_pull_fst_of_eq {T T' : Scheme.{u}} (g : T' ⟶ T) (q : T ⟶ S)
    {i j : I} (a : T ⟶ X i) (b : T ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q)
    (q' : T' ⟶ S) (ga : T' ⟶ X i) (gb : T' ⟶ X j)
    (hq : g ≫ q = q') (hga : g ≫ a = ga) (hgb : g ≫ b = gb) :
    (D.hom q' ga gb (by rw [← hga, Category.assoc, ha, hq])
      (by rw [← hgb, Category.assoc, hb, hq])).left ≫ pullback.fst _ _ =
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g) (by
        change pullback.fst (D.obj i).hom ga ≫ (D.obj i).hom =
          (pullback.snd (D.obj i).hom ga ≫ g) ≫ a
        exact pullback.condition.trans (by rw [Category.assoc, hga])) ≫
          (D.hom q a b ha hb).left ≫ pullback.fst _ _ := by
  subst q' ga gb
  exact hom_pull_fst D g q a b ha hb

/-- A descent comparison evaluates to transport on the universal generalized point. -/
theorem hom_transport {T : Scheme.{u}} (q : T ⟶ S) {i j : I}
    (a : T ⟶ X i) (b : T ⟶ X j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    (D.hom q a b ha hb).left ≫ pullback.fst _ _ =
      transport D i j (pullback.fst (D.obj i).hom a)
        (pullback.snd (D.obj i).hom a ≫ b) (by
          rw [← Category.assoc, pullback.condition, Category.assoc, Category.assoc, ha, hb]) := by
  let g := pullback.snd (D.obj i).hom a
  let c := pullback.fst (D.obj i).hom a
  have hga : g ≫ a = c ≫ (D.obj i).hom := pullback.condition.symm
  have hc : c ≫ (D.obj i).hom ≫ f i = g ≫ q := by
    rw [← Category.assoc, ← hga, Category.assoc, ha]
  have hb' : (g ≫ b) ≫ f j = g ≫ q := by rw [Category.assoc, hb]
  have h := hom_pull_fst_of_eq D g q a b ha hb (g ≫ q)
    (c ≫ (D.obj i).hom) (g ≫ b) rfl hga rfl
  have hu : pullback.lift c (𝟙 _) (by simp) ≫
      pullback.lift
        (pullback.fst (D.obj i).hom (c ≫ (D.obj i).hom))
        (pullback.snd (D.obj i).hom (c ≫ (D.obj i).hom) ≫ g)
        (by
          change pullback.fst (D.obj i).hom (c ≫ (D.obj i).hom) ≫ (D.obj i).hom =
            (pullback.snd (D.obj i).hom (c ≫ (D.obj i).hom) ≫ g) ≫ a
          exact pullback.condition.trans (by rw [Category.assoc, hga])) =
        𝟙 (pullback (D.obj i).hom a) := by
    apply pullback.hom_ext <;> simp [Category.assoc, c, g]
  symm
  rw [transport_eq_hom D (g ≫ q) i j c (g ≫ b) hc hb', h]
  erw [← Category.assoc, hu, Category.id_comp]

/-- Transport is natural in the test scheme. -/
theorem transport_naturality {T T' : Scheme.{u}} (g : T' ⟶ T) (i j : I)
    (a : T ⟶ (D.obj i).left) (b : T ⟶ X j)
    (h : a ≫ (D.obj i).hom ≫ f i = b ≫ f j) :
    g ≫ transport D i j a b h =
      transport D i j (g ≫ a) (g ≫ b) (by simpa only [Category.assoc] using
        (congrArg (fun t ↦ g ≫ t) h)) := by
  have hn := hom_pull_fst_of_eq D g (b ≫ f j) (a ≫ (D.obj i).hom) b h rfl
    ((g ≫ b) ≫ f j) ((g ≫ a) ≫ (D.obj i).hom) (g ≫ b)
    (Category.assoc g b (f j)).symm (Category.assoc g a (D.obj i).hom).symm rfl
  have hl : pullback.lift (g ≫ a) (𝟙 T') (by simp) ≫
      pullback.lift
        (pullback.fst (D.obj i).hom ((g ≫ a) ≫ (D.obj i).hom))
        (pullback.snd (D.obj i).hom ((g ≫ a) ≫ (D.obj i).hom) ≫ g)
        (by simp [pullback.condition, Category.assoc]) =
      g ≫ pullback.lift (f := (D.obj i).hom) (g := a ≫ (D.obj i).hom)
        a (𝟙 T) (by simp) := by
    apply pullback.hom_ext <;> simp [Category.assoc]
  unfold transport
  dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op] at hn ⊢
  erw [hn, reassoc_of% hl]

/-- Transport along a diagonal after precomposition. -/
theorem transport_self_comp {T T' : Scheme.{u}} (g : T' ⟶ T) (i : I)
    (a : T ⟶ (D.obj i).left) :
    transport D i i (g ≫ a) (g ≫ a ≫ (D.obj i).hom) (by simp [Category.assoc]) = g ≫ a := by
  calc
    _ = g ≫ transport D i i a (a ≫ (D.obj i).hom) (by simp [Category.assoc]) :=
      (transport_naturality D g i i a (a ≫ (D.obj i).hom) (by simp [Category.assoc])).symm
    _ = g ≫ a := by rw [transport_self]

/-- The composition law for transport is the cocycle of the input datum. -/
@[simp] theorem transport_comp {T : Scheme.{u}} (i j k : I)
    (a : T ⟶ (D.obj i).left) (b : T ⟶ X j) (c : T ⟶ X k)
    (hab : a ≫ (D.obj i).hom ≫ f i = b ≫ f j)
    (hbc : transport D i j a b hab ≫ (D.obj j).hom ≫ f j = c ≫ f k) :
    transport D j k (transport D i j a b hab) c hbc =
      transport D i k a c (hab.trans (by simpa only [transport_base_assoc] using hbc)) := by
  have hb : b ≫ f j = c ≫ f k := by simpa only [transport_base_assoc] using hbc
  have ha := hab.trans hb
  have hl : pullback.lift (transport D i j a b hab) (𝟙 T)
      (by simpa using transport_base D i j a b hab) =
      pullback.lift a (𝟙 T) (by simp) ≫
        (D.hom (c ≫ f k) (a ≫ (D.obj i).hom) b ha hb).left := by
    apply pullback.hom_ext
    · simpa only [pullback.lift_fst, Category.assoc] using
        transport_eq_hom D (c ≫ f k) i j a b ha hb
    · have hw : (D.hom (c ≫ f k) (a ≫ (D.obj i).hom) b ha hb).left ≫
          pullback.snd (D.obj j).hom b =
            pullback.snd (D.obj i).hom (a ≫ (D.obj i).hom) := Over.w _
      dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]
      simp only [Category.assoc, hw, pullback.lift_snd]
  rw [transport_eq_hom_of_eq D (c ≫ f k) j k _ b c
      (transport_base D i j a b hab) hb rfl,
    transport_eq_hom D (c ≫ f k) i k a c ha rfl]
  dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]
  erw [hl]
  simp only [Category.assoc]
  have hc := congrArg (fun t ↦ t.left)
    (D.hom_comp (c ≫ f k) (a ≫ (D.obj i).hom) b c ha hb rfl)
  change (D.hom (c ≫ f k) (a ≫ (D.obj i).hom) b ha hb).left ≫
      (D.hom (c ≫ f k) b c hb rfl).left =
        (D.hom (c ≫ f k) (a ≫ (D.obj i).hom) c ha rfl).left at hc
  simpa only [Category.assoc, Quiver.Hom.toLoc_as, Quiver.Hom.unop_op] using
    congrArg (fun t ↦ pullback.lift a (𝟙 T) (by simp) ≫ t ≫
      pullback.fst (D.obj k).hom c) hc

/-- The actual open overlap in component `i` lying over member `j`. -/
abbrev overlap (i j : I) : Scheme.{u} :=
  pullback ((D.obj i).hom ≫ f i) (f j)

/-- The open-overlap inclusion. -/
abbrev inclusion (i j : I) : overlap D i j ⟶ (D.obj i).left :=
  pullback.fst _ _

/-- The other component of an overlap, obtained from the original descent datum. -/
def other (i j : I) : overlap D i j ⟶ (D.obj j).left :=
  transport D i j (inclusion D i j) (pullback.snd _ _) (by
    simpa only [Category.assoc] using
      (pullback.condition (f := (D.obj i).hom ≫ f i) (g := f j)))

@[reassoc] theorem other_base (i j : I) :
    other D i j ≫ (D.obj j).hom = pullback.snd ((D.obj i).hom ≫ f i) (f j) :=
  transport_base D i j _ _ _

/-- Evaluation of the other overlap coordinate at a generalized point. -/
theorem other_comp {T : Scheme.{u}} (i j : I) (g : T ⟶ overlap D i j) :
    g ≫ other D i j = transport D i j (g ≫ inclusion D i j)
      (g ≫ pullback.snd _ _) (by
        simpa only [Category.assoc] using congrArg (fun t ↦ g ≫ t)
          (pullback.condition (f := (D.obj i).hom ≫ f i) (g := f j))) := by
  exact transport_naturality D g i j _ _ _

/-- The transition between the two presentations of the same open overlap. -/
def transition (i j : I) : overlap D i j ⟶ overlap D j i :=
  pullback.lift (other D i j) (inclusion D i j ≫ (D.obj i).hom) (by
    rw [← Category.assoc, other_base]
    exact (pullback.condition (f := (D.obj i).hom ≫ f i) (g := f j)).symm)

@[reassoc] theorem transition_fst (i j : I) :
    transition D i j ≫ inclusion D j i = other D i j :=
  pullback.lift_fst _ _ _

/-- The triple-overlap rotation, expressed entirely by pullback lifts and transport. -/
def triple (i j k : I) :
    pullback (inclusion D i j) (inclusion D i k) ⟶
      pullback (inclusion D j k) (inclusion D j i) :=
  pullback.lift
    (pullback.lift
      (pullback.fst (inclusion D i j) (inclusion D i k) ≫ other D i j)
      (pullback.snd (inclusion D i j) (inclusion D i k) ≫
        pullback.snd ((D.obj i).hom ≫ f i) (f k)) (by
          simp only [Category.assoc, other_base_assoc]
          rw [← pullback.condition, ← Category.assoc, pullback.condition,
            Category.assoc, pullback.condition]))
    (pullback.fst (inclusion D i j) (inclusion D i k) ≫ transition D i j) (by
      simp only [pullback.lift_fst, Category.assoc, transition_fst])

/-- A diagonal overlap is the original component. Its inverse is the graph of its
structure map, rather than an object chosen using essential surjectivity. -/
theorem inclusion_self_isIso (i : I) [Mono (f i)] :
    IsIso (inclusion D i i) := by
  refine ⟨⟨pullback.lift (𝟙 _) (D.obj i).hom (by simp), ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · simp [inclusion, Category.assoc]
    · apply (cancel_mono (f i)).mp
      simp only [Category.assoc, pullback.lift_snd_assoc, Category.id_comp]
      exact (pullback.condition (f := (D.obj i).hom ≫ f i) (g := f i))
  · simp [inclusion]

/-- On a diagonal overlap, both base coordinates coincide because `f i` is a mono. -/
theorem inclusion_self_base (i : I) [Mono (f i)] :
    inclusion D i i ≫ (D.obj i).hom = pullback.snd ((D.obj i).hom ≫ f i) (f i) := by
  apply (cancel_mono (f i)).mp
  exact pullback.condition (f := (D.obj i).hom ≫ f i) (g := f i)

/-- The diagonal transition is the identity. -/
theorem transition_self (i : I) [Mono (f i)] :
    transition D i i = 𝟙 _ := by
  have ho : other D i i = inclusion D i i := by
    simpa only [other, ← inclusion_self_base D i] using
      transport_self D i (inclusion D i i)
  apply pullback.hom_ext
  · simpa only [transition_fst, Category.id_comp] using ho
  · simp only [transition, pullback.lift_snd, Category.id_comp]
    exact inclusion_self_base D i

/-- The explicit triple rotation has the required second projection. -/
@[reassoc] theorem triple_snd (i j k : I) :
    triple D i j k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ transition D i j :=
  pullback.lift_snd _ _ _

@[reassoc] theorem triple_fst_inclusion (i j k : I) :
    triple D i j k ≫ pullback.fst _ _ ≫ inclusion D j k =
      pullback.fst _ _ ≫ other D i j := by
  simp [triple]

@[reassoc] theorem triple_fst_snd (i j k : I) :
    triple D i j k ≫ pullback.fst _ _ ≫
        pullback.snd ((D.obj j).hom ≫ f j) (f k) =
      pullback.snd _ _ ≫ pullback.snd ((D.obj i).hom ≫ f i) (f k) := by
  simp [triple]

@[reassoc] theorem transition_snd (i j : I) :
    transition D i j ≫ pullback.snd ((D.obj j).hom ≫ f j) (f i) =
      inclusion D i j ≫ (D.obj i).hom := by
  simp [transition]

/-- The cocycle of the given descent datum implies the triple-overlap rotation law. -/
theorem triple_cocycle (i j k : I) :
    triple D i j k ≫ triple D j k i ≫ triple D k i j = 𝟙 _ := by
  apply pullback.hom_ext <;> apply pullback.hom_ext <;>
    simp only [Category.assoc, triple_fst_inclusion, triple_fst_inclusion_assoc,
      triple_fst_snd, triple_fst_snd_assoc, triple_snd, triple_snd_assoc,
      transition_fst, transition_fst_assoc, transition_snd, transition_snd_assoc,
      other_comp, transport_naturality, transport_comp, transport_self, transport_self_comp,
      transport_base, transport_base_assoc, other_base, other_base_assoc,
      Category.id_comp, pullback.condition, pullback.condition_assoc]


end Transport

variable {S : Scheme.{u}} {I : Type u} {X : I → Scheme.{u}} {f : ∀ i, X i ⟶ S}
variable (D : Scheme.DescentData X f)

/-- Gluing data with the supplied components and the explicit overlap transitions. -/
def glueData [∀ i, IsOpenImmersion (f i)] : Scheme.GlueData.{u} where
  J := I
  U i := (D.obj i).left
  V p := overlap D p.1 p.2
  f := inclusion D
  f_id i := inclusion_self_isIso D i
  f_open _ _ := inferInstance
  t := transition D
  t_id i := transition_self D i
  t' := triple D
  t_fac := triple_snd D
  cocycle := triple_cocycle D

/-- The overlap isomorphism has the reversed, explicitly constructed transition as inverse. -/
def overlapIso [∀ i, IsOpenImmersion (f i)] (i j : I) :
    overlap D i j ≅ overlap D j i where
  hom := transition D i j
  inv := transition D j i
  hom_inv_id := (glueData D).toGlueData.t_inv i j
  inv_hom_id := (glueData D).toGlueData.t_inv j i

/-- The glued scheme, constructed by the scheme gluing API. -/
abbrev glued [∀ i, IsOpenImmersion (f i)] : Scheme.{u} := (glueData D).glued

/-- The component embeddings form an actual open cover of the glued scheme. -/
abbrev openCover [∀ i, IsOpenImmersion (f i)] : (glued D).OpenCover :=
  (glueData D).openCover

/-- The two structure maps on an overlap agree. -/
theorem structure_compatible [∀ i, IsOpenImmersion (f i)] (i j : I) :
    inclusion D i j ≫ (D.obj i).hom ≫ f i =
      (transition D i j ≫ inclusion D j i) ≫ (D.obj j).hom ≫ f j := by
  rw [transition_fst, other_base_assoc]
  exact (pullback.condition (f := (D.obj i).hom ≫ f i) (g := f j))

/-- The structure morphism to the base is the colimit descent of the component maps. -/
def toBase [∀ i, IsOpenImmersion (f i)] : glued D ⟶ S :=
  Multicoequalizer.desc (glueData D).toGlueData.diagram S
    (fun i ↦ (D.obj i).hom ≫ f i) (fun ⟨i, j⟩ ↦ structure_compatible D i j)

@[reassoc] theorem ι_toBase [∀ i, IsOpenImmersion (f i)] (i : I) :
    (glueData D).ι i ≫ toBase D = (D.obj i).hom ≫ f i :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- The descended scheme over the base. -/
def model [∀ i, IsOpenImmersion (f i)] : Over S := Over.mk (toBase D)

/-- The local comparison is the graph of the component embedding and its structure map. -/
def comparison [∀ i, IsOpenImmersion (f i)] (i : I) :
    D.obj i ⟶ (Over.pullback (f i)).obj (model D) :=
  Over.homMk (pullback.lift ((glueData D).ι i) (D.obj i).hom (ι_toBase D i))
    (by exact pullback.lift_snd _ _ _)

/-- Restriction of the glued scheme to a covering member recovers the supplied component.
Only the unique inverse of the displayed canonical comparison is used below. -/
theorem comparison_isIso [∀ i, IsOpenImmersion (f i)] (i : I) :
    IsIso (comparison D i) := by
  have hr : Set.range (pullback.fst (toBase D) (f i)) ⊆ Set.range ((glueData D).ι i) := by
    rintro _ ⟨z, rfl⟩
    have hcover := (glueData D).ι_jointly_surjective
      (pullback.fst (toBase D) (f i) z)
    change ∃ (j : I) (y : (D.obj j).left),
      (glueData D).ι j y = pullback.fst (toBase D) (f i) z at hcover
    obtain ⟨j, y, hy⟩ := hcover
    have hb : ((D.obj j).hom ≫ f j) y = f i (pullback.snd (toBase D) (f i) z) := by
      exact (congrArg (fun g ↦ g y) (ι_toBase D j)).symm.trans
        ((congrArg (toBase D) hy).trans
          (congrArg (fun g ↦ g z) (pullback.condition (f := toBase D) (g := f i))))
    have hm : y ∈ Set.range (inclusion D j i) := by
      rw [inclusion, IsOpenImmersion.range_pullbackFst]
      exact ⟨pullback.snd (toBase D) (f i) z, hb.symm⟩
    obtain ⟨w, hw⟩ := hm
    refine ⟨other D j i w, ?_⟩
    have hg : other D j i ≫ (glueData D).ι i =
        inclusion D j i ≫ (glueData D).ι j := by
      have h := (glueData D).glue_condition j i
      change transition D j i ≫ inclusion D i j ≫ (glueData D).ι i = _ at h
      rw [← Category.assoc, transition_fst] at h
      exact h
    exact (congrArg (fun g ↦ g w) hg).trans
      ((congrArg ((glueData D).ι j) hw).trans hy)
  let l := IsOpenImmersion.lift ((glueData D).ι i) (pullback.fst (toBase D) (f i)) hr
  have hl : l ≫ (glueData D).ι i = pullback.fst (toBase D) (f i) :=
    IsOpenImmersion.lift_fac _ _ _
  have hb : l ≫ (D.obj i).hom = pullback.snd (toBase D) (f i) := by
    apply (cancel_mono (f i)).mp
    rw [Category.assoc, ← ι_toBase D i, ← Category.assoc, hl]
    exact pullback.condition
  let e : (Over.pullback (f i)).obj (model D) ⟶ D.obj i := Over.homMk l hb
  refine ⟨⟨e, ?_, ?_⟩⟩
  · apply Over.OverMorphism.ext
    apply (cancel_mono ((glueData D).ι i)).mp
    change (comparison D i).left ≫ l ≫ (glueData D).ι i = _
    rw [hl]
    simp [comparison, model]
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change l ≫ (comparison D i).left ≫ pullback.fst _ _ = _
      simpa [comparison, model] using hl
    · change l ≫ (comparison D i).left ≫ pullback.snd _ _ = _
      simpa [comparison, model] using hb

/-- The local restriction isomorphism of the explicit glued object. -/
def restrictionIso [∀ i, IsOpenImmersion (f i)] (i : I) :
    D.obj i ≅ (Over.pullback (f i)).obj (model D) := by
  letI := comparison_isIso D i
  exact asIso (comparison D i)

/-- The forward local restriction map has the specified component embedding. -/
@[reassoc] theorem restrictionIso_hom_fst [∀ i, IsOpenImmersion (f i)] (i : I) :
    (restrictionIso D i).hom.left ≫ pullback.fst (toBase D) (f i) =
      (glueData D).ι i :=
  pullback.lift_fst _ _ _

/-- A pullback associativity comparison preserves the original scheme coordinate. -/
@[reassoc] theorem mapComp_hom_fst_fst {A B C : Scheme.{u}}
    (a : B ⟶ A) (b : C ⟶ B) (q : C ⟶ A) (h : b ≫ a = q) (V : Over A) :
    ((Scheme.overPseudofunctor.mapComp' a.op.toLoc b.op.toLoc q.op.toLoc
      (by cases h; rfl)).hom.toNatTrans.app V).left ≫
      pullback.fst _ _ ≫ pullback.fst _ _ = pullback.fst V.hom q := by
  subst q
  simp [Pseudofunctor.mapComp', Scheme.overPseudofunctor, Over.pullbackComp]

/-- The inverse pullback associativity comparison preserves that coordinate as well. -/
@[reassoc] theorem mapComp_inv_fst {A B C : Scheme.{u}}
    (a : B ⟶ A) (b : C ⟶ B) (q : C ⟶ A) (h : b ≫ a = q) (V : Over A) :
    ((Scheme.overPseudofunctor.mapComp' a.op.toLoc b.op.toLoc q.op.toLoc
      (by cases h; rfl)).inv.toNatTrans.app V).left ≫
      pullback.fst V.hom q = pullback.fst _ _ ≫ pullback.fst _ _ := by
  subst q
  simp [Pseudofunctor.mapComp', Scheme.overPseudofunctor, Over.pullbackComp]

section PullFunctorCoordinates

variable {S S' : Scheme.{u}} {I : Type v} {J : Type w}
  {X : I → Scheme.{u}} {Y : J → Scheme.{u}} {f : ∀ i, X i ⟶ S}
  {f' : ∀ j, Y j ⟶ S'} {p : S' ⟶ S} {a : J → I} {g : ∀ j, Y j ⟶ X (a j)}
  (h : ∀ j, g j ≫ f (a j) = f' j ≫ p)
  (D : Scheme.DescentData X f)
/-- First coordinates of a canonically pulled-back comparison. -/
@[reassoc] theorem pullFunctorHom_fst {T : Scheme.{u}} (q : T ⟶ S') {i j : J}
    (b : T ⟶ Y i) (c : T ⟶ Y j) (hb : b ≫ f' i = q) (hc : c ≫ f' j = q) :
    (Pseudofunctor.DescentData.pullFunctorObjHom
      (F := Scheme.overPseudofunctor) h D q b c hb hc).left ≫
        pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.lift
        (pullback.fst (pullback.snd (D.obj (a i)).hom (g i)) b ≫
          pullback.fst (D.obj (a i)).hom (g i))
        (pullback.snd (pullback.snd (D.obj (a i)).hom (g i)) b)
        (by
          dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]
          simp only [Category.assoc, pullback.condition, pullback.condition_assoc]) ≫
        (D.hom (q ≫ p) (b ≫ g i) (c ≫ g j)
          (by simp [Category.assoc, h, reassoc_of% hb])
          (by simp [Category.assoc, h, reassoc_of% hc])).left ≫ pullback.fst _ _ := by
  let e₁ : (Over.pullback b).obj ((Over.pullback (g i)).obj (D.obj (a i))) ⟶
      (Over.pullback (b ≫ g i)).obj (D.obj (a i)) :=
    (Scheme.overPseudofunctor.mapComp (g i).op.toLoc b.op.toLoc).inv.toNatTrans.app _
  let e₂ : (Over.pullback (c ≫ g j)).obj (D.obj (a j)) ⟶
      (Over.pullback c).obj ((Over.pullback (g j)).obj (D.obj (a j))) :=
    (Scheme.overPseudofunctor.mapComp (g j).op.toLoc c.op.toLoc).hom.toNatTrans.app _
  have he₂ : e₂.left ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.fst (D.obj (a j)).hom (c ≫ g j) := by
    simp [e₂, Scheme.overPseudofunctor, Over.pullbackComp, Category.assoc]
  have he₁ : e₁.left = pullback.lift
      (pullback.fst (pullback.snd (D.obj (a i)).hom (g i)) b ≫
        pullback.fst (D.obj (a i)).hom (g i))
      (pullback.snd (pullback.snd (D.obj (a i)).hom (g i)) b)
      (by
          dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]
          simp only [Category.assoc, pullback.condition, pullback.condition_assoc]) := by
    apply pullback.hom_ext
    · simp [e₁, Scheme.overPseudofunctor, Over.pullbackComp, Category.assoc]
    · simpa using Over.w e₁
  change (e₁.left ≫ _ ≫ e₂.left) ≫ _ ≫ _ = _
  dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]
  simp only [Category.assoc]
  erw [he₂]
  rw [he₁]

/-- Transport in a pulled-back datum preserves the original component coordinate. -/
theorem transport_pullFunctor_fst {T : Scheme.{u}} (i j : J)
  (b : T ⟶ pullback (D.obj (a i)).hom (g i))
  (c : T ⟶ Y j)
  (hb : b ≫ pullback.snd (D.obj (a i)).hom (g i) ≫ f' i = c ≫ f' j) :
  transport (Pseudofunctor.DescentData.pullFunctorObj
    (F := Scheme.overPseudofunctor) h D) i j b c hb ≫
    pullback.fst (D.obj (a j)).hom (g j) =
  transport D (a i) (a j) (b ≫ pullback.fst (D.obj (a i)).hom (g i))
    (c ≫ g j) (by
      have hw := congrArg (fun v ↦ v ≫ p) hb
      simpa only [Category.assoc, pullback.condition_assoc, h] using hw) := by
  conv_rhs =>
    rw [transport_eq_hom_of_eq D ((c ≫ f' j) ≫ p) (a i) (a j) _
      ((b ≫ pullback.snd (D.obj (a i)).hom (g i)) ≫ g i) _
      (by simp [Category.assoc, pullback.condition])
      (by
        simpa only [Category.assoc, h] using congrArg (fun v ↦ v ≫ p) hb)
      (by simp [Category.assoc, h])]
  dsimp only [transport, Pseudofunctor.DescentData.pullFunctorObj,
    Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]
  simp only [Category.assoc]
  have ho : ((Scheme.overPseudofunctor.map (g i).op.toLoc).toFunctor.obj
      (D.obj (a i))).hom = pullback.snd (D.obj (a i)).hom (g i) := rfl
  simp only [ho, hb]
  erw [pullFunctorHom_fst (f := f) (f' := f') (a := a) (g := g) h D
    (c ≫ f' j) (b ≫ pullback.snd (D.obj (a i)).hom (g i)) c hb rfl]
  simp only [← Category.assoc]
  congr 2
  apply pullback.hom_ext <;> simp [Category.assoc]

end PullFunctorCoordinates

/-- Canonical descent for an object preserves its coordinate over the base. -/
@[reassoc] theorem ofObj_hom_fst_fst {I : Type v} {X : I → Scheme.{u}}
    {f : ∀ i, X i ⟶ S} (V : Over S) {T : Scheme.{u}} (q : T ⟶ S)
    {i j : I} (a : T ⟶ X i) (b : T ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    ((ofObj X f V).hom q a b ha hb).left ≫
        pullback.fst _ _ ≫ pullback.fst V.hom (f j) =
      pullback.fst _ _ ≫ pullback.fst V.hom (f i) := by
  let c₁ := Scheme.overPseudofunctor.mapComp' (f i).op.toLoc a.op.toLoc q.op.toLoc
    (by cases ha; rfl)
  let c₂ := Scheme.overPseudofunctor.mapComp' (f j).op.toLoc b.op.toLoc q.op.toLoc
    (by cases hb; rfl)
  change ((c₁.inv.toNatTrans.app V).left ≫ (c₂.hom.toNatTrans.app V).left) ≫ _ ≫ _ = _
  dsimp only [c₁, c₂]
  erw [Category.assoc, mapComp_hom_fst_fst (f j) b q hb V,
    mapComp_inv_fst (f i) a q ha V]
  rfl

/-- The supplied descent comparison identifies the embeddings into the glued scheme. -/
@[reassoc] theorem hom_ι [∀ i, IsOpenImmersion (f i)] {T : Scheme.{u}}
    (q : T ⟶ S) {i j : I} (a : T ⟶ X i) (b : T ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    (D.hom q a b ha hb).left ≫ pullback.fst _ _ ≫ (glueData D).ι j =
      pullback.fst _ _ ≫ (glueData D).ι i := by
  let l : pullback (D.obj i).hom a ⟶ overlap D i j :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ b) (by
      rw [pullback.condition_assoc, Category.assoc, ha, hb])
  have hl : l ≫ other D i j = (D.hom q a b ha hb).left ≫ pullback.fst _ _ := by
    rw [other_comp]
    simpa only [l, pullback.lift_fst, pullback.lift_snd] using
      (hom_transport D q a b ha hb).symm
  have hg := (glueData D).glue_condition i j
  change transition D i j ≫ inclusion D j i ≫ (glueData D).ι j = _ at hg
  rw [transition_fst_assoc] at hg
  change other D i j ≫ (glueData D).ι j = inclusion D i j ≫ (glueData D).ι i at hg
  calc
    _ = (l ≫ other D i j) ≫ (glueData D).ι j := by
      simpa only [Category.assoc] using (congrArg (fun t ↦ t ≫ (glueData D).ι j) hl).symm
    _ = l ≫ inclusion D i j ≫ (glueData D).ι i := by rw [Category.assoc, hg]
    _ = _ := by simp [l]

/-- Transport followed by a chart embedding is the original map into the glued scheme. -/
theorem transport_ι [∀ i, IsOpenImmersion (f i)] {T : Scheme.{u}} (i j : I)
    (a : T ⟶ (D.obj i).left) (b : T ⟶ X j)
    (h : a ≫ (D.obj i).hom ≫ f i = b ≫ f j) :
    transport D i j a b h ≫ (glueData D).ι j = a ≫ (glueData D).ι i := by
  rw [transport_eq_hom D (b ≫ f j) i j a b h rfl]
  simp only [Category.assoc, hom_ι, pullback.lift_fst_assoc]

/-- The canonical local comparisons commute with the original descent comparisons. -/
theorem comparison_comm [∀ i, IsOpenImmersion (f i)] {T : Scheme.{u}}
    (q : T ⟶ S) {i j : I} (a : T ⟶ X i) (b : T ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    (Over.pullback a).map (comparison D i) ≫ (ofObj X f (model D)).hom q a b ha hb =
      D.hom q a b ha hb ≫ (Over.pullback b).map (comparison D j) := by
  apply Over.OverMorphism.ext
  change pullback.lift (pullback.fst (D.obj i).hom a ≫ (comparison D i).left)
      (pullback.snd (D.obj i).hom a) _ ≫ ((ofObj X f (model D)).hom q a b ha hb).left =
    (D.hom q a b ha hb).left ≫
      pullback.lift (pullback.fst (D.obj j).hom b ≫ (comparison D j).left)
        (pullback.snd (D.obj j).hom b) _
  apply pullback.hom_ext
  · apply (cancel_mono (pullback.fst (toBase D) (f j))).mp
    dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]
    simp only [Category.assoc]
    erw [ofObj_hom_fst_fst (model D) q a b ha hb]
    have hi : (comparison D i).left ≫ pullback.fst (toBase D) (f i) =
        (glueData D).ι i := pullback.lift_fst _ _ _
    have hj : (comparison D j).left ≫ pullback.fst (toBase D) (f j) =
        (glueData D).ι j := pullback.lift_fst _ _ _
    erw [pullback.lift_fst_assoc, pullback.lift_fst_assoc]
    simp only [Category.assoc]
    erw [hi, hj]
    simpa only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op] using (hom_ι D q a b ha hb).symm
  · dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]
    have hw : (D.hom q a b ha hb).left ≫ pullback.snd (D.obj j).hom b =
        pullback.snd (D.obj i).hom a := Over.w _
    have hw' : ((ofObj X f (model D)).hom q a b ha hb).left ≫
        pullback.snd _ _ = pullback.snd _ _ := Over.w _
    dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op] at hw'
    simp only [Over.comp_left, Category.assoc, hw', Over.pullback_map_left,
      pullback.lift_snd, pullback.lift_snd_assoc, hw]

/-- The gluing comparison as an isomorphism of canonical scheme descent data. -/
def descentIso [∀ i, IsOpenImmersion (f i)] : D ≅ ofObj X f (model D) :=
  Pseudofunctor.DescentData.isoMk (restrictionIso D)
    (fun _ q _ _ a b ha hb ↦ comparison_comm D q a b ha hb)

/-- On a small indexed Zariski cover, essential surjectivity uses the displayed
colimit model and its comparison, never an inverse functor selected from an equivalence. -/
theorem isEquivalenceOfCover (𝒰 : S.OpenCover.{u}) :
    (Scheme.overPseudofunctor.toDescentData 𝒰.f).IsEquivalence := by
  have hfpqc : Scheme.FpqcCovering (fun i ↦ Over.mk (𝒰.f i)) :=
    Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ 𝒰.mem₀
  obtain ⟨ff⟩ := Scheme.DescentData.fullyFaithfulOfFpqcCover
    (𝒰 := SemiRepresentableFamily.Over.ofArrows 𝒰.X 𝒰.f) hfpqc
  exact
    { faithful := ff.faithful
      full := ff.full
      essSurj := ⟨fun E ↦ ⟨model E, ⟨(descentIso E).symm⟩⟩⟩ }

end

end AlgebraicGeometry.Scheme.DescentData.ZariskiGluing

namespace AlgebraicGeometry.Scheme.DescentData.ZariskiGluing

noncomputable section

open CategoryTheory.Limits

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true
attribute [local reducible] Scheme.overPseudofunctor Over.pullback Scheme.DescentData.ofObj
set_option allowUnsafeReducibility false

variable {S : Scheme.{u}} {I : Type v} {X : I → Scheme.{u}} {f : ∀ i, X i ⟶ S}
variable (D : Scheme.DescentData X f) {J : Type u} (a : J → I)

/-- Restrict descent data by retaining the displayed components of a subfamily. -/
def subfamily : Scheme.DescentData (fun j ↦ X (a j)) (fun j ↦ f (a j)) where
  obj j := D.obj (a j)
  hom _ q _ _ b c hb hc := D.hom q b c hb hc
  pullHom_hom _ _ g q q' hq _ _ b c hb hc gb gc hgb hgc :=
    D.pullHom_hom g q q' hq b c hb hc gb gc hgb hgc
  hom_self _ q _ b hb := D.hom_self q b hb
  hom_comp _ q _ _ _ b c d hb hc hd := D.hom_comp q b c d hb hc hd

/-- The identity pullback comparison, with its inverse and section written explicitly. -/
def identityRestrictionIso {B : Scheme.{u}} (V : Over B) :
    V ≅ (Over.pullback (𝟙 B)).obj V where
  hom := Over.homMk (pullback.lift (𝟙 V.left) V.hom (by simp)) (by simp)
  inv := Over.homMk (pullback.fst V.hom (𝟙 B)) (by simp [pullback.condition])
  hom_inv_id := by
    apply Over.OverMorphism.ext
    simp
  inv_hom_id := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext <;> simp [pullback.condition]

/-- Restriction to any original member which factors through a retained chart.  Its maps
come from the input descent comparison and the small gluing comparison. -/
def representativeRestrictionIso [∀ i, IsOpenImmersion (f i)]
    (i : I) (j : J) (g : X i ⟶ X (a j)) (hg : g ≫ f (a j) = f i) :
    D.obj i ≅ (Over.pullback (f i)).obj (model (subfamily D a)) :=
  identityRestrictionIso (D.obj i) ≪≫
    D.iso (f i) (𝟙 (X i)) g (by simp) hg ≪≫
    (Over.pullback g).mapIso (restrictionIso (subfamily D a) j) ≪≫
    (Cat.Hom.toNatIso (Scheme.overPseudofunctor.mapComp'
      (f (a j)).op.toLoc g.op.toLoc (f i).op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← CategoryTheory.op_comp, hg]))).symm.app
        (model (subfamily D a))

/-- The comparison with any retained representative has the canonical transport formula. -/
theorem representativeRestrictionIso_hom_fst [∀ i, IsOpenImmersion (f i)]
    (i : I) (j : J) (g : X i ⟶ X (a j)) (hg : g ≫ f (a j) = f i) :
    (representativeRestrictionIso D a i j g hg).hom.left ≫
        pullback.fst (toBase (subfamily D a)) (f i) =
      transport D i (a j) (𝟙 _) ((D.obj i).hom ≫ g) (by simp [hg]) ≫
        (glueData (subfamily D a)).ι j := by
  dsimp only [representativeRestrictionIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    Functor.mapIso_hom, Pseudofunctor.DescentData.iso_hom, Cat.Hom.toNatIso_inv, Over.comp_left]
  dsimp only [Scheme.overPseudofunctor, LocallyDiscrete.mkPseudofunctor_obj, Cat.of_α,
    Over.comp_left, Over.homMk_left]
  simp only [Category.assoc]
  erw [mapComp_inv_fst (f (a j)) g (f i) hg (model (subfamily D a))]
  dsimp only [Scheme.overPseudofunctor, LocallyDiscrete.mkPseudofunctor_map,
    Functor.toCatHom_toFunctor, Over.pullback_obj_hom, model, Over.mk_hom,
    Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]
  rw [pullback.lift_fst_assoc]
  simp only [Category.assoc]
  erw [restrictionIso_hom_fst (subfamily D a) j]
  have h := hom_transport D (f i) (𝟙 _) g (by simp) hg
  dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op] at h
  rw [reassoc_of% h]
  rw [← Category.assoc, transport_naturality]
  simp [identityRestrictionIso]

/-- Different retained representatives give the same map into the glued scheme.  This is
the original cocycle followed by the small gluing relation. -/
theorem transport_ι_eq [∀ i, IsOpenImmersion (f i)] {T : Scheme.{u}}
    (i : I) (j k : J) (b : T ⟶ (D.obj i).left)
    (c : T ⟶ X (a j)) (d : T ⟶ X (a k))
    (hc : b ≫ (D.obj i).hom ≫ f i = c ≫ f (a j))
    (hd : b ≫ (D.obj i).hom ≫ f i = d ≫ f (a k)) :
    transport D i (a j) b c hc ≫ (glueData (subfamily D a)).ι j =
      transport D i (a k) b d hd ≫ (glueData (subfamily D a)).ι k := by
  have hcd : transport D i (a j) b c hc ≫ (D.obj (a j)).hom ≫ f (a j) =
      d ≫ f (a k) := by
    rw [transport_base_assoc]
    exact hc.symm.trans hd
  have h := transport_ι (subfamily D a) j k (transport D i (a j) b c hc) d hcd
  change transport D (a j) (a k) (transport D i (a j) b c hc) d hcd ≫ _ = _ at h
  rw [transport_comp] at h
  exact h.symm

/-- The restriction isomorphism is independent of the representative and factorisation. -/
theorem representativeRestrictionIso_independent [∀ i, IsOpenImmersion (f i)]
    (i : I) (j k : J) (g : X i ⟶ X (a j)) (h : X i ⟶ X (a k))
    (hg : g ≫ f (a j) = f i) (hh : h ≫ f (a k) = f i) :
    representativeRestrictionIso D a i j g hg =
      representativeRestrictionIso D a i k h hh := by
  apply Iso.ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (representativeRestrictionIso D a i j g hg).hom.left ≫
        pullback.fst (toBase (subfamily D a)) (f i) =
      (representativeRestrictionIso D a i k h hh).hom.left ≫
        pullback.fst (toBase (subfamily D a)) (f i)
    rw [representativeRestrictionIso_hom_fst, representativeRestrictionIso_hom_fst]
    exact transport_ι_eq D a i j k (𝟙 _) _ _ _ _
  · exact (Over.w _).trans (Over.w _).symm

variable [∀ i, IsOpenImmersion (f i)]
variable (r : I → J) (hr : ∀ i, Set.range (f i) = Set.range (f (a (r i))))
include r hr

/-- The canonical restriction comparison for every original component, including those not
retained in the small subfamily.  The factorisation is the unique open-immersion lift. -/
def originalRestrictionIso (i : I) :
    D.obj i ≅ (Over.pullback (f i)).obj (model (subfamily D a)) :=
  representativeRestrictionIso D a i (r i)
    (Scheme.zariskiRepresentativeLift f a r hr i)
    (Scheme.zariskiRepresentativeLift_fac f a r hr i)

/-- Any available retained chart computes the original restriction comparison. -/
theorem originalRestrictionIso_eq (i : I) (j : J) (g : X i ⟶ X (a j))
    (hg : g ≫ f (a j) = f i) :
    originalRestrictionIso D a r hr i = representativeRestrictionIso D a i j g hg :=
  representativeRestrictionIso_independent D a i (r i) j _ g _ hg

/-- The original comparison has the transport formula for every retained chart through which
the member factors; in particular it does not depend on the chosen representative. -/
theorem originalRestrictionIso_hom_fst (i : I) (j : J) (g : X i ⟶ X (a j))
    (hg : g ≫ f (a j) = f i) :
    (originalRestrictionIso D a r hr i).hom.left ≫
        pullback.fst (toBase (subfamily D a)) (f i) =
      transport D i (a j) (𝟙 _) ((D.obj i).hom ≫ g) (by simp [hg]) ≫
        (glueData (subfamily D a)).ι j := by
  rw [originalRestrictionIso_eq D a r hr i j g hg, representativeRestrictionIso_hom_fst]

/-- The original comparisons respect transport between all original components. -/
theorem transport_originalRestrictionIso {T : Scheme.{u}} (i j : I)
    (b : T ⟶ (D.obj i).left) (c : T ⟶ X j)
    (h : b ≫ (D.obj i).hom ≫ f i = c ≫ f j) :
    transport D i j b c h ≫ (originalRestrictionIso D a r hr j).hom.left ≫
        pullback.fst (toBase (subfamily D a)) (f j) =
      b ≫ (originalRestrictionIso D a r hr i).hom.left ≫
        pullback.fst (toBase (subfamily D a)) (f i) := by
  simp only [originalRestrictionIso, representativeRestrictionIso_hom_fst]
  rw [← Category.assoc, transport_naturality]
  simp only [Category.comp_id, transport_base_assoc]
  rw [transport_comp]
  symm
  rw [← Category.assoc, transport_naturality]
  simp only [Category.comp_id]
  exact transport_ι_eq D a i (r i) (r j) b _ _ _ _

/-- The original descent transition identifies the displayed maps into the small glued model. -/
theorem hom_originalRestrictionIso {T : Scheme.{u}} (q : T ⟶ S) {i j : I}
    (b : T ⟶ X i) (c : T ⟶ X j) (hb : b ≫ f i = q) (hc : c ≫ f j = q) :
    (D.hom q b c hb hc).left ≫ pullback.fst _ _ ≫
        (originalRestrictionIso D a r hr j).hom.left ≫
          pullback.fst (toBase (subfamily D a)) (f j) =
      pullback.fst _ _ ≫ (originalRestrictionIso D a r hr i).hom.left ≫
        pullback.fst (toBase (subfamily D a)) (f i) := by
  have h := transport_originalRestrictionIso D a r hr i j
    (pullback.fst (D.obj i).hom b) (pullback.snd (D.obj i).hom b ≫ c) (by
      rw [pullback.condition_assoc, Category.assoc, hb, hc])
  rw [← hom_transport D q b c hb hc] at h
  simpa only [Category.assoc, Quiver.Hom.toLoc_as, Quiver.Hom.unop_op] using h

/-- The comparisons on the original family commute with every descent transition. -/
theorem originalRestrictionIso_comm {T : Scheme.{u}} (q : T ⟶ S) {i j : I}
    (b : T ⟶ X i) (c : T ⟶ X j) (hb : b ≫ f i = q) (hc : c ≫ f j = q) :
    (Over.pullback b).map (originalRestrictionIso D a r hr i).hom ≫
        (ofObj X f (model (subfamily D a))).hom q b c hb hc =
      D.hom q b c hb hc ≫ (Over.pullback c).map (originalRestrictionIso D a r hr j).hom := by
  apply Over.OverMorphism.ext
  change pullback.lift
      (pullback.fst (D.obj i).hom b ≫ (originalRestrictionIso D a r hr i).hom.left)
      (pullback.snd (D.obj i).hom b) _ ≫
        ((ofObj X f (model (subfamily D a))).hom q b c hb hc).left =
    (D.hom q b c hb hc).left ≫ pullback.lift
      (pullback.fst (D.obj j).hom c ≫ (originalRestrictionIso D a r hr j).hom.left)
      (pullback.snd (D.obj j).hom c) _
  apply pullback.hom_ext
  · apply (cancel_mono (pullback.fst (toBase (subfamily D a)) (f j))).mp
    dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]
    simp only [Category.assoc]
    erw [ofObj_hom_fst_fst (model (subfamily D a)) q b c hb hc]
    erw [pullback.lift_fst_assoc, pullback.lift_fst_assoc]
    have h := (hom_originalRestrictionIso D a r hr q b c hb hc).symm
    dsimp only [Scheme.overPseudofunctor, LocallyDiscrete.mkPseudofunctor_map,
      Functor.toCatHom_toFunctor, Over.pullback_obj_left, model, Over.mk_hom,
      Quiver.Hom.toLoc_as, Quiver.Hom.unop_op] at h
    simpa only [Category.assoc, model, Over.mk_hom] using h
  · have hw : (D.hom q b c hb hc).left ≫ pullback.snd (D.obj j).hom c =
        pullback.snd (D.obj i).hom b := Over.w _
    have hw' : ((ofObj X f (model (subfamily D a))).hom q b c hb hc).left ≫
        pullback.snd _ _ = pullback.snd _ _ := Over.w _
    dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op] at hw' ⊢
    simp only [Category.assoc, hw', pullback.lift_snd, hw]

/-- The explicit small gluing model is effective for the entire original family. -/
def originalDescentIso : D ≅ ofObj X f (model (subfamily D a)) :=
  Pseudofunctor.DescentData.isoMk (originalRestrictionIso D a r hr)
    (fun _ q _ _ b c hb hc ↦ originalRestrictionIso_comm D a r hr q b c hb hc)

end

end AlgebraicGeometry.Scheme.DescentData.ZariskiGluing

namespace AlgebraicGeometry.Scheme.DescentData.Pullback

variable {S : Scheme.{u}}
variable {𝒰 : SemiRepresentableFamily.Over.{v} S}
variable {𝒱 : SemiRepresentableFamily.Over.{w} S}

noncomputable section

open CategoryTheory.Limits ZariskiGluing

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true
attribute [local reducible] Scheme.overPseudofunctor Over.pullback Scheme.DescentData.ofObj
  ZariskiGluing.subfamily ZariskiGluing.model
set_option allowUnsafeReducibility false

variable (φ : SemiRepresentableFamily.Over.Hom
  (SemiRepresentableFamily.Over.map (Over.map (𝟙 S)) 𝒰) 𝒱)
variable (D : DescentData (fun i ↦ (𝒰.obj i).left) (fun i ↦ (𝒰.obj i).hom))

/-- The tautological fiber lift has the original map to `S`. -/
@[reassoc] theorem zariskiFiberLift_base (j : 𝒱.index) (k : (φ.fiber j).index) :
    (fiberLocalCover φ).lift j k ≫ (𝒰.obj k.1).hom =
      ((φ.fiber j).obj k).hom ≫ (𝒱.obj j).hom :=
  (fiberLocalCover φ).w j k

/-- Pull back the original comparisons along the canonical map from an overlap over
`V j` to the corresponding overlap over `S`. The source lift eliminates the fiber index
equality, so no equality from `fiber_obj_left` is used to construct these data. -/
abbrev zariskiFiberDatum (j : 𝒱.index) :
    DescentData (fun k ↦ ((φ.fiber j).obj k).left)
      (fun k ↦ ((φ.fiber j).obj k).hom) :=
  Pseudofunctor.DescentData.pullFunctorObj
    (F := Scheme.overPseudofunctor)
    (f := fun i : 𝒰.index ↦ (𝒰.obj i).hom) (p := (𝒱.obj j).hom)
    (f' := fun k : (φ.fiber j).index ↦ ((φ.fiber j).obj k).hom)
    (α := fun k ↦ k.1) (p' := fun k ↦ (fiberLocalCover φ).lift j k)
    (zariskiFiberLift_base φ j) D

/-- The structure arrow of a fiber component is the displayed pullback projection. -/
@[simp] theorem zariskiFiberDatum_obj_hom (j : 𝒱.index) (i : (φ.fiber j).index) :
    ((zariskiFiberDatum φ D j).obj i).hom =
      pullback.snd (D.obj i.1).hom ((fiberLocalCover φ).lift j i) := rfl

/-- Pullback to a fiber preserves the original component coordinate of transport. -/
theorem zariskiFiber_transport_fst {T : Scheme.{u}} (j : 𝒱.index)
    (i k : (φ.fiber j).index) (b : T ⟶ ((zariskiFiberDatum φ D j).obj i).left)
    (c : T ⟶ ((φ.fiber j).obj k).left)
    (h : b ≫ ((zariskiFiberDatum φ D j).obj i).hom ≫ ((φ.fiber j).obj i).hom =
      c ≫ ((φ.fiber j).obj k).hom) :
    transport (zariskiFiberDatum φ D j) i k b c h ≫
        pullback.fst (D.obj k.1).hom ((fiberLocalCover φ).lift j k) =
      transport D i.1 k.1
        (b ≫ pullback.fst (D.obj i.1).hom ((fiberLocalCover φ).lift j i))
        (c ≫ (fiberLocalCover φ).lift j k) (by
          have hb := congrArg (fun t ↦ t ≫ (𝒱.obj j).hom) h
          simpa only [zariskiFiberDatum_obj_hom, Category.assoc, pullback.condition_assoc,
            zariskiFiberLift_base] using hb) := by
  exact transport_pullFunctor_fst
    (f := fun i : 𝒰.index ↦ (𝒰.obj i).hom)
    (f' := fun k : (φ.fiber j).index ↦ ((φ.fiber j).obj k).hom)
    (a := fun k ↦ k.1) (g := fun k ↦ (fiberLocalCover φ).lift j k)
    (zariskiFiberLift_base φ j) D i k b c h

variable [hopen : ∀ j (k : (φ.fiber j).index), IsOpenImmersion ((φ.fiber j).obj k).hom]
variable (J : 𝒱.index → Type u) (a : ∀ j, J j → (φ.fiber j).index)

/-- The fiber model is the actual colimit gluing of the retained charts. Representatives
are parameters; the final existence proof supplies them using the proved small-subcover lemma. -/
abbrev zariskiFiberModel (j : 𝒱.index) : Over (𝒱.obj j).left :=
  model (subfamily (zariskiFiberDatum φ D j) (a j))

variable (r : ∀ j, (φ.fiber j).index → J j)
variable (hr : ∀ j i, Set.range ((φ.fiber j).obj i).hom =
  Set.range ((φ.fiber j).obj (a j (r j i))).hom)

/-- The comparison for every original fiber member, including members not retained in the
small gluing. The representative independence theorem for `originalRestrictionIso` applies. -/
def zariskiFiberComparison (j : 𝒱.index) (i : (φ.fiber j).index) :
    (zariskiFiberDatum φ D j).obj i ≅
      (Over.pullback ((φ.fiber j).obj i).hom).obj (zariskiFiberModel φ D J a j) :=
  originalRestrictionIso (zariskiFiberDatum φ D j) (a j) (r j) (hr j) i

/-- Changing the representative assignment leaves every original-member comparison unchanged. -/
theorem zariskiFiberComparison_independent
    (r' : ∀ j, (φ.fiber j).index → J j)
    (hr' : ∀ j i, Set.range ((φ.fiber j).obj i).hom =
      Set.range ((φ.fiber j).obj (a j (r' j i))).hom)
    (j : 𝒱.index) (i : (φ.fiber j).index) :
    zariskiFiberComparison φ D J a r hr j i =
      zariskiFiberComparison φ D J a r' hr' j i := by
  exact originalRestrictionIso_eq (zariskiFiberDatum φ D j) (a j) (r j) (hr j) i
    (r' j i) (Scheme.zariskiRepresentativeLift
      (fun i ↦ ((φ.fiber j).obj i).hom) (a j) (r' j) (hr' j) i)
    (Scheme.zariskiRepresentativeLift_fac _ _ _ _ _)

/-- The comparison on the full fiber respects all its original descent transitions. -/
theorem zariskiFiberComparison_comm (j : 𝒱.index) {T : Scheme.{u}}
    (q : T ⟶ (𝒱.obj j).left) {i k : (φ.fiber j).index}
    (b : T ⟶ ((φ.fiber j).obj i).left) (c : T ⟶ ((φ.fiber j).obj k).left)
    (hb : b ≫ ((φ.fiber j).obj i).hom = q) (hc : c ≫ ((φ.fiber j).obj k).hom = q) :
    (Over.pullback b).map (zariskiFiberComparison φ D J a r hr j i).hom ≫
      (ofObj (fun l ↦ ((φ.fiber j).obj l).left)
        (fun l ↦ ((φ.fiber j).obj l).hom) (zariskiFiberModel φ D J a j)).hom q b c hb hc =
    (zariskiFiberDatum φ D j).hom q b c hb hc ≫
      (Over.pullback c).map (zariskiFiberComparison φ D J a r hr j k).hom :=
  originalRestrictionIso_comm (zariskiFiberDatum φ D j) (a j) (r j) (hr j) q b c hb hc

variable (hsmall : ∀ j, Presieve.ofArrows
  (fun l ↦ ((φ.fiber j).obj (a j l)).left)
  (fun l ↦ ((φ.fiber j).obj (a j l)).hom) ∈ Scheme.zariskiPrecoverage (𝒱.obj j).left)

/-- The retained source cover of a target member, with the supplied arrows. -/
abbrev zariskiFiberCover (j : 𝒱.index) : (𝒱.obj j).left.OpenCover where
  I₀ := J j
  X l := ((φ.fiber j).obj (a j l)).left
  f l := ((φ.fiber j).obj (a j l)).hom
  mem₀ := hsmall j

/-- Insert a transported original point through a specified retained target chart. -/
def zariskiChartPoint {T : Scheme.{u}} (i : 𝒰.index) (j : 𝒱.index) (l : J j)
    (b : T ⟶ (D.obj i).left) (c : T ⟶ ((φ.fiber j).obj (a j l)).left)
    (h : b ≫ (D.obj i).hom ≫ (𝒰.obj i).hom =
      c ≫ ((φ.fiber j).obj (a j l)).hom ≫ (𝒱.obj j).hom) :
    T ⟶ (zariskiFiberModel φ D J a j).left :=
  pullback.lift (transport D i (a j l).1 b (c ≫ (fiberLocalCover φ).lift j (a j l))
    (by rw [Category.assoc, zariskiFiberLift_base]; exact h)) c (transport_base D _ _ _ _ _) ≫
      (glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l

/-- Evaluation on a retained chart commutes with change of test scheme. -/
theorem zariskiChartPoint_naturality {T T' : Scheme.{u}} (g : T' ⟶ T)
    (i : 𝒰.index) (j : 𝒱.index) (l : J j)
    (b : T ⟶ (D.obj i).left) (c : T ⟶ ((φ.fiber j).obj (a j l)).left)
    (h : b ≫ (D.obj i).hom ≫ (𝒰.obj i).hom =
      c ≫ ((φ.fiber j).obj (a j l)).hom ≫ (𝒱.obj j).hom) :
    g ≫ zariskiChartPoint φ D J a i j l b c h =
      zariskiChartPoint φ D J a i j l (g ≫ b) (g ≫ c)
        (by simpa only [Category.assoc] using congrArg (fun t ↦ g ≫ t) h) := by
  unfold zariskiChartPoint
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
      transport_naturality]
  · simp

/-- Inserting through two retained target representatives gives the same point in the gluing. -/
theorem zariskiChartPoint_independent {T : Scheme.{u}} (i : 𝒰.index) (j : 𝒱.index)
    (l m : J j) (b : T ⟶ (D.obj i).left)
    (c : T ⟶ ((φ.fiber j).obj (a j l)).left)
    (d : T ⟶ ((φ.fiber j).obj (a j m)).left)
    (hc : b ≫ (D.obj i).hom ≫ (𝒰.obj i).hom =
      c ≫ ((φ.fiber j).obj (a j l)).hom ≫ (𝒱.obj j).hom)
    (hd : b ≫ (D.obj i).hom ≫ (𝒰.obj i).hom =
      d ≫ ((φ.fiber j).obj (a j m)).hom ≫ (𝒱.obj j).hom)
    (hcd : c ≫ ((φ.fiber j).obj (a j l)).hom = d ≫ ((φ.fiber j).obj (a j m)).hom) :
    zariskiChartPoint φ D J a i j l b c hc = zariskiChartPoint φ D J a i j m b d hd := by
  let b₁ := pullback.lift
    (transport D i (a j l).1 b (c ≫ (fiberLocalCover φ).lift j (a j l))
      (by rw [Category.assoc, zariskiFiberLift_base]; exact hc)) c (transport_base D _ _ _ _ _)
  let b₂ := pullback.lift
    (transport D i (a j m).1 b (d ≫ (fiberLocalCover φ).lift j (a j m))
      (by rw [Category.assoc, zariskiFiberLift_base]; exact hd)) d (transport_base D _ _ _ _ _)
  have hf : b₁ ≫ ((zariskiFiberDatum φ D j).obj (a j l)).hom ≫
      ((φ.fiber j).obj (a j l)).hom = d ≫ ((φ.fiber j).obj (a j m)).hom := by
    change b₁ ≫ pullback.snd _ _ ≫ _ = _
    simpa only [b₁, pullback.lift_snd_assoc] using hcd
  have ht : transport (zariskiFiberDatum φ D j) (a j l) (a j m) b₁ d hf = b₂ := by
    apply pullback.hom_ext
    · dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]
      erw [zariskiFiber_transport_fst]
      simp only [b₁, b₂, pullback.lift_fst, transport_comp]
    · dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]
      simpa only [b₂, zariskiFiberDatum_obj_hom, pullback.lift_snd] using
        transport_base (zariskiFiberDatum φ D j) (a j l) (a j m) b₁ d hf
  have hg := transport_ι (subfamily (zariskiFiberDatum φ D j) (a j)) l m b₁ d hf
  change transport (zariskiFiberDatum φ D j) (a j l) (a j m) b₁ d hf ≫ _ = _ at hg
  rw [ht] at hg
  exact hg.symm

/-- On a target chart, apply the original descent transport and then the chart embedding. -/
def zariskiTransportLocal {T : Scheme.{u}} (i : 𝒰.index) (j : 𝒱.index)
    (b : T ⟶ (D.obj i).left) (c : T ⟶ (𝒱.obj j).left)
    (h : b ≫ (D.obj i).hom ≫ (𝒰.obj i).hom = c ≫ (𝒱.obj j).hom)
    (l : J j) :
    pullback c ((φ.fiber j).obj (a j l)).hom ⟶ (zariskiFiberModel φ D J a j).left :=
  zariskiChartPoint φ D J a i j l (pullback.fst _ _ ≫ b) (pullback.snd _ _) (by
    simp only [Category.assoc]
    rw [h, pullback.condition_assoc])

/-- On two target charts, the original cocycle identifies their transported points after
embedding into the same fiber gluing. -/
theorem zariskiTransportLocal_compatible {T : Scheme.{u}} (i : 𝒰.index) (j : 𝒱.index)
    (b : T ⟶ (D.obj i).left) (c : T ⟶ (𝒱.obj j).left)
    (h : b ≫ (D.obj i).hom ≫ (𝒰.obj i).hom = c ≫ (𝒱.obj j).hom) (l m : J j) :
    pullback.fst (pullback.fst c ((φ.fiber j).obj (a j l)).hom)
        (pullback.fst c ((φ.fiber j).obj (a j m)).hom) ≫
      zariskiTransportLocal φ D J a i j b c h l =
    pullback.snd _ _ ≫ zariskiTransportLocal φ D J a i j b c h m := by
  dsimp only [zariskiTransportLocal]
  rw [zariskiChartPoint_naturality, zariskiChartPoint_naturality]
  simp only [← Category.assoc, pullback.condition]
  apply zariskiChartPoint_independent
  simp only [Category.assoc]
  calc
    _ = pullback.fst (pullback.fst c ((φ.fiber j).obj (a j l)).hom)
        (pullback.fst c ((φ.fiber j).obj (a j m)).hom) ≫
        pullback.fst c ((φ.fiber j).obj (a j l)).hom ≫ c := by rw [pullback.condition]
    _ = pullback.snd (pullback.fst c ((φ.fiber j).obj (a j l)).hom)
        (pullback.fst c ((φ.fiber j).obj (a j m)).hom) ≫
        pullback.fst c ((φ.fiber j).obj (a j m)).hom ≫ c := by
      simpa only [Category.assoc] using congrArg (fun t ↦ t ≫ c)
        (pullback.condition (f := pullback.fst c ((φ.fiber j).obj (a j l)).hom)
          (g := pullback.fst c ((φ.fiber j).obj (a j m)).hom))
    _ = _ := by rw [pullback.condition]

/-- Transport into a fiber model by gluing the original transitions over its retained cover. -/
def zariskiTransport {T : Scheme.{u}} (i : 𝒰.index) (j : 𝒱.index)
    (b : T ⟶ (D.obj i).left) (c : T ⟶ (𝒱.obj j).left)
    (h : b ≫ (D.obj i).hom ≫ (𝒰.obj i).hom = c ≫ (𝒱.obj j).hom) :
    T ⟶ (zariskiFiberModel φ D J a j).left :=
  Scheme.Cover.glueMorphisms ((zariskiFiberCover φ J a hsmall j).pullback₁ c)
    (zariskiTransportLocal φ D J a i j b c h)
    (zariskiTransportLocal_compatible φ D J a i j b c h)

/-- Restriction of the glued transport to each retained target chart. -/
@[reassoc] theorem zariskiTransport_fac {T : Scheme.{u}} (i : 𝒰.index) (j : 𝒱.index)
    (b : T ⟶ (D.obj i).left) (c : T ⟶ (𝒱.obj j).left)
    (h : b ≫ (D.obj i).hom ≫ (𝒰.obj i).hom = c ≫ (𝒱.obj j).hom) (l : J j) :
    pullback.fst c ((φ.fiber j).obj (a j l)).hom ≫
      zariskiTransport φ D J a hsmall i j b c h =
        zariskiTransportLocal φ D J a i j b c h l :=
  Scheme.Cover.ι_glueMorphisms ((zariskiFiberCover φ J a hsmall j).pullback₁ c)
    (zariskiTransportLocal φ D J a i j b c h)
    (zariskiTransportLocal_compatible φ D J a i j b c h) l

/-- Any factorisation of a test point through a retained chart computes the transport. -/
theorem zariskiTransport_on_chart {T T' : Scheme.{u}} (g : T' ⟶ T)
    (i : 𝒰.index) (j : 𝒱.index) (l : J j)
    (b : T ⟶ (D.obj i).left) (c : T ⟶ (𝒱.obj j).left)
    (h : b ≫ (D.obj i).hom ≫ (𝒰.obj i).hom = c ≫ (𝒱.obj j).hom)
    (d : T' ⟶ ((φ.fiber j).obj (a j l)).left)
    (hd : d ≫ ((φ.fiber j).obj (a j l)).hom = g ≫ c) :
    g ≫ zariskiTransport φ D J a hsmall i j b c h =
      zariskiChartPoint φ D J a i j l (g ≫ b) d (by
        simp only [Category.assoc]
        rw [h, reassoc_of% hd]) := by
  let t := pullback.lift g d hd.symm
  have ht := congrArg (fun v ↦ t ≫ v) (zariskiTransport_fac φ D J a hsmall i j b c h l)
  simpa only [t, zariskiTransportLocal, Category.assoc, pullback.lift_fst_assoc,
    zariskiChartPoint_naturality, pullback.lift_fst, pullback.lift_snd] using ht

/-- Glued transport from an original component is natural in the test scheme. -/
theorem zariskiTransport_naturality {T T' : Scheme.{u}} (g : T' ⟶ T)
    (i : 𝒰.index) (j : 𝒱.index) (b : T ⟶ (D.obj i).left) (c : T ⟶ (𝒱.obj j).left)
    (h : b ≫ (D.obj i).hom ≫ (𝒰.obj i).hom = c ≫ (𝒱.obj j).hom) :
    g ≫ zariskiTransport φ D J a hsmall i j b c h =
      zariskiTransport φ D J a hsmall i j (g ≫ b) (g ≫ c)
        (by simpa only [Category.assoc] using congrArg (fun t ↦ g ≫ t) h) := by
  apply Scheme.Cover.hom_ext ((zariskiFiberCover φ J a hsmall j).pullback₁ (g ≫ c))
  intro l
  change pullback.fst _ _ ≫ g ≫ _ = pullback.fst _ _ ≫ _
  rw [← Category.assoc]
  rw [zariskiTransport_on_chart φ D J a hsmall _ i j l b c h (pullback.snd _ _)
    (by rw [Category.assoc]; exact pullback.condition.symm)]
  rw [zariskiTransport_on_chart φ D J a hsmall _ i j l (g ≫ b) (g ≫ c) _
    (pullback.snd _ _) pullback.condition.symm]
  simp only [Category.assoc]

/-- Applying an original descent transition before gluing gives the same transported point. -/
theorem zariskiTransport_comp {T : Scheme.{u}} (i k : 𝒰.index) (j : 𝒱.index)
    (b : T ⟶ (D.obj i).left) (d : T ⟶ (𝒰.obj k).left) (c : T ⟶ (𝒱.obj j).left)
    (hd : b ≫ (D.obj i).hom ≫ (𝒰.obj i).hom = d ≫ (𝒰.obj k).hom)
    (hc : d ≫ (𝒰.obj k).hom = c ≫ (𝒱.obj j).hom) :
    zariskiTransport φ D J a hsmall k j (transport D i k b d hd) c
        (by rw [transport_base_assoc, hc]) =
      zariskiTransport φ D J a hsmall i j b c (hd.trans hc) := by
  apply Scheme.Cover.hom_ext ((zariskiFiberCover φ J a hsmall j).pullback₁ c)
  intro l
  change pullback.fst _ _ ≫ _ = pullback.fst _ _ ≫ _
  rw [zariskiTransport_fac, zariskiTransport_fac]
  simp only [zariskiTransportLocal, zariskiChartPoint, transport_naturality,
    transport_comp]

/-- The original point in a fiber chart lies over the image of that chart in `S`. -/
@[reassoc] theorem zariskiFiberChart_base (j : 𝒱.index) (l : J j) :
    pullback.fst (D.obj (a j l).1).hom ((fiberLocalCover φ).lift j (a j l)) ≫
        (D.obj (a j l).1).hom ≫ (𝒰.obj (a j l).1).hom =
      (glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l ≫
        (zariskiFiberModel φ D J a j).hom ≫ (𝒱.obj j).hom := by
  simp only [zariskiFiberModel, model, Over.mk_hom]
  rw [ι_toBase_assoc]
  change _ = pullback.snd (D.obj (a j l).1).hom
    ((fiberLocalCover φ).lift j (a j l)) ≫ ((φ.fiber j).obj (a j l)).hom ≫ (𝒱.obj j).hom
  rw [pullback.condition_assoc, zariskiFiberLift_base φ j (a j l)]

@[reassoc] theorem zariskiTransport_base {T : Scheme.{u}} (i : 𝒰.index) (j : 𝒱.index)
    (b : T ⟶ (D.obj i).left) (c : T ⟶ (𝒱.obj j).left)
    (h : b ≫ (D.obj i).hom ≫ (𝒰.obj i).hom = c ≫ (𝒱.obj j).hom) :
    zariskiTransport φ D J a hsmall i j b c h ≫ (zariskiFiberModel φ D J a j).hom = c := by
  apply Scheme.Cover.hom_ext ((zariskiFiberCover φ J a hsmall j).pullback₁ c)
  intro l
  change J j at l
  change pullback.fst c ((φ.fiber j).obj (a j l)).hom ≫ _ =
    pullback.fst c ((φ.fiber j).obj (a j l)).hom ≫ c
  rw [zariskiTransport_fac_assoc]
  simp only [zariskiTransportLocal, zariskiChartPoint, zariskiFiberModel, model,
    Over.mk_hom, Category.assoc, ι_toBase, zariskiFiberDatum_obj_hom,
    pullback.lift_snd_assoc]
  exact (pullback.condition (f := c) (g := ((φ.fiber j).obj (a j l)).hom)).symm

/-- On a source chart, use its original component as input for transport to the target fiber. -/
def zariskiTransferLocal {T : Scheme.{u}} (j k : 𝒱.index)
    (b : T ⟶ (zariskiFiberModel φ D J a j).left) (c : T ⟶ (𝒱.obj k).left)
    (h : b ≫ (zariskiFiberModel φ D J a j).hom ≫ (𝒱.obj j).hom =
      c ≫ (𝒱.obj k).hom) (l : J j) :
    pullback b ((glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l) ⟶
      (zariskiFiberModel φ D J a k).left :=
  zariskiTransport φ D J a hsmall (a j l).1 k
    (pullback.snd _ _ ≫ pullback.fst (D.obj (a j l).1).hom
      ((fiberLocalCover φ).lift j (a j l))) (pullback.fst _ _ ≫ c) (by
      simp only [Category.assoc]
      rw [zariskiFiberChart_base, ← pullback.condition_assoc]
      simpa only [Category.assoc] using congrArg (fun t ↦ pullback.fst b
        ((glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l) ≫ t) h)

/-- Equal points of two source charts are related by the original descent transition. -/
theorem zariskiFiberChart_transition {T : Scheme.{u}} (j : 𝒱.index) (l m : J j)
    (b : T ⟶ ((zariskiFiberDatum φ D j).obj (a j l)).left)
    (c : T ⟶ ((zariskiFiberDatum φ D j).obj (a j m)).left)
    (h : b ≫ (glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l =
      c ≫ (glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι m) :
    transport D (a j l).1 (a j m).1
      (b ≫ pullback.fst (D.obj (a j l).1).hom ((fiberLocalCover φ).lift j (a j l)))
      (c ≫ ((zariskiFiberDatum φ D j).obj (a j m)).hom ≫
        (fiberLocalCover φ).lift j (a j m)) (by
          have hb := congrArg (fun t ↦ t ≫
            toBase (subfamily (zariskiFiberDatum φ D j) (a j)) ≫ (𝒱.obj j).hom) h
          simpa only [Category.assoc, ι_toBase, ι_toBase_assoc, zariskiFiberDatum_obj_hom,
            pullback.condition_assoc, zariskiFiberLift_base] using hb) =
      c ≫ pullback.fst (D.obj (a j m).1).hom ((fiberLocalCover φ).lift j (a j m)) := by
  have hf : b ≫ ((zariskiFiberDatum φ D j).obj (a j l)).hom ≫
      ((φ.fiber j).obj (a j l)).hom =
    (c ≫ ((zariskiFiberDatum φ D j).obj (a j m)).hom) ≫ ((φ.fiber j).obj (a j m)).hom := by
    have hb := congrArg (fun t ↦ t ≫ toBase (subfamily (zariskiFiberDatum φ D j) (a j))) h
    simpa only [Category.assoc, ι_toBase, ι_toBase_assoc] using hb
  have ht : transport (zariskiFiberDatum φ D j) (a j l) (a j m) b
      (c ≫ ((zariskiFiberDatum φ D j).obj (a j m)).hom) hf = c := by
    apply (cancel_mono ((glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι m)).mp
    have hg := transport_ι (subfamily (zariskiFiberDatum φ D j) (a j)) l m b
      (c ≫ ((zariskiFiberDatum φ D j).obj (a j m)).hom) hf
    change transport (zariskiFiberDatum φ D j) (a j l) (a j m) b
      (c ≫ ((zariskiFiberDatum φ D j).obj (a j m)).hom) hf ≫ _ = _ at hg
    exact hg.trans h
  have ht' := congrArg (fun t ↦ t ≫
    pullback.fst (D.obj (a j m).1).hom ((fiberLocalCover φ).lift j (a j m))) ht
  erw [zariskiFiber_transport_fst] at ht'
  exact ht'

/-- Agreement on source-chart intersections is the original descent cocycle. -/
theorem zariskiTransferLocal_compatible {T : Scheme.{u}} (j k : 𝒱.index)
    (b : T ⟶ (zariskiFiberModel φ D J a j).left) (c : T ⟶ (𝒱.obj k).left)
    (h : b ≫ (zariskiFiberModel φ D J a j).hom ≫ (𝒱.obj j).hom =
      c ≫ (𝒱.obj k).hom) (l m : J j) :
    pullback.fst
      (pullback.fst b ((glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l))
      (pullback.fst b ((glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι m)) ≫
        zariskiTransferLocal φ D J a hsmall j k b c h l =
    pullback.snd _ _ ≫ zariskiTransferLocal φ D J a hsmall j k b c h m := by
  let f₁ := (glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l
  let f₂ := (glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι m
  let p := pullback.fst b f₁
  let q := pullback.fst b f₂
  let u := pullback.fst p q
  let v := pullback.snd p q
  let x := u ≫ pullback.snd b f₁
  let y := v ≫ pullback.snd b f₂
  have hxy : x ≫ f₁ = y ≫ f₂ := by
    dsimp only [x, y]
    simp only [Category.assoc]
    calc
      _ = u ≫ p ≫ b := by dsimp only [p]; rw [pullback.condition]
      _ = v ≫ q ≫ b := by
        simpa only [u, v, Category.assoc] using
          congrArg (fun t ↦ t ≫ b) (pullback.condition (f := p) (g := q))
      _ = _ := by dsimp only [q]; rw [pullback.condition]
  have he := zariskiFiberChart_transition φ D J a j l m x y hxy
  dsimp only [zariskiTransferLocal]
  rw [zariskiTransport_naturality, zariskiTransport_naturality]
  simp only [← Category.assoc]
  change zariskiTransport φ D J a hsmall (a j l).1 k
      (x ≫ pullback.fst _ _) ((u ≫ p) ≫ c) _ =
    zariskiTransport φ D J a hsmall (a j m).1 k
      (y ≫ pullback.fst _ _) ((v ≫ q) ≫ c) _
  have hpc : (u ≫ p) ≫ c = (v ≫ q) ≫ c :=
    congrArg (fun t ↦ t ≫ c) (pullback.condition (f := p) (g := q))
  dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]
  simp only [hpc, ← he]
  symm
  apply zariskiTransport_comp
  dsimp only [y, q, v, f₂]
  simp only [Category.assoc, zariskiFiberLift_base]
  rw [← ι_toBase_assoc (subfamily (zariskiFiberDatum φ D j) (a j)) m (𝒱.obj j).hom]
  rw [← pullback.condition_assoc]
  simpa only [v, q, f₂, zariskiFiberModel, model, Over.mk_hom, Category.assoc] using
    congrArg (fun t ↦ (v ≫ q) ≫ t) h


/-- Glue the explicit restrictions on the source charts to obtain the cross-fiber transfer. -/
def zariskiTransfer {T : Scheme.{u}} (j k : 𝒱.index)
    (b : T ⟶ (zariskiFiberModel φ D J a j).left) (c : T ⟶ (𝒱.obj k).left)
    (h : b ≫ (zariskiFiberModel φ D J a j).hom ≫ (𝒱.obj j).hom =
      c ≫ (𝒱.obj k).hom) : T ⟶ (zariskiFiberModel φ D J a k).left :=
  Scheme.Cover.glueMorphisms
    ((openCover (subfamily (zariskiFiberDatum φ D j) (a j))).pullback₁ b)
    (zariskiTransferLocal φ D J a hsmall j k b c h)
    (zariskiTransferLocal_compatible φ D J a hsmall j k b c h)

/-- The restriction formula on every retained source chart. Together with
`zariskiTransport_fac` this gives the original datum on each pair of charts. -/
@[reassoc] theorem zariskiTransfer_fac {T : Scheme.{u}} (j k : 𝒱.index)
    (b : T ⟶ (zariskiFiberModel φ D J a j).left) (c : T ⟶ (𝒱.obj k).left)
    (h : b ≫ (zariskiFiberModel φ D J a j).hom ≫ (𝒱.obj j).hom =
      c ≫ (𝒱.obj k).hom) (l : J j) :
    pullback.fst b ((glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l) ≫
      zariskiTransfer φ D J a hsmall j k b c h =
        zariskiTransferLocal φ D J a hsmall j k b c h l :=
  Scheme.Cover.ι_glueMorphisms
    ((openCover (subfamily (zariskiFiberDatum φ D j) (a j))).pullback₁ b)
    (zariskiTransferLocal φ D J a hsmall j k b c h)
    (zariskiTransferLocal_compatible φ D J a hsmall j k b c h) l

@[reassoc] theorem zariskiTransfer_base {T : Scheme.{u}} (j k : 𝒱.index)
    (b : T ⟶ (zariskiFiberModel φ D J a j).left) (c : T ⟶ (𝒱.obj k).left)
    (h : b ≫ (zariskiFiberModel φ D J a j).hom ≫ (𝒱.obj j).hom =
      c ≫ (𝒱.obj k).hom) :
    zariskiTransfer φ D J a hsmall j k b c h ≫ (zariskiFiberModel φ D J a k).hom = c := by
  apply Scheme.Cover.hom_ext
    ((openCover (subfamily (zariskiFiberDatum φ D j) (a j))).pullback₁ b)
  intro l
  change J j at l
  change pullback.fst b ((glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l) ≫ _ =
    pullback.fst b ((glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l) ≫ c
  rw [zariskiTransfer_fac_assoc]
  exact zariskiTransport_base φ D J a hsmall _ _ _ _ _

/-- A factorisation through any retained source chart computes the glued transfer. -/
theorem zariskiTransfer_on_chart {T T' : Scheme.{u}} (g : T' ⟶ T)
    (j k : 𝒱.index) (l : J j)
    (b : T ⟶ (zariskiFiberModel φ D J a j).left) (c : T ⟶ (𝒱.obj k).left)
    (h : b ≫ (zariskiFiberModel φ D J a j).hom ≫ (𝒱.obj j).hom = c ≫ (𝒱.obj k).hom)
    (d : T' ⟶ ((zariskiFiberDatum φ D j).obj (a j l)).left)
    (hd : d ≫ (glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l = g ≫ b) :
    g ≫ zariskiTransfer φ D J a hsmall j k b c h =
      zariskiTransport φ D J a hsmall (a j l).1 k
        (d ≫ pullback.fst (D.obj (a j l).1).hom ((fiberLocalCover φ).lift j (a j l)))
        (g ≫ c) (by
          simp only [Category.assoc]
          rw [zariskiFiberChart_base, reassoc_of% hd]
          simpa only [Category.assoc] using congrArg (fun t ↦ g ≫ t) h) := by
  let t := pullback.lift g d hd.symm
  have ht := congrArg (fun v ↦ t ≫ v) (zariskiTransfer_fac φ D J a hsmall j k b c h l)
  simpa only [t, zariskiTransferLocal, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
    zariskiTransport_naturality, pullback.lift_fst, pullback.lift_snd] using ht

/-- The cross-fiber transfer is natural in the test scheme. -/
theorem zariskiTransfer_naturality {T T' : Scheme.{u}} (g : T' ⟶ T) (j k : 𝒱.index)
    (b : T ⟶ (zariskiFiberModel φ D J a j).left) (c : T ⟶ (𝒱.obj k).left)
    (h : b ≫ (zariskiFiberModel φ D J a j).hom ≫ (𝒱.obj j).hom = c ≫ (𝒱.obj k).hom) :
    g ≫ zariskiTransfer φ D J a hsmall j k b c h =
      zariskiTransfer φ D J a hsmall j k (g ≫ b) (g ≫ c)
        (by simpa only [Category.assoc] using congrArg (fun t ↦ g ≫ t) h) := by
  apply Scheme.Cover.hom_ext
    ((openCover (subfamily (zariskiFiberDatum φ D j) (a j))).pullback₁ (g ≫ b))
  intro l
  change J j at l
  change pullback.fst (g ≫ b) ((glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l) ≫
      g ≫ _ =
    pullback.fst (g ≫ b) ((glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l) ≫ _
  rw [← Category.assoc]
  rw [zariskiTransfer_on_chart φ D J a hsmall _ j k l b c h (pullback.snd _ _)
    (by rw [Category.assoc]; exact pullback.condition.symm)]
  rw [zariskiTransfer_on_chart φ D J a hsmall _ j k l (g ≫ b) (g ≫ c) _
    (pullback.snd _ _) pullback.condition.symm]
  simp only [Category.assoc]

/-- A point already in a retained chart is unchanged by transport to that same chart. -/
theorem zariskiChartPoint_self {T : Scheme.{u}} (j : 𝒱.index) (l : J j)
    (d : T ⟶ ((zariskiFiberDatum φ D j).obj (a j l)).left) :
    zariskiChartPoint φ D J a (a j l).1 j l
      (d ≫ pullback.fst (D.obj (a j l).1).hom ((fiberLocalCover φ).lift j (a j l)))
      (d ≫ ((zariskiFiberDatum φ D j).obj (a j l)).hom) (by
        simp only [Category.assoc, zariskiFiberDatum_obj_hom, pullback.condition_assoc,
          zariskiFiberLift_base]) =
      d ≫ (glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l := by
  unfold zariskiChartPoint
  have hc : (d ≫ ((zariskiFiberDatum φ D j).obj (a j l)).hom) ≫
      (fiberLocalCover φ).lift j (a j l) =
    (d ≫ pullback.fst (D.obj (a j l).1).hom ((fiberLocalCover φ).lift j (a j l))) ≫
      (D.obj (a j l).1).hom := by
    simp only [zariskiFiberDatum_obj_hom, Category.assoc, pullback.condition]
  simp only [hc, transport_self]
  congr 1
  apply pullback.hom_ext <;> simp [zariskiFiberDatum_obj_hom]

/-- Original-component transport recovers the displayed embedding of a retained chart. -/
theorem zariskiTransport_chart_self {T : Scheme.{u}} (j : 𝒱.index) (l : J j)
    (d : T ⟶ ((zariskiFiberDatum φ D j).obj (a j l)).left) :
    zariskiTransport φ D J a hsmall (a j l).1 j
      (d ≫ pullback.fst (D.obj (a j l).1).hom ((fiberLocalCover φ).lift j (a j l)))
      (d ≫ ((zariskiFiberDatum φ D j).obj (a j l)).hom ≫ ((φ.fiber j).obj (a j l)).hom)
      (by simp only [Category.assoc, zariskiFiberDatum_obj_hom,
        pullback.condition_assoc, zariskiFiberLift_base]) =
      d ≫ (glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l := by
  have he := zariskiTransport_on_chart φ D J a hsmall (𝟙 T) (a j l).1 j l
    (d ≫ pullback.fst (D.obj (a j l).1).hom ((fiberLocalCover φ).lift j (a j l)))
    (d ≫ ((zariskiFiberDatum φ D j).obj (a j l)).hom ≫ ((φ.fiber j).obj (a j l)).hom)
    (by simp only [Category.assoc, zariskiFiberDatum_obj_hom,
      pullback.condition_assoc, zariskiFiberLift_base])
    (d ≫ ((zariskiFiberDatum φ D j).obj (a j l)).hom) (by simp)
  simpa only [Category.id_comp, zariskiChartPoint_self] using he

/-- The diagonal transfer fixes each point of a fiber model. -/
theorem zariskiTransfer_self {T : Scheme.{u}} (j : 𝒱.index)
    (b : T ⟶ (zariskiFiberModel φ D J a j).left) :
    zariskiTransfer φ D J a hsmall j j b (b ≫ (zariskiFiberModel φ D J a j).hom)
      (by simp only [Category.assoc]) = b := by
  apply Scheme.Cover.hom_ext
    ((openCover (subfamily (zariskiFiberDatum φ D j) (a j))).pullback₁ b)
  intro l
  change J j at l
  change pullback.fst b ((glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l) ≫ _ =
    pullback.fst b ((glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l) ≫ b
  rw [zariskiTransfer_on_chart φ D J a hsmall _ j j l _ _ _
    (pullback.snd _ _) pullback.condition.symm]
  have hc : pullback.fst b ((glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l) ≫
      (b ≫ (zariskiFiberModel φ D J a j).hom) =
    (pullback.snd b ((glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l) ≫
      ((zariskiFiberDatum φ D j).obj (a j l)).hom) ≫ ((φ.fiber j).obj (a j l)).hom := by
    simp only [zariskiFiberModel, model, Over.mk_hom]
    rw [← Category.assoc, pullback.condition, Category.assoc, ι_toBase]
    simp only [Category.assoc]
  simp only [hc, Category.assoc, zariskiTransport_chart_self]
  exact (pullback.condition (f := b)
    (g := (glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l)).symm

/-- Transporting an original point into an intermediate fiber, then into a third fiber,
is the direct original transport. This is checked on the intermediate source cover. -/
theorem zariskiTransfer_transport {T : Scheme.{u}} (i : 𝒰.index) (j k : 𝒱.index)
    (b : T ⟶ (D.obj i).left) (c : T ⟶ (𝒱.obj j).left) (d : T ⟶ (𝒱.obj k).left)
    (hc : b ≫ (D.obj i).hom ≫ (𝒰.obj i).hom = c ≫ (𝒱.obj j).hom)
    (hd : c ≫ (𝒱.obj j).hom = d ≫ (𝒱.obj k).hom) :
    zariskiTransfer φ D J a hsmall j k (zariskiTransport φ D J a hsmall i j b c hc) d
        (by rw [zariskiTransport_base_assoc]; exact hd) =
      zariskiTransport φ D J a hsmall i k b d (hc.trans hd) := by
  apply Scheme.Cover.hom_ext ((zariskiFiberCover φ J a hsmall j).pullback₁ c)
  intro l
  change J j at l
  let g := pullback.fst c ((φ.fiber j).obj (a j l)).hom
  let t := pullback.snd c ((φ.fiber j).obj (a j l)).hom
  have h₀ : (g ≫ b) ≫ (D.obj i).hom ≫ (𝒰.obj i).hom =
      (t ≫ (fiberLocalCover φ).lift j (a j l)) ≫ (𝒰.obj (a j l).1).hom := by
    simp only [Category.assoc, zariskiFiberLift_base, g, t]
    rw [hc, pullback.condition_assoc]
  let w := pullback.lift (transport D i (a j l).1 (g ≫ b)
    (t ≫ (fiberLocalCover φ).lift j (a j l)) h₀) t (transport_base D _ _ _ _ _)
  have hw : w ≫ (glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l =
      g ≫ zariskiTransport φ D J a hsmall i j b c hc := by
    symm
    change pullback.fst c ((φ.fiber j).obj (a j l)).hom ≫ _ = _
    rw [zariskiTransport_fac]
    rfl
  have hl : (t ≫ (fiberLocalCover φ).lift j (a j l)) ≫ (𝒰.obj (a j l).1).hom =
      (g ≫ d) ≫ (𝒱.obj k).hom := by
    simp only [Category.assoc, zariskiFiberLift_base, t, g]
    rw [← pullback.condition_assoc]
    simpa only [Category.assoc] using congrArg (fun v ↦ pullback.fst c
      ((φ.fiber j).obj (a j l)).hom ≫ v) hd
  change g ≫ _ = g ≫ _
  rw [zariskiTransfer_on_chart φ D J a hsmall g j k l _ d _ w hw]
  simpa only [w, pullback.lift_fst, zariskiTransport_naturality] using
    zariskiTransport_comp φ D J a hsmall i (a j l).1 k (g ≫ b)
      (t ≫ (fiberLocalCover φ).lift j (a j l)) (g ≫ d) h₀ hl

/-- The generalized cross-fiber transfers satisfy the cocycle. -/
theorem zariskiTransfer_comp {T : Scheme.{u}} (j k l : 𝒱.index)
    (b : T ⟶ (zariskiFiberModel φ D J a j).left)
    (c : T ⟶ (𝒱.obj k).left) (d : T ⟶ (𝒱.obj l).left)
    (hc : b ≫ (zariskiFiberModel φ D J a j).hom ≫ (𝒱.obj j).hom = c ≫ (𝒱.obj k).hom)
    (hd : c ≫ (𝒱.obj k).hom = d ≫ (𝒱.obj l).hom) :
    zariskiTransfer φ D J a hsmall k l (zariskiTransfer φ D J a hsmall j k b c hc) d
        (by rw [zariskiTransfer_base_assoc]; exact hd) =
      zariskiTransfer φ D J a hsmall j l b d (hc.trans hd) := by
  apply Scheme.Cover.hom_ext
    ((openCover (subfamily (zariskiFiberDatum φ D j) (a j))).pullback₁ b)
  intro n
  change J j at n
  let g := pullback.fst b ((glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι n)
  let t := pullback.snd b ((glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι n)
  have h₀ : (t ≫ pullback.fst (D.obj (a j n).1).hom ((fiberLocalCover φ).lift j (a j n))) ≫
      (D.obj (a j n).1).hom ≫ (𝒰.obj (a j n).1).hom = (g ≫ c) ≫ (𝒱.obj k).hom := by
    simp only [Category.assoc, zariskiFiberChart_base, t, g]
    rw [← pullback.condition_assoc]
    simpa only [Category.assoc] using congrArg (fun v ↦ pullback.fst b
      ((glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι n) ≫ v) hc
  have hjk := zariskiTransfer_on_chart φ D J a hsmall g j k n b c hc t pullback.condition.symm
  have hjl := zariskiTransfer_on_chart φ D J a hsmall g j l n b d (hc.trans hd) t
    pullback.condition.symm
  change g ≫ _ = g ≫ _
  rw [zariskiTransfer_naturality]
  simp only [hjk, hjl]
  exact zariskiTransfer_transport φ D J a hsmall (a j n).1 k l
    (t ≫ pullback.fst _ _) (g ≫ c) (g ≫ d) h₀
    (by simpa only [Category.assoc] using congrArg (fun v ↦ g ≫ v) hd)

/-- Cross-fiber transition over any test scheme; the test-scheme coordinate is unchanged. -/
def zariskiTransferHom {T : Scheme.{u}} (q : T ⟶ S) {j k : 𝒱.index}
    (b : T ⟶ (𝒱.obj j).left) (c : T ⟶ (𝒱.obj k).left)
    (hb : b ≫ (𝒱.obj j).hom = q) (hc : c ≫ (𝒱.obj k).hom = q) :
    (Over.pullback b).obj (zariskiFiberModel φ D J a j) ⟶
      (Over.pullback c).obj (zariskiFiberModel φ D J a k) :=
  Over.homMk (pullback.lift
    (zariskiTransfer φ D J a hsmall j k (pullback.fst _ _)
      (pullback.snd _ _ ≫ c) (by
        rw [← Category.assoc, pullback.condition, Category.assoc, Category.assoc, hb, hc]))
    (pullback.snd _ _) (by rw [zariskiTransfer_base])) (by simp)

/-- The first coordinate of the transition is exactly the displayed glued transfer. -/
@[reassoc] theorem zariskiTransferHom_fst {T : Scheme.{u}} (q : T ⟶ S) {j k : 𝒱.index}
    (b : T ⟶ (𝒱.obj j).left) (c : T ⟶ (𝒱.obj k).left)
    (hb : b ≫ (𝒱.obj j).hom = q) (hc : c ≫ (𝒱.obj k).hom = q) :
    (zariskiTransferHom φ D J a hsmall q b c hb hc).left ≫
        pullback.fst (zariskiFiberModel φ D J a k).hom c =
      zariskiTransfer φ D J a hsmall j k (pullback.fst _ _) (pullback.snd _ _ ≫ c) (by
        rw [← Category.assoc, pullback.condition, Category.assoc, Category.assoc, hb, hc]) :=
  pullback.lift_fst _ _ _

/-- Naturality of the glued cross-fiber maps in the test scheme. -/
theorem zariskiTransferHom_pullHom {T T' : Scheme.{u}} (g : T' ⟶ T)
    (q : T ⟶ S) (q' : T' ⟶ S) (hq : g ≫ q = q') {j k : 𝒱.index}
    (b : T ⟶ (𝒱.obj j).left) (c : T ⟶ (𝒱.obj k).left)
    (hb : b ≫ (𝒱.obj j).hom = q) (hc : c ≫ (𝒱.obj k).hom = q)
    (gb : T' ⟶ (𝒱.obj j).left) (gc : T' ⟶ (𝒱.obj k).left)
    (hgb : g ≫ b = gb) (hgc : g ≫ c = gc) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom
      (F := Scheme.overPseudofunctor)
      (zariskiTransferHom φ D J a hsmall q b c hb hc) g gb gc hgb hgc =
    zariskiTransferHom φ D J a hsmall q' gb gc
      (by rw [← hgb, Category.assoc, hb, hq])
      (by rw [← hgc, Category.assoc, hc, hq]) := by
  subst q' gb gc
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, Pseudofunctor.mapComp',
      Scheme.overPseudofunctor, Over.pullbackComp, zariskiTransferHom,
      zariskiTransfer_naturality, Category.assoc]
  · simp [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, Pseudofunctor.mapComp',
      Scheme.overPseudofunctor, Over.pullbackComp, zariskiTransferHom, Category.assoc]

/-- The diagonal transfer is the identity. -/
theorem zariskiTransferHom_self {T : Scheme.{u}} (q : T ⟶ S) {j : 𝒱.index}
    (b : T ⟶ (𝒱.obj j).left) (hb : b ≫ (𝒱.obj j).hom = q) :
    zariskiTransferHom φ D J a hsmall q b b hb hb = 𝟙 _ := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simpa only [zariskiTransferHom, Over.homMk_left, pullback.lift_fst, Over.id_left,
      Category.id_comp, pullback.condition] using
      zariskiTransfer_self φ D J a hsmall j (pullback.fst (zariskiFiberModel φ D J a j).hom b)
  · simp [zariskiTransferHom]

/-- The three cross-fiber transfers satisfy the original cocycle. -/
theorem zariskiTransferHom_comp {T : Scheme.{u}} (q : T ⟶ S) {j k l : 𝒱.index}
    (b : T ⟶ (𝒱.obj j).left) (c : T ⟶ (𝒱.obj k).left) (d : T ⟶ (𝒱.obj l).left)
    (hb : b ≫ (𝒱.obj j).hom = q) (hc : c ≫ (𝒱.obj k).hom = q)
    (hd : d ≫ (𝒱.obj l).hom = q) :
    zariskiTransferHom φ D J a hsmall q b c hb hc ≫
      zariskiTransferHom φ D J a hsmall q c d hc hd =
    zariskiTransferHom φ D J a hsmall q b d hb hd := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp [zariskiTransferHom, Category.assoc, zariskiTransfer_naturality,
      zariskiTransfer_comp, hc, hd]
  · simp [zariskiTransferHom, Category.assoc]

/-- The target-family datum with its explicit fiber objects and cross-fiber morphisms. -/
def zariskiDescendedDatum :
    DescentData (fun j ↦ (𝒱.obj j).left) (fun j ↦ (𝒱.obj j).hom) where
  obj := zariskiFiberModel φ D J a
  hom _ q _ _ b c hb hc := zariskiTransferHom φ D J a hsmall q b c hb hc
  pullHom_hom _ _ g q q' hq _ _ b c hb hc gb gc hgb hgc :=
    zariskiTransferHom_pullHom φ D J a hsmall g q q' hq b c hb hc gb gc hgb hgc
  hom_self _ q _ b hb := zariskiTransferHom_self φ D J a hsmall q b hb
  hom_comp _ q _ _ _ b c d hb hc hd :=
    zariskiTransferHom_comp φ D J a hsmall q b c d hb hc hd

/-- Both maps are explicit glued transfers; the inverse uses the reversed original transition. -/
def zariskiTransferIso {T : Scheme.{u}} (q : T ⟶ S) {j k : 𝒱.index}
    (b : T ⟶ (𝒱.obj j).left) (c : T ⟶ (𝒱.obj k).left)
    (hb : b ≫ (𝒱.obj j).hom = q) (hc : c ≫ (𝒱.obj k).hom = q) :
    (Over.pullback b).obj (zariskiFiberModel φ D J a j) ≅
      (Over.pullback c).obj (zariskiFiberModel φ D J a k) :=
  (zariskiDescendedDatum φ D J a hsmall).iso q b c hb hc

/-- The actual cross-fiber isomorphism `Y j ×[S] V k ≅ V j ×[S] Y k`.
Pullback pasting and symmetry only change the displayed presentations; the middle maps
are the two explicitly glued transfers. -/
def zariskiCrossFiberIso (j k : 𝒱.index) :
    pullback ((zariskiFiberModel φ D J a j).hom ≫ (𝒱.obj j).hom) (𝒱.obj k).hom ≅
      pullback (𝒱.obj j).hom ((zariskiFiberModel φ D J a k).hom ≫ (𝒱.obj k).hom) :=
  (pullbackRightPullbackFstIso (𝒱.obj j).hom (𝒱.obj k).hom
    (zariskiFiberModel φ D J a j).hom).symm ≪≫
  (Over.forget (pullback (𝒱.obj j).hom (𝒱.obj k).hom)).mapIso
    (zariskiTransferIso φ D J a hsmall
      (pullback.fst (𝒱.obj j).hom (𝒱.obj k).hom ≫ (𝒱.obj j).hom)
      (pullback.fst (𝒱.obj j).hom (𝒱.obj k).hom)
      (pullback.snd (𝒱.obj j).hom (𝒱.obj k).hom) rfl pullback.condition.symm) ≪≫
  pullbackSymmetry (zariskiFiberModel φ D J a k).hom
    (pullback.snd (𝒱.obj j).hom (𝒱.obj k).hom) ≪≫
  pullbackLeftPullbackSndIso (𝒱.obj j).hom (𝒱.obj k).hom
    (zariskiFiberModel φ D J a k).hom

/-- In the product presentation of the source, the second coordinate is the glued transfer. -/
@[reassoc] theorem zariskiCrossFiberIso_hom_snd (j k : 𝒱.index) :
    (zariskiCrossFiberIso φ D J a hsmall j k).hom ≫
        pullback.snd (𝒱.obj j).hom
          ((zariskiFiberModel φ D J a k).hom ≫ (𝒱.obj k).hom) =
      zariskiTransfer φ D J a hsmall j k
        (pullback.fst ((zariskiFiberModel φ D J a j).hom ≫ (𝒱.obj j).hom) (𝒱.obj k).hom)
        (pullback.snd ((zariskiFiberModel φ D J a j).hom ≫ (𝒱.obj j).hom) (𝒱.obj k).hom)
        (by simpa only [Category.assoc] using
          (pullback.condition (f := (zariskiFiberModel φ D J a j).hom ≫ (𝒱.obj j).hom)
            (g := (𝒱.obj k).hom))) := by
  simp [zariskiCrossFiberIso, zariskiTransferIso, zariskiDescendedDatum,
    Pseudofunctor.DescentData.iso_hom, zariskiTransferHom,
    zariskiTransfer_naturality, Category.assoc]

/-- The other coordinate of the product comparison is the original map to `V j`. -/
@[reassoc] theorem zariskiCrossFiberIso_hom_fst (j k : 𝒱.index) :
    (zariskiCrossFiberIso φ D J a hsmall j k).hom ≫
        pullback.fst (𝒱.obj j).hom
          ((zariskiFiberModel φ D J a k).hom ≫ (𝒱.obj k).hom) =
      pullback.fst ((zariskiFiberModel φ D J a j).hom ≫ (𝒱.obj j).hom) (𝒱.obj k).hom ≫
        (zariskiFiberModel φ D J a j).hom := by
  simp [zariskiCrossFiberIso, zariskiTransferIso, zariskiDescendedDatum,
    Pseudofunctor.DescentData.iso_hom, zariskiTransferHom, Category.assoc]

/-- The comparison of an arbitrary fiber member is the gluing of original transport. -/
theorem zariskiFiberComparison_transport {T : Scheme.{u}} (j : 𝒱.index)
    (i : (φ.fiber j).index) (b : T ⟶ ((zariskiFiberDatum φ D j).obj i).left) :
    b ≫ (zariskiFiberComparison φ D J a r hr j i).hom.left ≫
        pullback.fst (zariskiFiberModel φ D J a j).hom ((φ.fiber j).obj i).hom =
      zariskiTransport φ D J a hsmall i.1 j
        (b ≫ pullback.fst (D.obj i.1).hom ((fiberLocalCover φ).lift j i))
        (b ≫ ((zariskiFiberDatum φ D j).obj i).hom ≫ ((φ.fiber j).obj i).hom)
        (by simp only [Category.assoc, zariskiFiberDatum_obj_hom,
          pullback.condition_assoc, zariskiFiberLift_base]) := by
  let l := r j i
  let g := Scheme.zariskiRepresentativeLift
    (fun i ↦ ((φ.fiber j).obj i).hom) (a j) (r j) (hr j) i
  have hg : g ≫ ((φ.fiber j).obj (a j l)).hom = ((φ.fiber j).obj i).hom :=
    Scheme.zariskiRepresentativeLift_fac _ _ _ _ _
  let d := b ≫ ((zariskiFiberDatum φ D j).obj i).hom ≫ g
  have hd : d ≫ ((φ.fiber j).obj (a j l)).hom =
      b ≫ ((zariskiFiberDatum φ D j).obj i).hom ≫ ((φ.fiber j).obj i).hom := by
    simp only [d, Category.assoc, hg]
  have hbd : b ≫ ((zariskiFiberDatum φ D j).obj i).hom ≫ ((φ.fiber j).obj i).hom =
      d ≫ ((φ.fiber j).obj (a j l)).hom := hd.symm
  have he := originalRestrictionIso_hom_fst (zariskiFiberDatum φ D j)
    (a j) (r j) (hr j) i l g hg
  have ht := zariskiTransport_on_chart φ D J a hsmall (𝟙 T) i.1 j l
    (b ≫ pullback.fst (D.obj i.1).hom ((fiberLocalCover φ).lift j i))
    (b ≫ ((zariskiFiberDatum φ D j).obj i).hom ≫ ((φ.fiber j).obj i).hom)
    (by simp only [Category.assoc, zariskiFiberDatum_obj_hom,
      pullback.condition_assoc, zariskiFiberLift_base]) d (by simpa using hd)
  calc
    _ = transport (zariskiFiberDatum φ D j) i (a j l) b d hbd ≫
        (glueData (subfamily (zariskiFiberDatum φ D j) (a j))).ι l := by
      have hn := congrArg (fun v ↦ b ≫ v) he
      simp only [← Category.assoc] at hn
      rw [transport_naturality] at hn
      simpa only [zariskiFiberComparison, Category.assoc,
        Category.comp_id, d, zariskiFiberModel, model, Over.mk_hom] using hn
    _ = zariskiChartPoint φ D J a i.1 j l
        (b ≫ pullback.fst (D.obj i.1).hom ((fiberLocalCover φ).lift j i)) d (by
          have hv := congrArg (fun v ↦ v ≫ (𝒱.obj j).hom) hbd
          simpa only [Category.assoc, zariskiFiberLift_base, pullback.condition_assoc,
            zariskiFiberDatum_obj_hom] using hv) := by
      unfold zariskiChartPoint
      congr 1
      apply pullback.hom_ext
      · dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]
        simpa only [pullback.lift_fst] using zariskiFiber_transport_fst φ D j i (a j l) b d hbd
      · dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]
        simpa only [pullback.lift_snd, zariskiFiberDatum_obj_hom] using transport_base (zariskiFiberDatum φ D j) i (a j l) b d hbd
    _ = _ := by simpa only [Category.id_comp] using ht.symm

/-- The component comparison uses the explicit graph isomorphism for identity pullback,
followed by the comparison of the original (possibly non-retained) fiber member. -/
def zariskiOriginalComparison (i : 𝒰.index) :
    (show Over (𝒰.obj i).left from D.obj i) ≅ (Over.pullback (φ.f i).left).obj
      ((zariskiDescendedDatum φ D J a hsmall).obj (φ.α i)) :=
  Over.isoMk
    ((Over.forget (𝒰.obj i).left).mapIso (identityRestrictionIso (D.obj i)) ≪≫
      (Over.forget (𝒰.obj i).left).mapIso
        (zariskiFiberComparison φ D J a r hr (φ.α i) ⟨i, rfl⟩)) (by
      simp only [Iso.trans_hom, Functor.mapIso_hom, Over.forget_map, Category.assoc]
      have hw := Over.w (zariskiFiberComparison φ D J a r hr (φ.α i) ⟨i, rfl⟩).hom
      change (zariskiFiberComparison φ D J a r hr (φ.α i) ⟨i, rfl⟩).hom.left ≫
          pullback.snd (zariskiFiberModel φ D J a (φ.α i)).hom (φ.f i).left =
        pullback.snd (D.obj i).hom (𝟙 _) at hw
      change (identityRestrictionIso (D.obj i)).hom.left ≫
          (zariskiFiberComparison φ D J a r hr (φ.α i) ⟨i, rfl⟩).hom.left ≫
            pullback.snd (zariskiFiberModel φ D J a (φ.α i)).hom (φ.f i).left = _
      rw [hw]
      exact Over.w (identityRestrictionIso (D.obj i)).hom)

/-- The underlying comparison map is the displayed composition of the two canonical maps. -/
theorem zariskiOriginalComparison_hom_left (i : 𝒰.index) :
    (zariskiOriginalComparison φ D J a r hr hsmall i).hom.left =
      (identityRestrictionIso (D.obj i)).hom.left ≫
        (zariskiFiberComparison φ D J a r hr (φ.α i) ⟨i, rfl⟩).hom.left := by
  simp only [zariskiOriginalComparison, Over.isoMk_hom_left, Iso.trans_hom,
    Functor.mapIso_hom, Over.forget_map]

/-- The original component comparison has the prescribed gluing formula. -/
@[reassoc] theorem zariskiOriginalComparison_fst (i : 𝒰.index) :
    (zariskiOriginalComparison φ D J a r hr hsmall i).hom.left ≫
        pullback.fst (zariskiFiberModel φ D J a (φ.α i)).hom (φ.f i).left =
      zariskiTransport φ D J a hsmall i (φ.α i) (𝟙 _)
        ((D.obj i).hom ≫ (φ.f i).left) (by
          simp only [Category.id_comp]
          simpa only [Category.assoc, Category.comp_id] using
            congrArg (fun v ↦ (D.obj i).hom ≫ v)
              (SemiRepresentableFamily.Over.Hom.map_hom (𝟙 S) φ i).symm) := by
  simp only [zariskiOriginalComparison_hom_left, Category.assoc]
  have he := zariskiFiberComparison_transport φ D J a r hr hsmall (φ.α i)
    ⟨i, rfl⟩ (identityRestrictionIso (D.obj i)).hom.left
  change (identityRestrictionIso (D.obj i)).hom.left ≫
      (zariskiFiberComparison φ D J a r hr (φ.α i) ⟨i, rfl⟩).hom.left ≫
        pullback.fst (zariskiFiberModel φ D J a (φ.α i)).hom (φ.f i).left =
    zariskiTransport φ D J a hsmall i (φ.α i)
      ((identityRestrictionIso (D.obj i)).hom.left ≫ pullback.fst (D.obj i).hom (𝟙 _))
      ((identityRestrictionIso (D.obj i)).hom.left ≫ pullback.snd (D.obj i).hom (𝟙 _) ≫
        (φ.f i).left) _ at he
  simpa only [identityRestrictionIso, Over.homMk_left,
    pullback.lift_fst, pullback.lift_snd_assoc] using he

/-- Evaluation of the component comparison on any generalized point. -/
theorem zariskiOriginalComparison_point {T : Scheme.{u}} (i : 𝒰.index)
    (b : T ⟶ (D.obj i).left) :
    b ≫ (zariskiOriginalComparison φ D J a r hr hsmall i).hom.left ≫
        pullback.fst (zariskiFiberModel φ D J a (φ.α i)).hom (φ.f i).left =
      zariskiTransport φ D J a hsmall i (φ.α i) b
        (b ≫ (D.obj i).hom ≫ (φ.f i).left) (by
          simpa only [Category.assoc, Category.comp_id] using
            congrArg (fun v ↦ b ≫ (D.obj i).hom ≫ v)
              (SemiRepresentableFamily.Over.Hom.map_hom (𝟙 S) φ i).symm) := by
  rw [zariskiOriginalComparison_fst, zariskiTransport_naturality]
  simp only [Category.comp_id, Category.assoc]

/-- Cross-fiber transfer on an original component is its original transported point. -/
theorem zariskiOriginalComparison_transfer {T : Scheme.{u}} (i : 𝒰.index) (k : 𝒱.index)
    (b : T ⟶ (D.obj i).left) (c : T ⟶ (𝒱.obj k).left)
    (h : b ≫ (D.obj i).hom ≫ (𝒰.obj i).hom = c ≫ (𝒱.obj k).hom) :
    zariskiTransfer φ D J a hsmall (φ.α i) k
      (b ≫ (zariskiOriginalComparison φ D J a r hr hsmall i).hom.left ≫
        pullback.fst (zariskiFiberModel φ D J a (φ.α i)).hom (φ.f i).left)
      c (by
        have hw : (zariskiOriginalComparison φ D J a r hr hsmall i).hom.left ≫
            pullback.snd (zariskiFiberModel φ D J a (φ.α i)).hom (φ.f i).left =
              (D.obj i).hom := Over.w _
        dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op] at hw ⊢
        simp only [Category.assoc, pullback.condition_assoc]
        rw [reassoc_of% hw]
        simpa only [Category.assoc,
          SemiRepresentableFamily.Over.Hom.map_hom (𝟙 S) φ i,
          Category.comp_id] using h) =
      zariskiTransport φ D J a hsmall i k b c h := by
  simp only [zariskiOriginalComparison_point]
  exact zariskiTransfer_transport φ D J a hsmall i (φ.α i) k b
    (b ≫ (D.obj i).hom ≫ (φ.f i).left) c _ (by
      simpa only [Category.assoc,
        SemiRepresentableFamily.Over.Hom.map_hom (𝟙 S) φ i,
        Category.comp_id] using h)

/-- Projection formula for the pulled-back, explicitly glued datum. -/
@[reassoc] theorem zariskiDescendedPullback_hom_fst {T : Scheme.{u}} (q : T ⟶ S)
    {i k : 𝒰.index} (b : T ⟶ (𝒰.obj i).left) (c : T ⟶ (𝒰.obj k).left)
    (hb : b ≫ (𝒰.obj i).hom = q) (hc : c ≫ (𝒰.obj k).hom = q) :
    (((functorOfHom φ).obj (zariskiDescendedDatum φ D J a hsmall)).hom q b c hb hc).left ≫
        pullback.fst _ _ ≫
          pullback.fst (zariskiFiberModel φ D J a (φ.α k)).hom (φ.f k).left =
      zariskiTransfer φ D J a hsmall (φ.α i) (φ.α k)
        (pullback.fst (pullback.snd (zariskiFiberModel φ D J a (φ.α i)).hom
            (φ.f i).left) b ≫
          pullback.fst (zariskiFiberModel φ D J a (φ.α i)).hom (φ.f i).left)
        (pullback.snd (pullback.snd (zariskiFiberModel φ D J a (φ.α i)).hom
            (φ.f i).left) b ≫ c ≫ (φ.f k).left) (by
          simp only [Category.assoc, pullback.condition_assoc,
            SemiRepresentableFamily.Over.Hom.map_hom (𝟙 S) φ i,
            SemiRepresentableFamily.Over.Hom.map_hom (𝟙 S) φ k,
            Category.comp_id, hb, hc]) := by
  change (Pseudofunctor.DescentData.pullFunctorObjHom
    (F := Scheme.overPseudofunctor)
    (f := fun j : 𝒱.index ↦ (𝒱.obj j).hom) (p := 𝟙 S)
    (f' := fun i : 𝒰.index ↦ (𝒰.obj i).hom)
    (α := φ.α) (p' := fun i ↦ (φ.f i).left)
    (SemiRepresentableFamily.Over.Hom.map_hom (𝟙 S) φ)
    (zariskiDescendedDatum φ D J a hsmall) q b c hb hc).left ≫
      pullback.fst (pullback.snd (zariskiFiberModel φ D J a (φ.α k)).hom (φ.f k).left) c ≫
        pullback.fst (zariskiFiberModel φ D J a (φ.α k)).hom (φ.f k).left = _
  erw [pullFunctorHom_fst
    (f := fun j : 𝒱.index ↦ (𝒱.obj j).hom)
    (f' := fun i : 𝒰.index ↦ (𝒰.obj i).hom)
    (a := φ.α) (g := fun i ↦ (φ.f i).left)
    (SemiRepresentableFamily.Over.Hom.map_hom (𝟙 S) φ)
    (zariskiDescendedDatum φ D J a hsmall) q b c hb hc]
  dsimp only [zariskiDescendedDatum, Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]
  rw [zariskiTransferHom_fst, zariskiTransfer_naturality]
  simp only [pullback.lift_fst, pullback.lift_snd,
    pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc]

/-- Original transitions followed by component comparisons have the direct gluing formula. -/
theorem zariskiOriginalComparison_hom_transport {T : Scheme.{u}} (q : T ⟶ S)
    {i k : 𝒰.index} (b : T ⟶ (𝒰.obj i).left) (c : T ⟶ (𝒰.obj k).left)
    (hb : b ≫ (𝒰.obj i).hom = q) (hc : c ≫ (𝒰.obj k).hom = q) :
    (D.hom q b c hb hc).left ≫ pullback.fst (D.obj k).hom c ≫
        (zariskiOriginalComparison φ D J a r hr hsmall k).hom.left ≫
          pullback.fst (zariskiFiberModel φ D J a (φ.α k)).hom (φ.f k).left =
      zariskiTransport φ D J a hsmall i (φ.α k)
        (pullback.fst (D.obj i).hom b) (pullback.snd (D.obj i).hom b ≫ c ≫ (φ.f k).left)
        (by
          rw [pullback.condition_assoc]
          simp only [Category.assoc,
            SemiRepresentableFamily.Over.Hom.map_hom (𝟙 S) φ k,
            Category.comp_id, hb, hc]) := by
  have hw : (D.hom q b c hb hc).left ≫ pullback.snd (D.obj k).hom c =
      pullback.snd (D.obj i).hom b := Over.w _
  have hc' : ((D.hom q b c hb hc).left ≫ pullback.fst (D.obj k).hom c) ≫
        (D.obj k).hom ≫ (φ.f k).left =
      pullback.snd (D.obj i).hom b ≫ c ≫ (φ.f k).left := by
    simp only [Category.assoc, pullback.condition_assoc, reassoc_of% hw]
  simp only [Category.assoc] at hc'
  have hh := hom_transport D q b c hb hc
  dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op] at hh
  have hp := zariskiOriginalComparison_point φ D J a r hr hsmall k
    ((D.hom q b c hb hc).left ≫ pullback.fst (D.obj k).hom c)
  have hd : pullback.fst (D.obj i).hom b ≫ (D.obj i).hom ≫ (𝒰.obj i).hom =
      (pullback.snd (D.obj i).hom b ≫ c) ≫ (𝒰.obj k).hom := by
    simp only [Category.assoc, pullback.condition_assoc, hb, hc]
  have ht := zariskiTransport_comp φ D J a hsmall i k (φ.α k)
    (pullback.fst (D.obj i).hom b) (pullback.snd (D.obj i).hom b ≫ c)
    (pullback.snd (D.obj i).hom b ≫ c ≫ (φ.f k).left) hd (by
      simp only [Category.assoc,
        SemiRepresentableFamily.Over.Hom.map_hom (𝟙 S) φ k, Category.comp_id])
  simp only [← hh] at ht
  calc
    _ = zariskiTransport φ D J a hsmall k (φ.α k)
        ((D.hom q b c hb hc).left ≫ pullback.fst (D.obj k).hom c)
        (pullback.snd (D.obj i).hom b ≫ c ≫ (φ.f k).left) (by
          simp only [Category.assoc, pullback.condition_assoc, reassoc_of% hw,
            SemiRepresentableFamily.Over.Hom.map_hom (𝟙 S) φ k, Category.comp_id]) := by
      simpa only [Category.assoc, hc'] using hp
    _ = _ := ht

/-- These comparisons commute with original transitions between all source components. -/
theorem zariskiOriginalComparison_comm {T : Scheme.{u}} (q : T ⟶ S) {i k : 𝒰.index}
    (b : T ⟶ (𝒰.obj i).left) (c : T ⟶ (𝒰.obj k).left)
    (hb : b ≫ (𝒰.obj i).hom = q) (hc : c ≫ (𝒰.obj k).hom = q) :
    (Over.pullback b).map (zariskiOriginalComparison φ D J a r hr hsmall i).hom ≫
      ((functorOfHom φ).obj (zariskiDescendedDatum φ D J a hsmall)).hom q b c hb hc =
    D.hom q b c hb hc ≫
      (Over.pullback c).map (zariskiOriginalComparison φ D J a r hr hsmall k).hom  := by
  letI : IsOpenImmersion (φ.f k).left := hopen (φ.α k) ⟨k, rfl⟩
  apply Over.OverMorphism.ext
  change pullback.lift
      (f := pullback.snd (zariskiFiberModel φ D J a (φ.α i)).hom (φ.f i).left) (g := b)
      (pullback.fst (D.obj i).hom b ≫
        (zariskiOriginalComparison φ D J a r hr hsmall i).hom.left)
      (pullback.snd (D.obj i).hom b) _ ≫
        (((functorOfHom φ).obj (zariskiDescendedDatum φ D J a hsmall)).hom q b c hb hc).left =
    (D.hom q b c hb hc).left ≫ pullback.lift
      (f := pullback.snd (zariskiFiberModel φ D J a (φ.α k)).hom (φ.f k).left) (g := c)
      (pullback.fst (D.obj k).hom c ≫
        (zariskiOriginalComparison φ D J a r hr hsmall k).hom.left)
      (pullback.snd (D.obj k).hom c) _
  apply pullback.hom_ext
  · apply (cancel_mono
      (pullback.fst (zariskiFiberModel φ D J a (φ.α k)).hom (φ.f k).left)).mp
    dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]
    simp only [Category.assoc]
    erw [zariskiDescendedPullback_hom_fst φ D J a hsmall q b c hb hc]
    dsimp only [functorOfHom, Pseudofunctor.DescentData.pullFunctor,
      Pseudofunctor.DescentData.pullFunctorObj, zariskiDescendedDatum,
      Scheme.overPseudofunctor, LocallyDiscrete.mkPseudofunctor_map,
      Functor.toCatHom_toFunctor, Over.pullback_obj_hom, Over.mk_hom,
      Quiver.Hom.toLoc_as, Quiver.Hom.unop_op]
    rw [zariskiTransfer_naturality]
    simp only [pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc, Category.assoc]
    have hbase : pullback.fst (D.obj i).hom b ≫ (D.obj i).hom ≫ (𝒰.obj i).hom =
        (pullback.snd (D.obj i).hom b ≫ c ≫ (φ.f k).left) ≫ (𝒱.obj (φ.α k)).hom := by
      simp only [Category.assoc, pullback.condition_assoc,
        SemiRepresentableFamily.Over.Hom.map_hom (𝟙 S) φ k, Category.comp_id, hb, hc]
    have ht := zariskiOriginalComparison_transfer φ D J a r hr hsmall i (φ.α k)
      (pullback.fst (D.obj i).hom b)
      (pullback.snd (D.obj i).hom b ≫ c ≫ (φ.f k).left) hbase
    have hk := zariskiOriginalComparison_hom_transport φ D J a r hr hsmall q b c hb hc
    simpa only [zariskiFiberModel, model, Over.mk_hom, Category.assoc] using ht.trans hk.symm
  · have hw : (D.hom q b c hb hc).left ≫ pullback.snd (D.obj k).hom c =
        pullback.snd (D.obj i).hom b := Over.w _
    have hw' : (((functorOfHom φ).obj (zariskiDescendedDatum φ D J a hsmall)).hom
        q b c hb hc).left ≫
          pullback.snd (pullback.snd (zariskiFiberModel φ D J a (φ.α k)).hom (φ.f k).left) c =
        pullback.snd (pullback.snd (zariskiFiberModel φ D J a (φ.α i)).hom (φ.f i).left) b :=
      Over.w _
    change pullback.lift
        (pullback.fst (D.obj i).hom b ≫
          (zariskiOriginalComparison φ D J a r hr hsmall i).hom.left)
        (pullback.snd (D.obj i).hom b) _ ≫
        (((functorOfHom φ).obj (zariskiDescendedDatum φ D J a hsmall)).hom q b c hb hc).left ≫
          pullback.snd (pullback.snd (zariskiFiberModel φ D J a (φ.α k)).hom (φ.f k).left) c =
      (D.hom q b c hb hc).left ≫ pullback.lift
        (pullback.fst (D.obj k).hom c ≫
          (zariskiOriginalComparison φ D J a r hr hsmall k).hom.left)
        (pullback.snd (D.obj k).hom c) _ ≫
          pullback.snd (pullback.snd (zariskiFiberModel φ D J a (φ.α k)).hom (φ.f k).left) c
    dsimp only [Quiver.Hom.toLoc_as, Quiver.Hom.unop_op] at hw' ⊢
    simp only [Category.assoc, hw', pullback.lift_snd, pullback.lift_snd_assoc, hw]
    exact pullback.lift_snd _ _ _


/-- Pullback of the constructed target datum recovers the original datum. -/
def zariskiDescendedIso :
    D ≅ (functorOfHom φ).obj (zariskiDescendedDatum φ D J a hsmall) :=
  Pseudofunctor.DescentData.isoMk (zariskiOriginalComparison φ D J a r hr hsmall)
    (fun _ q _ _ b c hb hc ↦ zariskiOriginalComparison_comm φ D J a r hr hsmall q b c hb hc)

end

/-- A same-target refinement whose fiber over every target member is a Zariski covering induces
an equivalence on categories of scheme descent data. -/
theorem isEquivalenceOfZariskiFibers
    (φ : SemiRepresentableFamily.Over.Hom
      (SemiRepresentableFamily.Over.map (Over.map (𝟙 S)) 𝒰) 𝒱)
    (hzariski : ∀ j : 𝒱.index,
      SemiRepresentableFamily.Over.IsCovering Scheme.zariskiPrecoverage (φ.fiber j)) :
    (functorOfHom φ).IsEquivalence := by
  classical
  letI : ∀ j (k : (φ.fiber j).index), IsOpenImmersion ((φ.fiber j).obj k).hom :=
    fun j k ↦ ((Scheme.ofArrows_mem_zariskiPrecoverage_iff _ _).mp (hzariski j)).1 k
  have hfpqc : ∀ j : 𝒱.index, Scheme.FpqcCovering (φ.fiber j).obj :=
    fun j ↦ Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ (hzariski j)
  obtain ⟨ff⟩ := fullyFaithfulOfFpqcFibers φ hfpqc
  refine { faithful := ff.faithful, full := ff.full, essSurj := ⟨?_⟩ }
  intro D
  have hs := fun j ↦ Scheme.exists_small_zariski_subcover
    (fun i ↦ ((φ.fiber j).obj i).left) (fun i ↦ ((φ.fiber j).obj i).hom) (hzariski j)
  choose J a r hr hsmall using hs
  exact ⟨zariskiDescendedDatum φ D J a hsmall,
    ⟨(zariskiDescendedIso φ D J a r hr hsmall).symm⟩⟩

end AlgebraicGeometry.Scheme.DescentData.Pullback

namespace AlgebraicGeometry.Scheme.DescentData

variable {S : Scheme.{u}}
variable {𝒰 : SemiRepresentableFamily.Over.{v} S}

/-- A small Zariski subcover with factorisations in both directions.  The forward
factorisation is the unique lift to a representative with the same image; the reverse one
is the identity on a retained original member. -/
theorem exists_small_zariski_cover_comparison
    (h𝒰 : SemiRepresentableFamily.Over.IsCovering Scheme.zariskiPrecoverage 𝒰) :
    ∃ (𝒱 : S.OpenCover.{u}),
      (∀ i : 𝒰.index, ∃ j : 𝒱.I₀, ∃ g : (𝒰.obj i).left ⟶ 𝒱.X j,
        g ≫ 𝒱.f j = (𝒰.obj i).hom) ∧
      (∀ j : 𝒱.I₀, ∃ i : 𝒰.index, ∃ g : 𝒱.X j ⟶ (𝒰.obj i).left,
        g ≫ (𝒰.obj i).hom = 𝒱.f j) := by
  letI : ∀ i : 𝒰.index, IsOpenImmersion (𝒰.obj i).hom :=
    ((Scheme.ofArrows_mem_zariskiPrecoverage_iff
      (fun i : 𝒰.index ↦ (𝒰.obj i).left) (fun i ↦ (𝒰.obj i).hom)).mp h𝒰).1
  obtain ⟨J, a, r, hr, hsmall⟩ := Scheme.exists_small_zariski_subcover
    (fun i : 𝒰.index ↦ (𝒰.obj i).left) (fun i ↦ (𝒰.obj i).hom) h𝒰
  let 𝒱 : S.OpenCover.{u} :=
    { I₀ := J
      X := fun j ↦ (𝒰.obj (a j)).left
      f := fun j ↦ (𝒰.obj (a j)).hom
      mem₀ := hsmall }
  refine ⟨𝒱, ?_, ?_⟩
  · intro i
    exact ⟨r i, Scheme.zariskiRepresentativeLift (fun i ↦ (𝒰.obj i).hom) a r hr i,
      Scheme.zariskiRepresentativeLift_fac (fun i ↦ (𝒰.obj i).hom) a r hr i⟩
  · intro j
    exact ⟨a j, 𝟙 _, by simp [𝒱]⟩

/-- Restriction from schemes over a base to descent data for a Zariski covering family is an
equivalence. -/
theorem isEquivalenceOfZariskiCover
    (h𝒰 : SemiRepresentableFamily.Over.IsCovering Scheme.zariskiPrecoverage 𝒰) :
    (Scheme.overPseudofunctor.toDescentData
      (fun i : 𝒰.index ↦ (𝒰.obj i).hom)).IsEquivalence := by
  letI : ∀ i : 𝒰.index, IsOpenImmersion (𝒰.obj i).hom :=
    ((Scheme.ofArrows_mem_zariskiPrecoverage_iff
      (fun i : 𝒰.index ↦ (𝒰.obj i).left) (fun i ↦ (𝒰.obj i).hom)).mp h𝒰).1
  obtain ⟨J, a, r, hr, _⟩ := Scheme.exists_small_zariski_subcover
    (fun i : 𝒰.index ↦ (𝒰.obj i).left) (fun i ↦ (𝒰.obj i).hom) h𝒰
  have hfpqc : Scheme.FpqcCovering 𝒰.obj :=
    Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ h𝒰
  obtain ⟨ff⟩ := fullyFaithfulOfFpqcCover hfpqc
  exact
    { faithful := ff.faithful
      full := ff.full
      essSurj := ⟨fun E ↦ ⟨ZariskiGluing.model (ZariskiGluing.subfamily E a),
        ⟨(ZariskiGluing.originalDescentIso E a r hr).symm⟩⟩⟩ }

end AlgebraicGeometry.Scheme.DescentData
