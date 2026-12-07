module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.SmallHoms
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.LocalMorphisms
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification

/-!
# Local-arrow sections on an actual small local site

The separated stage already has original-universe Hom types. A local-arrow
representative gives a compatible family of those actual arrows after taking
the pullback covering sieve on a small local site.
-/

@[expose] public section

open CategoryTheory Opposite GrothendieckTopology
open CategoryTheory.Limits
open scoped CategoryTheory.Bicategory

noncomputable section

universe u v uX vX w

namespace CategoryTheory.Functor.StackificationConstruction

variable {C : Type u} [Category.{v} C] {X : Type uX} [Category.{vX} X]
variable (J : GrothendieckTopology C) (p : X ⥤ C) (χ : p.Cleavage)

/-- The separated cleavage retains the original lift objects, arrows and factors. -/
def separatedCleavage : (Separated.projection J p χ).Cleavage where
  lift {a V} f :=
    let l := χ.lift (x := (a : Separated J p χ).obj) f
    { source := (Separated.ofOriginal J p χ).obj l.source
      hom := (Separated.ofOriginal J p χ).map l.hom
      isStronglyCartesian :=
        @Separated.mapIsStronglyCartesian _ _ _ _ J p χ
          l.source a.obj V (p.obj a.obj) f l.hom l.isStronglyCartesian }

/-- An original object lies in the separated fibre over its actual base. -/
def separatedFiber (a : X) : (Separated.projection J p χ).Fiber (p.obj a) :=
  ⟨(Separated.ofOriginal J p χ).obj a, rfl⟩

/-- The original target's actual chosen restriction, in the separated fibre. -/
def separatedTarget (a b : X) (g : p.obj a ⟶ p.obj b) :
    (Separated.projection J p χ).Fiber (p.obj a) :=
  ⟨(Separated.ofOriginal J p χ).obj
      (χ.reindexLift g (⟨b, rfl⟩ : p.Fiber (p.obj b))).source,
    (χ.reindexLift g (⟨b, rfl⟩ : p.Fiber (p.obj b))).sourceObj⟩

/-- The separated Hom presheaf has values in the original Hom universe. -/
def separatedHom (a b : X) (g : p.obj a ⟶ p.obj b) :
    (Over (p.obj a))ᵒᵖ ⥤ Type vX :=
  (separatedCleavage J p χ).toPseudofunctor.presheafHom
    (separatedFiber J p χ a) (separatedTarget J p χ a b g)

/-- The separated lift has exactly the original lift object after its stored
fibre endpoint equality is eliminated. -/
theorem separatedReindex_obj {U V : C} (f : V ⟶ U) (x : p.Fiber U) :
    ((separatedCleavage J p χ).reindexObj f (⟨(Separated.ofOriginal J p χ).obj x.1, x.2⟩ :
      (Separated.projection J p χ).Fiber U)).1 =
      (Separated.ofOriginal J p χ).obj (χ.reindexObj f x).1 := by
  rcases x with ⟨x, rfl⟩
  rfl

/-- Restore a local arrow from its section by composing with the two selected
Cartesian arrows. This uses only the original cleavage and endpoint equalities. -/
def recoverSection {a b : X} (g : p.obj a ⟶ p.obj b) {V : C} (f : V ⟶ p.obj a)
    (s : (separatedHom J p χ a b g).obj (op (Over.mk f))) :
    (Separated.ofOriginal J p χ).obj
      (sourceRestriction J p χ ((Separated.ofOriginal J p χ).obj a) f) ⟶
        (Separated.ofOriginal J p χ).obj b :=
  let target := χ.reindexLift g (⟨b, rfl⟩ : p.Fiber (p.obj b))
  let restricted := χ.reindexLift f (⟨target.source, target.sourceObj⟩ : p.Fiber (p.obj a))
  eqToHom (separatedReindex_obj J p χ f (⟨a, rfl⟩ : p.Fiber (p.obj a))).symm ≫
    s.1 ≫ eqToHom (separatedReindex_obj J p χ f
      (⟨target.source, target.sourceObj⟩ : p.Fiber (p.obj a))) ≫
    (Separated.ofOriginal J p χ).map restricted.hom ≫
    (Separated.ofOriginal J p χ).map target.hom

/-- A local component is factored twice through actual original selected lifts,
so it becomes a section of the separated Hom presheaf. -/
def separatedSection {a b : X}
    (φ : LocalArrow J p χ ((Separated.ofOriginal J p χ).obj a)
      ((Separated.ofOriginal J p χ).obj b))
    (I : φ.cover.Arrow) : (separatedHom J p χ a b φ.base).obj (op (Over.mk I.f)) := by
  let q : Separated J p χ ⥤ C := Separated.projection J p χ
  let target := χ.reindexLift φ.base (⟨b, rfl⟩ : p.Fiber (p.obj b))
  let targetArrow : (Separated.ofOriginal J p χ).obj target.source ⟶
      (Separated.ofOriginal J p χ).obj b := (Separated.ofOriginal J p χ).map target.hom
  let targetStrong : q.IsStronglyCartesian φ.base targetArrow :=
    @Separated.mapIsStronglyCartesian _ _ _ _ J p χ
      target.source b (p.obj a) (p.obj b) φ.base target.hom target.isStronglyCartesian
  let first := @Functor.IsStronglyCartesian.map C (Separated J p χ) _ _ q
    (p.obj a) (p.obj b) ((Separated.ofOriginal J p χ).obj target.source)
    ((Separated.ofOriginal J p χ).obj b) φ.base targetArrow targetStrong
    I.Y ((Separated.ofOriginal J p χ).obj
      (sourceRestriction J p χ ((Separated.ofOriginal J p χ).obj a) I.f))
    I.f (I.f ≫ φ.base) rfl (φ.component I) (φ.isHomLift I)
  have firstLift : q.IsHomLift I.f first :=
    @Functor.IsStronglyCartesian.map_isHomLift C (Separated J p χ) _ _ q
      (p.obj a) (p.obj b) ((Separated.ofOriginal J p χ).obj target.source)
      ((Separated.ofOriginal J p χ).obj b) φ.base targetArrow targetStrong
      I.Y ((Separated.ofOriginal J p χ).obj
        (sourceRestriction J p χ ((Separated.ofOriginal J p χ).obj a) I.f))
      I.f (I.f ≫ φ.base) rfl (φ.component I) (φ.isHomLift I)
  let restricted := χ.reindexLift I.f (⟨target.source, target.sourceObj⟩ : p.Fiber (p.obj a))
  let restrictedArrow : (Separated.ofOriginal J p χ).obj restricted.source ⟶
      (Separated.ofOriginal J p χ).obj target.source :=
    (Separated.ofOriginal J p χ).map restricted.hom
  let restrictedStrong : q.IsStronglyCartesian I.f restrictedArrow :=
    @Separated.mapIsStronglyCartesian _ _ _ _ J p χ
      restricted.source target.source I.Y (p.obj a)
      I.f restricted.hom restricted.isStronglyCartesian
  let second := @Functor.IsStronglyCartesian.map C (Separated J p χ) _ _ q
    I.Y (p.obj a) ((Separated.ofOriginal J p χ).obj restricted.source)
    ((Separated.ofOriginal J p χ).obj target.source) I.f restrictedArrow restrictedStrong
    I.Y ((Separated.ofOriginal J p χ).obj
      (sourceRestriction J p χ ((Separated.ofOriginal J p χ).obj a) I.f))
    (𝟙 I.Y) I.f (Category.id_comp I.f).symm first firstLift
  have secondLift : q.IsHomLift (𝟙 I.Y) second :=
    @Functor.IsStronglyCartesian.map_isHomLift C (Separated J p χ) _ _ q
      I.Y (p.obj a) ((Separated.ofOriginal J p χ).obj restricted.source)
      ((Separated.ofOriginal J p χ).obj target.source) I.f restrictedArrow restrictedStrong
      I.Y ((Separated.ofOriginal J p χ).obj
        (sourceRestriction J p χ ((Separated.ofOriginal J p χ).obj a) I.f))
      (𝟙 I.Y) I.f (Category.id_comp I.f).symm first firstLift
  exact ⟨eqToHom (separatedReindex_obj J p χ I.f (⟨a, rfl⟩ : p.Fiber (p.obj a))) ≫
    second ≫ eqToHom (separatedReindex_obj J p χ I.f
      (⟨target.source, target.sourceObj⟩ : p.Fiber (p.obj a))).symm, by
      change q.IsHomLift (𝟙 I.Y) _
      rw [IsHomLift.comp_eqToHom_lift_iff, IsHomLift.eqToHom_comp_lift_iff]
      exact secondLift⟩

set_option backward.isDefEq.respectTransparency false in
/-- Composing a section with the two selected Cartesian arrows recovers its local component. -/
theorem separatedSection_recover {a b : X}
    (φ : LocalArrow J p χ ((Separated.ofOriginal J p χ).obj a)
      ((Separated.ofOriginal J p χ).obj b)) (I : φ.cover.Arrow) :
    recoverSection J p χ φ.base I.f (separatedSection J p χ φ I) = φ.component I := by
  dsimp only [recoverSection, separatedSection, Separated.ofOriginal]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  erw [Functor.IsStronglyCartesian.fac_assoc, Functor.IsStronglyCartesian.fac]

set_option backward.isDefEq.respectTransparency false in
/-- Equality of sections with the same base map recovers equality of their actual components. -/
theorem separatedSection_component_eq
    {a b : X} (φ ψ : LocalArrow J p χ ((Separated.ofOriginal J p χ).obj a)
      ((Separated.ofOriginal J p χ).obj b)) (hbase : φ.base = ψ.base)
    {V : C} (f : V ⟶ p.obj a) (hφ : φ.cover f) (hψ : ψ.cover f)
    (h : HEq (separatedSection J p χ φ ⟨V, f, hφ⟩)
      (separatedSection J p χ ψ ⟨V, f, hψ⟩)) :
    φ.component ⟨V, f, hφ⟩ = ψ.component ⟨V, f, hψ⟩ := by
  have hs : (⟨φ.base, separatedSection J p χ φ ⟨V, f, hφ⟩⟩ :
      Σ g : p.obj a ⟶ p.obj b, (separatedHom J p χ a b g).obj (op (Over.mk f))) =
      ⟨ψ.base, separatedSection J p χ ψ ⟨V, f, hψ⟩⟩ := Sigma.ext hbase h
  have hh := congrArg (fun s : Σ g : p.obj a ⟶ p.obj b,
      (separatedHom J p χ a b g).obj (op (Over.mk f)) ↦ recoverSection J p χ s.1 f s.2) hs
  exact (separatedSection_recover J p χ φ ⟨V, f, hφ⟩).symm.trans
    (hh.trans (separatedSection_recover J p χ ψ ⟨V, f, hψ⟩))

variable {D : Type vX} [Category.{vX} D] (K : GrothendieckTopology D)
variable {a b : X} (G : D ⥤ Over (p.obj a)) [G.IsCocontinuous K (J.over (p.obj a))]

/-- Pull back the original representative cover along the actual local-site
functor. The given cocontinuity witness supplies its original covering law. -/
def codeCover (φ : LocalArrow J p χ ((Separated.ofOriginal J p χ).obj a)
    ((Separated.ofOriginal J p χ).obj b)) (d : D) :
    K.Cover d :=
  ⟨((Sieve.overEquiv (G.obj d)).symm
      (φ.cover.pullback (G.obj d).hom : Sieve (G.obj d).left)).functorPullback G,
    G.cover_lift K (J.over (p.obj a))
      (J.overEquiv_symm_mem_over (G.obj d) _ (φ.cover.pullback (G.obj d).hom).2)⟩

/-- The actual slice-map equation identifies the original covering arrow. -/
theorem codeCover_member (φ : LocalArrow J p χ ((Separated.ofOriginal J p χ).obj a)
    ((Separated.ofOriginal J p χ).obj b))
    (d : D) (I : (codeCover J p χ K G φ d).Arrow) :
    φ.cover (G.obj I.Y).hom := by
  have member : φ.cover ((G.map I.f).left ≫ (G.obj d).hom) := I.hf
  exact (Over.w (G.map I.f)) ▸ member

/-- The code's matching-family entry is the actual separated local component. -/
def codeComponent (φ : LocalArrow J p χ ((Separated.ofOriginal J p χ).obj a)
    ((Separated.ofOriginal J p χ).obj b))
    (d : D) (I : (codeCover J p χ K G φ d).Arrow) :
    (G.op ⋙ separatedHom J p χ a b φ.base).obj (op I.Y) :=
  separatedSection J p χ φ ⟨(G.obj I.Y).left, (G.obj I.Y).hom,
    codeCover_member J p χ K G φ d I⟩

/-- The actual entries form a compatible family on that original pulled-back cover. -/
theorem codeComponent_compatible
    (φ : LocalArrow J p χ ((Separated.ofOriginal J p χ).obj a)
      ((Separated.ofOriginal J p χ).obj b)) (d : D)
    (I : (codeCover J p χ K G φ d).Relation) :
    (G.op ⋙ separatedHom J p χ a b φ.base).map I.r.g₁.op
        (codeComponent J p χ K G φ d I.fst) =
      (G.op ⋙ separatedHom J p χ a b φ.base).map I.r.g₂.op
        (codeComponent J p χ K G φ d I.snd) := sorry

/-- The actual small matching-family multiequalizer element. -/
def codeMatchingFamily
    (φ : LocalArrow J p χ ((Separated.ofOriginal J p χ).obj a)
      ((Separated.ofOriginal J p χ).obj b)) (d : D) :
    multiequalizer ((codeCover J p χ K G φ d).index
      (G.op ⋙ separatedHom J p χ a b φ.base)) :=
  (Multiequalizer.lift _ (PUnit : Type vX)
    (fun I ↦ ↾fun _ ↦ codeComponent J p χ K G φ d I)
    (by intro I; ext; exact codeComponent_compatible J p χ K G φ d I)) PUnit.unit

/-- Evaluating the stored matching family returns its actual local component. -/
@[simp]
theorem codeMatchingFamily_ι
    (φ : LocalArrow J p χ ((Separated.ofOriginal J p χ).obj a)
      ((Separated.ofOriginal J p χ).obj b)) (d : D)
    (I : (codeCover J p χ K G φ d).Arrow) :
    Multiequalizer.ι ((codeCover J p χ K G φ d).index
      (G.op ⋙ separatedHom J p χ a b φ.base)) I (codeMatchingFamily J p χ K G φ d) =
      codeComponent J p χ K G φ d I := by
  dsimp only [codeMatchingFamily]
  rw [← ConcreteCategory.comp_apply, Multiequalizer.lift_ι]
  rfl

/-- A representative gives its literal plus-construction class on the small local site. -/
def rawCode (φ : LocalArrow J p χ ((Separated.ofOriginal J p χ).obj a)
    ((Separated.ofOriginal J p χ).obj b)) (d : D) :
    (K.plusObj (G.op ⋙ separatedHom J p χ a b φ.base)).obj (op d) :=
  colimit.ι (K.diagram (G.op ⋙ separatedHom J p χ a b φ.base) d)
    (op (codeCover J p χ K G φ d)) (codeMatchingFamily J p χ K G φ d)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Equality of literal plus classes with a fixed base map is equality of
matching-family components on some common covering refinement of the small site. -/
theorem rawCode_eq_iff_exists_components
    (φ ψ : LocalArrow J p χ ((Separated.ofOriginal J p χ).obj a)
      ((Separated.ofOriginal J p χ).obj b)) (hbase : φ.base = ψ.base) (d : D) :
    HEq (rawCode J p χ K G φ d) (rawCode J p χ K G ψ d) ↔
      ∃ (R : K.Cover d)
        (hφ : R ≤ codeCover J p χ K G φ d)
        (hψ : R ≤ codeCover J p χ K G ψ d),
        ∀ I : R.Arrow,
          HEq (codeComponent J p χ K G φ d (I.map (homOfLE hφ)))
            (codeComponent J p χ K G ψ d (I.map (homOfLE hψ))) := by
  rcases φ with ⟨g, Rφ, cφ, lφ, hφ⟩
  rcases ψ with ⟨g', Rψ, cψ, lψ, hψ⟩
  dsimp only at hbase
  subst g'
  dsimp only
  simp only [heq_eq_eq]
  rw [rawCode, rawCode, Concrete.colimit_rep_eq_iff_exists]
  constructor
  · rintro ⟨R, eφ, eψ, h⟩
    refine ⟨R.unop, leOfHom eφ.unop, leOfHom eψ.unop, ?_⟩
    intro I
    have hi := congrArg (fun x ↦ Multiequalizer.ι (R.unop.index
      (G.op ⋙ separatedHom J p χ a b g)) I x) h
    dsimp only [diagram] at hi
    rw [← ConcreteCategory.comp_apply, Multiequalizer.lift_ι,
      ← ConcreteCategory.comp_apply, Multiequalizer.lift_ι] at hi
    erw [codeMatchingFamily_ι, codeMatchingFamily_ι] at hi
    exact hi
  · rintro ⟨R, eφ, eψ, h⟩
    refine ⟨op R, (homOfLE eφ).op, (homOfLE eψ).op, ?_⟩
    apply Concrete.multiequalizer_ext (C := Type vX)
      (I := R.index (G.op ⋙ separatedHom J p χ a b g))
    intro I
    dsimp only [diagram]
    rw [← ConcreteCategory.comp_apply, Multiequalizer.lift_ι,
      ← ConcreteCategory.comp_apply, Multiequalizer.lift_ι]
    erw [codeMatchingFamily_ι, codeMatchingFamily_ι]
    exact h I

omit [G.IsCocontinuous K (J.over (p.obj a))] in
set_option backward.isDefEq.respectTransparency false in
/-- A cover on the local chart gives a cover of the original source when the
chart map is invertible and the site functor preserves covers. -/
theorem codeCover_image_covering
    (hG : CoverPreserving K (J.over (p.obj a)) G) (d : D) [IsIso (G.obj d).hom]
    (R : K.Cover d) :
    Sieve.ofArrows (fun I : R.Arrow ↦ (G.obj I.Y).left)
      (fun I ↦ (G.obj I.Y).hom) ∈ J (p.obj a) := by
  have hcover : Sieve.overEquiv (G.obj d) ((R : Sieve d).functorPushforward G) ∈
      J (G.obj d).left := hG.cover_preserve R.2
  apply GrothendieckTopology.pullback_mem_iff_of_isIso.mp
    (J.superset_covering (R := (Sieve.ofArrows (fun I : R.Arrow ↦ (G.obj I.Y).left)
      (fun I ↦ (G.obj I.Y).hom)).pullback (G.obj d).hom) ?_ hcover)
  intro V f hf
  rw [Sieve.overEquiv_iff] at hf
  obtain ⟨W, u, v, hu, _⟩ := hf
  exact (Sieve.mem_ofArrows_iff _ _ _).mpr ⟨⟨W, u, hu⟩, v.left, (Over.w v).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Recover the original local-arrow equivalence from equal small codes at a
chart covering the source. The base-map equality is supplied separately. -/
theorem rawCode_eq_implies_equivalent
    (hG : CoverPreserving K (J.over (p.obj a)) G) (d : D) [IsIso (G.obj d).hom]
    (φ ψ : LocalArrow J p χ ((Separated.ofOriginal J p χ).obj a)
      ((Separated.ofOriginal J p χ).obj b)) (hbase : φ.base = ψ.base)
    (hcode : HEq (rawCode J p χ K G φ d) (rawCode J p χ K G ψ d)) :
    LocalArrow.Equivalent J p χ φ ψ := by
  obtain ⟨R, hφ, hψ, h⟩ :=
    (rawCode_eq_iff_exists_components J p χ K G φ ψ hbase d).mp hcode
  let T : J.Cover (p.obj a) :=
    ⟨Sieve.ofArrows (fun I : R.Arrow ↦ (G.obj I.Y).left) (fun I ↦ (G.obj I.Y).hom),
      codeCover_image_covering J p K G hG d R⟩
  have hTφ : T ≤ φ.cover := by
    intro V f hf
    obtain ⟨I, k, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hf
    exact φ.cover.1.downward_closed
      (codeCover_member J p χ K G φ d (I.map (homOfLE hφ))) k
  have hTψ : T ≤ ψ.cover := by
    intro V f hf
    obtain ⟨I, k, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hf
    exact ψ.cover.1.downward_closed
      (codeCover_member J p χ K G ψ d (I.map (homOfLE hψ))) k
  apply LocalArrow.equivalent_of_cover J p χ φ ψ hbase T hTφ hTψ
  rintro ⟨V, f, hf⟩
  obtain ⟨I, k, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hf
  let Iφ : φ.cover.Arrow := ⟨(G.obj I.Y).left, (G.obj I.Y).hom,
    codeCover_member J p χ K G φ d (I.map (homOfLE hφ))⟩
  let Iψ : ψ.cover.Arrow := ⟨(G.obj I.Y).left, (G.obj I.Y).hom,
    codeCover_member J p χ K G ψ d (I.map (homOfLE hψ))⟩
  have hc : φ.component Iφ = ψ.component Iψ :=
    separatedSection_component_eq J p χ φ ψ hbase _ Iφ.hf Iψ.hf (h I)
  exact (φ.compatibility Iφ k).symm.trans
    ((congrArg (fun c ↦ (Separated.ofOriginal J p χ).map
      (refinementArrow J p χ ((Separated.ofOriginal J p χ).obj a) Iφ.f k) ≫ c) hc).trans
        (ψ.compatibility Iψ k))

/-- Both the original base map and the actual small plus class are recorded. -/
def LocalArrowCode (d : D) : Type (max v vX) :=
  Σ g : p.obj a ⟶ p.obj b, (K.plusObj (G.op ⋙ separatedHom J p χ a b g)).obj (op d)

/-- Encode a local-arrow class using its native representative and actual family code. -/
def encodeLocalArrow (d : D)
    (τ : (Localized.category J p χ).Hom
      ((Localized.fromOriginal J p χ).obj a) ((Localized.fromOriginal J p χ).obj b)) :
    LocalArrowCode J p χ K G (b := b) d :=
  let φ : LocalArrow J p χ ((Separated.ofOriginal J p χ).obj a)
      ((Separated.ofOriginal J p χ).obj b) := Quotient.out τ
  ⟨φ.base, rawCode J p χ K G φ d⟩

set_option backward.isDefEq.respectTransparency false in
/-- At a chart whose base arrow is invertible, equality of the small plus
codes is the original local-arrow quotient equality. -/
theorem encodeLocalArrow_injective
    (hG : CoverPreserving K (J.over (p.obj a)) G) (d : D) [IsIso (G.obj d).hom] :
    Function.Injective (encodeLocalArrow J p χ K G (b := b) d) := by
  intro τ σ h
  have hbase := (Sigma.mk.inj h).1
  have hcode := (Sigma.mk.inj h).2
  have heq := rawCode_eq_implies_equivalent J p χ K G hG d
    (_root_.Quotient.out τ) (_root_.Quotient.out σ) hbase hcode
  rw [← _root_.Quotient.out_eq τ, ← _root_.Quotient.out_eq σ]
  exact _root_.Quotient.sound heq

include K G in
/-- The specified small local-site code witnesses the original-universe Hom bound. -/
theorem localizedHomSmall
    (hG : CoverPreserving K (J.over (p.obj a)) G) (d : D) [IsIso (G.obj d).hom] :
    Small.{max v vX} ((Localized.category J p χ).Hom
      ((Localized.fromOriginal J p χ).obj a) ((Localized.fromOriginal J p χ).obj b)) :=
  small_of_injective (encodeLocalArrow_injective J p χ K G (b := b) hG d)

end CategoryTheory.Functor.StackificationConstruction
