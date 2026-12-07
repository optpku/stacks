module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Coproduct
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.MorphismProperty.Comma

/-!
# Local factorization through summands of a coproduct of fppf sheaves

The factorization loci are defined using all flat, locally finitely presented
maps on which the section factors. No representing object of a summand is used.
This is the local argument of Stacks 0F15, in indexed form.
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace

noncomputable section

universe u v

namespace AlgebraicGeometry.SheafCoprodLocal

variable {S : Scheme.{u}} {I : Type v}
variable {F : I → Sheaf (Scheme.fppfTopology.over S) (Type u)} {c : Cofan F}

/-- The subpresheaf of sections which already come from one summand. -/
def factorSections (c : Cofan F) : Subfunctor c.pt.obj where
  obj V := {s | ∃ i t, (c.inj i).hom.app V t = s}
  map {V W} f := by
    rintro s ⟨i, t, rfl⟩
    exact ⟨i, (F i).obj.map f t, (c.inj i).hom.naturality_apply f t⟩

/-- The sieve of maps on which a given section comes from some summand. -/
def factorSieve (c : Cofan F) {U : Over S} (s : c.pt.obj.obj (op U)) : Sieve U :=
  (factorSections c).sieveOfSection s

set_option backward.isDefEq.respectTransparency false in
/-- The colimit universal property forces the union of the summands to be
locally all of the coproduct. This argument does not require a small index type. -/
theorem factorSieve_mem (hc : IsColimit c) {U : Over S}
    (s : c.pt.obj.obj (op U)) : factorSieve c s ∈ (Scheme.fppfTopology.over S) U := by
  let G := (factorSections c).sheafify (Scheme.fppfTopology.over S)
  let H : Sheaf (Scheme.fppfTopology.over S) (Type u) := ⟨G.toFunctor, by
    rw [isSheaf_iff_isSheaf_of_type]
    exact (factorSections c).sheafify_isSheaf
      ((isSheaf_iff_isSheaf_of_type _ _).mp c.pt.property)⟩
  let a (i : I) : F i ⟶ H := ⟨{
    app := fun V ↦ ↾fun t ↦ ⟨(c.inj i).hom.app V t,
      (factorSections c).le_sheafify (Scheme.fppfTopology.over S) V ⟨i, t, rfl⟩⟩
    naturality := fun V W f ↦ by
      ext t
      apply Subtype.ext
      change (c.inj i).hom.app W ((F i).obj.map f t) =
        c.pt.obj.map f ((c.inj i).hom.app V t)
      exact (c.inj i).hom.naturality_apply f t }⟩
  let m : H ⟶ c.pt := ⟨G.ι⟩
  have ha (i : I) : a i ≫ m = c.inj i := by rfl
  have hm : hc.desc (Cofan.mk H a) ≫ m = 𝟙 c.pt := by
    apply Cofan.IsColimit.hom_ext hc
    intro i
    simpa only [Cofan.inj, Category.assoc, Category.comp_id] using
      (congrArg (fun k : F i ⟶ H ↦ k ≫ m) (hc.fac (Cofan.mk H a) ⟨i⟩)).trans (ha i)
  have h := congrArg (fun f : c.pt ⟶ c.pt ↦ f.hom.app (op U) s) hm
  have ht := ((hc.desc (Cofan.mk H a)).hom.app (op U) s).property
  change factorSieve c _ ∈ (Scheme.fppfTopology.over S) U at ht
  change ((hc.desc (Cofan.mk H a)).hom.app (op U) s).val = s at h
  rwa [h] at ht

/-- An fppf covering family on which the section factors into summands. -/
theorem exists_cover (hc : IsColimit c) {U : Over S} (s : c.pt.obj.obj (op U)) :
    ∃ (E : Scheme.Cover.{u} Scheme.fppfPrecoverage U.left),
      ∀ k, ∃ i t, (c.inj i).hom.app (op (Over.mk (E.f k ≫ U.hom))) t =
        c.pt.obj.map (Over.homMk (E.f k)).op s := by
  have h := factorSieve_mem hc s
  change Sieve.overEquiv U (factorSieve c s) ∈ Scheme.fppfTopology U.left at h
  letI : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).IsMultiplicative :=
    { id_mem := fun X ↦ ⟨inferInstance, inferInstance⟩
      comp_mem := fun f g hf hg ↦ by
        letI := hf.1; letI := hf.2; letI := hg.1; letI := hg.2
        exact ⟨inferInstance, inferInstance⟩ }
  obtain ⟨E, hE⟩ := Scheme.exists_cover_of_mem_grothendieckTopology h
  refine ⟨E, fun k ↦ ?_⟩
  exact (Sieve.overEquiv_iff _ _).mp (hE _ _ (Presieve.ofArrows.mk k))

/-- Coproduct injections are injective on sections, including on the empty scheme. -/
theorem inj_injective (hc : IsColimit c) (i : I) (U : Over S) :
    Function.Injective ((c.inj i).hom.app (op U)) := by
  classical
  intro x y hxy
  let T := Over.star U ⋙ Over.forget U
  letI : T.IsContinuous (Scheme.fppfTopology.over S) (Scheme.fppfTopology.over S) := by
    exact Functor.isContinuous_comp (Over.star U) (Over.forget U)
      (Scheme.fppfTopology.over S) ((Scheme.fppfTopology.over S).over U)
      (Scheme.fppfTopology.over S)
  let H : Sheaf (Scheme.fppfTopology.over S) (Type u) :=
    ⟨T.op ⋙ (F i).obj, T.op_comp_isSheaf _ _ (F i)⟩
  let a : F i ⟶ H := ⟨{
    app := fun V ↦ (F i).obj.map (prod.snd : U ⨯ V.unop ⟶ V.unop).op
    naturality := fun V W f ↦ by
      change (F i).obj.map f ≫ (F i).obj.map prod.snd.op =
        (F i).obj.map prod.snd.op ≫ (F i).obj.map (prod.map (𝟙 U) f.unop).op
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      exact (congrArg (fun k : U ⨯ W.unop ⟶ V.unop ↦ k.op)
        (prod.map_snd (𝟙 U) f.unop)).symm }⟩
  let b (j : I) : F j ⟶ H := ⟨{
    app := fun V ↦ TypeCat.ofHom fun _ ↦
      (F i).obj.map (prod.fst : U ⨯ V.unop ⟶ U).op x
    naturality := fun V W f ↦ by
      ext z
      change (F i).obj.map (prod.fst : U ⨯ W.unop ⟶ U).op x =
        (F i).obj.map (prod.map (𝟙 U) f.unop).op
          ((F i).obj.map (prod.fst : U ⨯ V.unop ⟶ U).op x)
      rw [← Functor.map_comp_apply, ← op_comp]
      simp }⟩
  let d := Cofan.mk H (fun j ↦ if hj : j = i then eqToHom (congrArg F hj) ≫ a else b j)
  have ha : c.inj i ≫ hc.desc d = a := by
    simpa [d] using hc.fac d ⟨i⟩
  have he : a.hom.app (op U) x = a.hom.app (op U) y := by
    have hh := congrArg (fun z ↦ (hc.desc d).hom.app (op U) z) hxy
    change ((c.inj i ≫ hc.desc d).hom.app (op U)) x =
      ((c.inj i ≫ hc.desc d).hom.app (op U)) y at hh
    rwa [ha] at hh
  have hh := congrArg ((F i).obj.map (prod.lift (𝟙 U) (𝟙 U)).op) he
  change (F i).obj.map (prod.lift (𝟙 U) (𝟙 U)).op
      ((F i).obj.map prod.snd.op x) =
    (F i).obj.map (prod.lift (𝟙 U) (𝟙 U)).op ((F i).obj.map prod.snd.op y) at hh
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
    prod.lift_snd] at hh
  simpa only [op_id, (F i).obj.map_id, types_id_apply] using hh

/-- A two-colour test scheme distinguishes any fixed summand from all others. -/
def labelScheme (S : Scheme.{u}) : Over S :=
  Over.mk (coprod.desc (𝟙 S) (𝟙 S) : S ⨿ S ⟶ S)

/-- The constant label transformation, with its value specified by a scheme map. -/
def labelMap (i : I) (j : I) : F j ⟶ (Scheme.fppfTopology.over S).yoneda.obj
    (labelScheme S) := by
  classical
  let l : S ⟶ S ⨿ S := if j = i then coprod.inl else coprod.inr
  have hl : l ≫ coprod.desc (𝟙 S) (𝟙 S) = 𝟙 S := by
    by_cases h : j = i
    · simpa only [l, if_pos h] using coprod.inl_desc (𝟙 S) (𝟙 S)
    · simpa only [l, if_neg h] using coprod.inr_desc (𝟙 S) (𝟙 S)
  exact ⟨{
    app := fun V ↦ ↾fun _ ↦ Over.homMk (V.unop.hom ≫ l) (by
      change (V.unop.hom ≫ l) ≫ coprod.desc (𝟙 S) (𝟙 S) = V.unop.hom
      rw [Category.assoc, hl, Category.comp_id])
    naturality := fun V W f ↦ by
      ext t
      apply Over.OverMorphism.ext
      change W.unop.hom ≫ l = f.unop.left ≫ V.unop.hom ≫ l
      exact (congrArg (· ≫ l) f.unop.w).symm.trans (Category.assoc _ _ _) }⟩

/-- Sections coming from distinct summands can coincide only on an empty test scheme. -/
theorem isEmpty_of_inj_eq (hc : IsColimit c) {i j : I} (hij : i ≠ j)
    {U : Over S} (a : (F i).obj.obj (op U)) (b : (F j).obj.obj (op U))
    (h : (c.inj i).hom.app (op U) a = (c.inj j).hom.app (op U) b) :
    IsEmpty U.left := by
  classical
  let d := hc.desc (Cofan.mk _ (labelMap (F := F) i))
  have hi := congrArg (fun f : F i ⟶ _ ↦ f.hom.app (op U) a)
    (hc.fac (Cofan.mk _ (labelMap (F := F) i)) ⟨i⟩)
  have hj := congrArg (fun f : F j ⟶ _ ↦ f.hom.app (op U) b)
    (hc.fac (Cofan.mk _ (labelMap (F := F) i)) ⟨j⟩)
  have he : (labelMap (F := F) i i).hom.app (op U) a =
      (labelMap (F := F) i j).hom.app (op U) b := by
    exact hi.symm.trans ((congrArg (d.hom.app (op U)) h).trans hj)
  have he' := congrArg (fun f : U ⟶ labelScheme S ↦ f.left) he
  simp only [labelMap, if_pos rfl, if_neg (Ne.symm hij)] at he'
  refine ⟨fun x ↦ ?_⟩
  exact inl_ne_inr S S (U.hom x) (U.hom x)
    (congrArg (fun f : U.left ⟶ S ⨿ S ↦ f x) he')

/-- The point locus of fppf local factorization through one specified summand. -/
def points {U : Over S} (s : c.pt.obj.obj (op U)) (i : I) : Set U.left :=
  {x | ∃ (V : Over S) (f : V ⟶ U), Flat f.left ∧ LocallyOfFinitePresentation f.left ∧
    (∃ t, (c.inj i).hom.app (op V) t = c.pt.obj.map f.op s) ∧
    x ∈ Set.range f.left}

/-- Flat maps locally of finite presentation have open image. -/
theorem isOpen_points {U : Over S} (s : c.pt.obj.obj (op U)) (i : I) :
    IsOpen (points s i) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨V, f, hf, hfp, ht, hx⟩
  letI := hf
  letI := hfp
  exact ⟨Set.range f.left, fun y hy ↦ ⟨V, f, hf, hfp, ht, hy⟩,
    f.left.isOpenMap.isOpen_range, hx⟩

/-- Every point is in the factorization locus of some summand. -/
theorem points_cover (hc : IsColimit c) {U : Over S} (s : c.pt.obj.obj (op U))
    (x : U.left) : ∃ i, x ∈ points s i := by
  obtain ⟨E, hE⟩ := exists_cover hc s
  have hcov := (Scheme.ofArrows_mem_precoverage_iff _).mp E.mem₀
  obtain ⟨k, hk⟩ := hcov.1 x
  obtain ⟨i, t, ht⟩ := hE k
  exact ⟨i, Over.mk (E.f k ≫ U.hom), Over.homMk (E.f k),
    (hcov.2 k).1, (hcov.2 k).2, ⟨t, ht⟩, hk⟩

/-- The local factorization loci of different summands are disjoint. -/
theorem disjoint_points (hc : IsColimit c) {U : Over S} (s : c.pt.obj.obj (op U))
    {i j : I} (hij : i ≠ j) : Disjoint (points s i) (points s j) := by
  rw [Set.disjoint_left]
  rintro x ⟨V, f, _, _, ⟨a, ha⟩, y, hy⟩ ⟨W, g, _, _, ⟨b, hb⟩, z, hz⟩
  let P : Over S := Over.mk (pullback.fst f.left g.left ≫ V.hom)
  let p : P ⟶ V := Over.homMk (pullback.fst f.left g.left)
  let q : P ⟶ W := Over.homMk (pullback.snd f.left g.left) (by
    dsimp [P]
    rw [← f.w, ← g.w, ← Category.assoc, pullback.condition, Category.assoc]
    rfl)
  have hpq : p ≫ f = q ≫ g := by
    apply Over.OverMorphism.ext
    exact pullback.condition
  have he : (c.inj i).hom.app (op P) ((F i).obj.map p.op a) =
      (c.inj j).hom.app (op P) ((F j).obj.map q.op b) := by
    rw [(c.inj i).hom.naturality_apply, (c.inj j).hom.naturality_apply, ha, hb,
      ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hpq]
  letI := isEmpty_of_inj_eq hc hij _ _ he
  obtain ⟨w, _, _⟩ := Scheme.Pullback.exists_preimage_pullback y z (hy.trans hz.symm)
  exact isEmptyElim (show P.left from w)

/-- The complement of one locus is precisely the union of all other loci. -/
theorem compl_points (hc : IsColimit c) {U : Over S} (s : c.pt.obj.obj (op U))
    (i : I) : (points s i)ᶜ = ⋃ j : {j : I // j ≠ i}, points s j.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := points_cover hc s x
    have hji : j ≠ i := by rintro rfl; exact hx hj
    exact Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩
  · intro hx hi
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (disjoint_points hc s (Ne.symm j.property)) hi hj

/-- Closedness follows directly from the open complement, without representability. -/
theorem isClosed_points (hc : IsColimit c) {U : Over S}
    (s : c.pt.obj.obj (op U)) (i : I) : IsClosed (points s i) := by
  rw [← isOpen_compl_iff, compl_points hc s i]
  exact isOpen_iUnion fun j ↦ isOpen_points s j.val

/-- The explicit open subset associated to local factorization. -/
def opens {U : Over S} (s : c.pt.obj.obj (op U)) (i : I) : U.left.Opens :=
  ⟨points s i, isOpen_points s i⟩

/-- The actual open subscheme, with its structure map to the given base. -/
def component {U : Over S} (s : c.pt.obj.obj (op U)) (i : I) : Over S :=
  Over.mk ((opens s i).ι ≫ U.hom)

/-- The inclusion is the restriction inclusion, not a chosen representative. -/
def inclusion {U : Over S} (s : c.pt.obj.obj (op U)) (i : I) : component s i ⟶ U :=
  Over.homMk (opens s i).ι

@[simp]
theorem inclusion_left {U : Over S} (s : c.pt.obj.obj (op U)) (i : I) :
    (inclusion s i).left = (opens s i).ι := rfl

instance {U : Over S} (s : c.pt.obj.obj (op U)) (i : I) :
    IsOpenImmersion (inclusion s i).left := inferInstanceAs (IsOpenImmersion (opens s i).ι)

theorem isClosedImmersion_inclusion (hc : IsColimit c) {U : Over S}
    (s : c.pt.obj.obj (op U)) (i : I) : IsClosedImmersion (inclusion s i).left := by
  apply IsClosedImmersion.of_isPreimmersion
  change IsClosed (Set.range (opens s i).ι)
  rw [Scheme.Opens.range_ι]
  exact isClosed_points hc s i

end AlgebraicGeometry.SheafCoprodLocal
