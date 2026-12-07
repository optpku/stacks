module
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FiberLimits
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Coproduct
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite
@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.FiniteEtale.GeometricFrames
variable {X : Scheme.{u}} (Y : FiniteEtale X)
/-- Degree uses the geometric fiber over the actual algebraic closure of the residue field. -/
def degree (x : X) : ℕ := by
  let Ω := AlgebraicClosure (X.residueField x)
  let point : Spec (.of Ω) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) Ω)) ≫ X.fromSpecResidueField x
  exact Nat.card (Scheme.FiniteEtale.fiber point |>.obj Y)
/-- The actual finite product parametrizes tuples of sections over the base. -/
abbrev tuples (n : ℕ) : FiniteEtale X := ∏ᶜ fun _ : Fin n ↦ Y
/-- Each coordinate is the native product projection. -/
abbrev coordinate (n : ℕ) (i : Fin n) : tuples Y n ⟶ Y := Pi.π _ i
/-- Equal coordinates are detected by the scheme diagonal, including nonrational fibers. -/
def equalCoordinates (n : ℕ) (i j : Fin n) : Set (tuples Y n).left :=
  (pullback.lift (coordinate Y n i).left (coordinate Y n j).left (by
    rw [MorphismProperty.Over.w, MorphismProperty.Over.w])) ⁻¹'
    Set.range (pullback.lift (f := Y.hom) (g := Y.hom)
      (𝟙 Y.left) (𝟙 Y.left) (by simp))
/-- The frame locus consists of degree-n tuples outside every pairwise diagonal. -/
def frameLocus (n : ℕ) : Set (tuples Y n).left :=
  {t | degree Y ((tuples Y n).hom t) = n ∧
    ∀ i j : Fin n, i ≠ j → t ∉ equalCoordinates Y n i j}
set_option backward.isDefEq.respectTransparency false in
/-- Finite étale degree strata and complements of diagonals are open. -/
theorem frameLocus_isOpen (n : ℕ) : IsOpen (frameLocus Y n) := by
  classical
  let T := (tuples Y n).left
  let f : T ⟶ X := (tuples Y n).hom
  let P := pullback Y.hom f
  let q : P ⟶ T := pullback.snd Y.hom f
  let s (i : Fin n) : T ⟶ P :=
    pullback.lift (coordinate Y n i).left (𝟙 T) (by
      rw [MorphismProperty.Over.w, Category.id_comp])
  letI : IsFinite Y.hom := Y.prop.1
  letI : Etale Y.hom := Y.prop.2
  letI : Etale f := (tuples Y n).prop.2
  letI : IsFinite q := MorphismProperty.pullback_snd _ _ inferInstance
  letI : Etale q := MorphismProperty.pullback_snd _ _ inferInstance
  have hs (i : Fin n) : s i ≫ q = 𝟙 T := by simp [s, q]
  haveI (i : Fin n) : IsOpenImmersion (s i) := by
    letI : Mono (s i) := mono_of_mono_fac (hs i)
    letI : Etale (s i ≫ q) := by rw [hs]; infer_instance
    letI : Etale (s i) := Etale.of_comp _ q
    exact IsOpenImmersion.of_flat_of_mono _
  -- Exclude the diagonals and the image of points missed by all coordinate sections.
  let D : Set T := {t | ∀ i j : Fin n, i ≠ j → t ∉ equalCoordinates Y n i j}
  let B : Set P := (⋃ i, Set.range (s i))ᶜ
  have hD : IsOpen D := by
    have heq (i j : Fin n) : IsClosed (equalCoordinates Y n i j) := by
      exact (pullback.diagonal Y.hom).isClosedEmbedding.isClosed_range.preimage
        (pullback.lift (coordinate Y n i).left (coordinate Y n j).left
          (by rw [MorphismProperty.Over.w, MorphismProperty.Over.w])).continuous
    have h := isOpen_iInter_of_finite (fun i : Fin n ↦
      isOpen_iInter_of_finite (fun j : Fin n ↦
        isOpen_iInter_of_finite (fun _ : i ≠ j ↦ (heq i j).isOpen_compl)))
    convert h using 1
    ext t
    simp [D]
  have hB : IsClosed B := by
    exact (isOpen_iUnion (fun i ↦ (s i).isOpenEmbedding.isOpen_range)).isClosed_compl
  have hG : IsOpen (q '' B)ᶜ := (q.isClosedMap _ hB).isOpen_compl
  have hframe : frameLocus Y n = D ∩ (q '' B)ᶜ := by
    ext t
    let x := f t
    let Ω := AlgebraicClosure (X.residueField x)
    let point : Spec (.of Ω) ⟶ X :=
      Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) Ω)) ≫
        X.fromSpecResidueField x
    have hp : point default = x := X.fromSpecResidueField_apply x _
    obtain ⟨u, hu, hut⟩ := exists_fac_of_etale_of_isSepClosed f point t hp.symm
    let c : Fin n → (Scheme.FiniteEtale.fiber point).obj Y := fun i ↦
      Over.homMk (u ≫ (coordinate Y n i).left) (by
        change (u ≫ (coordinate Y n i).left) ≫ Y.hom = point
        rw [Category.assoc, MorphismProperty.Over.w]
        exact hu)
    -- A geometric lift detects equality of coordinates via the open diagonal.
    have hdistinct : t ∈ D ↔ Function.Injective c := by
      constructor
      · intro ht i j hij
        by_contra hne
        have hc : u ≫ (coordinate Y n i).left = u ≫ (coordinate Y n j).left :=
          congrArg (fun e : (Scheme.FiniteEtale.fiber point).obj Y ↦ e.left) hij
        have hd : u ≫ pullback.lift (coordinate Y n i).left (coordinate Y n j).left
            (by rw [MorphismProperty.Over.w, MorphismProperty.Over.w]) =
            (u ≫ (coordinate Y n i).left) ≫ pullback.diagonal Y.hom := by
          apply pullback.hom_ext
          · simp
          · simpa using hc.symm
        apply ht i j hne
        refine ⟨(u ≫ (coordinate Y n i).left) default, ?_⟩
        have h := congrArg (fun g : Spec (.of Ω) ⟶ pullback Y.hom Y.hom ↦ g default) hd
        simpa only [Scheme.Hom.comp_apply, hut, pullback.diagonal, Functor.id_obj] using h.symm
      · intro hc i j hij heq
        let d := pullback.diagonal Y.hom
        let a : T ⟶ pullback Y.hom Y.hom :=
          pullback.lift (coordinate Y n i).left (coordinate Y n j).left
            (by rw [MorphismProperty.Over.w, MorphismProperty.Over.w])
        let m := u ≫ a
        have hm : Set.range m ⊆ Set.range d := by
          rintro _ ⟨w, rfl⟩
          obtain rfl := Subsingleton.elim w (default : Spec (.of Ω))
          change a t ∈ Set.range d at heq
          simpa only [m, Scheme.Hom.comp_apply, hut] using heq
        let l := IsOpenImmersion.lift d m hm
        have hl : l ≫ d = m := IsOpenImmersion.lift_fac d m hm
        have hi : u ≫ (coordinate Y n i).left = l := by
          have h := hl =≫ pullback.fst Y.hom Y.hom
          simpa [d, m, a] using h.symm
        have hj : u ≫ (coordinate Y n j).left = l := by
          have h := hl =≫ pullback.snd Y.hom Y.hom
          simpa [d, m, a] using h.symm
        exact hij (hc (by
          apply Over.OverMorphism.ext
          exact hi.trans hj.symm))
    -- Open-immersion lifting identifies coverage of points with coverage of geometric lifts.
    have hexhaustive : t ∉ q '' B ↔ Function.Surjective c := by
      constructor
      · intro ht y
        let l : Spec (.of Ω) ⟶ P := pullback.lift y.left u ((Over.w y).trans hu.symm)
        have hlq : l ≫ q = u := by simp [l, q]
        have hlB : l default ∉ B := by
          intro hbad
          exact ht ⟨l default, hbad, by
            simpa only [← Scheme.Hom.comp_apply, hlq] using hut⟩
        obtain ⟨i, hi⟩ : ∃ i, l default ∈ Set.range (s i) := by
          simpa only [B, Set.mem_compl_iff, Set.mem_iUnion, not_not] using hlB
        have hrange : Set.range l ⊆ Set.range (s i) := by
          rintro _ ⟨w, rfl⟩
          simpa only [Subsingleton.elim w (default : Spec (.of Ω))] using hi
        let v := IsOpenImmersion.lift (s i) l hrange
        have hv : v ≫ s i = l := IsOpenImmersion.lift_fac (s i) l hrange
        have hvu : v = u := by
          have h := hv =≫ q
          simpa only [Category.assoc, hs, Category.comp_id, hlq] using h
        refine ⟨i, ?_⟩
        apply Over.OverMorphism.ext
        change u ≫ (coordinate Y n i).left = y.left
        have h := hv =≫ pullback.fst Y.hom f
        simpa only [hvu, Category.assoc, s, l, pullback.lift_fst] using h
      · intro hc ht
        obtain ⟨p, hpB, hpt⟩ := ht
        obtain ⟨l, hl, hlp⟩ := exists_fac_of_etale_of_isSepClosed q u p (hpt.trans hut.symm)
        let y : (Scheme.FiniteEtale.fiber point).obj Y :=
          Over.homMk (l ≫ pullback.fst Y.hom f) (by
            change (l ≫ pullback.fst Y.hom f) ≫ Y.hom = point
            rw [Category.assoc, pullback.condition, ← Category.assoc]
            rw [show l ≫ pullback.snd Y.hom f = u from hl]
            exact hu)
        obtain ⟨i, hi⟩ := hc y
        have hleft : u ≫ (coordinate Y n i).left = l ≫ pullback.fst Y.hom f :=
          congrArg (fun e : (Scheme.FiniteEtale.fiber point).obj Y ↦ e.left) hi
        have hsec : u ≫ s i = l := by
          apply pullback.hom_ext
          · simpa only [Category.assoc, s, pullback.lift_fst] using hleft
          · simpa only [Category.assoc, s, pullback.lift_snd, Category.comp_id] using hl.symm
        apply hpB
        apply Set.mem_iUnion.mpr
        refine ⟨i, u default, ?_⟩
        simpa only [← Scheme.Hom.comp_apply, hsec] using hlp
    have hcard : Nat.card ((Scheme.FiniteEtale.fiber point).obj Y) = degree Y x := rfl
    change (degree Y x = n ∧ t ∈ D) ↔ t ∈ D ∧ t ∉ q '' B
    constructor
    · rintro ⟨hdeg, ht⟩
      refine ⟨ht, hexhaustive.mpr ?_⟩
      let e : (Scheme.FiniteEtale.fiber point).obj Y ≃ Fin n :=
        (Finite.equivFin _).trans (finCongr (hcard.trans hdeg))
      have hinj : Function.Injective (e ∘ c) := e.injective.comp (hdistinct.mp ht)
      have hsurj := Finite.surjective_of_injective hinj
      intro y
      obtain ⟨i, hi⟩ := hsurj (e y)
      exact ⟨i, e.injective hi⟩
    · rintro ⟨ht, hgood⟩
      refine ⟨?_, ht⟩
      have hbij : Function.Bijective c := ⟨hdistinct.mp ht, hexhaustive.mp hgood⟩
      exact hcard.symm.trans ((Nat.card_congr (Equiv.ofBijective c hbij)).symm.trans
        (Nat.card_fin n))
  rw [hframe]
  exact hD.inter hG
/-- Restriction to the explicit open frame locus supplies the actual frame scheme. -/
def frameOpen (n : ℕ) : (tuples Y n).left.Opens :=
  ⟨frameLocus Y n, frameLocus_isOpen Y n⟩
/-- The frame scheme maps to the original base by its open inclusion and tuple map. -/
def frameMap (n : ℕ) : (frameOpen Y n).toScheme ⟶ X :=
  (frameOpen Y n).ι ≫ (tuples Y n).hom
set_option backward.isDefEq.respectTransparency false in
/-- The actual frame maps are étale. -/
instance frameMap_etale (n : ℕ) : Etale (frameMap Y n) := by
  letI : Etale (tuples Y n).hom := (tuples Y n).prop.2
  exact inferInstanceAs (Etale ((frameOpen Y n).ι ≫ (tuples Y n).hom))
set_option backward.isDefEq.respectTransparency false in
/-- A frame has a specified coordinate section of the pulled finite étale cover. -/
def coordinateSection (n : ℕ) (i : Fin n) :
    (frameOpen Y n).toScheme ⟶ pullback Y.hom (frameMap Y n) :=
  pullback.lift ((frameOpen Y n).ι ≫ (coordinate Y n i).left) (𝟙 _) (by
    rw [Category.assoc, MorphismProperty.Over.w (coordinate Y n i), Category.id_comp]
    rfl)
set_option backward.isDefEq.respectTransparency false in
/-- Coordinate sections are open immersions. -/
instance coordinateSection_isOpenImmersion (n : ℕ) (i : Fin n) :
    IsOpenImmersion (coordinateSection Y n i) := by
  let q := pullback.snd Y.hom (frameMap Y n)
  have h : coordinateSection Y n i ≫ q = 𝟙 _ := by
    simp [coordinateSection, q]
  letI : Mono (coordinateSection Y n i) := mono_of_mono_fac h
  letI : Etale Y.hom := Y.prop.2
  letI : Etale (coordinateSection Y n i ≫ q) := by rw [h]; infer_instance
  letI : Etale (coordinateSection Y n i) := Etale.of_comp _ q
  exact IsOpenImmersion.of_flat_of_mono _
set_option backward.isDefEq.respectTransparency false in
/-- Distinct coordinate sections of a frame have empty intersection. -/
theorem coordinateSections_disjoint (n : ℕ) {i j : Fin n} (hij : i ≠ j)
    {W : Scheme.{u}} (a b : W ⟶ (frameOpen Y n).toScheme)
    (hab : a ≫ coordinateSection Y n i = b ≫ coordinateSection Y n j) : IsEmpty W := by
  have hab' : a = b := by
    have h := hab =≫ pullback.snd Y.hom (frameMap Y n)
    simpa only [Category.assoc, coordinateSection, pullback.lift_snd, Category.comp_id] using h
  subst b
  have hc : (a ≫ (frameOpen Y n).ι) ≫ (coordinate Y n i).left =
      (a ≫ (frameOpen Y n).ι) ≫ (coordinate Y n j).left := by
    have h := hab =≫ pullback.fst Y.hom (frameMap Y n)
    simpa only [Category.assoc, coordinateSection, pullback.lift_fst] using h
  have hd : (a ≫ (frameOpen Y n).ι) ≫
      pullback.lift (coordinate Y n i).left (coordinate Y n j).left
        (by rw [MorphismProperty.Over.w, MorphismProperty.Over.w]) =
      ((a ≫ (frameOpen Y n).ι) ≫ (coordinate Y n i).left) ≫
        pullback.lift (f := Y.hom) (g := Y.hom) (𝟙 Y.left) (𝟙 Y.left) (by simp) := by
    apply pullback.hom_ext
    · simp
    · simpa using hc.symm
  refine ⟨fun w ↦ (show (a w).val ∉ equalCoordinates Y n i j from (a w).property.2 i j hij) ?_⟩
  exact ⟨(coordinate Y n i).left ((a w).val),
    (congrArg (fun f : W ⟶ pullback Y.hom Y.hom ↦ f w) hd).symm⟩
/-- The coordinates of an actual frame cover its pulled geometric fiber. -/
def coordinateCover (n : ℕ) : (pullback Y.hom (frameMap Y n)).OpenCover where
  I₀ := Fin n
  X _ := (frameOpen Y n).toScheme
  f i := coordinateSection Y n i
  mem₀ := by
    rw [presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun i ↦ inferInstance⟩
    intro p
    let q := pullback.snd Y.hom (frameMap Y n)
    let t : (frameOpen Y n).toScheme := q p
    let x : X := (tuples Y n).hom t.1
    let Ω := AlgebraicClosure (X.residueField x)
    let point : Spec (.of Ω) ⟶ X :=
      Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) Ω)) ≫
        X.fromSpecResidueField x
    have hp : point default = x := by
      exact X.fromSpecResidueField_apply x _
    letI : Etale Y.hom := Y.prop.2
    letI : Etale (frameMap Y n) := frameMap_etale Y n
    obtain ⟨s, hs, hst⟩ :=
      exists_fac_of_etale_of_isSepClosed (frameMap Y n) point t (by
        change x = point default
        exact hp.symm)
    letI : Etale q := MorphismProperty.pullback_snd _ _ inferInstance
    have hq : q p = s default := by
      simpa [t] using hst.symm
    obtain ⟨l, hl, hlp⟩ :=
      exists_fac_of_etale_of_isSepClosed q s p hq
    let F := Scheme.FiniteEtale.finiteFiber point
    let u : Spec (.of Ω) ⟶
        (Scheme.FiniteEtale.toEtale X).obj (tuples Y n) |>.left :=
      s ≫ (frameOpen Y n).ι
    let z : (Scheme.FiniteEtale.fiber point).obj (tuples Y n) :=
      Over.homMk u (by
        change u ≫ ((Scheme.FiniteEtale.toEtale X).obj (tuples Y n)).hom =
          (Over.mk point).hom
        change s ≫ (frameOpen Y n).ι ≫ (tuples Y n).hom = point at hs
        change s ≫ (frameOpen Y n).ι ≫ (tuples Y n).hom = (Over.mk point).hom at hs
        exact hs)
    let y : (Scheme.FiniteEtale.fiber point).obj Y :=
      Over.homMk (l ≫ pullback.fst Y.hom (frameMap Y n)) (by
        change (l ≫ pullback.fst Y.hom (frameMap Y n)) ≫ Y.hom = point
        rw [Category.assoc, pullback.condition, ← Category.assoc, hl]
        change s ≫ frameMap Y n = point
        exact hs)
    let c : Fin n → (Scheme.FiniteEtale.fiber point).obj Y :=
      fun i ↦ F.map (coordinate Y n i) z
    have hc : Function.Injective c := by
      intro i j hij
      by_contra hne
      have hleft :
          (s ≫ (frameOpen Y n).ι) ≫ (coordinate Y n i).left =
            (s ≫ (frameOpen Y n).ι) ≫ (coordinate Y n j).left := by
        have h' := congrArg
          (fun e : (Scheme.FiniteEtale.fiber point).obj Y ↦ e.left) hij
        change (u ≫ (coordinate Y n i).left) = (u ≫ (coordinate Y n j).left) at h'
        simpa [u] using h'
      have hsec : s ≫ coordinateSection Y n i = s ≫ coordinateSection Y n j := by
        apply pullback.hom_ext
        · simpa only [Category.assoc, coordinateSection, pullback.lift_fst,
            Functor.id_obj] using hleft
        · simp only [Category.assoc, coordinateSection, pullback.lift_snd, Category.comp_id]
      letI : IsEmpty (Spec (.of Ω)) :=
        coordinateSections_disjoint Y n hne s s hsec
      exact isEmptyElim (default : Spec (.of Ω))
    have hcard : Nat.card ((Scheme.FiniteEtale.fiber point).obj Y) = n := by
      simpa [degree, x, frameMap, point, Ω] using t.property.1
    let eY : (Scheme.FiniteEtale.fiber point).obj Y ≃ Fin n :=
      (Finite.equivFin _).trans (finCongr hcard)
    have hc_surj : Function.Surjective c := by
      let d : Fin n → Fin n := eY ∘ c
      have hd : Function.Injective d := eY.injective.comp hc
      have hd' : Function.Surjective d := Finite.surjective_of_injective hd
      intro v
      obtain ⟨i, hi⟩ := hd' (eY v)
      exact ⟨i, eY.injective hi⟩
    obtain ⟨i, hi⟩ := hc_surj y
    have hleft :
        (s ≫ (frameOpen Y n).ι) ≫ (coordinate Y n i).left =
          l ≫ pullback.fst Y.hom (frameMap Y n) := by
      have h' := congrArg
        (fun e : (Scheme.FiniteEtale.fiber point).obj Y ↦ e.left) hi
      change (u ≫ (coordinate Y n i).left) =
        l ≫ pullback.fst Y.hom (frameMap Y n) at h'
      simpa [u] using h'
    have hsec : s ≫ coordinateSection Y n i = l := by
      apply pullback.hom_ext
      · simpa only [Category.assoc, coordinateSection, pullback.lift_fst,
          Functor.id_obj] using hleft
      · simpa only [Category.assoc, coordinateSection, pullback.lift_snd, Category.comp_id]
          using hl.symm
    refine ⟨i, s default, ?_⟩
    have hpoint := congrArg (fun f : Spec (.of Ω) ⟶ pullback Y.hom (frameMap Y n) ↦
      f default) hsec
    change (coordinateSection Y n i) (s default) = p
    rw [← hlp]
    simpa only [Scheme.Hom.comp_apply] using hpoint
/-- A geometric frame yields a finite disjoint union evaluation map. -/
def evaluation (n : ℕ) :
    (∐ fun _ : Fin n ↦ (frameOpen Y n).toScheme) ⟶ pullback Y.hom (frameMap Y n) :=
  Sigma.desc (coordinateSection Y n)
/-- Inclusions of coordinate sections into their disjoint union agree on overlaps. -/
theorem coordinateInclusions_compatible (n : ℕ) (i j : Fin n) :
    pullback.fst (coordinateSection Y n i) (coordinateSection Y n j) ≫
        Sigma.ι (fun _ : Fin n ↦ (frameOpen Y n).toScheme) i =
      pullback.snd (coordinateSection Y n i) (coordinateSection Y n j) ≫
        Sigma.ι (fun _ : Fin n ↦ (frameOpen Y n).toScheme) j := by
  by_cases hij : i = j
  · subst j
    rw [fst_eq_snd_of_mono_eq]
  · letI : IsEmpty (pullback (C := Scheme) (coordinateSection Y n i) (coordinateSection Y n j)) :=
      coordinateSections_disjoint Y n hij (pullback.fst _ _) (pullback.snd _ _)
        pullback.condition
    exact isInitialOfIsEmpty.hom_ext _ _
/-- The reverse coordinates glue the actual coproduct inclusions over the coordinate open cover. -/
def evaluationInverse (n : ℕ) :
    pullback Y.hom (frameMap Y n) ⟶ ∐ fun _ : Fin n ↦ (frameOpen Y n).toScheme :=
  (coordinateCover Y n).glueMorphisms
    (Sigma.ι (fun _ : Fin n ↦ (frameOpen Y n).toScheme))
    (coordinateInclusions_compatible Y n)
set_option backward.isDefEq.respectTransparency false in
/-- Both directions of the split finite étale chart are concretely specified. -/
def evaluationIso (n : ℕ) :
    (∐ fun _ : Fin n ↦ (frameOpen Y n).toScheme) ≅ pullback Y.hom (frameMap Y n) where
  hom := evaluation Y n
  inv := evaluationInverse Y n
  hom_inv_id := by
    apply Sigma.hom_ext
    intro i
    simp only [evaluation, Sigma.ι_desc_assoc, evaluationInverse,
      ← show (coordinateCover Y n).f i = coordinateSection Y n i from rfl,
      Scheme.Cover.ι_glueMorphisms, Category.comp_id]
  inv_hom_id := by
    apply (coordinateCover Y n).hom_ext
    intro i
    change coordinateSection Y n i ≫ evaluationInverse Y n ≫ evaluation Y n =
      coordinateSection Y n i ≫ 𝟙 _
    simp only [evaluationInverse,
      ← show (coordinateCover Y n).f i = coordinateSection Y n i from rfl,
      Scheme.Cover.ι_glueMorphisms_assoc]
    change Sigma.ι _ i ≫ evaluation Y n = coordinateSection Y n i ≫ 𝟙 _
    simp [evaluation]
/-- Frame charts of each degree give the actual small étale chart family. -/
def chart (n : ℕ) : X.Etale := Scheme.Etale.mk (frameMap Y n)
/-- Each actual frame chart maps to the identity étale object over the base. -/
def chartToBase (n : ℕ) : chart Y n ⟶ Scheme.Etale.mk (𝟙 X) :=
  MorphismProperty.Over.homMk (frameMap Y n) (by
    change frameMap Y n ≫ 𝟙 X = frameMap Y n
    exact Category.comp_id _)
set_option backward.isDefEq.respectTransparency false in
/-- Enumerating a geometric fiber gives a frame lying over the specified base point. -/
theorem exists_frame_over (x : X) :
    ∃ t : (tuples Y (degree Y x)).left,
      t ∈ frameLocus Y (degree Y x) ∧ (tuples Y (degree Y x)).hom t = x := by
  classical
  letI : Etale Y.hom := Y.prop.2
  let Ω := AlgebraicClosure (X.residueField x)
  let point : Spec (.of Ω) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) Ω)) ≫ X.fromSpecResidueField x
  have hp : point default = x := by
    exact X.fromSpecResidueField_apply x _
  let n := degree Y x
  let F := Scheme.FiniteEtale.finiteFiber point
  let e : Fin n ≃ (Scheme.FiniteEtale.fiber point).obj Y := (Finite.equivFin _).symm
  let z : F.obj (tuples Y n) :=
    inv (piComparison F (fun _ : Fin n ↦ Y))
      ((FintypeCat.productEquiv (fun _ : Fin n ↦ F.obj Y)).symm (fun i ↦ e i))
  have hz (i : Fin n) : F.map (coordinate Y n i) z = e i := by
    change (inv (piComparison F _) ≫ F.map (Pi.π _ i)) _ = _
    simp only [inv_piComparison_comp_map_π, FintypeCat.productEquiv_symm_comp_π_apply]
  let t : (tuples Y n).left := z.left (default : Spec (.of Ω))
  have htx : (tuples Y n).hom t = x := by
    change (z.left ≫ (tuples Y n).hom) (default : Spec (.of Ω)) = x
    have hw : z.left ≫ (tuples Y n).hom = point := Over.w z
    exact (congrArg (fun f : Spec (.of Ω) ⟶ X ↦ f default) hw).trans hp
  have ht : t ∈ frameLocus Y n := by
    refine ⟨?_, ?_⟩
    · change degree Y ((tuples Y n).hom t) = n
      rw [htx]
    · intro i j hij heq
      let d := pullback.diagonal Y.hom
      let a : (tuples Y n).left ⟶ pullback Y.hom Y.hom :=
        pullback.lift (coordinate Y n i).left (coordinate Y n j).left
          (by rw [MorphismProperty.Over.w, MorphismProperty.Over.w])
      let m : Spec (.of Ω) ⟶ pullback Y.hom Y.hom := z.left ≫ a
      have hm : Set.range m ⊆ Set.range d := by
        rintro _ ⟨w, rfl⟩
        obtain rfl := Subsingleton.elim w (default : Spec (.of Ω))
        exact heq
      let l := IsOpenImmersion.lift d m hm
      have hl : l ≫ d = m := IsOpenImmersion.lift_fac d m hm
      have hi : z.left ≫ (coordinate Y n i).left = l := by
        have h := hl =≫ pullback.fst Y.hom Y.hom
        simpa [d, m, a] using h.symm
      have hj : z.left ≫ (coordinate Y n j).left = l := by
        have h := hl =≫ pullback.snd Y.hom Y.hom
        simpa [d, m, a] using h.symm
      have hmap : F.map (coordinate Y n i) z = F.map (coordinate Y n j) z := by
        apply Over.OverMorphism.ext
        exact hi.trans hj.symm
      exact hij (e.injective ((hz i).symm.trans (hmap.trans (hz j))))
  exact ⟨t, ht, htx⟩
/-- Actual finite-degree frame charts cover every geometric fiber of the base. -/
theorem charts_covering :
    Sieve.ofArrows (chart Y) (chartToBase Y)
      ∈ X.smallEtaleTopology (Scheme.Etale.mk (𝟙 X)) := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨t, ht, htx⟩ := exists_frame_over Y x
  exact Set.mem_iUnion.mpr ⟨degree Y x, ⟨t, ht⟩, htx⟩
/-- The pulled cover regarded as an object over the actual frame chart. -/
def pulledObject (n : ℕ) : Over (chart Y n) := by
  letI : Etale Y.hom := Y.prop.2
  letI : Etale (pullback.snd Y.hom (frameMap Y n)) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  exact Over.mk (MorphismProperty.Over.homMk (pullback.snd Y.hom (frameMap Y n))
    (by rfl) :
    Scheme.Etale.mk (pullback.snd Y.hom (frameMap Y n) ≫ frameMap Y n) ⟶ chart Y n)
set_option backward.isDefEq.respectTransparency false in
/-- Each coordinate section is the actual inclusion of a terminal slice branch. -/
def branch (n : ℕ) (i : ULift.{u + 1} (Fin n)) : Over.mk (𝟙 (chart Y n)) ⟶ pulledObject Y n :=
  Over.homMk (MorphismProperty.Over.homMk (coordinateSection Y n i.down) (by
    change coordinateSection Y n i.down ≫
      (pullback.snd Y.hom (frameMap Y n) ≫ frameMap Y n) = frameMap Y n
    simp only [coordinateSection, pullback.lift_snd_assoc, Category.id_comp])) (by
      apply MorphismProperty.Over.Hom.ext
      change coordinateSection Y n i.down ≫ pullback.snd Y.hom (frameMap Y n) = 𝟙 _
      simp [coordinateSection])
instance branch_mono (n : ℕ) (i : ULift.{u + 1} (Fin n)) : Mono (branch Y n i) := by
  constructor
  intro V a b hab
  apply Over.OverMorphism.ext
  exact (Over.w a).trans (Over.w b).symm
def branchCofan (n : ℕ) : Cofan fun _ : ULift.{u + 1} (Fin n) ↦ Over.mk (𝟙 (chart Y n)) :=
  Cofan.mk (pulledObject Y n) (branch Y n)
set_option backward.isDefEq.respectTransparency false in
theorem branchCovering (n : ℕ) : Sieve.ofArrows _ (branchCofan Y n).inj ∈
    (X.smallEtaleTopology.over (chart Y n)) (pulledObject Y n) := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows,
    Scheme.ofArrows_mem_smallEtaleTopology_iff]
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨i, t, ht⟩ := (coordinateCover Y n).exists_eq p
  exact Set.mem_iUnion.mpr ⟨ULift.up i, t, ht⟩
theorem branchDisjoint (n : ℕ) {i j : ULift.{u + 1} (Fin n)} (hij : i ≠ j)
    {V : Over (chart Y n)} (a : V ⟶ Over.mk (𝟙 (chart Y n)))
    (b : V ⟶ Over.mk (𝟙 (chart Y n)))
    (hab : a ≫ (branchCofan Y n).inj i = b ≫ (branchCofan Y n).inj j) :
    (⊥ : Sieve V) ∈ (X.smallEtaleTopology.over (chart Y n)) V := by
  have hij' : i.down ≠ j.down := fun h ↦ hij (ULift.ext _ _ h)
  letI : IsEmpty V.left.left := coordinateSections_disjoint Y n hij' a.left.left b.left.left
    (congrArg (fun f ↦ f.left.left) hab)
  rw [GrothendieckTopology.mem_over_iff, map_bot]
  have h : Sieve.ofArrows (fun i : Empty ↦ Empty.elim i)
      (fun i ↦ Empty.elim i) ∈ X.smallEtaleTopology V.left := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    exact Set.eq_univ_of_forall fun x ↦ isEmptyElim x
  convert h using 1
  symm
  apply le_antisymm ?_ bot_le
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro W f ⟨i⟩
  exact Empty.elim i
/-- The constant-chart comparison descends the actual disjoint coordinate cover in both directions. -/
def constantChartIso (n : ℕ)
    [HasWeakSheafify (X.smallEtaleTopology.over (chart Y n)) (Type (u + 1))] :
    (constantSheaf (X.smallEtaleTopology.over (chart Y n)) (Type (u + 1))).obj
        (ULift.{u + 1} (Fin n)) ≅
      (X.smallEtaleTopology.over (chart Y n)).sheafifiedRepresentable (pulledObject Y n) := by
  letI : ∀ i, Mono ((branchCofan Y n).inj i) := fun i ↦ branch_mono Y n i
  exact GrothendieckTopology.constantSheafIsoOfDisjointCover.{u + 1, u + 1, u}
    (X.smallEtaleTopology.over (chart Y n)) Over.mkIdTerminal _ (branchCofan Y n)
    (branchCovering Y n) (branchDisjoint Y n)
set_option backward.isDefEq.respectTransparency false in
/-- Restricting raw Yoneda to the frame slice is actual scheme pullback on maps. -/
def rawRepresentationSliceIso (n : ℕ) :
    (Over.forget (chart Y n)).op ⋙ uliftYoneda.{u + 1}.obj ((Scheme.FiniteEtale.toEtale X).obj Y) ≅
      uliftYoneda.{u + 1}.obj (pulledObject Y n) :=
  NatIso.ofComponents
    (fun V ↦ Equiv.toIso
      { toFun := fun h ↦
          ⟨Over.homMk (MorphismProperty.Over.homMk
            (pullback.lift h.down.left V.unop.hom.left (by
              exact (MorphismProperty.Over.w h.down).trans
                (MorphismProperty.Over.w V.unop.hom).symm)) (by
                  change pullback.lift _ _ _ ≫
                    (pullback.snd Y.hom (frameMap Y n) ≫ frameMap Y n) = _
                  rw [pullback.lift_snd_assoc]
                  exact MorphismProperty.Over.w V.unop.hom)) (by
                    apply MorphismProperty.Over.Hom.ext
                    exact pullback.lift_snd _ _ _)⟩
        invFun := fun h ↦
          ⟨MorphismProperty.Over.homMk
            (h.down.left.left ≫ pullback.fst Y.hom (frameMap Y n)) (by
              change (h.down.left.left ≫ pullback.fst Y.hom (frameMap Y n)) ≫ Y.hom = _
              rw [Category.assoc, pullback.condition, ← Category.assoc]
              exact MorphismProperty.Over.w h.down.left)⟩
        left_inv := by
          intro h
          apply ULift.ext
          apply MorphismProperty.Over.Hom.ext
          exact pullback.lift_fst _ _ _
        right_inv := by
          intro h
          apply ULift.ext
          apply Over.OverMorphism.ext
          apply MorphismProperty.Over.Hom.ext
          apply pullback.hom_ext
          · simp
          · change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
            rw [pullback.lift_snd]
            exact (congrArg (fun f ↦ f.left) (Over.w h.down)).symm })
    (by
      intro V W f
      apply ConcreteCategory.hom_ext
      intro h
      apply ULift.ext
      apply Over.OverMorphism.ext
      apply MorphismProperty.Over.Hom.ext
      apply pullback.hom_ext
      · change pullback.lift _ _ _ ≫ pullback.fst _ _ =
          f.unop.left.left ≫ pullback.lift _ _ _ ≫ pullback.fst _ _
        simp only [pullback.lift_fst, pullback.lift_fst_assoc]
        rfl
      · change pullback.lift _ _ _ ≫ pullback.snd _ _ =
          f.unop.left.left ≫ pullback.lift _ _ _ ≫ pullback.snd _ _
        simp only [pullback.lift_snd, pullback.lift_snd_assoc]
        exact (congrArg (fun k ↦ k.left) (Over.w f.unop)).symm)
/-- Native continuous/cocontinuous slice restriction commutes with sheafification. -/
def representationSliceIso (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
    [HasWeakSheafify (X.smallEtaleTopology.over (chart Y n)) (Type (u + 1))] :
    (X.smallEtaleTopology.sheafifiedRepresentable
      ((Scheme.FiniteEtale.toEtale X).obj Y)).over (chart Y n) ≅
      (X.smallEtaleTopology.over (chart Y n)).sheafifiedRepresentable (pulledObject Y n) :=
  ((Over.forget (chart Y n)).pushforwardContinuousSheafificationCompatibility
    (Type (u + 1)) (X.smallEtaleTopology.over (chart Y n)) X.smallEtaleTopology).symm.app
      (uliftYoneda.{u + 1}.obj ((Scheme.FiniteEtale.toEtale X).obj Y)) ≪≫
    (presheafToSheaf (X.smallEtaleTopology.over (chart Y n)) (Type (u + 1))).mapIso
      (rawRepresentationSliceIso Y n)
/-- The actual represented sheaf is constant on each frame chart, with both maps specified. -/
def representedConstantChartIso (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
    [HasWeakSheafify (X.smallEtaleTopology.over (chart Y n)) (Type (u + 1))] :
    (X.smallEtaleTopology.sheafifiedRepresentable
      ((Scheme.FiniteEtale.toEtale X).obj Y)).over (chart Y n) ≅
      (constantSheaf (X.smallEtaleTopology.over (chart Y n)) (Type (u + 1))).obj
        (ULift.{u + 1} (Fin n)) :=
  representationSliceIso Y n ≪≫ (constantChartIso Y n).symm
/-- Frame charts refined over any actual étale test object by native pullback. -/
def refinedChart (U : X.Etale) (n : ℕ) : Over U :=
  Over.mk (pullback.snd (chartToBase Y n) (MorphismProperty.Over.homMk U.hom (Category.comp_id U.hom)))
/-- Refined frame charts have the actual projection to their original frame. -/
def refinedChartToFrame (U : X.Etale) (n : ℕ) : (refinedChart Y U n).left ⟶ chart Y n :=
  pullback.fst (chartToBase Y n) (MorphismProperty.Over.homMk U.hom (Category.comp_id U.hom))
/-- True frame coverage remains a covering family after the actual test pullback. -/
theorem refinedCharts_covering (U : X.Etale) :
    (X.smallEtaleTopology.over U).CoversTop (refinedChart Y U) := by
  apply (X.smallEtaleTopology.over U).coversTop_iff_of_isTerminal
    (Over.mk (𝟙 U)) Over.mkIdTerminal (refinedChart Y U) |>.2
  rw [← Sieve.ofArrows_eq_ofObjects Over.mkIdTerminal _ (fun n ↦
    Over.homMk (refinedChart Y U n).hom (Category.comp_id _))]
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  have h := X.smallEtaleTopology.pullback_stable
    (MorphismProperty.Over.homMk U.hom (Category.comp_id U.hom)) (charts_covering Y)
  change Sieve.ofArrows (fun n ↦ (refinedChart Y U n).left)
    (fun n ↦ (refinedChart Y U n).hom) ∈ X.smallEtaleTopology U
  change Sieve.ofArrows
    (fun n ↦ pullback (chartToBase Y n)
      (MorphismProperty.Over.homMk U.hom (Category.comp_id U.hom)))
    (fun n ↦ pullback.snd (chartToBase Y n)
      (MorphismProperty.Over.homMk U.hom (Category.comp_id U.hom))) ∈ X.smallEtaleTopology U
  rw [Sieve.ofArrows_eq_pullback_of_isPullback (chartToBase Y)
    (fun n ↦ (IsPullback.of_hasPullback _ _).flip)]
  exact h
/-- Actual constant chart maps persist on the native refined cover. -/
def refinedConstantChartIso (U : X.Etale) (n : ℕ)
    [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
    [∀ V : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over V) (Type (u + 1))] :
    (X.smallEtaleTopology.sheafifiedRepresentable
      ((Scheme.FiniteEtale.toEtale X).obj Y)).over (refinedChart Y U n).left ≅
      (constantSheaf (X.smallEtaleTopology.over (refinedChart Y U n).left) (Type (u + 1))).obj
        (ULift.{u + 1} (Fin n)) :=
  (Sheaf.pushforwardOverMapIso _ (refinedChartToFrame Y U n)).symm ≪≫
    ((Over.map (refinedChartToFrame Y U n)).sheafPushforwardContinuous (Type (u + 1))
      (X.smallEtaleTopology.over (refinedChart Y U n).left)
      (X.smallEtaleTopology.over (chart Y n))).mapIso (representedConstantChartIso Y n) ≪≫
    ((Over.map (refinedChartToFrame Y U n)).pushforwardContinuousSheafificationCompatibility
      (Type (u + 1)) (X.smallEtaleTopology.over (refinedChart Y U n).left)
      (X.smallEtaleTopology.over (chart Y n))).symm.app
        ((Functor.const (Over (chart Y n))ᵒᵖ).obj (ULift.{u + 1} (Fin n)))
/-- The universe-small actual frame family covers the slice over any test object. -/
theorem refinedCharts_ulift_covering (U : X.Etale) :
    (X.smallEtaleTopology.over U).CoversTop
      (fun n : ULift.{u + 1} ℕ ↦ refinedChart Y U n.down) := by
  intro V
  apply (X.smallEtaleTopology.over U).superset_covering _ (refinedCharts_covering Y U V)
  intro W f hf
  obtain ⟨n, ⟨a⟩⟩ := hf
  exact ⟨ULift.up n, ⟨a⟩⟩
/-- Represented finite étale sheaves have the implemented frame covers and constant chart maps. -/
instance represented_isFiniteLocallyConstant
    [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
    [∀ V : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over V) (Type (u + 1))] :
    Sheaf.IsFiniteLocallyConstant (X.smallEtaleTopology.sheafifiedRepresentable
      ((Scheme.FiniteEtale.toEtale X).obj Y)) where
  existsConstantCover U :=
    ⟨ULift.{u + 1} ℕ, (fun n ↦ refinedChart Y U n.down),
      refinedCharts_ulift_covering Y U,
      fun n ↦ ⟨ULift.{u + 1} (Fin n.down), inferInstance,
        ⟨refinedConstantChartIso Y U n.down⟩⟩⟩
end AlgebraicGeometry.Scheme.FiniteEtale.GeometricFrames
