module

public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.PageZeroMorphism

/-!
# Morphisms of Associated Spectral Sequences

This file packages spectral-sequence morphisms compatible with a filtered-complex morphism and
provides their identity, composition, uniqueness, existence, and first-page computation API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FilteredComplex

/-- A spectral-sequence morphism is compatible with a filtered-complex morphism relative to
chosen associations when it commutes with their zeroth-page graded-piece comparisons. This is
the representation-independent compatibility notion used by general functoriality; the
association coherence laws propagate it through the representative classes on every page. -/
@[stacks 012O "compatible morphism of associated spectral sequences"]
def Association.IsCompatible {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E')
    (α : K ⟶ L) (φ : E ⟶ E') : Prop :=
  Page.Zero.IsCompatible A.toComparison B.toComparison α φ

namespace Association.IsCompatible

/-! ### Explicit page maps

The restrictions to cycles and boundary-cycle intersections use fully proved
factorisations. Their composites with the monic inclusions specify them uniquely;
the quotient map is the cokernel map of the resulting square. -/

/-- An ambient map preserving two subobjects preserves their intersection. -/
theorem map_inf_factors {X Y : C} (a : X ⟶ Y)
    (P Q : Subobject X) (P' Q' : Subobject Y)
    (hP : P'.Factors (P.arrow ≫ a)) (hQ : Q'.Factors (Q.arrow ≫ a)) :
    (P' ⊓ Q').Factors ((P ⊓ Q).arrow ≫ a) := by
  apply (Subobject.inf_factors _).mpr
  constructor
  · simpa only [Subobject.ofLE_arrow_assoc] using
      Subobject.factors_of_factors_right (Subobject.ofLE _ _ _root_.inf_le_left) hP
  · simpa only [Subobject.ofLE_arrow_assoc] using
      Subobject.factors_of_factors_right (Subobject.ofLE _ _ _root_.inf_le_right) hQ

/-- An ambient map preserving two subobjects preserves their sum. -/
theorem map_sup_factors {X Y : C} (a : X ⟶ Y)
    (P Q : Subobject X) (P' Q' : Subobject Y)
    (hP : P'.Factors (P.arrow ≫ a)) (hQ : Q'.Factors (Q.arrow ≫ a)) :
    (P' ⊔ Q').Factors ((P ⊔ Q).arrow ≫ a) := by
  apply (pullback_factors_iff a _ _).mp
  apply Subobject.factors_of_le _ (show P ⊔ Q ≤
      (Subobject.pullback a).obj (P' ⊔ Q') from ?_)
    (Subobject.factors_self _)
  apply sup_le
  · exact (Subobject.le_of_factors (pullback_factors a _ _ hP)).trans
      ((Subobject.pullback a).monotone _root_.le_sup_left)
  · exact (Subobject.le_of_factors (pullback_factors a _ _ hQ)).trans
      ((Subobject.pullback a).monotone _root_.le_sup_right)

/-- The chain-map square preserves strict page cycles. This proof uses only the
stage-preservation certificates of the supplied map and pullback universal properties. -/
theorem strictCycleMap_factors {K L : FilteredComplex C}
    (α : K ⟶ L) (r : ℕ) (n p : ℤ) :
    (Page.Representative.strictCycle L r n p).Factors
      ((Page.Representative.strictCycle K r n p).arrow ≫ (α.f n).hom) := by
  apply map_inf_factors
  · exact (α.f n).preserves p
  · apply pullback_factors
    have hcomm := congrArg DecreasingFilteredObject.Hom.hom (α.comm n (n + 1))
    change (α.f n).hom ≫ (L.d n (n + 1)).hom =
      (K.d n (n + 1)).hom ≫ (α.f (n + 1)).hom at hcomm
    rw [Category.assoc, hcomm, ← Category.assoc,
      ← (Subobject.isPullback (K.d n (n + 1)).hom
        ((K.X (n + 1)).filtration.stage (p + r))).w, Category.assoc]
    exact Subobject.factors_of_factors_right _ ((α.f (n + 1)).preserves (p + r))

/-- Fully proved preservation of the enlarged page-cycle representative. -/
theorem cycleMap_factors {K L : FilteredComplex C}
    (α : K ⟶ L) (r : ℕ) (n p : ℤ) :
    (Page.Representative.cycle L r n p).Factors
      ((Page.Representative.cycle K r n p).arrow ≫ (α.f n).hom) := by
  exact map_sup_factors _ _ _ _ _ (strictCycleMap_factors α r n p)
    ((α.f n).preserves (p + 1))

/-- The chain-map square preserves the image of the preceding filtration stage. -/
theorem boundaryImageMap_factors {K L : FilteredComplex C}
    (α : K ⟶ L) (n s : ℤ) :
    (imageSubobject (((L.X (n - 1)).filtration.stage s).arrow ≫
      (L.d (n - 1) n).hom)).Factors
      ((imageSubobject (((K.X (n - 1)).filtration.stage s).arrow ≫
        (K.d (n - 1) n).hom)).arrow ≫ (α.f n).hom) := by
  let sq : Arrow.mk (((K.X (n - 1)).filtration.stage s).arrow ≫
      (K.d (n - 1) n).hom) ⟶
      Arrow.mk (((L.X (n - 1)).filtration.stage s).arrow ≫
        (L.d (n - 1) n).hom) :=
    Arrow.homMk' ((α.f (n - 1)).stageMap s) (α.f n).hom (by
      have hcomm := congrArg DecreasingFilteredObject.Hom.hom (α.comm (n - 1) n)
      change (α.f (n - 1)).hom ≫ (L.d (n - 1) n).hom =
        (K.d (n - 1) n).hom ≫ (α.f n).hom at hcomm
      simp only [← Category.assoc, DecreasingFilteredObject.Hom.stageMap_arrow]
      simp only [Category.assoc, hcomm])
  exact (Subobject.factors_iff _ _).mpr
    ⟨imageSubobjectMap sq, imageSubobjectMap_arrow sq⟩

/-- Fully proved preservation of the page-boundary representative. -/
theorem boundaryMap_factors {K L : FilteredComplex C}
    (α : K ⟶ L) (r : ℕ) (n p : ℤ) :
    (Page.Representative.boundary L r n p).Factors
      ((Page.Representative.boundary K r n p).arrow ≫ (α.f n).hom) := by
  apply map_sup_factors
  · exact map_inf_factors _ _ _ _ _ ((α.f n).preserves p)
      (boundaryImageMap_factors α n (p - r + 1))
  · exact (α.f n).preserves (p + 1)

/-- Fully proved preservation of the relations defining the page quotient. -/
theorem intersectionMap_factors {K L : FilteredComplex C}
    (α : K ⟶ L) (r : ℕ) (n p : ℤ) :
    (Page.Representative.boundary L r n p ⊓ Page.Representative.cycle L r n p).Factors
      ((Page.Representative.boundary K r n p ⊓ Page.Representative.cycle K r n p).arrow ≫
        (α.f n).hom) := by
  exact map_inf_factors _ _ _ _ _ (boundaryMap_factors α r n p)
    (cycleMap_factors α r n p)

/-- The unique restriction of the ambient component to page-cycle representatives. -/
def cycleMap
    {K L : FilteredComplex C} (α : K ⟶ L) (r : ℕ) (n p : ℤ) :
    (Page.Representative.cycle K r n p : C) ⟶
      (Page.Representative.cycle L r n p : C) :=
  (Page.Representative.cycle L r n p).factorThru
    ((Page.Representative.cycle K r n p).arrow ≫ (α.f n).hom)
    (cycleMap_factors α r n p)

/-- The unique restriction of the ambient component to the relations in the page quotient. -/
def intersectionMap
    {K L : FilteredComplex C} (α : K ⟶ L) (r : ℕ) (n p : ℤ) :
    ((Page.Representative.boundary K r n p ⊓ Page.Representative.cycle K r n p : Subobject (K.X n).obj) : C) ⟶
      ((Page.Representative.boundary L r n p ⊓ Page.Representative.cycle L r n p : Subobject (L.X n).obj) : C) :=
  (Page.Representative.boundary L r n p ⊓ Page.Representative.cycle L r n p).factorThru
    ((Page.Representative.boundary K r n p ⊓ Page.Representative.cycle K r n p).arrow ≫
      (α.f n).hom)
    (intersectionMap_factors α r n p)

/-- The cycle restriction recovers the original map after the target inclusion. -/
@[reassoc (attr := simp)]
theorem cycleMap_arrow {K L : FilteredComplex C}
    (α : K ⟶ L) (r : ℕ) (n p : ℤ) :
    cycleMap α r n p ≫ (Page.Representative.cycle L r n p).arrow =
      (Page.Representative.cycle K r n p).arrow ≫ (α.f n).hom :=
  Subobject.factorThru_arrow _ _ _

/-- The restriction to relations recovers the original map after the target inclusion. -/
@[reassoc (attr := simp)]
theorem intersectionMap_arrow {K L : FilteredComplex C}
    (α : K ⟶ L) (r : ℕ) (n p : ℤ) :
    intersectionMap α r n p ≫
        (Page.Representative.boundary L r n p ⊓ Page.Representative.cycle L r n p).arrow =
      (Page.Representative.boundary K r n p ⊓ Page.Representative.cycle K r n p).arrow ≫
        (α.f n).hom :=
  Subobject.factorThru_arrow _ _ _

@[stacks 012O "cycle-intersection square for the canonical quotient map"]
theorem quotientMap_comm
    {K L : FilteredComplex C} (α : K ⟶ L) (r : ℕ) (n p : ℤ) :
    Subobject.ofLE (Page.Representative.boundary K r n p ⊓ Page.Representative.cycle K r n p)
        (Page.Representative.cycle K r n p) _root_.inf_le_right ≫ cycleMap α r n p =
      intersectionMap α r n p ≫
        Subobject.ofLE (Page.Representative.boundary L r n p ⊓ Page.Representative.cycle L r n p)
          (Page.Representative.cycle L r n p) _root_.inf_le_right := by
  apply (cancel_mono (Page.Representative.cycle L r n p).arrow).1
  simp [cycleMap, intersectionMap, Category.assoc]

/-- The induced map on the actual cycle/boundary quotient, constructed as a cokernel map. -/
def quotientMap
    {K L : FilteredComplex C} (α : K ⟶ L) (r : ℕ) (n p : ℤ) :
    Page.Representative.quotient K r n p ⟶
      Page.Representative.quotient L r n p :=
  DecreasingFilteredObject.Hom.Page.Map.map (intersectionMap α r n p) (cycleMap α r n p)
    (quotientMap_comm α r n p)

@[reassoc (attr := simp), stacks 012O "representative formula for the canonical quotient map"]
theorem toQuotient_quotientMap
    {K L : FilteredComplex C} (α : K ⟶ L) (r : ℕ) (n p : ℤ) :
    Page.Representative.toQuotient K r n p ≫ quotientMap α r n p =
      cycleMap α r n p ≫ Page.Representative.toQuotient L r n p := by
  exact cokernel.π_desc _ _ _

/-- The constructed quotient map is induced by the original degreewise map. -/
theorem quotientMap_isInduced {K L : FilteredComplex C}
    (α : K ⟶ L) (r : ℕ) (n p : ℤ) :
    Page.Map.IsInduced α r n p (quotientMap α r n p) := by
  refine ⟨cycleMap α r n p, Subobject.factorThru_arrow _ _ _, ?_⟩
  exact toQuotient_quotientMap α r n p

@[stacks 012O "canonical quotient map on every finite page"]
def pageMap
    {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (α : K ⟶ L)
    (r : ℕ) (p q : ℤ) : (E.page r).X (p, q) ⟶ (E'.page r).X (p, q) :=
  (A.toPresentation.entryIso r p q).hom ≫
    quotientMap α r (p + q) p ≫
    (B.toPresentation.entryIso r p q).inv

set_option backward.isDefEq.respectTransparency false in
/-- In total-degree coordinates, the canonical page map has no entry reindexing transports. -/
theorem pageMap_sub {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (α : K ⟶ L)
    (r : ℕ) (n p : ℤ) :
    pageMap A B α r p (n - p) =
      (A.pageIso r n p).hom ≫ quotientMap α r n p ≫ (B.pageIso r n p).inv := by
  have H (m : ℤ) (hm : m = n) :
      eqToHom (congrArg (fun t : ℤ ↦ (E.page r).X (p, t - p)) hm).symm ≫
          (A.pageIso r m p).hom ≫ quotientMap α r m p ≫ (B.pageIso r m p).inv ≫
          eqToHom (congrArg (fun t : ℤ ↦ (E'.page r).X (p, t - p)) hm) =
        (A.pageIso r n p).hom ≫ quotientMap α r n p ≫ (B.pageIso r n p).inv := by
    subst m
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  simpa only [pageMap, Page.Presentation.entryIso, Iso.trans_hom, Iso.trans_inv,
    eqToIso.hom, eqToIso.inv, Category.assoc] using H (p + (n - p)) (by omega)

@[stacks 012O "canonical page map is induced by the filtered-complex map"]
theorem canonical_pageMap_isInduced
    {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (α : K ⟶ L)
    (r : ℕ) (p q : ℤ) :
    Page.Map.IsInduced α r (p + q) p
      ((A.toPresentation.entryIso r p q).inv ≫ pageMap A B α r p q ≫
        (B.toPresentation.entryIso r p q).hom) := by
  simpa only [pageMap, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id] using quotientMap_isInduced α r (p + q) p

set_option backward.isDefEq.respectTransparency false in
/-- The canonical quotient map sends strict representatives by their ambient restriction. -/
theorem strictToQuotient_naturality {K L : FilteredComplex C}
    (α : K ⟶ L) (r : ℕ) (n p : ℤ)
    (f : (Page.Representative.strictCycle K r n p : C) ⟶
      (Page.Representative.strictCycle L r n p : C))
    (hf : f ≫ (Page.Representative.strictCycle L r n p).arrow =
      (Page.Representative.strictCycle K r n p).arrow ≫ (α.f n).hom) :
    Page.Representative.strictToQuotient K r n p ≫ quotientMap α r n p =
      f ≫ Page.Representative.strictToQuotient L r n p := by
  change (Subobject.ofLE _ _ _root_.le_sup_left ≫
    Page.Representative.toQuotient K r n p) ≫ _ =
    f ≫ (Subobject.ofLE _ _ _root_.le_sup_left ≫ Page.Representative.toQuotient L r n p)
  rw [Category.assoc, toQuotient_quotientMap, ← Category.assoc, ← Category.assoc]
  congr 1
  apply (cancel_mono (Page.Representative.cycle L r n p).arrow).1
  let iK := Subobject.ofLE (Page.Representative.strictCycle K r n p)
    (Page.Representative.cycle K r n p) _root_.le_sup_left
  let iL := Subobject.ofLE (Page.Representative.strictCycle L r n p)
    (Page.Representative.cycle L r n p) _root_.le_sup_left
  change (iK ≫ cycleMap α r n p) ≫ (Page.Representative.cycle L r n p).arrow =
    (f ≫ iL) ≫ (Page.Representative.cycle L r n p).arrow
  calc
    _ = iK ≫ (cycleMap α r n p ≫ (Page.Representative.cycle L r n p).arrow) :=
      Category.assoc _ _ _
    _ = iK ≫ ((Page.Representative.cycle K r n p).arrow ≫ (α.f n).hom) :=
      congrArg (fun g ↦ iK ≫ g) (cycleMap_arrow α r n p)
    _ = (iK ≫ (Page.Representative.cycle K r n p).arrow) ≫ (α.f n).hom :=
      (Category.assoc _ _ _).symm
    _ = (Page.Representative.strictCycle K r n p).arrow ≫ (α.f n).hom :=
      congrArg (fun g ↦ g ≫ (α.f n).hom) (Subobject.ofLE_arrow _)
    _ = f ≫ (Page.Representative.strictCycle L r n p).arrow := hf.symm
    _ = f ≫ (iL ≫ (Page.Representative.cycle L r n p).arrow) :=
      congrArg (fun g ↦ f ≫ g) (Subobject.ofLE_arrow _).symm
    _ = _ := (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The explicit quotient maps commute with the differentials induced on strict cycles. -/
theorem quotientMap_differential {K L : FilteredComplex C}
    (α : K ⟶ L) (r : ℕ) (n p : ℤ) :
    quotientMap α r n p ≫ Page.Representative.differential L r n p =
      Page.Representative.differential K r n p ≫ quotientMap α r (n + 1) (p + r) := by
  let s := (Page.Representative.strictCycle L r n p).factorThru
    ((Page.Representative.strictCycle K r n p).arrow ≫ (α.f n).hom)
    (strictCycleMap_factors α r n p)
  let t := (Page.Representative.strictCycle L r (n + 1) (p + r)).factorThru
    ((Page.Representative.strictCycle K r (n + 1) (p + r)).arrow ≫ (α.f (n + 1)).hom)
    (strictCycleMap_factors α r (n + 1) (p + r))
  let dK := (Page.Representative.strictCycle K r (n + 1) (p + r)).factorThru
    ((Page.Representative.strictCycle K r n p).arrow ≫ (K.d n (n + 1)).hom)
    (Page.Representative.d_factors K r n p)
  let dL := (Page.Representative.strictCycle L r (n + 1) (p + r)).factorThru
    ((Page.Representative.strictCycle L r n p).arrow ≫ (L.d n (n + 1)).hom)
    (Page.Representative.d_factors L r n p)
  have hs := strictToQuotient_naturality α r n p s (Subobject.factorThru_arrow _ _ _)
  have ht := strictToQuotient_naturality α r (n + 1) (p + r) t
    (Subobject.factorThru_arrow _ _ _)
  have hd : s ≫ dL = dK ≫ t := by
    apply (cancel_mono (Page.Representative.strictCycle L r (n + 1) (p + r)).arrow).1
    have hcomm := congrArg DecreasingFilteredObject.Hom.hom (α.comm n (n + 1))
    change (α.f n).hom ≫ (L.d n (n + 1)).hom =
      (K.d n (n + 1)).hom ≫ (α.f (n + 1)).hom at hcomm
    simp only [s, t, dK, dL, Category.assoc, Subobject.factorThru_arrow,
      Subobject.factorThru_arrow_assoc]
    rw [hcomm]
  letI := Page.Representative.strictToQuotient_epi K r n p
  apply (cancel_epi (Page.Representative.strictToQuotient K r n p)).1
  rw [← Category.assoc, hs, Category.assoc,
    Page.Representative.strictToQuotient_differential,
    Page.Representative.strictToQuotient_differential_assoc]
  change s ≫ (dL ≫ Page.Representative.strictToQuotient L r (n + 1) (p + r)) =
    (dK ≫ Page.Representative.strictToQuotient K r (n + 1) (p + r)) ≫ _
  rw [Category.assoc dK, ht, ← Category.assoc, hd, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A represented differential agrees with the explicit strict-cycle differential. -/
theorem presentation_differential {K : FilteredComplex C}
    {E : CohomologicalSpectralSequence C 0} (A : Page.Presentation K E)
    (r : ℕ) (n p : ℤ) :
    Page.Differential.transport K E A.pageIso r n p =
      Page.Representative.differential K r n p := by
  obtain ⟨h, hd⟩ := A.isRepresentation r n p
  letI := Page.Representative.strictToQuotient_epi K r n p
  apply (cancel_epi (Page.Representative.strictToQuotient K r n p)).1
  apply (cancel_mono (eqToHom (Page.Representative.quotient_succ K r n p))).1
  rw [Page.Representative.strictToQuotient_differential]
  simpa only [Category.assoc] using hd.trans
    (Page.Representative.strictD_quotient_succ K r n p h).symm

set_option backward.isDefEq.respectTransparency false in
/-- Conjugating the quotient maps by presentations gives a chain-map square. -/
theorem pageIsoMap_comm {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (A : Page.Presentation K E) (B : Page.Presentation L E') (α : K ⟶ L)
    (r : ℕ) (n p : ℤ) :
    ((A.pageIso r n p).hom ≫ quotientMap α r n p ≫ (B.pageIso r n p).inv) ≫
      (E'.page r).d (p, n - p) (p + r, n + 1 - (p + r)) =
    (E.page r).d (p, n - p) (p + r, n + 1 - (p + r)) ≫
      (A.pageIso r (n + 1) (p + r)).hom ≫
      quotientMap α r (n + 1) (p + r) ≫ (B.pageIso r (n + 1) (p + r)).inv := by
  apply (cancel_epi (A.pageIso r n p).inv).1
  apply (cancel_mono (B.pageIso r (n + 1) (p + r)).hom).1
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have h := quotientMap_differential α r n p
  rw [← presentation_differential A,
    ← presentation_differential B] at h
  simpa only [Page.Differential.transport, Category.assoc] using h

set_option backward.isDefEq.respectTransparency false in
@[stacks 012O "canonical page map commutes with the page differential"]
theorem pageMap_comm
    {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (α : K ⟶ L)
    (r : ℕ) (p q p' q' : ℤ)
    (h : (ComplexShape.up' (⟨(r : ℤ), 1 - (r : ℤ)⟩ : ℤ × ℤ)).Rel
      (p, q) (p', q')) :
    pageMap A B α r p q ≫ (E'.page r).d (p, q) (p', q') =
      (E.page r).d (p, q) (p', q') ≫ pageMap A B α r p' q' := by
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, q = n - p := ⟨p + q, by omega⟩
  change (p, n - p) + ((r : ℤ), 1 - (r : ℤ)) = (p', q') at h
  have hp : p' = p + r := (congrArg _root_.Prod.fst h).symm
  have hq : q' = n + 1 - (p + r) := by
    have := congrArg _root_.Prod.snd h
    dsimp at this
    omega
  subst p'
  subst q'
  rw [pageMap_sub A B α r n p, pageMap_sub A B α r (n + 1) (p + r)]
  exact pageIsoMap_comm A.toPresentation B.toPresentation α r n p

def pageHom
    {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (α : K ⟶ L)
    (r : ℤ) (hr : 0 ≤ r) : E.page r ⟶ E'.page r :=
  by
    cases r with
    | ofNat n =>
        exact
          { f := fun pq ↦ pageMap A B α n pq.1 pq.2
            comm' := by
              intro i j hij
              exact pageMap_comm A B α n i.1 i.2 j.1 j.2 hij }
    | negSucc n => omega

set_option backward.isDefEq.respectTransparency false in
/-- Successor coherence identifies the homology map with the next explicit quotient map. -/
theorem induced_comm_nat {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (α : K ⟶ L)
    (r : ℕ) (p q : ℤ) :
    HomologicalComplex.homologyMap (pageHom A B α r (by positivity)) (p, q) ≫
        (E'.iso (r : ℤ) ((r + 1 : ℕ) : ℤ) (p, q)).hom =
      (E.iso (r : ℤ) ((r + 1 : ℕ) : ℤ) (p, q)).hom ≫
        pageMap A B α (r + 1) p q := by
  let s := (Page.Representative.strictCycle L (r + 1) (p + q) p).factorThru
    ((Page.Representative.strictCycle K (r + 1) (p + q) p).arrow ≫ (α.f (p + q)).hom)
    (strictCycleMap_factors α (r + 1) (p + q) p)
  have hcycle :
      Subobject.ofLE _ _ (Page.Representative.successor_strictCycle_le_cycle K r (p + q) p) ≫
        cycleMap α r (p + q) p =
      s ≫ Subobject.ofLE _ _
        (Page.Representative.successor_strictCycle_le_cycle L r (p + q) p) := by
    apply (cancel_mono (Page.Representative.cycle L r (p + q) p).arrow).1
    simp only [s, Category.assoc, cycleMap_arrow, Subobject.ofLE_arrow,
      Subobject.ofLE_arrow_assoc, Subobject.factorThru_arrow]
  have hsPage : A.toPresentation.successorCycleToPage r p q ≫
        (pageHom A B α r (by positivity)).f (p, q) =
      s ≫ B.toPresentation.successorCycleToPage r p q := by
    change A.toPresentation.successorCycleToPage r p q ≫ pageMap A B α r p q = _
    simp only [Page.Presentation.successorCycleToPage, pageMap, Category.assoc,
      Iso.inv_hom_id_assoc, toQuotient_quotientMap_assoc]
    rw [reassoc_of% hcycle]
  have hsH : A.toPresentation.successorCycleToHomology r p q ≫
        HomologicalComplex.homologyMap (pageHom A B α r (by positivity)) (p, q) =
      s ≫ B.toPresentation.successorCycleToHomology r p q := by
    let uA := (E.page r).liftCycles (A.toPresentation.successorCycleToPage r p q) _ rfl
      (A.toPresentation.successorCycleToPage_comp_d r p q _)
    let uB := (E'.page r).liftCycles (B.toPresentation.successorCycleToPage r p q) _ rfl
      (B.toPresentation.successorCycleToPage_comp_d r p q _)
    have hc : uA ≫ HomologicalComplex.cyclesMap (pageHom A B α r (by positivity)) (p, q) =
        s ≫ uB := by
      apply (cancel_mono ((E'.page r).iCycles (p, q))).1
      simpa only [uA, uB, Category.assoc, HomologicalComplex.cyclesMap_i,
        HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i_assoc] using hsPage
    change (uA ≫ (E.page r).homologyπ (p, q)) ≫ _ =
      s ≫ (uB ≫ (E'.page r).homologyπ (p, q))
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
      ← Category.assoc, hc, Category.assoc]
  haveI : Epi (A.toPresentation.successorCycleToHomology r p q) := by
    apply (epi_comp_iff_of_isIso _
      ((E.iso (r : ℤ) ((r + 1 : ℕ) : ℤ) (p, q)).hom ≫
        (A.toPresentation.entryIso (r + 1) p q).hom)).mp
    rw [A.successorCycleToHomology_comp_iso]
    exact Page.Representative.strictToQuotient_epi K (r + 1) (p + q) p
  apply (cancel_epi (A.toPresentation.successorCycleToHomology r p q)).1
  apply (cancel_mono (B.toPresentation.entryIso (r + 1) p q).hom).1
  simp only [Category.assoc]
  rw [reassoc_of% hsH, B.successorCycleToHomology_comp_iso]
  simp only [pageMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% (A.successorCycleToHomology_comp_iso r p q)]
  exact (strictToQuotient_naturality α (r + 1) (p + q) p s
    (Subobject.factorThru_arrow _ _ _)).symm

set_option backward.isDefEq.respectTransparency false in
@[stacks 012O "page-homology compatibility for the canonical spectral-sequence map"]
theorem induced_comm
    {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (α : K ⟶ L)
    (r r' : ℤ) (pq : ℤ × ℤ)
    (hrr' : r + 1 = r' := by lia) (hr : 0 ≤ r := by lia) :
    HomologicalComplex.homologyMap (pageHom A B α r hr) pq ≫ (E'.iso r r' pq).hom =
      (E.iso r r' pq).hom ≫ (pageHom A B α r' (by lia)).f pq := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = r := ⟨r.toNat, by
    simpa only [Int.ofNat_eq_natCast] using Int.toNat_of_nonneg hr⟩
  rcases pq with ⟨p, q⟩
  have hn : r' = ((n + 1 : ℕ) : ℤ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hrr'.symm
  rcases hn with rfl
  exact induced_comm_nat A B α n p q

@[stacks 012O "canonical spectral-sequence morphism induced by a filtered-complex map"]
def induced
    {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (α : K ⟶ L) : E ⟶ E' :=
  { hom := pageHom A B α
    comm := fun r r' pq hrr' hr => induced_comm A B α r r' pq hrr' hr }

set_option backward.isDefEq.respectTransparency false in
/-- On page zero the quotient map is the map on graded pieces, through the canonical
stage-to-cycle comparison. -/
theorem gradedPieceToQuotient_naturality {K L : FilteredComplex C}
    (α : K ⟶ L) (n p : ℤ) :
    Page.Zero.gradedPieceToQuotient K n p ≫ quotientMap α 0 n p =
      (gradedPieceMap α p).f n ≫ Page.Zero.gradedPieceToQuotient L n p := by
  let iK := Subobject.ofLE ((K.X n).filtration.stage p)
    (Page.Representative.cycle K 0 n p) (Page.Zero.stage_le_cycle K n p)
  let iL := Subobject.ofLE ((L.X n).filtration.stage p)
    (Page.Representative.cycle L 0 n p) (Page.Zero.stage_le_cycle L n p)
  have hc : iK ≫ cycleMap α 0 n p = (α.f n).stageMap p ≫ iL := by
    apply (cancel_mono (Page.Representative.cycle L 0 n p).arrow).1
    simp [iK, iL, Category.assoc]
  have hg : cokernel.π ((K.X n).filtration.succInclusion p) ≫
      (gradedPieceMap α p).f n =
      (α.f n).stageMap p ≫ cokernel.π ((L.X n).filtration.succInclusion p) := by
    exact cokernel.π_desc _ _ _
  apply (cancel_epi (cokernel.π ((K.X n).filtration.succInclusion p))).1
  calc
    _ = (iK ≫ Page.Representative.toQuotient K 0 n p) ≫ quotientMap α 0 n p := by
      rw [← Category.assoc, Page.Zero.gradedPieceToQuotient, cokernel.π_desc]
    _ = (iK ≫ cycleMap α 0 n p) ≫ Page.Representative.toQuotient L 0 n p := by
      rw [Category.assoc, toQuotient_quotientMap, Category.assoc]
    _ = ((α.f n).stageMap p ≫ iL) ≫ Page.Representative.toQuotient L 0 n p := by
      rw [hc]
    _ = ((α.f n).stageMap p ≫ cokernel.π ((L.X n).filtration.succInclusion p)) ≫
        Page.Zero.gradedPieceToQuotient L n p := by
      simp only [iL, Category.assoc, Page.Zero.gradedPieceToQuotient, cokernel.π_desc]
    _ = _ := by rw [← hg, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
@[stacks 012O "canonical spectral-sequence morphism is compatible"]
theorem induced_compatible
    {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (α : K ⟶ L) :
    Association.IsCompatible A B α (induced A B α) := by
  intro p
  constructor
  apply HomologicalComplex.hom_ext
  intro q
  let a := HomologicalComplex.Hom.isoApp (A.columnIso p) q
  let b := HomologicalComplex.Hom.isoApp (B.columnIso p) q
  have hA : a.inv ≫ (CohomologicalSpectralSequence.PageZeroColumn.xIso E p q).hom ≫
      (A.toPresentation.entryIso 0 p q).hom =
      Page.Zero.gradedPieceToQuotient K (p + q) p := by
    exact A.columnIso_inv_comp_entryIso p q
  have hB : b.inv ≫ (CohomologicalSpectralSequence.PageZeroColumn.xIso E' p q).hom ≫
      (B.toPresentation.entryIso 0 p q).hom =
      Page.Zero.gradedPieceToQuotient L (p + q) p := by
    exact B.columnIso_inv_comp_entryIso p q
  change (CohomologicalSpectralSequence.PageZeroColumn.map (induced A B α) p).f q ≫
    b.hom = a.hom ≫ (gradedPieceMap α p).f (p + q)
  apply (cancel_epi a.inv).1
  apply (cancel_mono (b.inv ≫
    (CohomologicalSpectralSequence.PageZeroColumn.xIso E' p q).hom ≫
    (B.toPresentation.entryIso 0 p q).hom)).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  rw [hB]
  rw [CohomologicalSpectralSequence.PageZeroColumn.xIso_hom_naturality_assoc]
  change a.inv ≫ (CohomologicalSpectralSequence.PageZeroColumn.xIso E p q).hom ≫
      pageMap A B α 0 p q ≫ (B.toPresentation.entryIso 0 p q).hom = _
  simp only [pageMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hA]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    gradedPieceToQuotient_naturality α (p + q) p

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility on page zero determines every page through the homology structure maps. -/
theorem eq_induced {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    {A : Association K E} {B : Association L E'}
    {α : K ⟶ L} {φ : E ⟶ E'} (hφ : Association.IsCompatible A B α φ) :
    φ = induced A B α := by
  have hzero : φ.hom 0 = (induced A B α).hom 0 := by
    apply HomologicalComplex.hom_ext
    rintro ⟨p, q⟩
    have hcanon := induced_compatible A B α
    have h₁ := congrArg (fun f : E.pageZeroColumn p ⟶ GradedPiece.Column.complex L p ↦ f.f q)
      (hφ p).w
    have h₂ := congrArg (fun f : E.pageZeroColumn p ⟶ GradedPiece.Column.complex L p ↦ f.f q)
      (hcanon p).w
    change (φ.hom 0).f (p, q) ≫ (B.columnIso p).hom.f q =
      (A.columnIso p).hom.f q ≫ (gradedPieceMap α p).f (p + q) at h₁
    change ((induced A B α).hom 0).f (p, q) ≫ (B.columnIso p).hom.f q =
      (A.columnIso p).hom.f q ≫ (gradedPieceMap α p).f (p + q) at h₂
    apply (cancel_mono ((B.columnIso p).hom.f q)).1
    exact h₁.trans h₂.symm
  have heq : ∀ r : ℕ, φ.hom (r : ℤ) = (induced A B α).hom (r : ℤ) := by
    intro r
    induction r with
    | zero => exact hzero
    | succ r ih =>
        apply HomologicalComplex.hom_ext
        intro pq
        apply (cancel_epi (E.iso (r : ℤ) ((r + 1 : ℕ) : ℤ) pq).hom).1
        rw [← φ.comm (r : ℤ) ((r + 1 : ℕ) : ℤ) pq (by omega) (by omega),
          ← (induced A B α).comm (r : ℤ) ((r + 1 : ℕ) : ℤ) pq (by omega) (by omega), ih]
  apply SpectralSequence.hom_ext
  intro r hr
  cases r with
  | ofNat r => exact heq r
  | negSucc r => omega

set_option backward.isDefEq.respectTransparency false in
/-- A compatible spectral-sequence morphism acts on every explicit page quotient by the
given filtered-complex morphism. The successor-page coherence of the associations identifies
the map induced on homology with the next representative map. -/
@[stacks 012O "compatible maps preserve every page representative"]
theorem pageMap_isInduced {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    {A : Association K E} {B : Association L E'}
    {α : K ⟶ L} {φ : E ⟶ E'} (hφ : Association.IsCompatible A B α φ)
    (r : ℕ) (n p : ℤ) :
    Page.Map.IsInduced α r n p
      (Page.Representative.transport A.pageIso B.pageIso φ r n p) := by
  have h := eq_induced hφ
  subst φ
  change Page.Map.IsInduced α r n p
    ((A.pageIso r n p).inv ≫ pageMap A B α r p (n - p) ≫ (B.pageIso r n p).hom)
  rw [pageMap_sub]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using
    quotientMap_isInduced α r n p

/-- Identity morphisms are compatible with any fixed association. -/
@[stacks 012O "identity map of associated spectral sequences"]
theorem id {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) :
    Association.IsCompatible A A (𝟙 K) (𝟙 E) := by
  exact Page.Zero.IsCompatible.id A.toComparison

/-- Compatible morphisms between associated spectral sequences are closed under composition. -/
@[stacks 012O "composition of associated spectral-sequence maps"]
theorem comp {K L M : FilteredComplex C}
    {E E' E'' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (D : Association M E'')
    {α : K ⟶ L} {β : L ⟶ M} {φ : E ⟶ E'} {ψ : E' ⟶ E''}
    (hφ : Association.IsCompatible A B α φ)
    (hψ : Association.IsCompatible B D β ψ) :
    Association.IsCompatible A D (α ≫ β) (φ ≫ ψ) := by
  exact Page.Zero.IsCompatible.comp A.toComparison B.toComparison D.toComparison hφ hψ

/-- Two spectral-sequence morphisms compatible with the same associated filtered-complex map
are equal. -/
@[stacks 012O "uniqueness of compatible associated spectral-sequence maps"]
theorem hom_ext {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (α : K ⟶ L)
    {φ ψ : E ⟶ E'} (hφ : Association.IsCompatible A B α φ)
    (hψ : Association.IsCompatible A B α ψ) :
    φ = ψ := by
  exact Page.Zero.IsCompatible.hom_ext A.toComparison B.toComparison α hφ hψ

/-- Stacks 012O: a filtered-complex morphism induces a unique compatible morphism between
spectral sequences equipped with chosen associations. -/
@[stacks 012O "canonical morphism of associated spectral sequences"]
theorem existsUnique {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (α : K ⟶ L) :
    ∃! φ : E ⟶ E', Association.IsCompatible A B α φ := by
  refine ⟨induced A B α, induced_compatible A B α, ?_⟩
  intro φ hφ
  exact hom_ext A B α hφ (induced_compatible A B α)

/-- The canonical map of an identity filtered-complex map is the identity. -/
@[simp, stacks 012O "identity law for the canonical induced map"]
theorem induced_id {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) : induced A A (𝟙 K) = 𝟙 E := by
  exact hom_ext A A (𝟙 K) (induced_compatible A A (𝟙 K)) (id A)

/-- Canonical maps preserve composition of filtered-complex maps. -/
@[stacks 012O "composition law for the canonical induced map"]
theorem induced_comp {K L M : FilteredComplex C}
    {E E' E'' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (D : Association M E'')
    (α : K ⟶ L) (β : L ⟶ M) :
    induced A D (α ≫ β) = induced A B α ≫ induced B D β := by
  exact hom_ext A D (α ≫ β) (induced_compatible A D (α ≫ β))
    (comp A B D (induced_compatible A B α) (induced_compatible B D β))

/-- Every component of the canonical spectral-sequence map is the specified quotient map
conjugated by the association presentations. -/
@[simp]
theorem induced_f {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (α : K ⟶ L)
    (r : ℕ) (p q : ℤ) :
    ((induced A B α).hom r).f (p, q) = pageMap A B α r p q := rfl

/-- Representative computation for every page of the canonical induced map. -/
@[reassoc]
theorem induced_representative {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (α : K ⟶ L)
    (r : ℕ) (p q : ℤ) :
    Page.Representative.toQuotient K r (p + q) p ≫
        (A.toPresentation.entryIso r p q).inv ≫
        ((induced A B α).hom r).f (p, q) ≫
        (B.toPresentation.entryIso r p q).hom =
      cycleMap α r (p + q) p ≫ Page.Representative.toQuotient L r (p + q) p := by
  simp only [induced_f, pageMap, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, toQuotient_quotientMap]

end Association.IsCompatible

/-- An explicitly supplied morphism between associated spectral sequences over a fixed
filtered-complex morphism. The morphism is data; only its compatibility is proof-valued. -/
@[stacks 012O "morphism of associated spectral sequences"]
structure Association.Hom {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (α : K ⟶ L) where
  /-- The underlying morphism of cohomological spectral sequences. -/
  hom : E ⟶ E'
  /-- Compatibility with the filtered-complex morphism on the zeroth page. -/
  compatible : Association.IsCompatible A B α hom

namespace Association.Hom

/-- The canonical data-valued morphism induced by a filtered-complex map. -/
@[stacks 012O "canonical associated spectral-sequence morphism"]
def canonical {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (α : K ⟶ L) :
    Association.Hom A B α where
  hom := Association.IsCompatible.induced A B α
  compatible := Association.IsCompatible.induced_compatible A B α

/-- The identity morphism of an associated spectral sequence. -/
@[stacks 012O "identity morphism of associated spectral sequences"]
def id {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) : Association.Hom A A (𝟙 K) where
  hom := 𝟙 E
  compatible := Association.IsCompatible.id A

/-- The underlying spectral-sequence map of the identity association morphism is the identity.
-/
@[simp, stacks 012O "identity map of associated spectral sequences"]
theorem id_hom {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) :
    (id A).hom = 𝟙 E := rfl

/-- The composite of explicitly supplied compatible morphisms. -/
@[stacks 012O "composition of associated spectral-sequence morphisms"]
def comp {K L M : FilteredComplex C}
    {E E' E'' : CohomologicalSpectralSequence C 0}
    {A : Association K E} {B : Association L E'} {D : Association M E''}
    {α : K ⟶ L} {β : L ⟶ M}
    (f : Association.Hom A B α) (g : Association.Hom B D β) :
    Association.Hom A D (α ≫ β) where
  hom := f.hom ≫ g.hom
  compatible := Association.IsCompatible.comp A B D f.compatible g.compatible

/-- The underlying spectral-sequence map of a composite association morphism is the composite.
-/
@[simp, stacks 012O "composition of associated spectral-sequence maps"]
theorem comp_hom {K L M : FilteredComplex C}
    {E E' E'' : CohomologicalSpectralSequence C 0}
    {A : Association K E} {B : Association L E'} {D : Association M E''}
    {α : K ⟶ L} {β : L ⟶ M}
    (f : Association.Hom A B α) (g : Association.Hom B D β) :
    (comp f g).hom = f.hom ≫ g.hom := rfl

/-- Compatible association morphisms are determined by their underlying spectral-sequence
morphisms. -/
@[ext, stacks 012O "extensionality of associated spectral-sequence morphisms"]
theorem ext {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    {A : Association K E} {B : Association L E'} {α : K ⟶ L}
    {f g : Association.Hom A B α} (h : f.hom = g.hom) :
    f = g := by
  cases f
  cases g
  cases h
  rfl

/-- For a fixed filtered-complex morphism, compatible association morphisms are unique. -/
@[stacks 012O "uniqueness of associated spectral-sequence morphisms"]
theorem unique {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    {A : Association K E} {B : Association L E'} {α : K ⟶ L}
    (f g : Association.Hom A B α) :
    f = g := by
  exact ext (Association.IsCompatible.hom_ext A B α f.compatible g.compatible)

/-- Compatible association morphisms over a fixed filtered-complex morphism form a subsingleton. -/
instance {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    {A : Association K E} {B : Association L E'} {α : K ⟶ L} :
    Subsingleton (Association.Hom A B α) := ⟨unique⟩

/-- The canonical association morphism over the identity is the supplied identity. -/
@[simp]
theorem canonical_id {K : FilteredComplex C} {E : CohomologicalSpectralSequence C 0}
    (A : Association K E) : canonical A A (𝟙 K) = id A := by
  exact ext (Association.IsCompatible.induced_id A)

/-- Canonical association morphisms agree with composition of association morphisms. -/
theorem canonical_comp {K L M : FilteredComplex C}
    {E E' E'' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (D : Association M E'')
    (α : K ⟶ L) (β : L ⟶ M) :
    canonical A D (α ≫ β) = comp (canonical A B α) (canonical B D β) := by
  exact ext (Association.IsCompatible.induced_comp A B D α β)

/-- A compatible association morphism exists over every filtered-complex morphism. This is kept
proposition-valued so that no concrete map is selected from deferred existence proofs. -/
@[stacks 012O "existence of an associated spectral-sequence morphism"]
theorem nonempty {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    (A : Association K E) (B : Association L E') (α : K ⟶ L) :
    Nonempty (Association.Hom A B α) :=
  ⟨Association.Hom.canonical A B α⟩

/-- The first-page comparison carried by associated spectral sequences is natural for an induced
morphism of filtered complexes. -/
@[reassoc, stacks 012O "naturality of the induced first-page map"]
theorem pageOne_naturality {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    {A : Association K E} {B : Association L E'} {α : K ⟶ L}
    (φ : Association.Hom A B α) (p q : ℤ) :
    (φ.hom.hom 1).f (p, q) ≫ (B.pageOneIso p q).hom =
      (A.pageOneIso p q).hom ≫
        HomologicalComplex.homologyMap (gradedPieceMap α p) (p + q) := by
  exact Page.One.iso_hom_naturality A.toComparison B.toComparison α φ.hom φ.compatible p q

/-- Inverse naturality of the first-page comparison carried by associated spectral sequences. -/
@[reassoc, stacks 012O "inverse naturality of the induced first-page map"]
theorem pageOne_inv_naturality {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    {A : Association K E} {B : Association L E'} {α : K ⟶ L}
    (φ : Association.Hom A B α) (p q : ℤ) :
    HomologicalComplex.homologyMap (gradedPieceMap α p) (p + q) ≫
        (B.pageOneIso p q).inv =
      (A.pageOneIso p q).inv ≫ (φ.hom.hom 1).f (p, q) := by
  exact Page.One.iso_inv_naturality A.toComparison B.toComparison α φ.hom φ.compatible p q

/-- Inverting the target first-page comparison recovers the underlying page component from the
map on graded-piece homology. This is the computation-oriented form of
`Association.Hom.pageOne_naturality`. -/
@[reassoc, stacks 012O "computation of the induced first-page map"]
theorem pageOne_naturality_inv {K L : FilteredComplex C}
    {E E' : CohomologicalSpectralSequence C 0}
    {A : Association K E} {B : Association L E'} {α : K ⟶ L}
    (φ : Association.Hom A B α) (p q : ℤ) :
    (A.pageOneIso p q).hom ≫
        HomologicalComplex.homologyMap (gradedPieceMap α p) (p + q) ≫
        (B.pageOneIso p q).inv =
      (φ.hom.hom 1).f (p, q) := by
  exact Page.One.iso_naturality_inv A.toComparison B.toComparison α φ.hom φ.compatible p q

end Association.Hom

end FilteredComplex

end CategoryTheory
