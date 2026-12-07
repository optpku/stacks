module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Abelian.Refinements
public import ReasLib.CategoryTheory.Filtration.Complex.Functors
public import ReasLib.CategoryTheory.Filtration.Morphism.PageRepresentatives
public import ReasLib.CategoryTheory.Subobject.Quotient.Intersection
public import ReasLib.CategoryTheory.Subobject.Quotient

/-!
# Page Representatives of a Filtered Complex

This file defines the cycle, boundary, and quotient representatives of a finite spectral-sequence
page. It also records the representation-independent conditions for page differentials and maps
induced by filtered-complex morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FilteredComplex

/-- The representative in `(K.X n).obj` of the page-cycle object. -/
@[stacks 012M "finite-page cycle representative"]
abbrev Page.Representative.cycle (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Subobject ((K.X n).obj) :=
  (K.d n (n + 1)).cycleRepresentative r p

/-- The strict part of the page-cycle representative, before adjoining the filtration-negligible
summand in degree `p + 1`. -/
@[stacks 012M "strict finite-page cycle representative"]
abbrev Page.Representative.strictCycle (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Subobject ((K.X n).obj) :=
  DecreasingFilteredObject.Hom.Page.strictCycle (K.d n (n + 1)) r p

/-- The strict summand inclusion, stated in the ambient subobject order. -/
theorem Page.Representative.strictCycle_le_cycle (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Page.Representative.strictCycle K r n p ≤ Page.Representative.cycle K r n p :=
  _root_.le_sup_left

/-- The negligible summand inclusion, stated in the ambient subobject order. -/
theorem Page.Representative.nextStage_le_cycle (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    (K.X n).filtration.stage (p + 1) ≤ Page.Representative.cycle K r n p :=
  _root_.le_sup_right

/-- The representative in `(K.X n).obj` of the page-boundary object. -/
@[stacks 012M "finite-page boundary representative"]
abbrev Page.Representative.boundary (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Subobject ((K.X n).obj) :=
  (K.d (n - 1) n).boundaryRepresentative r p

/-- Enlarged cycle representatives decrease as the page number increases. -/
theorem Page.Representative.cycle_antitone (K : FilteredComplex C) (n p : ℤ) :
    Antitone (fun r : ℕ ↦ Page.Representative.cycle K r n p) := by
  intro r s hrs
  apply sup_le_sup_right
  apply inf_le_inf_left
  apply (Subobject.pullback (K.d n (n + 1)).hom).monotone
  exact (K.X (n + 1)).filtration.stage_mono (by omega)

/-- The page-cycle inclusion with its two page indices explicit in the conclusion. -/
theorem Page.Representative.cycle_le_of_le (K : FilteredComplex C) (n p : ℤ)
    {r s : ℕ} (h : r ≤ s) :
    Page.Representative.cycle K s n p ≤ Page.Representative.cycle K r n p :=
  Page.Representative.cycle_antitone K n p h

/-- Every finite boundary lies in every enlarged cycle representative. -/
theorem Page.Representative.boundary_le_cycle_of_pages
    (K : FilteredComplex C) (r s : ℕ) (n p : ℤ) :
    Page.Representative.boundary K r n p ≤ Page.Representative.cycle K s n p := by
  have hi : imageSubobject
      (((K.X (n - 1)).filtration.stage (p - r + 1)).arrow ≫
        (K.d (n - 1) n).hom) ≤
      (Subobject.pullback (K.d n (n + 1)).hom).obj
        ((K.X (n + 1)).filtration.stage (p + s)) := by
    apply Subobject.le_of_factors
    apply pullback_factors
    rw [imageSubobject_arrow_comp_eq_zero (by
      rw [Category.assoc, (show (K.d (n - 1) n).hom ≫ (K.d n (n + 1)).hom = 0 from
        K.underlying.d_comp_d (n - 1) n (n + 1)), comp_zero])]
    exact Subobject.factors_zero
  exact sup_le_sup (inf_le_inf_left _ hi) le_rfl

/-- The page-boundary representative is contained in the page-cycle representative. -/
@[stacks 012M "finite-page boundary containment"]
theorem Page.Representative.boundary_le_cycle
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Page.Representative.boundary K r n p ≤ Page.Representative.cycle K r n p := by
  have hi : imageSubobject
      (((K.X (n - 1)).filtration.stage (p - r + 1)).arrow ≫
        (K.d (n - 1) n).hom) ≤
      (Subobject.pullback (K.d n (n + 1)).hom).obj
        ((K.X (n + 1)).filtration.stage (p + r)) := by
    apply Subobject.le_of_factors
    apply pullback_factors
    rw [imageSubobject_arrow_comp_eq_zero (by
      rw [Category.assoc, (show (K.d (n - 1) n).hom ≫ (K.d n (n + 1)).hom = 0 from
        K.underlying.d_comp_d (n - 1) n (n + 1)), comp_zero])]
    exact Subobject.factors_zero
  exact sup_le_sup (inf_le_inf_left _ hi) le_rfl

/-- The explicit page object attached to a filtered complex, represented canonically as
`Zᵣ / (Bᵣ ⊓ Zᵣ)`. The theorem `Page.Representative.boundary_le_cycle` identifies this with the
textbook quotient `Zᵣ / Bᵣ` without making the object depend on an unfinished proof. -/
@[stacks 012M "finite-page quotient representative"]
noncomputable abbrev Page.Representative.quotient (K : FilteredComplex C) (r : ℕ) (n p : ℤ) : C :=
  DecreasingFilteredObject.Hom.Page.quotient (K.d (n - 1) n) (K.d n (n + 1)) r p

/-- The canonical quotient map from the cycle representative to
`Page.Representative.quotient K r n p`. -/
@[stacks 012M "finite-page quotient projection"]
noncomputable abbrev Page.Representative.toQuotient (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    (Page.Representative.cycle K r n p : C) ⟶ Page.Representative.quotient K r n p :=
  DecreasingFilteredObject.Hom.Page.toQuotient (K.d (n - 1) n) (K.d n (n + 1)) r p

/-- The proof-free page representative is isomorphic to the textbook quotient `Zᵣ / Bᵣ`. -/
@[stacks 012M "finite-page quotient comparison"]
theorem Page.Representative.quotient_isIsomorphic (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    IsIsomorphic (Page.Representative.quotient K r n p)
      (cokernel (Subobject.ofLE
        (Page.Representative.boundary K r n p)
        (Page.Representative.cycle K r n p)
        (Page.Representative.boundary_le_cycle K r n p))) := by
  refine ⟨cokernel.mapIso _ _
    (Subobject.isoOfEq _ _ (inf_eq_left.mpr (Page.Representative.boundary_le_cycle K r n p)))
    (Iso.refl _) ?_⟩
  apply (cancel_mono (Page.Representative.cycle K r n p).arrow).1
  simp [Subobject.isoOfEq]

/-- Changing the next degree transports the strict-cycle subobject in the fixed source. -/
theorem Page.Representative.strictCycle_reindex (K : FilteredComplex C)
    (r : ℕ) (n p a b : ℤ) (h : a = b) :
    DecreasingFilteredObject.Hom.Page.strictCycle (K.d n a) r p =
      DecreasingFilteredObject.Hom.Page.strictCycle (K.d n b) r p := by
  subst b
  rfl

/-- Reindex both outer degrees of a composable-pair quotient. -/
theorem Page.Representative.quotient_reindex (K : FilteredComplex C)
    (r : ℕ) (n p a a' b b' : ℤ) (ha : a = a') (hb : b = b') :
    DecreasingFilteredObject.Hom.Page.quotient (K.d a n) (K.d n b) r p =
      DecreasingFilteredObject.Hom.Page.quotient (K.d a' n) (K.d n b') r p := by
  subst a'
  subst b'
  rfl

/-- The strict-cycle inclusion and quotient projection commute with degree transport. -/
theorem Page.Representative.strictCycleInclusion_reindex (K : FilteredComplex C)
    (r : ℕ) (n p a b : ℤ) (h : a = b) :
    eqToHom (congrArg (fun S : Subobject ((K.X n).obj) ↦ (S : C))
        (Page.Representative.strictCycle_reindex K r n p a b h)) ≫
        Subobject.ofLE _ _ (_root_.le_sup_left :
          DecreasingFilteredObject.Hom.Page.strictCycle (K.d n b) r p ≤
            (K.d n b).cycleRepresentative r p) =
      Subobject.ofLE _ _ (_root_.le_sup_left :
          DecreasingFilteredObject.Hom.Page.strictCycle (K.d n a) r p ≤
            (K.d n a).cycleRepresentative r p) ≫
        eqToHom (congrArg (fun S : Subobject ((K.X n).obj) ↦ (S : C))
          (congrArg (fun t : ℤ ↦ (K.d n t).cycleRepresentative r p) h)) := by
  subst b
  dsimp only [DecreasingFilteredObject.Hom.cycleRepresentative, DecreasingFilteredObject.Hom.Page.strictCycle]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The strict-cycle quotient cover commutes with transport of its two outer degrees. -/
theorem Page.Representative.strictToQuotient_reindex (K : FilteredComplex C)
    (r : ℕ) (n p a a' b b' : ℤ) (ha : a = a') (hb : b = b') :
    eqToHom (congrArg (fun S : Subobject ((K.X n).obj) ↦ (S : C))
        (Page.Representative.strictCycle_reindex K r n p b b' hb)) ≫
        DecreasingFilteredObject.Hom.Page.strictCycleToQuotient (K.d a' n) (K.d n b') r p =
      DecreasingFilteredObject.Hom.Page.strictCycleToQuotient (K.d a n) (K.d n b) r p ≫
        eqToHom (Page.Representative.quotient_reindex K r n p a a' b b' ha hb) := by
  subst a'
  subst b'
  simp

/-- Factorization through a strict-cycle subobject commutes with changing the next degree. -/
theorem Page.Representative.factorThru_reindex (K : FilteredComplex C)
    (r : ℕ) (n p a b : ℤ) (h : a = b) {T : C} (f : T ⟶ (K.X n).obj)
    (ha : (DecreasingFilteredObject.Hom.Page.strictCycle (K.d n a) r p).Factors f)
    (hb : (DecreasingFilteredObject.Hom.Page.strictCycle (K.d n b) r p).Factors f) :
    (DecreasingFilteredObject.Hom.Page.strictCycle (K.d n a) r p).factorThru f ha ≫
        eqToHom (congrArg (fun S : Subobject ((K.X n).obj) ↦ (S : C))
          (Page.Representative.strictCycle_reindex K r n p a b h)) =
      (DecreasingFilteredObject.Hom.Page.strictCycle (K.d n b) r p).factorThru f hb := by
  subst b
  simp

/-- Reindexing the representative quotient at the successor total degree identifies its
preceding differential with the differential in degree `n`. -/
@[stacks 012M "successor reindexing of a finite-page quotient representative"]
theorem Page.Representative.quotient_succ (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Page.Representative.quotient K r (n + 1) (p + r) =
      DecreasingFilteredObject.Hom.Page.quotient (K.d n (n + 1)) (K.d (n + 1) (n + 2)) r (p + r) :=
  Page.Representative.quotient_reindex K r (n + 1) (p + r)
    (n + 1 - 1) n (n + 1 + 1) (n + 2) (by omega) (by omega)

/-- A page differential is represented on strict cycles when its quotient action is induced by
the raw differential after discarding the filtration-negligible source summand. The target is
written in the natural successor total degree; internally it is reindexed to the generic
composable-pair quotient through `Page.Representative.quotient_succ`. -/
@[stacks 012M "strict-cycle representation of a finite-page differential"]
def Page.Differential.IsRepresented (K : FilteredComplex C) (r : ℕ) (n p : ℤ)
    (δ : Page.Representative.quotient K r n p ⟶
      Page.Representative.quotient K r (n + 1) (p + r)) : Prop :=
  DecreasingFilteredObject.Hom.Page.Differential.IsRepresented
    (f0 := K.d (n - 1) n) (f1 := K.d n (n + 1)) (f2 := K.d (n + 1) (n + 2)) r p
    (δ ≫ eqToHom (Page.Representative.quotient_succ K r n p))

/-- Compatibility name for the canonical abelian epimorphism descent. -/
abbrev Page.Representative.descEpi {X Y T : C} (e : X ⟶ Y) [Epi e]
    (f : X ⟶ T) (h : kernel.ι e ≫ f = 0) : Y ⟶ T :=
  Abelian.epiDesc e f h

/-- Compatibility computation rule for canonical epimorphism descent. -/
@[reassoc]
theorem Page.Representative.comp_descEpi {X Y T : C} (e : X ⟶ Y) [Epi e]
    (f : X ⟶ T) (h : kernel.ι e ≫ f = 0) :
    e ≫ Page.Representative.descEpi e f h = f :=
  Abelian.comp_epiDesc e f h

/-- Strict cycles cover the explicit page quotient. -/
abbrev Page.Representative.strictToQuotient (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    (Page.Representative.strictCycle K r n p : C) ⟶
      Page.Representative.quotient K r n p :=
  DecreasingFilteredObject.Hom.Page.strictCycleToQuotient
    (K.d (n - 1) n) (K.d n (n + 1)) r p

/-- The strict cover is the inclusion of its specified summand followed by the quotient. -/
theorem Page.Representative.strictToQuotient_eq (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Page.Representative.strictToQuotient K r n p =
      Subobject.ofLE _ _ (Page.Representative.strictCycle_le_cycle K r n p) ≫
        Page.Representative.toQuotient K r n p := rfl

/-- A map out of the sum of two subobjects vanishes if it vanishes on both summands. -/
theorem Page.Representative.sup_cancel_zero {X T : C} (P Q : Subobject X)
    (f : ((P ⊔ Q : Subobject X) : C) ⟶ T)
    (hP : Subobject.ofLE P (P ⊔ Q) _root_.le_sup_left ≫ f = 0)
    (hQ : Subobject.ofLE Q (P ⊔ Q) _root_.le_sup_right ≫ f = 0) : f = 0 := by
  let k := kernel.ι f ≫ (P ⊔ Q).arrow
  have hPk : P ≤ Subobject.mk k := by
    simpa only [Subobject.mk_arrow] using Subobject.mk_le_mk_of_comm
      (f₁ := P.arrow) (f₂ := k)
      (kernel.lift f (Subobject.ofLE P (P ⊔ Q) _root_.le_sup_left) hP)
      (by simp [k, Category.assoc])
  have hQk : Q ≤ Subobject.mk k := by
    simpa only [Subobject.mk_arrow] using Subobject.mk_le_mk_of_comm
      (f₁ := Q.arrow) (f₂ := k)
      (kernel.lift f (Subobject.ofLE Q (P ⊔ Q) _root_.le_sup_right) hQ)
      (by simp [k, Category.assoc])
  let u := Subobject.ofLE (P ⊔ Q) (Subobject.mk k) (sup_le hPk hQk) ≫
    (Subobject.underlyingIso k).hom
  have hu : u ≫ kernel.ι f = 𝟙 _ := by
    apply (cancel_mono (P ⊔ Q).arrow).1
    dsimp [u]
    rw [Category.assoc, Category.assoc,
      Subobject.underlyingIso_hom_comp_eq_mk k, Subobject.ofLE_arrow, Category.id_comp]
  calc
    f = (u ≫ kernel.ι f) ≫ f := by rw [hu, Category.id_comp]
    _ = 0 := by rw [Category.assoc, kernel.condition, comp_zero]

/-- The strict and negligible inclusions detect a map out of an enlarged cycle representative.
The definitional comparison with the sum is kept explicit to make the source of each map stable. -/
theorem Page.Representative.cycle_cancel_zero (K : FilteredComplex C) (r : ℕ) (n p : ℤ)
    {T : C} (f : (Page.Representative.cycle K r n p : C) ⟶ T)
    (hS : Subobject.ofLE (Page.Representative.strictCycle K r n p)
      (Page.Representative.cycle K r n p) (Page.Representative.strictCycle_le_cycle K r n p) ≫ f = 0)
    (hN : Subobject.ofLE ((K.X n).filtration.stage (p + 1))
      (Page.Representative.cycle K r n p) (Page.Representative.nextStage_le_cycle K r n p) ≫ f = 0) : f = 0 := by
  let S := Page.Representative.strictCycle K r n p
  let N := (K.X n).filtration.stage (p + 1)
  let e : ((S ⊔ N : Subobject _) : C) ≅ (Page.Representative.cycle K r n p : C) :=
    eqToIso (by rfl)
  have hs : Subobject.ofLE S (S ⊔ N) _root_.le_sup_left ≫ e.hom =
      Subobject.ofLE S (Page.Representative.cycle K r n p)
        (Page.Representative.strictCycle_le_cycle K r n p) := by
    exact Category.comp_id _
  have hn : Subobject.ofLE N (S ⊔ N) _root_.le_sup_right ≫ e.hom =
      Subobject.ofLE N (Page.Representative.cycle K r n p)
        (Page.Representative.nextStage_le_cycle K r n p) := by
    exact Category.comp_id _
  have hz : e.hom ≫ f = 0 := by
    apply Page.Representative.sup_cancel_zero S N
    · rw [← Category.assoc, hs]
      exact hS
    · rw [← Category.assoc, hn]
      exact hN
  apply (cancel_epi e.hom).1
  rw [hz, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The strict-cycle cover is epi without using the generic admitted cover certificate. -/
theorem Page.Representative.strictToQuotient_epi
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Epi (Page.Representative.strictToQuotient K r n p) := by
  apply Preadditive.epi_of_cancel_zero
  intro T g hg
  letI : Epi (Page.Representative.toQuotient K r n p) := coequalizer.π_epi
  apply (cancel_epi (Page.Representative.toQuotient K r n p)).1
  rw [comp_zero]
  apply Page.Representative.sup_cancel_zero
    (Page.Representative.strictCycle K r n p) ((K.X n).filtration.stage (p + 1))
  · simpa only [Page.Representative.strictToQuotient,
      DecreasingFilteredObject.Hom.Page.strictCycleToQuotient, Page.Representative.strictCycle,
      Page.Representative.toQuotient, DecreasingFilteredObject.Hom.cycleRepresentative,
      DecreasingFilteredObject.Hom.Page.strictCycle, Category.assoc] using hg
  · have hI : (K.X n).filtration.stage (p + 1) ≤
        Page.Representative.boundary K r n p ⊓ Page.Representative.cycle K r n p :=
      le_inf _root_.le_sup_right _root_.le_sup_right
    have hπ : Subobject.ofLE ((K.X n).filtration.stage (p + 1))
        (Page.Representative.cycle K r n p) _root_.le_sup_right ≫
        Page.Representative.toQuotient K r n p = 0 := by
      have hz : Subobject.ofLE
          (Page.Representative.boundary K r n p ⊓ Page.Representative.cycle K r n p)
          (Page.Representative.cycle K r n p) _root_.inf_le_right ≫
          Page.Representative.toQuotient K r n p = 0 := cokernel.condition _
      rw [← Subobject.ofLE_comp_ofLE _
        (Page.Representative.boundary K r n p ⊓ Page.Representative.cycle K r n p)
        (Page.Representative.cycle K r n p) hI _root_.inf_le_right,
        Category.assoc, hz, comp_zero]
    change Subobject.ofLE ((K.X n).filtration.stage (p + 1))
      (Page.Representative.cycle K r n p) _ ≫ (Page.Representative.toQuotient K r n p ≫ g) = 0
    rw [← Category.assoc, hπ, zero_comp]

/-- The raw differential carries strict page cycles into strict cycles in the target
filtration degree. -/
theorem Page.Representative.d_factors (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    (Page.Representative.strictCycle K r (n + 1) (p + r)).Factors
      ((Page.Representative.strictCycle K r n p).arrow ≫ (K.d n (n + 1)).hom) := by
  apply Subobject.inf_factors _ |>.mpr
  constructor
  · apply (pullback_factors_iff (K.d n (n + 1)).hom
      ((K.X (n + 1)).filtration.stage (p + r)) _).mp
    exact Subobject.factors_of_le _ _root_.inf_le_right (Subobject.factors_self _)
  · apply pullback_factors
    have hdd : (K.d n (n + 1)).hom ≫ (K.d (n + 1) (n + 1 + 1)).hom = 0 :=
      K.underlying.d_comp_d n (n + 1) (n + 1 + 1)
    rw [Category.assoc, hdd, comp_zero]
    exact Subobject.factors_zero

/-- The differential on strict cycles, before descending to the page quotient. -/
def Page.Representative.strictD (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    (Page.Representative.strictCycle K r n p : C) ⟶
      Page.Representative.quotient K r (n + 1) (p + r) :=
  (Page.Representative.strictCycle K r (n + 1) (p + r)).factorThru
      ((Page.Representative.strictCycle K r n p).arrow ≫ (K.d n (n + 1)).hom)
      (Page.Representative.d_factors K r n p) ≫
    Page.Representative.strictToQuotient K r (n + 1) (p + r)

/-- The strict differential agrees, after successor transport, with the generic strict map. -/
theorem Page.Representative.strictD_quotient_succ
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ)
    (h : (DecreasingFilteredObject.Hom.Page.strictCycle (K.d (n + 1) (n + 2)) r (p + r)).Factors
      ((Page.Representative.strictCycle K r n p).arrow ≫ (K.d n (n + 1)).hom)) :
    Page.Representative.strictD K r n p ≫
        eqToHom (Page.Representative.quotient_succ K r n p) =
      DecreasingFilteredObject.Hom.Page.Differential.strictMapOf h ≫
        DecreasingFilteredObject.Hom.Page.strictCycleToQuotient
          (K.d n (n + 1)) (K.d (n + 1) (n + 2)) r (p + r) := by
  unfold Page.Representative.strictD
  rw [Category.assoc, ← Page.Representative.strictToQuotient_reindex K r (n + 1)
    (p + r) (n + 1 - 1) n (n + 1 + 1) (n + 2) (by omega) (by omega)]
  rw [← Category.assoc, Page.Representative.factorThru_reindex K r (n + 1)
    (p + r) (n + 1 + 1) (n + 2) (by omega)]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A strict representative whose ambient map is a boundary has zero quotient class. -/
theorem Page.Representative.comp_strictToQuotient_eq_zero
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) {T : C}
    (f : T ⟶ (Page.Representative.strictCycle K r n p : C))
    (hf : (Page.Representative.boundary K r n p).Factors
      (f ≫ (Page.Representative.strictCycle K r n p).arrow)) :
    f ≫ Page.Representative.strictToQuotient K r n p = 0 := by
  let S := Page.Representative.strictCycle K r n p
  let Z := Page.Representative.cycle K r n p
  let B := Page.Representative.boundary K r n p
  have hZ : Z.Factors (f ≫ S.arrow) :=
    Subobject.factors_of_le _ _root_.le_sup_left (Subobject.factors_comp_arrow f)
  let t := (B ⊓ Z).factorThru (f ≫ S.arrow) ((Subobject.inf_factors _).mpr ⟨hf, hZ⟩)
  have ht : f ≫ Subobject.ofLE S Z _root_.le_sup_left =
      t ≫ Subobject.ofLE (B ⊓ Z) Z _root_.inf_le_right := by
    apply (cancel_mono Z.arrow).1
    simp only [Category.assoc, Subobject.ofLE_arrow, t, Subobject.factorThru_arrow]
  change f ≫ (Subobject.ofLE S Z _root_.le_sup_left ≫
    Page.Representative.toQuotient K r n p) = 0
  rw [← Category.assoc, ht, Category.assoc]
  change t ≫ (Subobject.ofLE (B ⊓ Z) Z _root_.inf_le_right ≫
    cokernel.π (Subobject.ofLE (B ⊓ Z) Z _root_.inf_le_right)) = 0
  rw [cokernel.condition, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The kernel of the strict quotient cover is an ambient boundary. -/
theorem Page.Representative.kernel_strictToQuotient_factors_boundary
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    (Page.Representative.boundary K r n p).Factors
      (kernel.ι (Page.Representative.strictToQuotient K r n p) ≫
        (Page.Representative.strictCycle K r n p).arrow) := by
  let S := Page.Representative.strictCycle K r n p
  let Z := Page.Representative.cycle K r n p
  let B := Page.Representative.boundary K r n p
  let i := Subobject.ofLE (B ⊓ Z) Z _root_.inf_le_right
  let k := kernel.ι (Page.Representative.strictToQuotient K r n p)
  have hk : (k ≫ Subobject.ofLE S Z _root_.le_sup_left) ≫ cokernel.π i = 0 := by
    rw [Category.assoc]
    exact kernel.condition (Page.Representative.strictToQuotient K r n p)
  let t := Abelian.monoLift i (k ≫ Subobject.ofLE S Z _root_.le_sup_left) hk
  apply (Subobject.factors_iff _ _).mpr
  refine ⟨t ≫ Subobject.ofLE (B ⊓ Z) B _root_.inf_le_left, ?_⟩
  calc
    _ = t ≫ i ≫ Z.arrow := by
      change (t ≫ Subobject.ofLE (B ⊓ Z) B _root_.inf_le_left) ≫ B.arrow = _
      simp only [i, Category.assoc, Subobject.ofLE_arrow]
    _ = k ≫ S.arrow := by rw [← Category.assoc, Abelian.monoLift_comp]; simp

set_option backward.isDefEq.respectTransparency false in
/-- The differential of any ambient boundary is in the image of the negligible stage.
The image summand is killed by the original complex's square-zero equation. -/
theorem Page.Representative.boundary_d_factors_image
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    (imageSubobject (((K.X n).filtration.stage (p + 1)).arrow ≫
      (K.d n (n + 1)).hom)).Factors
      ((Page.Representative.boundary K r n p).arrow ≫ (K.d n (n + 1)).hom) := by
  let I := imageSubobject (((K.X n).filtration.stage (p + 1)).arrow ≫
    (K.d n (n + 1)).hom)
  apply (pullback_factors_iff (K.d n (n + 1)).hom I _).mp
  apply Subobject.factors_of_le _ (show Page.Representative.boundary K r n p ≤
    (Subobject.pullback (K.d n (n + 1)).hom).obj I from ?_) (Subobject.factors_self _)
  apply sup_le
  · apply le_trans _root_.inf_le_right
    apply Subobject.le_of_factors
    apply pullback_factors
    rw [imageSubobject_arrow_comp_eq_zero]
    · exact Subobject.factors_zero
    · rw [Category.assoc, (show (K.d (n - 1) n).hom ≫ (K.d n (n + 1)).hom = 0 from
        K.underlying.d_comp_d (n - 1) n (n + 1)), comp_zero]
  · apply Subobject.le_of_factors
    apply pullback_factors
    exact (Subobject.factors_iff _ _).mpr
      ⟨factorThruImageSubobject _, imageSubobject_arrow_comp _⟩

set_option backward.isDefEq.respectTransparency false in
/-- The strict-cycle differential kills the kernel of the strict-cycle quotient cover. -/
theorem Page.Representative.kernel_strictToQuotient_comp_strictD
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    kernel.ι (Page.Representative.strictToQuotient K r n p) ≫
      Page.Representative.strictD K r n p = 0 := by
  let k := kernel.ι (Page.Representative.strictToQuotient K r n p)
  let f := (Page.Representative.strictCycle K r (n + 1) (p + r)).factorThru
    ((Page.Representative.strictCycle K r n p).arrow ≫ (K.d n (n + 1)).hom)
    (Page.Representative.d_factors K r n p)
  change k ≫ (f ≫ Page.Representative.strictToQuotient K r (n + 1) (p + r)) = 0
  rw [← Category.assoc]
  apply Page.Representative.comp_strictToQuotient_eq_zero
  apply Subobject.factors_of_le _ _root_.le_sup_left
  apply (Subobject.inf_factors _).mpr
  constructor
  · exact Subobject.factors_of_le _ _root_.inf_le_left
      (Subobject.factors_comp_arrow (k ≫ f))
  · have hf := Subobject.factors_of_factors_right
      ((Page.Representative.boundary K r n p).factorThru
        (k ≫ (Page.Representative.strictCycle K r n p).arrow)
        (Page.Representative.kernel_strictToQuotient_factors_boundary K r n p))
      (Page.Representative.boundary_d_factors_image K r n p)
    have hi : p + (r : ℤ) - (r : ℤ) + 1 = p + 1 := by omega
    change (imageSubobject (((K.X (n + 1 - 1)).filtration.stage
      (p + (r : ℤ) - (r : ℤ) + 1)).arrow ≫ (K.d (n + 1 - 1) (n + 1)).hom)).Factors _
    rw [show n + 1 - 1 = n by omega, hi]
    simpa only [f, Category.assoc, Subobject.factorThru_arrow,
      Subobject.factorThru_arrow_assoc] using hf

/-- The actual differential on the explicit subquotients, induced by `K.d` on strict
cycles. No morphism is selected from `existsMap`. -/
def Page.Representative.differential (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Page.Representative.quotient K r n p ⟶
      Page.Representative.quotient K r (n + 1) (p + r) :=
  letI := Page.Representative.strictToQuotient_epi K r n p
  Abelian.epiDesc (Page.Representative.strictToQuotient K r n p)
    (Page.Representative.strictD K r n p)
    (Page.Representative.kernel_strictToQuotient_comp_strictD K r n p)

/-- The quotient differential acts on every strict-cycle representative by the raw
filtered-complex differential. -/
@[reassoc]
theorem Page.Representative.strictToQuotient_differential
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Page.Representative.strictToQuotient K r n p ≫
        Page.Representative.differential K r n p =
      Page.Representative.strictD K r n p := by
  letI := Page.Representative.strictToQuotient_epi K r n p
  exact Abelian.comp_epiDesc _ _ _

/-- A cycle map whose ambient image lies in the boundary dies in the page quotient. -/
theorem Page.Representative.comp_toQuotient_eq_zero
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) {T : C}
    (f : T ⟶ (Page.Representative.cycle K r n p : C))
    (hf : (Page.Representative.boundary K r n p).Factors
      (f ≫ (Page.Representative.cycle K r n p).arrow)) :
    f ≫ Page.Representative.toQuotient K r n p = 0 := by
  have hI := (Subobject.inf_factors _).mpr
    ⟨hf, (Subobject.factors_iff _ _).mpr ⟨f, rfl⟩⟩
  let g := (Page.Representative.boundary K r n p ⊓
    Page.Representative.cycle K r n p).factorThru
      (f ≫ (Page.Representative.cycle K r n p).arrow) hI
  have hg : g ≫ Subobject.ofLE _ (Page.Representative.cycle K r n p)
      _root_.inf_le_right = f := by
    apply (cancel_mono (Page.Representative.cycle K r n p).arrow).1
    simp [g, Category.assoc]
  rw [← hg, Category.assoc]
  change g ≫ (_ ≫ cokernel.π _) = 0
  rw [cokernel.condition, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- A zero class in the cycle quotient is an ambient boundary. -/
theorem Page.Representative.comp_toQuotient_factors_boundary
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) {T : C}
    (f : T ⟶ (Page.Representative.cycle K r n p : C))
    (hf : f ≫ Page.Representative.toQuotient K r n p = 0) :
    (Page.Representative.boundary K r n p).Factors
      (f ≫ (Page.Representative.cycle K r n p).arrow) := by
  let B := Page.Representative.boundary K r n p
  let Z := Page.Representative.cycle K r n p
  let i := Subobject.ofLE (B ⊓ Z) Z _root_.inf_le_right
  let t := Abelian.monoLift i f hf
  apply (Subobject.factors_iff _ _).mpr
  refine ⟨t ≫ Subobject.ofLE (B ⊓ Z) B _root_.inf_le_left, ?_⟩
  change (t ≫ Subobject.ofLE (B ⊓ Z) B _root_.inf_le_left) ≫ B.arrow = f ≫ Z.arrow
  rw [Category.assoc, Subobject.ofLE_arrow]
  rw [← Subobject.ofLE_arrow (X := B ⊓ Z) (Y := Z) _root_.inf_le_right,
    ← Category.assoc]
  exact congrArg (fun t ↦ t ≫ Z.arrow) (Abelian.monoLift_comp i f hf)

/-- Page boundaries increase with the page number. -/
theorem Page.Representative.boundary_le_successor
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Page.Representative.boundary K r n p ≤ Page.Representative.boundary K (r + 1) n p := by
  refine sup_le_sup ?_ le_rfl
  apply inf_le_inf_left
  let A := (K.X (n - 1)).filtration.stage (p - (r + 1 : ℕ) + 1)
  let B := (K.X (n - 1)).filtration.stage (p - r + 1)
  have hBA : B ≤ A := (K.X (n - 1)).filtration.stage_mono (by omega)
  apply imageSubobject_le _ (Subobject.ofLE B A hBA ≫
    factorThruImageSubobject (A.arrow ≫ (K.d (n - 1) n).hom))
  simp only [Category.assoc, imageSubobject_arrow_comp]
  rw [← Category.assoc, Subobject.ofLE_arrow]

set_option backward.isDefEq.respectTransparency false in
/-- The differential of a strict current-page representative is a next-page boundary. -/
theorem Page.Representative.strict_d_factors_successor_boundary
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    (Page.Representative.boundary K (r + 1) (n + 1) (p + r)).Factors
      ((Page.Representative.strictCycle K r n p).arrow ≫ (K.d n (n + 1)).hom) := by
  have hn : n + 1 - 1 = n := by omega
  have hp : p + (r : ℤ) - ((r + 1 : ℕ) : ℤ) + 1 = p := by omega
  have hB : Page.Representative.boundary K (r + 1) (n + 1) (p + r) =
      ((K.X (n + 1)).filtration.stage (p + r) ⊓
        imageSubobject (((K.X n).filtration.stage p).arrow ≫ (K.d n (n + 1)).hom)) ⊔
      (K.X (n + 1)).filtration.stage (p + r + 1) := by
    dsimp only [Page.Representative.boundary, DecreasingFilteredObject.Hom.boundaryRepresentative]
    rw [hn]
    rw [congrArg (fun s : ℤ ↦ imageSubobject
      (((K.X n).filtration.stage s).arrow ≫ (K.d n (n + 1)).hom)) hp]
  rw [hB]
  apply Subobject.factors_of_le _ _root_.le_sup_left
  apply (Subobject.inf_factors _).mpr
  constructor
  · exact (pullback_factors_iff (K.d n (n + 1)).hom _ _).mp
      (Subobject.factors_of_le _ _root_.inf_le_right (Subobject.factors_self _))
  · let u := Subobject.ofLE (Page.Representative.strictCycle K r n p)
      ((K.X n).filtration.stage p) _root_.inf_le_left
    have hi := Subobject.factors_of_factors_right u
      ((Subobject.factors_iff _ _).mpr
        ⟨factorThruImageSubobject (((K.X n).filtration.stage p).arrow ≫
          (K.d n (n + 1)).hom), imageSubobject_arrow_comp _⟩)
    simpa only [← Category.assoc, u, Subobject.ofLE_arrow] using hi

/-- Transporting the middle degree and filtration index commutes with the cycle projection. -/
@[reassoc]
theorem Page.Representative.cycle_reindex_toQuotient
    (K : FilteredComplex C) (r : ℕ) (n p n' p' : ℤ) (hn : n = n') (hp : p = p') :
    eqToHom (by subst n'; subst p'; rfl :
        (Page.Representative.cycle K r n p : C) = (Page.Representative.cycle K r n' p' : C)) ≫
      Page.Representative.toQuotient K r n' p' =
    Page.Representative.toQuotient K r n p ≫
      eqToHom (by subst n'; subst p'; rfl :
        Page.Representative.quotient K r n p = Page.Representative.quotient K r n' p') := by
  subst n'; subst p'; simp

/-- Boundary factorization is unchanged by transport of a cycle's degree and filtration index. -/
theorem Page.Representative.cycle_reindex_boundary_factors
    (K : FilteredComplex C) (r s : ℕ) (n p n' p' : ℤ) (hn : n = n') (hp : p = p')
    {T : C} (f : T ⟶ (Page.Representative.cycle K r n p : C))
    (hf : (Page.Representative.boundary K s n p).Factors
      (f ≫ (Page.Representative.cycle K r n p).arrow)) :
    (Page.Representative.boundary K s n' p').Factors
      ((f ≫ eqToHom (by subst n'; subst p'; rfl :
        (Page.Representative.cycle K r n p : C) = (Page.Representative.cycle K r n' p' : C))) ≫
        (Page.Representative.cycle K r n' p').arrow) := by
  subst n'; subst p'; simpa only [eqToHom_refl, Category.comp_id] using hf

set_option backward.isDefEq.respectTransparency false in
/-- A strict next-page cycle has zero current-page differential: its differential lands
in the filtration stage already killed in the target quotient. -/
theorem Page.Representative.successor_comp_differential
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ)
    (h : Page.Representative.strictCycle K (r + 1) n p ≤
      Page.Representative.cycle K r n p) :
    Subobject.ofLE _ _ h ≫ Page.Representative.toQuotient K r n p ≫
      Page.Representative.differential K r n p = 0 := by
  have hs : Page.Representative.strictCycle K (r + 1) n p ≤
      Page.Representative.strictCycle K r n p := by
    apply inf_le_inf_left
    apply (Subobject.pullback (K.d n (n + 1)).hom).monotone
    exact (K.X (n + 1)).filtration.stage_mono (by omega)
  have heq : Subobject.ofLE _ _ h =
      Subobject.ofLE _ _ hs ≫ Subobject.ofLE
        (Page.Representative.strictCycle K r n p) (Page.Representative.cycle K r n p)
        _root_.le_sup_left := (Subobject.ofLE_comp_ofLE _ _ _ hs _root_.le_sup_left).symm
  rw [heq]
  simp only [Category.assoc]
  rw [← Category.assoc (Subobject.ofLE
    (Page.Representative.strictCycle K r n p) (Page.Representative.cycle K r n p)
    _root_.le_sup_left)]
  change Subobject.ofLE _ _ hs ≫ (Page.Representative.strictToQuotient K r n p ≫
    Page.Representative.differential K r n p) = 0
  rw [Page.Representative.strictToQuotient_differential]
  unfold Page.Representative.strictD Page.Representative.strictToQuotient
    DecreasingFilteredObject.Hom.Page.strictCycleToQuotient
  simp only [← Category.assoc]
  apply Page.Representative.comp_toQuotient_eq_zero
  simp only [Category.assoc, Subobject.ofLE_arrow,
    Subobject.factorThru_arrow, Subobject.ofLE_arrow_assoc]
  apply Subobject.factors_of_le _ (_root_.le_sup_right :
    (K.X (n + 1)).filtration.stage (p + r + 1) ≤
      Page.Representative.boundary K r (n + 1) (p + r))
  apply (pullback_factors_iff (K.d n (n + 1)).hom
    ((K.X (n + 1)).filtration.stage (p + r + 1)) _).mp
  apply Subobject.factors_of_le _ _ (Subobject.factors_self _)
  change Page.Representative.strictCycle K (r + 1) n p ≤ _
  simpa only [Page.Representative.strictCycle, DecreasingFilteredObject.Hom.Page.strictCycle,
    Nat.cast_add, Nat.cast_one, add_assoc] using
    (_root_.inf_le_right : Page.Representative.strictCycle K (r + 1) n p ≤
      (Subobject.pullback (K.d n (n + 1)).hom).obj
        ((K.X (n + 1)).filtration.stage (p + ((r + 1 : ℕ) : ℤ))))

/-- The two summands cover their subobject sum. -/
theorem Page.Representative.sup_desc_epi {X : C} (P Q : Subobject X) :
    Epi (biprod.desc (Subobject.ofLE P (P ⊔ Q) _root_.le_sup_left)
      (Subobject.ofLE Q (P ⊔ Q) _root_.le_sup_right)) := by
  apply Preadditive.epi_of_cancel_zero
  intro T f hf
  apply Page.Representative.sup_cancel_zero P Q f
  · simpa only [← Category.assoc, biprod.inl_desc, comp_zero] using
      congrArg (fun t ↦ biprod.inl ≫ t) hf
  · simpa only [← Category.assoc, biprod.inr_desc, comp_zero] using
      congrArg (fun t ↦ biprod.inr ≫ t) hf

/-- A morphism into a sum splits into its summands after a genuine epi refinement. -/
theorem Page.Representative.sup_refinement {X T : C} (P Q : Subobject X)
    (f : T ⟶ ((P ⊔ Q : Subobject X) : C)) :
    ∃ (A : C) (π : A ⟶ T) (_ : Epi π) (a : A ⟶ (P : C)) (b : A ⟶ (Q : C)),
      π ≫ f = a ≫ Subobject.ofLE P (P ⊔ Q) _root_.le_sup_left +
        b ≫ Subobject.ofLE Q (P ⊔ Q) _root_.le_sup_right := by
  let e := biprod.desc (Subobject.ofLE P (P ⊔ Q) _root_.le_sup_left)
    (Subobject.ofLE Q (P ⊔ Q) _root_.le_sup_right)
  letI := Page.Representative.sup_desc_epi P Q
  obtain ⟨A, π, hπ, z, hz⟩ := CategoryTheory.surjective_up_to_refinements_of_epi e f
  refine ⟨A, π, hπ, z ≫ biprod.fst, z ≫ biprod.snd, ?_⟩
  simpa only [e, biprod.desc_eq, Preadditive.comp_add, Category.assoc] using hz

/- The old page-representative name is retained only as a compatibility alias to
   mathlib's general subobject API. The argument adapter preserves the historical
   call shape without maintaining a second proof. -/
abbrev Page.Representative.factors_add {C : Type u} [Category.{v} C] [Preadditive C]
    {X T : C} (P : Subobject X)
    {f g : T ⟶ X} (hf : P.Factors f) (hg : P.Factors g) : P.Factors (f + g) :=
  Subobject.factors_add f g hf hg

/-- Factorization through a subobject is closed under subtraction. -/
theorem Page.Representative.factors_sub {X T : C} (P : Subobject X)
    {f g : T ⟶ X} (hf : P.Factors f) (hg : P.Factors g) : P.Factors (f - g) := by
  apply (Subobject.factors_iff _ _).mpr
  exact ⟨P.factorThru f hf - P.factorThru g hg, by simp [Preadditive.sub_comp]⟩

set_option backward.isDefEq.respectTransparency false in
/-- A current strict cycle with zero quotient differential can be adjusted, after an epi
refinement and modulo the negligible stage, to a strict successor cycle. -/
theorem Page.Representative.successor_refinement
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ)
    (h : Page.Representative.strictCycle K (r + 1) n p ≤
      Page.Representative.cycle K r n p) {T : C}
    (x : T ⟶ (Page.Representative.strictCycle K r n p : C))
    (hx : x ≫ Page.Representative.strictD K r n p = 0) :
    ∃ (A : C) (π : A ⟶ T) (_ : Epi π)
      (w : A ⟶ (Page.Representative.strictCycle K (r + 1) n p : C)),
      π ≫ x ≫ Page.Representative.strictToQuotient K r n p =
        w ≫ Subobject.ofLE _ _ h ≫ Page.Representative.toQuotient K r n p := by
  let S := Page.Representative.strictCycle K r n p
  let Z := Page.Representative.cycle K r n p
  let N := (K.X n).filtration.stage (p + 1)
  let d := (K.d n (n + 1)).hom
  let F := (K.X (n + 1)).filtration.stage (p + r + 1)
  let I := imageSubobject (N.arrow ≫ d)
  let P := (K.X (n + 1)).filtration.stage (p + r) ⊓ I
  let v := (Page.Representative.strictCycle K r (n + 1) (p + r)).factorThru
    (S.arrow ≫ d) (Page.Representative.d_factors K r n p)
  have hv : (x ≫ v) ≫ Page.Representative.strictToQuotient K r (n + 1) (p + r) = 0 := by
    change x ≫ (v ≫ Page.Representative.strictToQuotient K r (n + 1) (p + r)) = 0 at hx
    simpa only [Category.assoc] using hx
  have hb := Subobject.factors_of_factors_right
    (kernel.lift (Page.Representative.strictToQuotient K r (n + 1) (p + r)) (x ≫ v) hv)
    (Page.Representative.kernel_strictToQuotient_factors_boundary K r (n + 1) (p + r))
  have hb' : (P ⊔ F).Factors (x ≫ S.arrow ≫ d) := by
    have hn : n + 1 - 1 = n := by omega
    have hp : p + (r : ℤ) - r + 1 = p + 1 := by omega
    dsimp only [Page.Representative.boundary, DecreasingFilteredObject.Hom.boundaryRepresentative] at hb
    rw [hn] at hb
    have himage := congrArg (fun s : ℤ ↦ imageSubobject
      (((K.X n).filtration.stage s).arrow ≫ (K.d n (n + 1)).hom)) hp
    rw [himage] at hb
    dsimp only [v] at hb
    simpa only [Category.assoc, kernel.lift_ι_assoc, Subobject.factorThru_arrow,
      Subobject.factorThru_arrow_assoc,
      P, I, N, d, F] using hb
  let b := (P ⊔ F).factorThru (x ≫ S.arrow ≫ d) hb'
  obtain ⟨A, π, hπ, a, c, hac⟩ := Page.Representative.sup_refinement P F b
  letI := hπ
  let aI := a ≫ Subobject.ofLE P I _root_.inf_le_right
  obtain ⟨A', σ, hσ, u, hu⟩ := CategoryTheory.surjective_up_to_refinements_of_epi
    (factorThruImageSubobject (N.arrow ≫ d)) aI
  letI := hσ
  have heq : (σ ≫ π ≫ x ≫ S.arrow - u ≫ N.arrow) ≫ d = σ ≫ c ≫ F.arrow := by
    have hraw := congrArg (fun t ↦ σ ≫ t ≫ (P ⊔ F).arrow) hac
    have hu' := congrArg (fun t ↦ t ≫ I.arrow) hu
    simp only [Category.assoc, aI, Subobject.ofLE_arrow,
      I, imageSubobject_arrow_comp, Subobject.factorThru_arrow, b,
      Subobject.factorThru_arrow_assoc, Preadditive.add_comp, Preadditive.comp_add] at hraw hu'
    simp only [Preadditive.sub_comp, Category.assoc]
    rw [← hu']
    rw [hraw]
    abel
  have hw : (Page.Representative.strictCycle K (r + 1) n p).Factors
      (σ ≫ π ≫ x ≫ S.arrow - u ≫ N.arrow) := by
    apply (Subobject.inf_factors _).mpr
    constructor
    · apply Page.Representative.factors_sub
      · simpa only [Category.assoc] using Subobject.factors_of_le _
          (show S ≤ (K.X n).filtration.stage p from _root_.inf_le_left)
          (Subobject.factors_comp_arrow (σ ≫ π ≫ x))
      · exact Subobject.factors_of_le _ ((K.X n).filtration.stage_mono (by omega : p ≤ p + 1))
          (Subobject.factors_comp_arrow u)
    · apply pullback_factors
      rw [heq]
      simpa only [F, Nat.cast_add, Nat.cast_one, add_assoc, Category.assoc] using
        (Subobject.factors_comp_arrow (σ ≫ c))
  let w := (Page.Representative.strictCycle K (r + 1) n p).factorThru
    (σ ≫ π ≫ x ≫ S.arrow - u ≫ N.arrow) hw
  let z := u ≫ Subobject.ofLE N Z _root_.le_sup_right
  have hz : z ≫ Page.Representative.toQuotient K r n p = 0 := by
    apply Page.Representative.comp_toQuotient_eq_zero
    change (Page.Representative.boundary K r n p).Factors
      ((u ≫ Subobject.ofLE N Z _root_.le_sup_right) ≫ Z.arrow)
    rw [Category.assoc, Subobject.ofLE_arrow]
    exact Subobject.factors_of_le _ _root_.le_sup_right (Subobject.factors_comp_arrow u)
  have hclass : w ≫ Subobject.ofLE _ _ h =
      σ ≫ π ≫ x ≫ Subobject.ofLE S Z _root_.le_sup_left - z := by
    apply (cancel_mono Z.arrow).1
    change (w ≫ Subobject.ofLE _ Z h) ≫ Z.arrow =
      (σ ≫ π ≫ x ≫ Subobject.ofLE S Z _root_.le_sup_left - z) ≫ Z.arrow
    simp only [Category.assoc, Subobject.ofLE_arrow, Preadditive.sub_comp, z]
    exact Subobject.factorThru_arrow _ _ hw
  refine ⟨A', σ ≫ π, inferInstance, w, ?_⟩
  rw [← Category.assoc w, hclass, Preadditive.sub_comp, hz, sub_zero]
  simp only [Page.Representative.strictToQuotient,
    DecreasingFilteredObject.Hom.Page.strictCycleToQuotient, S, Z,
    Page.Representative.toQuotient, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A next-page boundary in the current cycle object is, modulo the negligible stage,
the differential of a strict current-page representative after an epi refinement.
This includes `r = 0`. -/
theorem Page.Representative.successor_boundary_refinement
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) {T : C}
    (f : T ⟶ (Page.Representative.cycle K r (n + 1) (p + r) : C))
    (hf : (Page.Representative.boundary K (r + 1) (n + 1) (p + r)).Factors
      (f ≫ (Page.Representative.cycle K r (n + 1) (p + r)).arrow)) :
    ∃ (A : C) (π : A ⟶ T) (_ : Epi π)
      (a : A ⟶ (Page.Representative.strictCycle K r n p : C)),
      π ≫ f ≫ Page.Representative.toQuotient K r (n + 1) (p + r) =
        a ≫ Page.Representative.strictD K r n p := by
  let M := (K.X n).filtration.stage p
  let d := (K.d n (n + 1)).hom
  let I := imageSubobject (M.arrow ≫ d)
  let P := (K.X (n + 1)).filtration.stage (p + r) ⊓ I
  let N := (K.X (n + 1)).filtration.stage (p + r + 1)
  let Z := Page.Representative.cycle K r (n + 1) (p + r)
  have hb : (P ⊔ N).Factors (f ≫ Z.arrow) := by
    have hn : n + 1 - 1 = n := by omega
    have hp : p + (r : ℤ) - ((r + 1 : ℕ) : ℤ) + 1 = p := by omega
    dsimp only [Page.Representative.boundary, DecreasingFilteredObject.Hom.boundaryRepresentative] at hf
    rw [hn] at hf
    rw [congrArg (fun s : ℤ ↦ imageSubobject
      (((K.X n).filtration.stage s).arrow ≫ d)) hp] at hf
    exact hf
  let b := (P ⊔ N).factorThru (f ≫ Z.arrow) hb
  obtain ⟨A, π, hπ, x, y, hxy⟩ := Page.Representative.sup_refinement P N b
  letI := hπ
  obtain ⟨A', σ, hσ, u, hu⟩ := CategoryTheory.surjective_up_to_refinements_of_epi
    (factorThruImageSubobject (M.arrow ≫ d)) (x ≫ Subobject.ofLE P I _root_.inf_le_right)
  letI := hσ
  have hu' : u ≫ M.arrow ≫ d = σ ≫ x ≫ P.arrow := by
    have ht := congrArg (fun t ↦ t ≫ I.arrow) hu
    simpa only [I, Category.assoc, imageSubobject_arrow_comp,
      Subobject.ofLE_arrow] using ht.symm
  have ha : (Page.Representative.strictCycle K r n p).Factors (u ≫ M.arrow) := by
    apply (Subobject.inf_factors _).mpr
    constructor
    · exact Subobject.factors_comp_arrow u
    · apply pullback_factors
      change ((K.X (n + 1)).filtration.stage (p + r)).Factors ((u ≫ M.arrow) ≫ d)
      rw [Category.assoc, hu']
      apply Subobject.factors_of_le _ _root_.inf_le_left
      simpa only [Category.assoc] using Subobject.factors_comp_arrow (σ ≫ x)
  let a := (Page.Representative.strictCycle K r n p).factorThru (u ≫ M.arrow) ha
  let v := (Page.Representative.strictCycle K r (n + 1) (p + r)).factorThru
    ((Page.Representative.strictCycle K r n p).arrow ≫ d)
    (Page.Representative.d_factors K r n p)
  let t := a ≫ v ≫ Subobject.ofLE _ Z _root_.le_sup_left
  have ht : t ≫ Z.arrow = σ ≫ x ≫ P.arrow := by
    simp only [t, Category.assoc, Subobject.ofLE_arrow, v,
      Subobject.factorThru_arrow, Subobject.factorThru_arrow_assoc, a]
    exact hu'
  have heq : (σ ≫ π ≫ f - t) ≫ Z.arrow = σ ≫ y ≫ N.arrow := by
    have hraw := congrArg (fun s ↦ σ ≫ s ≫ (P ⊔ N).arrow) hxy
    simp only [Category.assoc, b, Subobject.factorThru_arrow,
      Preadditive.add_comp, Preadditive.comp_add, Subobject.ofLE_arrow] at hraw
    rw [Preadditive.sub_comp, ht]
    simp only [Category.assoc]
    rw [hraw]
    abel
  have hz : (σ ≫ π ≫ f - t) ≫ Page.Representative.toQuotient K r (n + 1) (p + r) = 0 := by
    apply Page.Representative.comp_toQuotient_eq_zero
    rw [heq]
    apply Subobject.factors_of_le _ _root_.le_sup_right
    simpa only [Category.assoc] using Subobject.factors_comp_arrow (σ ≫ y)
  rw [Preadditive.sub_comp, sub_eq_zero] at hz
  refine ⟨A', σ ≫ π, inferInstance, a, ?_⟩
  simpa only [t, Page.Representative.strictD, Page.Representative.strictToQuotient,
    DecreasingFilteredObject.Hom.Page.strictCycleToQuotient, v, d, Z, Category.assoc] using hz

set_option backward.isDefEq.respectTransparency false in
/-- The entire enlarged successor cycle, including its negligible summand, has zero
current-page differential. -/
theorem Page.Representative.successor_cycle_comp_differential
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Subobject.ofLE _ _ (Page.Representative.cycle_le_of_le K n p (Nat.le_succ r)) ≫
      Page.Representative.toQuotient K r n p ≫
      Page.Representative.differential K r n p = 0 := by
  have hW := Page.Representative.cycle_le_of_le K n p (Nat.le_succ r)
  let c := Subobject.ofLE _ _ hW
  change c ≫ Page.Representative.toQuotient K r n p ≫
    Page.Representative.differential K r n p = 0
  apply Page.Representative.sup_cancel_zero
    (Page.Representative.strictCycle K (r + 1) n p) ((K.X n).filtration.stage (p + 1))
  · have hi : Subobject.ofLE (Page.Representative.strictCycle K (r + 1) n p)
        (Page.Representative.cycle K (r + 1) n p) _root_.le_sup_left ≫ c =
        Subobject.ofLE (Page.Representative.strictCycle K (r + 1) n p)
          (Page.Representative.cycle K r n p) (_root_.le_sup_left.trans hW) := by
      apply (cancel_mono (Page.Representative.cycle K r n p).arrow).1
      simp only [c, Category.assoc, Subobject.ofLE_arrow] <;> rfl
    change Subobject.ofLE (Page.Representative.strictCycle K (r + 1) n p)
      (Page.Representative.cycle K (r + 1) n p) _root_.le_sup_left ≫
      (c ≫ Page.Representative.toQuotient K r n p ≫ Page.Representative.differential K r n p) = 0
    rw [← Category.assoc, hi]
    exact Page.Representative.successor_comp_differential K r n p _
  · have hi : Subobject.ofLE ((K.X n).filtration.stage (p + 1))
        (Page.Representative.cycle K (r + 1) n p) _root_.le_sup_right ≫ c =
        Subobject.ofLE _ (Page.Representative.cycle K r n p) _root_.le_sup_right := by
      apply (cancel_mono (Page.Representative.cycle K r n p).arrow).1
      simp only [c, Category.assoc, Subobject.ofLE_arrow]
    change Subobject.ofLE ((K.X n).filtration.stage (p + 1))
      (Page.Representative.cycle K (r + 1) n p) _root_.le_sup_right ≫
      (c ≫ Page.Representative.toQuotient K r n p ≫ Page.Representative.differential K r n p) = 0
    rw [← Category.assoc, hi, ← Category.assoc]
    have hz := Page.Representative.comp_toQuotient_eq_zero K r n p
      (Subobject.ofLE ((K.X n).filtration.stage (p + 1))
        (Page.Representative.cycle K r n p) _root_.le_sup_right)
      (by
        simp only [Subobject.ofLE_arrow]
        exact Subobject.factors_of_le _ _root_.le_sup_right (Subobject.factors_self _))
    rw [hz, zero_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The kernel condition on the quotient differential is exactly the next cycle condition
on ambient representatives. Epi refinements are eliminated in this proof, never selected as data. -/
theorem Page.Representative.comp_differential_eq_zero_iff
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) {T : C}
    (x : T ⟶ (Page.Representative.cycle K r n p : C)) :
    x ≫ Page.Representative.toQuotient K r n p ≫
        Page.Representative.differential K r n p = 0 ↔
      (Page.Representative.cycle K (r + 1) n p).Factors
        (x ≫ (Page.Representative.cycle K r n p).arrow) := by
  let Z := Page.Representative.cycle K r n p
  let W := Page.Representative.cycle K (r + 1) n p
  have hW : W ≤ Z := Page.Representative.cycle_le_of_le K n p (Nat.le_succ r)
  have hs : Page.Representative.strictCycle K (r + 1) n p ≤ Z :=
    _root_.le_sup_left.trans hW
  constructor
  · intro hx
    letI := Page.Representative.strictToQuotient_epi K r n p
    obtain ⟨A, π, hπ, a, ha⟩ := surjective_up_to_refinements_of_epi
      (Page.Representative.strictToQuotient K r n p)
      (x ≫ Page.Representative.toQuotient K r n p)
    letI := hπ
    have had : a ≫ Page.Representative.strictD K r n p = 0 := by
      rw [← Page.Representative.strictToQuotient_differential, ← Category.assoc, ← ha]
      simp only [Category.assoc, hx, comp_zero]
    obtain ⟨A', σ, hσ, w, hw⟩ :=
      Page.Representative.successor_refinement K r n p hs a had
    letI := hσ
    have hz : (σ ≫ π ≫ x - w ≫ Subobject.ofLE _ Z hs) ≫
        Page.Representative.toQuotient K r n p = 0 := by
      rw [Preadditive.sub_comp]
      simpa only [Category.assoc, ← ha] using (sub_eq_zero.mpr hw)
    have hb := Page.Representative.comp_toQuotient_factors_boundary K r n p _ hz
    have hbW := Subobject.factors_of_le _
      (Page.Representative.boundary_le_cycle_of_pages K r (r + 1) n p) hb
    have hwW : W.Factors ((w ≫ Subobject.ofLE _ Z hs) ≫ Z.arrow) := by
      simp only [Category.assoc, Subobject.ofLE_arrow]
      exact Subobject.factors_of_le _ _root_.le_sup_left (Subobject.factors_comp_arrow w)
    have hsum := Subobject.factors_add _ _ hbW hwW
    simp only [Z, W, Preadditive.sub_comp, Category.assoc, sub_add_cancel] at hsum
    exact (Subobject.factors_comp_epi_iff W (σ ≫ π) (x ≫ Z.arrow)).mp
      (by simpa only [Category.assoc] using hsum)
  · intro hx
    let w := W.factorThru (x ≫ Z.arrow) hx
    have hw : w ≫ Subobject.ofLE W Z hW = x := by
      apply (cancel_mono Z.arrow).1
      simp [w, Category.assoc]
    rw [← hw]
    simp only [Z, W, Category.assoc, Page.Representative.successor_cycle_comp_differential,
      comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The image condition on an incoming page differential is exactly the next boundary
condition on ambient representatives. -/
theorem Page.Representative.image_differential_factors_iff_boundary
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) {T : C}
    (x : T ⟶ (Page.Representative.cycle K r (n + 1) (p + r) : C)) :
    (imageSubobject (Page.Representative.differential K r n p)).Factors
        (x ≫ Page.Representative.toQuotient K r (n + 1) (p + r)) ↔
      (Page.Representative.boundary K (r + 1) (n + 1) (p + r)).Factors
        (x ≫ (Page.Representative.cycle K r (n + 1) (p + r)).arrow) := by
  let Z := Page.Representative.cycle K r (n + 1) (p + r)
  let B := Page.Representative.boundary K (r + 1) (n + 1) (p + r)
  let δ := Page.Representative.differential K r n p
  let πZ := Page.Representative.toQuotient K r (n + 1) (p + r)
  constructor
  · intro hx
    let f := (imageSubobject δ).factorThru (x ≫ πZ) hx
    obtain ⟨A, π, hπ, a, ha⟩ := surjective_up_to_refinements_of_epi
      (factorThruImageSubobject δ) f
    letI := hπ
    letI := Page.Representative.strictToQuotient_epi K r n p
    obtain ⟨A', σ, hσ, b, hb⟩ := surjective_up_to_refinements_of_epi
      (Page.Representative.strictToQuotient K r n p) a
    letI := hσ
    let v := (Page.Representative.strictCycle K r (n + 1) (p + r)).factorThru
      ((Page.Representative.strictCycle K r n p).arrow ≫ (K.d n (n + 1)).hom)
      (Page.Representative.d_factors K r n p)
    let c := b ≫ v ≫ Subobject.ofLE _ Z _root_.le_sup_left
    have hc : c ≫ πZ = σ ≫ π ≫ x ≫ πZ := by
      have ha' := congrArg (fun t ↦ σ ≫ t ≫ (imageSubobject δ).arrow) ha
      simp only [Category.assoc, imageSubobject_arrow_comp,
        f, Subobject.factorThru_arrow, Subobject.factorThru_arrow_assoc] at ha'
      calc
        c ≫ πZ = b ≫ Page.Representative.strictD K r n p := by
          simp only [c, πZ, Page.Representative.strictD,
            Page.Representative.strictToQuotient,
            DecreasingFilteredObject.Hom.Page.strictCycleToQuotient, v, Z, Category.assoc]
        _ = (b ≫ Page.Representative.strictToQuotient K r n p) ≫ δ := by
          rw [Category.assoc, Page.Representative.strictToQuotient_differential]
        _ = (σ ≫ a) ≫ δ := by rw [← hb]
        _ = σ ≫ π ≫ x ≫ πZ := by simpa only [Category.assoc] using ha'.symm
    have hz : (σ ≫ π ≫ x - c) ≫ πZ = 0 := by
      rw [Preadditive.sub_comp, hc]
      simp only [Category.assoc, sub_self]
    have hcurrent := Page.Representative.comp_toQuotient_factors_boundary K r (n + 1)
      (p + r) _ hz
    have hB := Subobject.factors_of_le _
      (Page.Representative.boundary_le_successor K r (n + 1) (p + r)) hcurrent
    have hcB : B.Factors (c ≫ Z.arrow) := by
      simpa only [c, v, Category.assoc, Subobject.ofLE_arrow,
        Subobject.factorThru_arrow, Subobject.factorThru_arrow_assoc] using
        Subobject.factors_of_factors_right b
          (Page.Representative.strict_d_factors_successor_boundary K r n p)
    have hsum := Subobject.factors_add _ _ hB hcB
    simp only [Z, B, Preadditive.sub_comp, Category.assoc, sub_add_cancel] at hsum
    exact (Subobject.factors_comp_epi_iff B (σ ≫ π) (x ≫ Z.arrow)).mp
      (by simpa only [Category.assoc] using hsum)
  · intro hx
    obtain ⟨A, π, hπ, a, ha⟩ :=
      Page.Representative.successor_boundary_refinement K r n p x hx
    letI := hπ
    apply (Subobject.factors_comp_epi_iff (imageSubobject δ) π (x ≫ πZ)).mp
    change (imageSubobject δ).Factors (π ≫ x ≫ πZ)
    rw [ha]
    rw [← Page.Representative.strictToQuotient_differential, ← Category.assoc]
    exact imageSubobject_factors_comp_self _ _

/-- The induced quotient differential commutes with reindexing both source degrees. -/
@[reassoc]
theorem Page.Representative.differential_reindex
    (K : FilteredComplex C) (r : ℕ) (n p n' p' : ℤ) (hn : n = n') (hp : p = p') :
    eqToHom (by subst n'; subst p'; rfl :
        Page.Representative.quotient K r n p = Page.Representative.quotient K r n' p') ≫
        Page.Representative.differential K r n' p' =
      Page.Representative.differential K r n p ≫
        eqToHom (by subst n'; subst p'; rfl :
          Page.Representative.quotient K r (n + 1) (p + r) =
            Page.Representative.quotient K r (n' + 1) (p' + r)) := by
  subst n'
  subst p'
  simp

/-- The incoming differential with its target transported to the indicated entry. -/
def Page.Representative.incomingDifferential (K : FilteredComplex C)
    (r : ℕ) (n p : ℤ) :
    Page.Representative.quotient K r (n - 1) (p - r) ⟶
      Page.Representative.quotient K r n p :=
  Page.Representative.differential K r (n - 1) (p - r) ≫
    eqToHom (by congr 1 <;> omega)

/-- A class is an incoming differential precisely when its representative is a successor
boundary. This is the same fixed differential for every representative. -/
theorem Page.Representative.incoming_class_factors_iff_boundary
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) {T : C}
    (x : T ⟶ (Page.Representative.cycle K r n p : C)) :
    (imageSubobject (Page.Representative.incomingDifferential K r n p)).Factors
        (x ≫ Page.Representative.toQuotient K r n p) ↔
      (Page.Representative.boundary K (r + 1) n p).Factors
        (x ≫ (Page.Representative.cycle K r n p).arrow) := by
  obtain ⟨a, rfl⟩ : ∃ a : ℤ, n = a + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℤ, p = b + r := ⟨p - r, by omega⟩
  have ha : a + 1 - 1 = a := by omega
  have hb : b + (r : ℤ) - r = b := by omega
  have hin : Page.Representative.incomingDifferential K r (a + 1) (b + r) =
      eqToHom (by rw [ha, hb]) ≫ Page.Representative.differential K r a b := by
    exact (Page.Representative.differential_reindex K r (a + 1 - 1) (b + r - r) a b ha hb).symm
  rw [hin, imageSubobject_iso_comp]
  exact Page.Representative.image_differential_factors_iff_boundary K r a b x

/-- On the strict-cycle cover, two successive differentials are the restriction of `d ≫ d`.
This argument includes page zero and imposes no bound on the integer total degree. -/
theorem Page.Representative.differential_comp
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Page.Representative.differential K r n p ≫
      Page.Representative.differential K r (n + 1) (p + r) = 0 := by
  letI := Page.Representative.strictToQuotient_epi K r n p
  apply (cancel_epi (Page.Representative.strictToQuotient K r n p)).1
  rw [← Category.assoc, Page.Representative.strictToQuotient_differential, comp_zero]
  let f := (Page.Representative.strictCycle K r (n + 1) (p + r)).factorThru
    ((Page.Representative.strictCycle K r n p).arrow ≫ (K.d n (n + 1)).hom)
    (Page.Representative.d_factors K r n p)
  let g := (Page.Representative.strictCycle K r (n + 1 + 1) (p + r + r)).factorThru
    ((Page.Representative.strictCycle K r (n + 1) (p + r)).arrow ≫
      (K.d (n + 1) (n + 1 + 1)).hom)
    (Page.Representative.d_factors K r (n + 1) (p + r))
  change (f ≫ Page.Representative.strictToQuotient K r (n + 1) (p + r)) ≫ _ = 0
  rw [Category.assoc, Page.Representative.strictToQuotient_differential]
  change f ≫ (g ≫ Page.Representative.strictToQuotient K r (n + 1 + 1) (p + r + r)) = 0
  have hfg : f ≫ g = 0 := by
    have hdd : (K.d n (n + 1)).hom ≫ (K.d (n + 1) (n + 1 + 1)).hom = 0 :=
      K.underlying.d_comp_d n (n + 1) (n + 1 + 1)
    apply (cancel_mono (Page.Representative.strictCycle K r (n + 1 + 1)
      (p + r + r)).arrow).1
    dsimp [f, g]
    rw [Category.assoc, Subobject.factorThru_arrow, ← Category.assoc,
      Subobject.factorThru_arrow, Category.assoc,
      hdd, comp_zero, zero_comp]
  rw [← Category.assoc, hfg, zero_comp]

/-- The constructed differential has the required strict-cycle representation. -/
theorem Page.Representative.differential_isRepresented
    (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Page.Differential.IsRepresented K r n p
      (Page.Representative.differential K r n p) := by
  have h : (DecreasingFilteredObject.Hom.Page.strictCycle (K.d (n + 1) (n + 2)) r (p + r)).Factors
      ((Page.Representative.strictCycle K r n p).arrow ≫ (K.d n (n + 1)).hom) := by
    rw [← Page.Representative.strictCycle_reindex K r (n + 1) (p + r)
      (n + 1 + 1) (n + 2) (by omega)]
    exact Page.Representative.d_factors K r n p
  refine ⟨h, ?_⟩
  rw [← Category.assoc, Page.Representative.strictToQuotient_differential,
    Page.Representative.strictD_quotient_succ]

namespace Page.Differential.IsRepresented

/-- A strict-cycle represented page differential of a filtered complex is unique. -/
@[stacks 012M "uniqueness of a strict-cycle represented finite-page differential"]
theorem unique
    {K : FilteredComplex C} {r : ℕ} {n p : ℤ}
    {δ ε : Page.Representative.quotient K r n p ⟶
      Page.Representative.quotient K r (n + 1) (p + r)}
    (hδ : Page.Differential.IsRepresented K r n p δ)
    (hε : Page.Differential.IsRepresented K r n p ε) :
    δ = ε := sorry

/-- The two adjacent square-zero equations of a filtered complex supply a finite-page
differential in the strict-cycle representation. This proposition does not choose the map as
non-Prop data. -/
@[stacks 012M "existence of a strict-cycle represented finite-page differential"]
theorem existsMap (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    ∃ δ : Page.Representative.quotient K r n p ⟶
      Page.Representative.quotient K r (n + 1) (p + r),
      Page.Differential.IsRepresented K r n p δ := sorry

/-- The strict-cycle represented finite-page differential of a filtered complex is unique. -/
@[stacks 012M "unique existence of a strict-cycle represented finite-page differential"]
theorem existsUniqueMap (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    ∃! δ : Page.Representative.quotient K r n p ⟶
      Page.Representative.quotient K r (n + 1) (p + r),
      Page.Differential.IsRepresented K r n p δ := sorry

end Page.Differential.IsRepresented

/-- A map between explicit page representatives is induced by a filtered-complex morphism when
its degree-`n` component induces the corresponding generic map of a composable filtered pair. -/
@[stacks 012M "finite-page morphism inducedness"]
def Page.Map.IsInduced {K L : FilteredComplex C} (α : K ⟶ L) (r : ℕ) (n p : ℤ)
    (γ : Page.Representative.quotient K r n p ⟶ Page.Representative.quotient L r n p) : Prop :=
  DecreasingFilteredObject.Hom.Page.Map.IsInduced
    (f0 := K.d (n - 1) n) (f1 := K.d n (n + 1))
    (g0 := L.d (n - 1) n) (g1 := L.d n (n + 1))
    (α.f n) r p γ

namespace Page.Map

/-- A morphism of filtered complexes maps source page-cycle representatives into target
page-cycle representatives. This is the filtered-complex bridge to
`DecreasingFilteredObject.Hom.Page.Map.cycle_factors`. -/
@[stacks 012M "filtered-complex morphism cycle factorization"]
theorem cycle_factors
    {K L : FilteredComplex C} (α : K ⟶ L) (r : ℕ) (n p : ℤ) :
    (Page.Representative.cycle L r n p).Factors
      ((Page.Representative.cycle K r n p).arrow ≫ (α.f n).hom) := sorry

/-- A morphism of filtered complexes maps source boundary-cycle intersections into target
boundary-cycle intersections. This is the filtered-complex bridge to the two-square generic
factorization theorem. -/
@[stacks 012M "filtered-complex morphism intersection factorization"]
theorem intersection_factors
    {K L : FilteredComplex C} (α : K ⟶ L) (r : ℕ) (n p : ℤ) :
    (Page.Representative.boundary L r n p ⊓ Page.Representative.cycle L r n p).Factors
      ((Page.Representative.boundary K r n p ⊓
        Page.Representative.cycle K r n p).arrow ≫ (α.f n).hom) := sorry

end Page.Map

namespace Page.Map.IsInduced

/-- The identity of an explicit page representative is induced by the identity map of the
filtered complex. -/
@[stacks 012M "identity map of explicit page representatives"]
theorem id (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Page.Map.IsInduced (𝟙 K) r n p
      (𝟙 (Page.Representative.quotient K r n p)) := sorry

/-- Maps of explicit page representatives induced by filtered-complex maps are closed under
composition. -/
@[stacks 012M "composition of explicit page representative maps"]
theorem comp {K L M : FilteredComplex C} {α : K ⟶ L} {β : L ⟶ M}
    {r : ℕ} {n p : ℤ}
    {γ : Page.Representative.quotient K r n p ⟶ Page.Representative.quotient L r n p}
    {δ : Page.Representative.quotient L r n p ⟶ Page.Representative.quotient M r n p}
    (hγ : Page.Map.IsInduced α r n p γ) (hδ : Page.Map.IsInduced β r n p δ) :
    Page.Map.IsInduced (α ≫ β) r n p (γ ≫ δ) := sorry

/-- Two explicit page-quotient maps induced by the same filtered-complex morphism are equal. -/
@[stacks 012M "uniqueness of finite-page quotient maps of filtered-complex morphisms"]
theorem unique {K L : FilteredComplex C} {α : K ⟶ L} {r : ℕ} {n p : ℤ}
    {γ δ : Page.Representative.quotient K r n p ⟶ Page.Representative.quotient L r n p}
    (hγ : Page.Map.IsInduced α r n p γ) (hδ : Page.Map.IsInduced α r n p δ) :
    γ = δ := sorry

/-- Every morphism of filtered complexes induces a map between the corresponding explicit
finite-page representatives. This statement avoids selecting morphism data from deferred
factorization proofs. -/
@[stacks 012M "existence of finite-page quotient maps of filtered-complex morphisms"]
theorem existsMap {K L : FilteredComplex C} (α : K ⟶ L) (r : ℕ) (n p : ℤ) :
    ∃ γ : Page.Representative.quotient K r n p ⟶ Page.Representative.quotient L r n p,
      Page.Map.IsInduced α r n p γ := sorry

/-- The explicit finite-page map induced by a morphism of filtered complexes is unique. -/
@[stacks 012M "unique existence of finite-page quotient maps of filtered-complex morphisms"]
theorem existsUniqueMap {K L : FilteredComplex C} (α : K ⟶ L) (r : ℕ) (n p : ℤ) :
    ∃! γ : Page.Representative.quotient K r n p ⟶ Page.Representative.quotient L r n p,
      Page.Map.IsInduced α r n p γ := sorry

end Page.Map.IsInduced

end FilteredComplex

end CategoryTheory
