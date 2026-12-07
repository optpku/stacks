module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Comparison
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Filtration.GradedPieces
public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalHomotopy
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-!
# The filtered Čech–injective total complex

The outer degree is the injective-resolution degree `q`, and the inner degree is the Čech
degree `p`. Extend both nonnegative degrees by zero before totalizing. The second filtration
retains Čech degrees at least `p`, so its associated spectral sequence has the convention of
Tag 01ES. No spectral sequence or resolution map is selected from an existence theorem here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech

variable {X : RingedSpace.{u}} (U : Opens X.carrier)
variable {ι : Type u} (cover : ι → Over U)

/-- Apply Čech cochains and extend both degrees by zero. The input is an actual complex of
coefficient sheaves; in particular, this functor accepts maps of injective resolutions. -/
abbrev integerCechBicomplexFunctor :
    CochainComplex X.Modules ℕ ⥤
      HomologicalComplex₂ (ModuleCat (sectionsRingOnOpen X U)) (up ℤ) (up ℤ) :=
  ((complex U cover ⋙ embeddingUpNat.extendFunctor
      (ModuleCat (sectionsRingOnOpen X U))).mapHomologicalComplex (up ℕ)) ⋙
    embeddingUpNat.extendFunctor (CochainComplex (ModuleCat (sectionsRingOnOpen X U)) ℤ)

/-- The integer-indexed extension of the actual nonnegative Čech–injective bicomplex in
`Comparison`. The resolution is the same proved large-site choice used by that owner. -/
abbrev cechBicomplexInt (F : X.Modules) :
    HomologicalComplex₂ (ModuleCat (sectionsRingOnOpen X U)) (up ℤ) (up ℤ) :=
  (integerCechBicomplexFunctor U cover).obj
    (@injectiveResolution X.Modules _ _ F ((Modules.hasInjectiveResolutions X).out F)).cocomplex

/-- On nonnegative indices the integer bicomplex is exactly `Čᵖ(U,Iᑫ)`, up to the canonical
extension-by-zero identifications. -/
def cechBicomplexIntXIso (F : X.Modules) (q p : ℕ) :
    ((cechBicomplexInt U cover F).X (q : ℤ)).X (p : ℤ) ≅
      ((cechBicomplex U cover F).X q).X p :=
  (HomologicalComplex.eval _ (up ℤ) (p : ℤ)).mapIso
    ((((complex U cover ⋙ embeddingUpNat.extendFunctor
      (ModuleCat (sectionsRingOnOpen X U))).mapHomologicalComplex (up ℕ)).obj
        (@injectiveResolution X.Modules _ _ F
          ((Modules.hasInjectiveResolutions X).out F)).cocomplex).extendXIso
            embeddingUpNat (i := q) rfl) ≪≫
    ((cechBicomplex U cover F).X q).extendXIso embeddingUpNat (i := p) rfl

/-- Negative resolution or Čech degree vanishes by extension by zero, with no covering or
coefficient-acyclicity assumptions. -/
theorem cechBicomplexInt_isZero (F : X.Modules) (q p : ℤ)
    (h : q < 0 ∨ p < 0) : IsZero (((cechBicomplexInt U cover F).X q).X p) := by
  let K := (((complex U cover ⋙ embeddingUpNat.extendFunctor
    (ModuleCat (sectionsRingOnOpen X U))).mapHomologicalComplex (up ℕ)).obj
      (@injectiveResolution X.Modules _ _ F
        ((Modules.hasInjectiveResolutions X).out F)).cocomplex)
  change IsZero (((K.extend embeddingUpNat).X q).X p)
  rcases h with hq | hp
  · exact (HomologicalComplex.eval _ (up ℤ) p).map_isZero
      (K.isZero_extend_X embeddingUpNat q (by intro n hn; change (n : ℤ) = q at hn; omega))
  · by_cases hq : q < 0
    · exact (HomologicalComplex.eval _ (up ℤ) p).map_isZero
        (K.isZero_extend_X embeddingUpNat q (by intro n hn; change (n : ℤ) = q at hn; omega))
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q)
      exact (((complex U cover).obj
          ((@injectiveResolution X.Modules _ _ F
            ((Modules.hasInjectiveResolutions X).out F)).cocomplex.X n)).isZero_extend_X
              embeddingUpNat p (by intro m hm; change (m : ℤ) = p at hm; omega)).of_iso
                ((HomologicalComplex.eval _ (up ℤ) p).mapIso
                  (K.extendXIso embeddingUpNat (i := n) rfl))

/-- Each total degree has support inside the finite interval `[0,n]`. -/
theorem cechBicomplexInt_finiteSupport (F : X.Modules) :
    HomologicalComplex₂.AntidiagonalSupport.Finite (cechBicomplexInt U cover F) := by
  intro n
  apply (Set.finite_Icc (0 : ℤ) n).subset
  intro q hq
  change ¬ IsZero (((cechBicomplexInt U cover F).X q).X (n - q)) at hq
  by_contra h
  exact hq (cechBicomplexInt_isZero U cover F q (n - q) (by
    simp only [Set.mem_Icc, not_and_or, not_le] at h
    omega))

set_option backward.isDefEq.respectTransparency false in
/-- Čech-degree-filtered totalization is functorial for actual maps of coefficient complexes.
To obtain a functor on coefficient sheaves, this still needs a functorial resolution construction;
independent pointwise choices of injective resolutions do not supply such a functor. -/
def integerCechFilteredFunctor :
    CochainComplex X.Modules ℕ ⥤ FilteredComplex (ModuleCat (sectionsRingOnOpen X U)) where
  obj I := HomologicalComplex₂.Second.Filtration.total
    ((integerCechBicomplexFunctor U cover).obj I)
  map f := HomologicalComplex₂.Second.Filtration.Map.hom
    ((integerCechBicomplexFunctor U cover).map f)
  map_id I := by
    rw [CategoryTheory.Functor.map_id, HomologicalComplex₂.Second.Filtration.Map.id]
  map_comp f g := by
    rw [CategoryTheory.Functor.map_comp, HomologicalComplex₂.Second.Filtration.Map.comp]

/-- The induced filtered map has the actual total-map component after forgetting the filtration.
This computation rule exposes all non-proof data in the map construction. -/
@[simp]
theorem integerCechFilteredFunctor_map_f_hom
    {I J : CochainComplex X.Modules ℕ} (f : I ⟶ J) (n : ℤ) :
    (((integerCechFilteredFunctor U cover).map f).f n).hom =
      (HomologicalComplex₂.total.map ((integerCechBicomplexFunctor U cover).map f) (up ℤ)).f n :=
  rfl

/-! Homotopies in the resolution direction preserve the Čech-degree filtration. -/

namespace IntegerCechHomotopy

variable {K L : HomologicalComplex₂ (ModuleCat.{u} (sectionsRingOnOpen X U)) (up ℤ) (up ℤ)}

set_option backward.isDefEq.respectTransparency false in
/-- A first-direction degree-minus-one family commutes with every Čech cutoff. -/
theorem cutoff_comm (h : ∀ i j, K.X i ⟶ L.X j) (n m p : ℤ) :
    HomologicalComplex₂.Total.Filtration.cutoff K OrderHom.snd n p ≫
        HomologicalComplex₂.Total.Homotopy.First.component h n m =
      HomologicalComplex₂.Total.Homotopy.First.component h n m ≫
        HomologicalComplex₂.Total.Filtration.cutoff L OrderHom.snd m p := by
  apply HomologicalComplex₂.total.hom_ext
  intro i j hij
  rw [HomologicalComplex₂.Total.Filtration.ι_cutoff_assoc]
  change (if p ≤ j then K.ιTotal (up ℤ) i j n hij else 0) ≫ _ = _
  by_cases hp : p ≤ j
  all_goals
    simp only [hp, ↓reduceIte, zero_comp,
      HomologicalComplex₂.Total.Homotopy.First.ι_component,
      HomologicalComplex₂.Total.Homotopy.First.ι_component_assoc,
      CategoryTheory.Linear.units_smul_comp, Category.assoc]
    by_cases hm : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) ((up ℤ).prev i, j) = m
    · rw [HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ hm]
      rw [HomologicalComplex₂.Total.Filtration.ι_cutoff]
      simp only [show OrderHom.snd ((up ℤ).prev i, j) = j from rfl,
        hp, ↓reduceIte, comp_zero, smul_zero]
    · rw [HomologicalComplex₂.ιTotalOrZero_eq_zero _ _ _ _ _ hm]
      simp

set_option backward.isDefEq.respectTransparency false in
/-- The totalized homotopy component preserves every Čech filtration stage. -/
theorem preserves (h : ∀ i j, K.X i ⟶ L.X j) (n m p : ℤ) :
    (((HomologicalComplex₂.Second.Filtration.total L).X m).filtration.stage p).Factors
      ((((HomologicalComplex₂.Second.Filtration.total K).X n).filtration.stage p).arrow ≫
        HomologicalComplex₂.Total.Homotopy.First.component h n m) := by
  let a := HomologicalComplex₂.Total.Filtration.cutoff K OrderHom.snd n p
  let b := HomologicalComplex₂.Total.Filtration.cutoff L OrderHom.snd m p
  let t := HomologicalComplex₂.Total.Homotopy.First.component (c₁₂ := up ℤ) h n m
  let sq : Arrow.mk a ⟶ Arrow.mk b := Arrow.homMk' t t (cutoff_comm U h n m p).symm
  exact (Subobject.factors_iff _ _).mpr
    ⟨imageSubobjectMap sq, imageSubobjectMap_arrow sq⟩

/-- The explicit total homotopy, with each component carrying its filtration certificate. -/
def filtered {f g : K ⟶ L} (h : Homotopy f g) :
    Homotopy (HomologicalComplex₂.Second.Filtration.Map.hom f)
      (HomologicalComplex₂.Second.Filtration.Map.hom g) where
  hom n m :=
    { hom := HomologicalComplex₂.Total.Homotopy.First.component h.hom n m
      preserves := preserves U h.hom n m }
  zero n m hnm := by
    apply DecreasingFilteredObject.Hom.ext
    exact HomologicalComplex₂.Total.Homotopy.First.component_zero h n m hnm
  comm n := by
    apply DecreasingFilteredObject.Hom.ext
    exact HomologicalComplex₂.Total.Homotopy.First.component_comm h n

end IntegerCechHomotopy

set_option backward.isDefEq.respectTransparency false in
/-- Applying Čech and both extensions by zero to an actual resolution homotopy. -/
def integerCechBicomplexHomotopy {I J : CochainComplex X.Modules ℕ}
    {f g : I ⟶ J} (h : Homotopy f g) :
    Homotopy ((integerCechBicomplexFunctor U cover).map f)
      ((integerCechBicomplexFunctor U cover).map g) := by
  letI : (Presheaf.complex U cover).Additive :=
    SheafOfModules.RingedSite.cechComplex_additive X.ringCatSheaf U cover
  letI : (complex U cover).Additive := ⟨by
    intro F G f g
    change (Presheaf.complex U cover).map
      ((SheafOfModules.forget X.ringCatSheaf).map f +
        (SheafOfModules.forget X.ringCatSheaf).map g) = _
    exact Functor.map_add _⟩
  exact ((complex U cover ⋙ embeddingUpNat.extendFunctor
    (ModuleCat (sectionsRingOnOpen X U))).mapHomotopy h).extend embeddingUpNat

/-- Čech filtered totalization carries the specified cochain homotopy to a filtered homotopy.
Its components are the signed first-direction total components, so no homotopy is selected. -/
def integerCechFilteredHomotopy {I J : CochainComplex X.Modules ℕ}
    {f g : I ⟶ J} (h : Homotopy f g) :
    Homotopy ((integerCechFilteredFunctor U cover).map f)
      ((integerCechFilteredFunctor U cover).map g) :=
  IntegerCechHomotopy.filtered U (integerCechBicomplexHomotopy U cover h)

/-- Actual cochain homotopy equivalences induce Čech filtration-preserving homotopy equivalences.
The forward and reverse maps are the images of the supplied cochain maps. -/
def integerCechFilteredHomotopyEquiv {I J : CochainComplex X.Modules ℕ}
    (e : HomotopyEquiv I J) :
    HomotopyEquiv ((integerCechFilteredFunctor U cover).obj I)
      ((integerCechFilteredFunctor U cover).obj J) where
  hom := (integerCechFilteredFunctor U cover).map e.hom
  inv := (integerCechFilteredFunctor U cover).map e.inv
  homotopyHomInvId :=
    (Homotopy.ofEq ((integerCechFilteredFunctor U cover).map_comp e.hom e.inv).symm).trans
      ((integerCechFilteredHomotopy U cover e.homotopyHomInvId).trans
        (Homotopy.ofEq ((integerCechFilteredFunctor U cover).map_id I)))
  homotopyInvHomId :=
    (Homotopy.ofEq ((integerCechFilteredFunctor U cover).map_comp e.inv e.hom).symm).trans
      ((integerCechFilteredHomotopy U cover e.homotopyInvHomId).trans
        (Homotopy.ofEq ((integerCechFilteredFunctor U cover).map_id J)))

/-- The actual Čech-degree filtration on the integer total of `Čᵖ(U,Iᑫ)`. -/
abbrev cechFilteredComplex (F : X.Modules) :
    FilteredComplex (ModuleCat (sectionsRingOnOpen X U)) :=
  HomologicalComplex₂.Second.Filtration.total (cechBicomplexInt U cover F)

/-- Forgetting the filtration recovers the actual total differential. -/
@[simp]
theorem cechFilteredComplex_underlying (F : X.Modules) :
    (cechFilteredComplex U cover F).underlying = (cechBicomplexInt U cover F).total (up ℤ) := rfl

/-- The Čech total has finite term filtrations even for an infinite or empty indexed family. -/
theorem cechFilteredComplex_hasFiniteFiltrations (F : X.Modules) :
    (cechFilteredComplex U cover F).HasFiniteFiltrations :=
  HomologicalComplex₂.AntidiagonalSupport.Finite.Second.hasFiniteFiltrations
    (cechBicomplexInt_finiteSupport U cover F)

/-- Any spectral sequence associated to the actual Čech total is supported in the first
quadrant on every page, including page zero. This follows from the zero-extended bicomplex,
rather than from comparisons stated only at natural bidegrees. -/
theorem cechFilteredComplex_firstQuadrant (F : X.Modules)
    (E : CohomologicalSpectralSequence (ModuleCat (sectionsRingOnOpen X U)) 0)
    (hE : FilteredComplex.IsAssociated (cechFilteredComplex U cover F) E)
    (r : ℕ) (p q : ℤ) (h : p < 0 ∨ q < 0) :
    IsZero ((E.page r).X (p, q)) := by
  obtain ⟨A⟩ := hE
  apply CohomologicalSpectralSequence.Page.isZero_of_initial E (r := (r : ℤ)) _ (by omega)
  let K := cechBicomplexInt U cover F
  let B := HomologicalComplex₂.Second.GradedPiece.comparisons K p
  exact (cechBicomplexInt_isZero U cover F q p (h.elim Or.inr Or.inl)).of_iso
    ((HomologicalComplex.eval _ (up ℤ) q).mapIso (A.toComparison.columnIso p) ≪≫
      HomologicalComplex₂.Second.GradedPiece.componentIsoOf K p q (B.h_zero q) (B.component q))

end AlgebraicGeometry.RingedSpace.ModuleCech
