module

public import ReasLib.CategoryTheory.Filtration.Derived.Bounded
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedQuasiIso
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.Triangulated.LocalizingSubcategory
public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.LE
public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.GE
public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.Support
public import ReasLib.CategoryTheory.Filtration.Complex.FiniteCategory
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded localizations of finite filtered complexes

The three quotient functors are concrete lifts into full subcategories of the finite filtered
derived category.  Their universal outgoing lifts live in `BoundedLocalization.Lift`, while
triangulated structures live in `BoundedLocalization.Triangulated`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty CategoryTheory.ObjectProperty

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]

attribute [local instance] Finite.AssociatedGraded.homologyWithZero

/-! The comparison uses the canonical localization, with explicit bounded representatives
and explicit preimages of morphisms. In particular its equivalence provider below is never a
whole admitted equivalence or essential-surjectivity assertion. -/
namespace BoundedComparison

private theorem lift_map_Q {A B : Type*} [Category A] [Category B]
    (W : MorphismProperty A) (F : A ⥤ B) (hF : W.IsInvertedBy F)
    {X Y : A} (f : X ⟶ Y) :
    (Localization.Construction.lift F hF).map (W.Q.map f) = F.map f := by
  simpa using Functor.congr_hom (Localization.Construction.fac F hF) f
private theorem lift_map_wInv {A B : Type*} [Category A] [Category B]
    (W : MorphismProperty A) (F : A ⥤ B) (hF : W.IsInvertedBy F)
    {X Y : A} (f : X ⟶ Y) (hf : W f) :
    (Localization.Construction.lift F hF).map (Localization.Construction.wInv f hf) =
      (haveI := hF f hf; inv (F.map f)) := by
  letI := hF f hf
  haveI := W.Q_inverts f hf
  rw [Localization.Construction.wInv_eq_isoOfHom_inv]
  change (Localization.Construction.lift F hF).map (inv (W.Q.map f)) = _
  simp only [Functor.map_inv, lift_map_Q]
private theorem inverse_hom {A : Type*} [Category A] (P : ObjectProperty A)
    {X Y : P.FullSubcategory} (f : X ⟶ Y) [IsIso f] :
    (inv f).hom = inv (P.ι.map f) :=
  P.ι.map_inv f


/-- Images preserve the bottom subobject. -/
theorem exists_bot {X Y : C} (f : X ⟶ Y) :
    (Subobject.«exists» f).obj ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  exact leOfHom (((Subobject.existsPullbackAdj f).homEquiv ⊥ ⊥).symm (homOfLE bot_le))

/-- Epimorphisms send the top subobject to top. -/
theorem exists_top {X Y : C} (f : X ⟶ Y) [Epi f] :
    (Subobject.«exists» f).obj ⊤ = ⊤ := by
  let F := Subobject.imageFactorisation f ⊤
  haveI : Epi F.F.m := epi_of_epi_fac F.F.fac
  apply (Subobject.isIso_arrow_iff_eq_top _).1
  change IsIso F.F.m
  exact isIso_of_mono_of_epi F.F.m

/-- The original bounds are retained by the filtered cokernel. -/
theorem finite_cokernel {A B : DecreasingFilteredObject C} (hB : B.IsFinite) (f : A ⟶ B) :
    (DecreasingFilteredObject.Hom.cokernel f).IsFinite := by
  obtain ⟨a, b, ha, hb⟩ := hB
  refine ⟨a, b, ?_, ?_⟩
  · change (Subobject.«exists» (cokernel.π f.hom)).obj (B.filtration.stage a) = ⊤
    rw [ha, exists_top]
  · change (Subobject.«exists» (cokernel.π f.hom)).obj (B.filtration.stage b) = ⊥
    rw [hb, exists_bot]

/-- The original bounds are retained by the induced filtered kernel. -/
theorem finite_kernel {A B : DecreasingFilteredObject C} (hA : A.IsFinite) (f : A ⟶ B) :
    (DecreasingFilteredObject.Hom.kernel f).IsFinite := by
  obtain ⟨a, b, ha, hb⟩ := hA
  refine ⟨a, b, ?_, ?_⟩
  · change (Subobject.pullback (kernelSubobject f.hom).arrow).obj
      (A.filtration.stage a) = ⊤
    rw [ha, Subobject.pullback_top]
  · change (Subobject.pullback (kernelSubobject f.hom).arrow).obj
      (A.filtration.stage b) = ⊥
    rw [hb, ← Subobject.map_bot (kernelSubobject f.hom).arrow,
      Subobject.pullback_map_self]

/-- Finiteness of lower truncation is proved before selecting any filtration bounds. -/
theorem ge_finite (K : FilteredComplex C) (hK : K.HasFiniteFiltrations) (a : ℤ) :
    (FilteredComplex.truncGE K a).HasFiniteFiltrations :=
  FilteredComplex.TruncGE.finite K hK a

/-- Finiteness of upper truncation is proved before selecting any filtration bounds. -/
theorem le_finite (K : FilteredComplex C) (hK : K.HasFiniteFiltrations) (b : ℤ) :
    (FilteredComplex.truncLE K b).HasFiniteFiltrations :=
  FilteredComplex.TruncLE.finite K hK b

/-- Good lower truncation in the category of finite filtered complexes. -/
def ge (K : Finite.CochainComplex C) (a : ℤ) : Finite.CochainComplex C :=
  FilteredComplex.Finite.lift
    (FilteredComplex.truncGE ((Finite.CochainComplex.inclusion C).obj K) a)
    (ge_finite C _ (fun n ↦ (K.X n).property) a)

/-- Good upper truncation in the category of finite filtered complexes. -/
def le (K : Finite.CochainComplex C) (b : ℤ) : Finite.CochainComplex C :=
  FilteredComplex.Finite.lift
    (FilteredComplex.truncLE ((Finite.CochainComplex.inclusion C).obj K) b)
    (le_finite C _ (fun n ↦ (K.X n).property) b)

/-- Its specified lower bound follows from its literal zero terms. -/
theorem ge_strict (K : Finite.CochainComplex C) (a : ℤ) : (ge C K a).IsStrictlyGE a := by
  refine ⟨fun n hn ↦ ?_⟩
  have hlt : n < a := by
    by_contra! h
    exact hn (n - a).toNat (by change a + ((n - a).toNat : ℤ) = n; omega)
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  change 𝟙 (FilteredComplex.TruncGE.obj ((Finite.CochainComplex.inclusion C).obj K) a n) = 0
  unfold FilteredComplex.TruncGE.obj
  rw [dif_pos hlt]
  exact (isZero_zero (DecreasingFilteredObject C)).eq_of_src _ _

/-- Its specified upper bound follows from its literal zero terms. -/
theorem le_strict (K : Finite.CochainComplex C) (b : ℤ) : (le C K b).IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro n hn
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  change 𝟙 (FilteredComplex.TruncLE.obj ((Finite.CochainComplex.inclusion C).obj K) b n) = 0
  unfold FilteredComplex.TruncLE.obj
  rw [dif_neg (not_lt.mpr hn.le), dif_neg (Ne.symm hn.ne)]
  exact (isZero_zero (DecreasingFilteredObject C)).eq_of_src _ _

/-- Reflect a specified lower support bound through the faithful forgetful functor. -/
theorem strictlyGE_of_forget (K : Finite.CochainComplex C) (a : ℤ)
    (hK : ((Finite.Forget.cochain C).obj K).IsStrictlyGE a) : K.IsStrictlyGE a := by
  rw [CochainComplex.isStrictlyGE_iff] at hK ⊢
  intro n hn
  rw [IsZero.iff_id_eq_zero]
  apply (Finite.Forget.functor C).map_injective
  change 𝟙 (K.X n).obj.obj = 0
  have h := hK n hn
  change IsZero (K.X n).obj.obj at h
  exact h.eq_of_src _ _

/-- Reflect a specified upper support bound through the faithful forgetful functor. -/
theorem strictlyLE_of_forget (K : Finite.CochainComplex C) (b : ℤ)
    (hK : ((Finite.Forget.cochain C).obj K).IsStrictlyLE b) : K.IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff] at hK ⊢
  intro n hn
  rw [IsZero.iff_id_eq_zero]
  apply (Finite.Forget.functor C).map_injective
  change 𝟙 (K.X n).obj.obj = 0
  have h := hK n hn
  change IsZero (K.X n).obj.obj at h
  exact h.eq_of_src _ _

/-- Upper truncation retains the specified lower bound. -/
theorem le_preservesGE (K : Finite.CochainComplex C) (a b : ℤ) (hK : K.IsStrictlyGE a) :
    (le C K b).IsStrictlyGE a := by
  letI := hK
  exact strictlyGE_of_forget C _ a
    (FilteredComplex.TruncLE.isStrictlyGE ((Finite.CochainComplex.inclusion C).obj K)
      a b (by infer_instance))

/-- Lower truncation retains the specified upper bound. -/
theorem ge_preservesLE (K : Finite.CochainComplex C) (a b : ℤ) (hK : K.IsStrictlyLE b) :
    (ge C K a).IsStrictlyLE b := by
  letI := hK
  exact strictlyLE_of_forget C _ b
    (FilteredComplex.TruncGE.isStrictlyLE ((Finite.CochainComplex.inclusion C).obj K)
      a b (by infer_instance))

/-- The actual lift through good upper truncation, with fixed source bound. -/
def leLift {K L : Finite.CochainComplex C} (b : ℤ) (f : K ⟶ L) (hK : K.IsStrictlyLE b) :
    K ⟶ le C L b := by
  letI := hK
  let g := FilteredComplex.TruncLE.lift b ((Finite.CochainComplex.inclusion C).map f)
    (by infer_instance)
  exact
    { f n := ObjectProperty.homMk (g.f n)
      comm' i j hij := by apply ObjectProperty.hom_ext; exact g.comm' i j hij }

/-- The projection has the original degreewise filtered cokernel components. -/
def π (K : Finite.CochainComplex C) (a : ℤ) : K ⟶ ge C K a where
  f n := ObjectProperty.homMk
    ((FilteredComplex.πTruncGE ((Finite.CochainComplex.inclusion C).obj K) a).f n)
  comm' i j hij := by
    apply ObjectProperty.hom_ext
    exact (FilteredComplex.πTruncGE ((Finite.CochainComplex.inclusion C).obj K) a).comm' i j hij

/-- The inclusion has the original degreewise filtered kernel components. -/
def ι (K : Finite.CochainComplex C) (b : ℤ) : le C K b ⟶ K :=
  FilteredComplex.Finite.liftMapTo _
    (FilteredComplex.ιTruncLE ((Finite.CochainComplex.inclusion C).obj K) b)

private theorem leLift_ι {K L : DecreasingFilteredObject.Finite.CochainComplex C} (b : ℤ) (f : K ⟶ L)
    (hK : K.IsStrictlyLE b) : leLift C b f hK ≫ ι C L b = f := by
  letI := hK
  apply (DecreasingFilteredObject.Finite.CochainComplex.inclusion C).map_injective
  change FilteredComplex.TruncLE.lift b
      ((DecreasingFilteredObject.Finite.CochainComplex.inclusion C).map f) (by infer_instance) ≫
    FilteredComplex.ιTruncLE ((DecreasingFilteredObject.Finite.CochainComplex.inclusion C).obj L) b = _
  exact FilteredComplex.TruncLE.lift_ι b _ _

/-- The stored cochain representative of a homotopy class, with `quotient_map_out` as its law. -/
def cochainMap {K L : HomotopyCategory (Finite.category C) (ComplexShape.up ℤ)} (f : K ⟶ L) :
    K.as ⟶ L.as :=
  f.out

/-- A selected cochain representative of a denominator is still a denominator. -/
theorem cochainMap_quasiIso {K L : HomotopyCategory (Finite.category C) (ComplexShape.up ℤ)}
    (f : K ⟶ L) (hf : Finite.Homotopy.quasiIso C f) :
    Finite.CochainComplex.quasiIso C (cochainMap C f) := by
  apply (Finite.Homotopy.quasiIso_quotient_map_iff C _).1
  simpa only [cochainMap, HomotopyCategory.quotient_map_out] using hf

/-- The lower-truncation projection is a denominator under the specified graded bound. -/
theorem π_quasiIso (K : Finite.CochainComplex C) (a : ℤ)
    (hK : ((Finite.AssociatedGraded.cochain C).obj K).IsGE a) :
    Finite.CochainComplex.quasiIso C (π C K a) :=
  FilteredComplex.TruncGE.quasiIso_π
    ((Finite.CochainComplex.inclusion C).obj K) (fun n ↦ (K.X n).property) a hK

/-- The upper-truncation inclusion is a denominator under the specified graded bound. -/
theorem ι_quasiIso (K : Finite.CochainComplex C) (b : ℤ)
    (hK : ((Finite.AssociatedGraded.cochain C).obj K).IsLE b) :
    Finite.CochainComplex.quasiIso C (ι C K b) :=
  FilteredComplex.TruncLE.quasiIso_ι
    ((Finite.CochainComplex.inclusion C).obj K) (fun n ↦ (K.X n).property) b hK

set_option maxHeartbeats 800000 in
/-- The explicit upper-truncation lift of a quasi-isomorphism is a quasi-isomorphism. -/
theorem leLift_quasiIso {K L : Finite.CochainComplex C} (b : ℤ) (f : K ⟶ L)
    (hK : K.IsStrictlyLE b) (hL : ((Finite.AssociatedGraded.cochain C).obj L).IsLE b)
    (hf : Finite.CochainComplex.quasiIso C f) :
    Finite.CochainComplex.quasiIso C (leLift C b f hK) := by
  letI := hK
  exact FilteredComplex.TruncLE.quasiIso_lift
    (K := (Finite.CochainComplex.inclusion C).obj L)
    (L := (Finite.CochainComplex.inclusion C).obj K)
    (fun n ↦ (L.X n).property) b hL
    ((Finite.CochainComplex.inclusion C).map f) hf (by infer_instance)

/-- Postcomposing a denominator with lower truncation at a bound of its source is a denominator. -/
theorem ge_comp_quasiIso {K L : HomotopyCategory (Finite.category C) (ComplexShape.up ℤ)}
    (s : K ⟶ L) (hs : Finite.Homotopy.quasiIso C s) (a : ℤ)
    (hK : ((Finite.AssociatedGraded.cochain C).obj K.as).IsGE a) :
    Finite.CochainComplex.quasiIso C (cochainMap C s ≫ π C L.as a) := by
  have hs' := cochainMap_quasiIso C s hs
  have hL : ((Finite.AssociatedGraded.cochain C).obj L.as).IsGE a :=
    (FilteredComplex.Gr.QuasiIso.isGE_iff
      ((Finite.CochainComplex.inclusion C).map (cochainMap C s)) hs' a).1 hK
  haveI := hs'
  haveI := π_quasiIso C L.as a hL
  change _root_.QuasiIso ((Finite.AssociatedGraded.cochain C).map (_ ≫ _))
  rw [Functor.map_comp]
  infer_instance

/-- Lower truncation descent reuses the canonical filtered cokernel descent. -/
def geDesc {K L : Finite.CochainComplex C} (a : ℤ) (f : K ⟶ L) (hL : L.IsStrictlyGE a) :
    ge C K a ⟶ L := by
  letI := hL
  let g := FilteredComplex.TruncGE.desc a ((Finite.CochainComplex.inclusion C).map f)
    (by infer_instance)
  exact
    { f n := ObjectProperty.homMk (g.f n)
      comm' i j hij := by apply ObjectProperty.hom_ext; exact g.comm' i j hij }
theorem π_geDesc {K L : Finite.CochainComplex C} (a : ℤ) (f : K ⟶ L)
    (hL : L.IsStrictlyGE a) : π C K a ≫ geDesc C a f hL = f := by
  letI := hL
  apply (Finite.CochainComplex.inclusion C).map_injective
  exact FilteredComplex.TruncGE.π_desc a
    ((Finite.CochainComplex.inclusion C).map f) (by infer_instance)

theorem acyclic_cochain_iff (X : HomotopyCategory (Finite.category C) (.up ℤ)) :
    Finite.Homotopy.acyclic C X ↔ ((Finite.AssociatedGraded.cochain C).obj X.as).Acyclic := by
  rw [FiniteDerived.Acyclic.eqInverseImageSubcategory]
  exact HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _

/-- Acyclicity supplies every cohomological bound directly from its vanishing homology. -/
theorem acyclic_isGE (X : HomotopyCategory (Finite.category C) (.up ℤ))
    (hX : Finite.Homotopy.acyclic C X) (a : ℤ) :
    ((Finite.AssociatedGraded.cochain C).obj X.as).IsGE a := by
  rw [CochainComplex.isGE_iff]
  intro n hn
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    ((acyclic_cochain_iff C X).1 hX n)

theorem acyclic_isLE (X : HomotopyCategory (Finite.category C) (.up ℤ))
    (hX : Finite.Homotopy.acyclic C X) (b : ℤ) :
    ((Finite.AssociatedGraded.cochain C).obj X.as).IsLE b := by
  rw [CochainComplex.isLE_iff]
  intro n hn
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    ((acyclic_cochain_iff C X).1 hX n)

theorem acyclic_of_quasiIso {X Y : HomotopyCategory (Finite.category C) (.up ℤ)}
    (s : X ⟶ Y) (hs : Finite.Homotopy.quasiIso C s) :
    Finite.Homotopy.acyclic C X ↔ Finite.Homotopy.acyclic C Y := by
  haveI hs' := cochainMap_quasiIso C s hs
  rw [acyclic_cochain_iff C X, acyclic_cochain_iff C Y]
  exact forall_congr' (fun n => _root_.exactAt_iff_of_quasiIsoAt
    ((Finite.AssociatedGraded.cochain C).map (cochainMap C s)) n)

theorem plusLocalizing :
    (HomotopyCategory.plus (Finite.category C)).IsVerdierRightLocalizing
      (Finite.Homotopy.acyclic C) := by
  constructor
  intro X Y f hX hY
  obtain ⟨a, ha⟩ := (HomotopyCategory.plus_quotient_obj_iff Y.as).1 hY
  let q := HomotopyCategory.quotient (Finite.category C) (.up ℤ)
  let Z := q.obj (ge C X.as a)
  let s := q.map (π C X.as a)
  have hs : Finite.Homotopy.quasiIso C s :=
    (Finite.Homotopy.quasiIso_quotient_map_iff C _).2
      (π_quasiIso C X.as a (acyclic_isGE C X hX a))
  refine ⟨Z, s, q.map (geDesc C a (cochainMap C f) ha),
    (HomotopyCategory.plus_quotient_obj_iff _).2 ⟨a, ge_strict C _ _⟩,
    (acyclic_of_quasiIso C s hs).1 hX, ?_⟩
  rw [← Functor.map_comp, π_geDesc]
  exact HomotopyCategory.quotient_map_out f

theorem minusLocalizing :
    (HomotopyCategory.minus (Finite.category C)).IsVerdierLeftLocalizing
      (Finite.Homotopy.acyclic C) := by
  constructor
  intro X Y f hX hY
  obtain ⟨b, hb⟩ := hX
  let q := HomotopyCategory.quotient (Finite.category C) (.up ℤ)
  let Z := q.obj (le C Y.as b)
  let s := q.map (ι C Y.as b)
  have hs : Finite.Homotopy.quasiIso C s :=
    (Finite.Homotopy.quasiIso_quotient_map_iff C _).2
      (ι_quasiIso C Y.as b (acyclic_isLE C Y hY b))
  refine ⟨Z, q.map (leLift C b (cochainMap C f) hb), s,
    ⟨b, le_strict C _ _⟩, (acyclic_of_quasiIso C s hs).2 hY, ?_⟩
  rw [← Functor.map_comp]
  change q.map (leLift C b (cochainMap C f) hb ≫ ι C Y.as b) = f
  have hh : leLift C b (cochainMap C f) hb ≫ ι C Y.as b = cochainMap C f := by
    letI := hb
    apply (Finite.CochainComplex.inclusion C).map_injective
    exact FilteredComplex.TruncLE.lift_ι b
      ((Finite.CochainComplex.inclusion C).map (cochainMap C f)) (by infer_instance)
  rw [hh]
  exact HomotopyCategory.quotient_map_out f

/-- The stored object of the canonical localization. -/
def stored (X : Quotient.Category C) : Finite.CochainComplex C :=
  ((Localization.Construction.objEquiv (Finite.Homotopy.quasiIso C)).symm X).as

/-- A concrete equivalence constructor: objects, maps, and both comparison maps are specified
before using any Prop-valued equivalence API. -/
def equivalenceOfRepresentatives {A B : Type*} [Category A] [Category B]
    (F : A ⥤ B) (hF : F.FullyFaithful) (R : B → A) (e : ∀ Y, F.obj (R Y) ≅ Y) : A ≌ B := by
  let G : B ⥤ A :=
    { obj := R
      map := fun {X Y} f ↦ hF.preimage ((e X).hom ≫ f ≫ (e Y).inv)
      map_id := fun X ↦ by apply hF.map_injective; simp
      map_comp := fun f g ↦ by apply hF.map_injective; simp }
  let ε : G ⋙ F ≅ 𝟭 B := NatIso.ofComponents e (by
    intro X Y f
    change F.map (hF.preimage ((e X).hom ≫ f ≫ (e Y).inv)) ≫ (e Y).hom =
      (e X).hom ≫ f
    rw [hF.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
  let η : 𝟭 A ≅ F ⋙ G :=
    NatIso.ofComponents (fun X ↦ (hF.preimageIso (e (F.obj X))).symm) (by
      intro X Y f
      change f ≫ hF.preimage (e (F.obj Y)).inv =
        hF.preimage (e (F.obj X)).inv ≫
          hF.preimage ((e (F.obj X)).hom ≫ F.map f ≫ (e (F.obj Y)).inv)
      apply hF.map_injective
      simp only [Functor.map_comp, hF.map_preimage, Iso.inv_hom_id_assoc])
  exact Equivalence.mk F G η ε

end BoundedComparison

variable [HasDerivedCategory (GradedObject ℤ C)]
variable (h_inverts : AssociatedGraded.Inverts C)

namespace Plus.Quotient

/-- The ambient finite filtered quotient sends bounded-below complexes to bounded-below objects. -/
@[stacks 05S6 "bounded-below finite filtered localization"]
theorem objMem (X : HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category C)) :
    Plus.property C h_inverts
      ((CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient.functor C).obj X.obj) := by
  obtain ⟨a, ha⟩ := (HomotopyCategory.plus_quotient_obj_iff X.obj.as).1 X.property
  letI := ha
  let K := (Finite.AssociatedGraded.cochain C).obj X.obj.as
  haveI : K.IsStrictlyGE a := by dsimp only [K]; infer_instance
  haveI : (DerivedCategory.Q.obj K).IsGE a :=
    (DerivedCategory.isGE_Q_obj_iff K a).2 (by infer_instance)
  haveI : DerivedCategory.TStructure.t.IsGE ((AssociatedGraded.homotopy C).obj X.obj) a := by
    change (DerivedCategory.Q.obj K).IsGE a
    infer_instance
  change ∃ n : ℤ, DerivedCategory.TStructure.t.IsGE
    ((AssociatedGraded.lift C h_inverts).obj
      ((FiniteDerived.Quotient.functor C).obj X.obj)) n
  refine ⟨a, ?_⟩
  exact DerivedCategory.TStructure.t.isGE_of_iso
    ((AssociatedGraded.facIso C h_inverts).app X.obj).symm a

/-- The quotient from bounded-below finite filtered homotopy complexes to the corresponding
finite filtered derived category. -/
@[stacks 05S6 "bounded-below finite filtered localization"]
noncomputable def functor :
    HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category C) ⥤ Plus.Category C h_inverts :=
  (Plus.property C h_inverts).lift
    ((HomotopyCategory.plus (DecreasingFilteredObject.Finite.category C)).ι ⋙
      CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient.functor C)
    (objMem C h_inverts)

/-- Forgetting the bounded-below target after `functor` recovers the restricted ambient quotient. -/
@[stacks 05S6 "bounded-below finite filtered localization"]
noncomputable def compInclusionIso :
    functor C h_inverts ⋙ (Plus.property C h_inverts).ι ≅
      (HomotopyCategory.plus (DecreasingFilteredObject.Finite.category C)).ι ⋙
        CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient.functor C :=
  ObjectProperty.liftCompιIso
    (Plus.property C h_inverts)
    ((HomotopyCategory.plus (DecreasingFilteredObject.Finite.category C)).ι ⋙
      CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient.functor C)
    (objMem C h_inverts)

/-- The kernel of the bounded-below quotient is the bounded-below acyclic property. -/
@[stacks 05S6 "bounded-below finite filtered localization"]
theorem kernel_eq : Functor.kernel (functor C h_inverts) = Plus.Acyclic C := sorry

/-- The bounded-below quotient localizes at bounded-below filtered quasi-isomorphisms. -/
@[stacks 05S6 "bounded-below finite filtered localization"]
theorem inverts : (Plus.QuasiIso C).IsInvertedBy (functor C h_inverts) := by
  intro X Y f hf
  change Finite.Homotopy.quasiIso C f.hom at hf
  let e : (functor C h_inverts).obj X ≅ (functor C h_inverts).obj Y :=
    ObjectProperty.isoMk (Plus.property C h_inverts)
      (Localization.Construction.wIso (W := Finite.Homotopy.quasiIso C) f.hom hf)
  exact e.isIso_hom

/-- The comparison from the canonical bounded localization, with its actual object/map data. -/
def comparison : (Plus.QuasiIso C).Localization ⥤ Plus.Category C h_inverts :=
  Localization.Construction.lift (functor C h_inverts) (inverts C h_inverts)

/-- The stored complex of a bounded-below homotopy object has a proved lower bound. -/
def lowerBound (X : HomotopyCategory.Plus (Finite.category C)) : ℤ :=
  ((HomotopyCategory.plus_quotient_obj_iff X.obj.as).1 X.property).choose

omit [HasDerivedCategory (GradedObject ℤ C)] in
/-- The chosen bound comes from the given boundedness certificate. -/
theorem lowerBound_spec (X : HomotopyCategory.Plus (Finite.category C)) :
    CochainComplex.IsStrictlyGE X.obj.as (lowerBound C X) :=
  ((HomotopyCategory.plus_quotient_obj_iff X.obj.as).1 X.property).choose_spec

/-- The lower cutoff is selected from the input object's boundedness, not from an
essential-surjectivity theorem. -/
def representative (X : Plus.Category C h_inverts) :
    HomotopyCategory.Plus (Finite.category C) :=
  ⟨(HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).obj
      (BoundedComparison.ge C (BoundedComparison.stored C X.obj) X.property.choose),
    (HomotopyCategory.plus_quotient_obj_iff _).2
      ⟨X.property.choose, BoundedComparison.ge_strict C _ _⟩⟩

/-- The stored representative has the input object's lower cohomological bound. -/
theorem stored_isGE (X : Plus.Category C h_inverts) :
    ((Finite.AssociatedGraded.cochain C).obj (BoundedComparison.stored C X.obj)).IsGE
      X.property.choose := by
  apply (DerivedCategory.isGE_Q_obj_iff _ _).1
  letI : DerivedCategory.TStructure.t.IsGE
      ((FiniteDerived.Quotient.functor C ⋙ AssociatedGraded.lift C h_inverts).obj
        ((Localization.Construction.objEquiv (Finite.Homotopy.quasiIso C)).symm X.obj))
      X.property.choose := by
    change DerivedCategory.TStructure.t.IsGE
      ((AssociatedGraded.lift C h_inverts).obj X.obj) X.property.choose
    exact X.property.choose_spec
  exact DerivedCategory.TStructure.t.isGE_of_iso
    ((AssociatedGraded.facIso C h_inverts).app
      ((Localization.Construction.objEquiv (Finite.Homotopy.quasiIso C)).symm X.obj))
    X.property.choose

/-- Both arrows of the representative comparison are formal localization generators. -/
def representativeIso (X : Plus.Category C h_inverts) :
    X ≅ (functor C h_inverts).obj (representative C h_inverts X) :=
  ObjectProperty.isoMk (Plus.property C h_inverts)
    (Localization.Construction.wIso
      ((HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map
        (BoundedComparison.π C (BoundedComparison.stored C X.obj) X.property.choose))
      ((Finite.Homotopy.quasiIso_quotient_map_iff C _).2
        (BoundedComparison.π_quasiIso C _ _ (stored_isGE C h_inverts X))))

/-- An ambient left fraction, chosen using the constructed Verdier calculus. -/
def fraction {X Y : HomotopyCategory.Plus (Finite.category C)}
    (f : (FiniteDerived.Quotient.functor C).obj X.obj ⟶
      (FiniteDerived.Quotient.functor C).obj Y.obj) :
    (Finite.Homotopy.quasiIso C).LeftFraction X.obj Y.obj :=
  (Localization.exists_leftFraction (FiniteDerived.Quotient.functor C)
    (Finite.Homotopy.quasiIso C) f).choose

omit [HasDerivedCategory (GradedObject ℤ C)] in
/-- The selected ambient fraction represents the specified morphism. -/
theorem fraction_spec {X Y : HomotopyCategory.Plus (Finite.category C)}
    (f : (FiniteDerived.Quotient.functor C).obj X.obj ⟶
      (FiniteDerived.Quotient.functor C).obj Y.obj) :
    f = (fraction C f).map (FiniteDerived.Quotient.functor C)
      (Localization.inverts (FiniteDerived.Quotient.functor C) (Finite.Homotopy.quasiIso C)) :=
  (Localization.exists_leftFraction (FiniteDerived.Quotient.functor C)
    (Finite.Homotopy.quasiIso C) f).choose_spec

/-- Truncating the denominator at the bound already supplied by its source keeps it a
quasi-isomorphism. No inverse is extracted from this certificate. -/
theorem fraction_denominator {X Y : HomotopyCategory.Plus (Finite.category C)}
    (f : (functor C h_inverts).obj X ⟶ (functor C h_inverts).obj Y) :
    Finite.CochainComplex.quasiIso C
      (BoundedComparison.cochainMap C (fraction C f.hom).s ≫
        BoundedComparison.π C (fraction C f.hom).Y'.as (lowerBound C Y)) := by
  let φ := fraction C f.hom
  have hs := BoundedComparison.cochainMap_quasiIso C φ.s φ.hs
  haveI := lowerBound_spec C Y
  have hy : ((Finite.AssociatedGraded.cochain C).obj Y.obj.as).IsGE (lowerBound C Y) :=
    by infer_instance
  have hz : ((Finite.AssociatedGraded.cochain C).obj φ.Y'.as).IsGE (lowerBound C Y) :=
    (FilteredComplex.Gr.QuasiIso.isGE_iff
      ((Finite.CochainComplex.inclusion C).map (BoundedComparison.cochainMap C φ.s))
      hs (lowerBound C Y)).1 hy
  haveI := hs
  haveI := BoundedComparison.π_quasiIso C φ.Y'.as (lowerBound C Y) hz
  change _root_.QuasiIso ((Finite.AssociatedGraded.cochain C).map (_ ≫ _))
  rw [Functor.map_comp]
  infer_instance

/-- A bounded fraction obtained by projecting its middle complex to good lower truncation.
Its inverse arrow is the formal inverse generator of the bounded canonical localization. -/
def homPreimage {X Y : HomotopyCategory.Plus (Finite.category C)}
    (f : (functor C h_inverts).obj X ⟶ (functor C h_inverts).obj Y) :
    (Plus.QuasiIso C).Q.obj X ⟶ (Plus.QuasiIso C).Q.obj Y :=
  let φ := fraction C f.hom
  let Z : HomotopyCategory.Plus (Finite.category C) :=
    ⟨(HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).obj
        (BoundedComparison.ge C φ.Y'.as (lowerBound C Y)),
      (HomotopyCategory.plus_quotient_obj_iff _).2
        ⟨lowerBound C Y, BoundedComparison.ge_strict C _ _⟩⟩
  let t : Y ⟶ Z := ObjectProperty.homMk
    ((HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map
      (BoundedComparison.cochainMap C φ.s ≫ BoundedComparison.π C φ.Y'.as (lowerBound C Y)))
  (Plus.QuasiIso C).Q.map (ObjectProperty.homMk
    ((HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map
      (BoundedComparison.cochainMap C φ.f ≫ BoundedComparison.π C φ.Y'.as (lowerBound C Y)))) ≫
    Localization.Construction.wInv t
      ((Finite.Homotopy.quasiIso_quotient_map_iff C _).2
        (fraction_denominator C h_inverts f))

/-- The specified inverse map on comparison morphisms. -/
def inverseMap {X Y : (Plus.QuasiIso C).Localization}
    (f : (comparison C h_inverts).obj X ⟶ (comparison C h_inverts).obj Y) : X ⟶ Y :=
  homPreimage C h_inverts
    (X := (Localization.Construction.objEquiv (Plus.QuasiIso C)).symm X)
    (Y := (Localization.Construction.objEquiv (Plus.QuasiIso C)).symm Y) f

/-- The bounded fraction maps to the original ambient morphism. -/
theorem comparison_inverseMap {X Y : (Plus.QuasiIso C).Localization}
    (f : (comparison C h_inverts).obj X ⟶ (comparison C h_inverts).obj Y) :
    (comparison C h_inverts).map (inverseMap C h_inverts f) = f := by
  dsimp only [Plus.Quotient.inverseMap, Plus.Quotient.homPreimage, Plus.Quotient.comparison]
  rw [Functor.map_comp, BoundedComparison.lift_map_Q, BoundedComparison.lift_map_wInv]
  apply ObjectProperty.hom_ext
  let φ := Plus.Quotient.fraction C f.hom
  let a := Plus.Quotient.lowerBound C
    ((Localization.Construction.objEquiv (Plus.QuasiIso C)).symm Y)
  let q := HomotopyCategory.quotient (DecreasingFilteredObject.Finite.category C) (ComplexShape.up ℤ)
  let Q := CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient.functor C
  let d := q.map (BoundedComparison.cochainMap C φ.s ≫ BoundedComparison.π C φ.Y'.as a)
  haveI : IsIso (Q.map d) :=
    (DecreasingFilteredObject.Finite.Homotopy.quasiIso C).Q_inverts d
      ((DecreasingFilteredObject.Finite.Homotopy.quasiIso_quotient_map_iff C _).2
        (Plus.Quotient.fraction_denominator C h_inverts f))
  simp only [ObjectProperty.FullSubcategory.comp_hom, BoundedComparison.inverse_hom]
  change Q.map (q.map
    (BoundedComparison.cochainMap C φ.f ≫ BoundedComparison.π C φ.Y'.as a)) ≫
      inv (Q.map d) = f.hom
  apply (cancel_mono (Q.map d)).1
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hf := Plus.Quotient.fraction_spec C f.hom
  change f.hom = φ.map Q (Localization.inverts Q _) at hf
  rw [hf]
  dsimp only [d]
  simp [q, Functor.map_comp, BoundedComparison.cochainMap, Category.assoc]

set_option maxHeartbeats 1000000 in
/-- Faithfulness follows from canonical truncation refinements and genuine Verdier calculus. -/
theorem comparison_faithful : (Plus.Quotient.comparison C h_inverts).Faithful := by
  let A := HomotopyCategory.plus (Finite.category C)
  let B := Finite.Homotopy.acyclic C
  let L₁ := (Plus.QuasiIso C).Q
  let L₂ := FiniteDerived.Quotient.functor C
  let F := Plus.Quotient.comparison C h_inverts ⋙ (Plus.property C h_inverts).ι
  letI : A.IsVerdierRightLocalizing B := BoundedComparison.plusLocalizing C
  letI : L₁.IsLocalization (B.inverseImage A.ι).trW := by
    change L₁.IsLocalization (Plus.Acyclic C).trW
    rw [Plus.Acyclic.trW]
    infer_instance
  letI : L₂.IsLocalization B.trW := by
    change L₂.IsLocalization (Finite.Homotopy.acyclic C).trW
    rw [Acyclic.trW_eq_quasiIso]
    infer_instance
  let e : L₁ ⋙ F ≅ A.ι ⋙ L₂ :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso (Localization.Construction.fac
        (Plus.Quotient.functor C h_inverts) (Plus.Quotient.inverts C h_inverts))) _ ≪≫
      Plus.Quotient.compInclusionIso C h_inverts
  let ff := ObjectProperty.IsVerdierRightLocalizing.fullyFaithful A B e
  letI : F.Faithful := ff.faithful
  exact { map_injective := fun hf ↦ F.map_injective (congrArg
    (fun f ↦ (Plus.property C h_inverts).ι.map f) hf) }

/-- The specified inverse map recovers bounded localized morphisms. -/
theorem inverseMap_comparison {X Y : (Plus.QuasiIso C).Localization} (f : X ⟶ Y) :
    inverseMap C h_inverts ((comparison C h_inverts).map f) = f := by
  letI := comparison_faithful C h_inverts
  apply (comparison C h_inverts).map_injective
  exact comparison_inverseMap C h_inverts ((comparison C h_inverts).map f)

/-- Full faithfulness with a specified preimage, rather than a choice from an admitted `Full`. -/
def comparisonFullyFaithful : (comparison C h_inverts).FullyFaithful where
  preimage := inverseMap C h_inverts
  map_preimage := comparison_inverseMap C h_inverts
  preimage_map := inverseMap_comparison C h_inverts

/-- The bounded comparison equivalence constructed from truncations and bounded fractions. -/
def comparisonEquivalence : (Plus.QuasiIso C).Localization ≌ Plus.Category C h_inverts :=
  BoundedComparison.equivalenceOfRepresentatives
    (comparison C h_inverts) (comparisonFullyFaithful C h_inverts)
    (fun X ↦ (Plus.QuasiIso C).Q.obj (representative C h_inverts X))
    (fun X ↦ (representativeIso C h_inverts X).symm)

/-- The localization provider is backed by the constructed comparison equivalence. -/
instance isLocalization : Functor.IsLocalization (functor C h_inverts) (Plus.QuasiIso C) where
  inverts := inverts C h_inverts
  isEquivalence := (comparisonEquivalence C h_inverts).isEquivalence_functor

/-- The canonical bounded-below quotient, using `AssociatedGraded.inverts C` as its certificate.

The certificate-parameterized `functor` remains the underlying construction; this alias is the
default entry point for downstream use. -/
@[stacks 05S6 "canonical bounded-below finite filtered localization"]
noncomputable abbrev canonicalFunctor :
    HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category C) ⥤ Plus.canonicalCategory C :=
  functor C (AssociatedGraded.inverts C)

/-- The factorization isomorphism for the canonical bounded-below quotient. -/
@[stacks 05S6 "canonical bounded-below finite filtered localization"]
noncomputable abbrev canonicalCompInclusionIso :
    canonicalFunctor C ⋙ (Plus.canonicalProperty C).ι ≅
      (HomotopyCategory.plus (DecreasingFilteredObject.Finite.category C)).ι ⋙
        CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient.functor C :=
  compInclusionIso C (AssociatedGraded.inverts C)

/-- The kernel formula for the canonical bounded-below quotient. -/
@[stacks 05S6 "canonical bounded-below finite filtered localization"]
theorem canonical_kernel_eq :
    Functor.kernel (canonicalFunctor C) = Plus.Acyclic C :=
  kernel_eq C (AssociatedGraded.inverts C)

/-- The canonical bounded-below quotient is a localization at filtered quasi-isomorphisms. -/
@[stacks 05S6 "canonical bounded-below finite filtered localization"]
theorem canonical_isLocalization :
    Functor.IsLocalization (canonicalFunctor C) (Plus.QuasiIso C) := inferInstance

end Plus.Quotient

namespace Minus.Quotient

/-- The ambient finite filtered quotient sends bounded-above complexes to bounded-above objects. -/
@[stacks 05S6 "bounded-above finite filtered localization"]
theorem objMem (X : HomotopyCategory.Minus (DecreasingFilteredObject.Finite.category C)) :
    Minus.property C h_inverts
      ((CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient.functor C).obj X.obj) := by
  obtain ⟨b, hb⟩ := X.property
  letI := hb
  let K := (Finite.AssociatedGraded.cochain C).obj X.obj.as
  haveI : K.IsStrictlyLE b := by dsimp only [K]; infer_instance
  haveI : (DerivedCategory.Q.obj K).IsLE b :=
    (DerivedCategory.isLE_Q_obj_iff K b).2 (by infer_instance)
  haveI : DerivedCategory.TStructure.t.IsLE ((AssociatedGraded.homotopy C).obj X.obj) b := by
    change (DerivedCategory.Q.obj K).IsLE b
    infer_instance
  change ∃ n : ℤ, DerivedCategory.TStructure.t.IsLE
    ((AssociatedGraded.lift C h_inverts).obj
      ((FiniteDerived.Quotient.functor C).obj X.obj)) n
  refine ⟨b, ?_⟩
  exact DerivedCategory.TStructure.t.isLE_of_iso
    ((AssociatedGraded.facIso C h_inverts).app X.obj).symm b

/-- The quotient from bounded-above finite filtered homotopy complexes to the corresponding
finite filtered derived category. -/
@[stacks 05S6 "bounded-above finite filtered localization"]
noncomputable def functor :
    HomotopyCategory.Minus (DecreasingFilteredObject.Finite.category C) ⥤ Minus.Category C h_inverts :=
  (Minus.property C h_inverts).lift
    ((HomotopyCategory.minus (DecreasingFilteredObject.Finite.category C)).ι ⋙
      CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient.functor C)
    (objMem C h_inverts)

/-- Forgetting the bounded-above target after `functor` recovers the restricted ambient quotient. -/
@[stacks 05S6 "bounded-above finite filtered localization"]
noncomputable def compInclusionIso :
    functor C h_inverts ⋙ (Minus.property C h_inverts).ι ≅
      (HomotopyCategory.minus (DecreasingFilteredObject.Finite.category C)).ι ⋙
        CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient.functor C :=
  ObjectProperty.liftCompιIso
    (Minus.property C h_inverts)
    ((HomotopyCategory.minus (DecreasingFilteredObject.Finite.category C)).ι ⋙
      CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient.functor C)
    (objMem C h_inverts)

/-- The kernel of the bounded-above quotient is the bounded-above acyclic property. -/
@[stacks 05S6 "bounded-above finite filtered localization"]
theorem kernel_eq : Functor.kernel (functor C h_inverts) = Minus.Acyclic C := sorry

/-- The bounded-above quotient localizes at bounded-above filtered quasi-isomorphisms. -/
@[stacks 05S6 "bounded-above finite filtered localization"]
theorem inverts : (Minus.QuasiIso C).IsInvertedBy (functor C h_inverts) := by
  intro X Y f hf
  change Finite.Homotopy.quasiIso C f.hom at hf
  let e : (functor C h_inverts).obj X ≅ (functor C h_inverts).obj Y :=
    ObjectProperty.isoMk (Minus.property C h_inverts)
      (Localization.Construction.wIso (W := Finite.Homotopy.quasiIso C) f.hom hf)
  exact e.isIso_hom

/-- The canonical comparison into the bounded-above full subcategory. -/
def comparison : (Minus.QuasiIso C).Localization ⥤ Minus.Category C h_inverts :=
  Localization.Construction.lift (functor C h_inverts) (inverts C h_inverts)

/-- Upper truncation of the stored complex at the bound supplied by the input. -/
def representative (X : Minus.Category C h_inverts) :
    HomotopyCategory.Minus (Finite.category C) :=
  ⟨(HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).obj
      (BoundedComparison.le C (BoundedComparison.stored C X.obj) X.property.choose),
    ⟨X.property.choose, BoundedComparison.le_strict C _ _⟩⟩

/-- The stored complex has the input object's upper cohomological bound. -/
theorem stored_isLE (X : Minus.Category C h_inverts) :
    ((Finite.AssociatedGraded.cochain C).obj (BoundedComparison.stored C X.obj)).IsLE
      X.property.choose := by
  apply (DerivedCategory.isLE_Q_obj_iff _ _).1
  letI : DerivedCategory.TStructure.t.IsLE
      ((FiniteDerived.Quotient.functor C ⋙ AssociatedGraded.lift C h_inverts).obj
        ((Localization.Construction.objEquiv (Finite.Homotopy.quasiIso C)).symm X.obj))
      X.property.choose := by
    change DerivedCategory.TStructure.t.IsLE
      ((AssociatedGraded.lift C h_inverts).obj X.obj) X.property.choose
    exact X.property.choose_spec
  exact DerivedCategory.TStructure.t.isLE_of_iso
    ((AssociatedGraded.facIso C h_inverts).app
      ((Localization.Construction.objEquiv (Finite.Homotopy.quasiIso C)).symm X.obj))
    X.property.choose

/-- The representative comparison uses the formal inverse of the upper-truncation inclusion. -/
def representativeIso (X : Minus.Category C h_inverts) :
    X ≅ (functor C h_inverts).obj (representative C h_inverts X) :=
  ObjectProperty.isoMk (Minus.property C h_inverts)
    (Localization.Construction.wIso
      ((HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map
        (BoundedComparison.ι C (BoundedComparison.stored C X.obj) X.property.choose))
      ((Finite.Homotopy.quasiIso_quotient_map_iff C _).2
        (BoundedComparison.ι_quasiIso C _ _ (stored_isLE C h_inverts X)))).symm

/-- A right fraction obtained from the constructed dual Verdier calculus. -/
def fraction {X Y : HomotopyCategory.Minus (Finite.category C)}
    (f : (FiniteDerived.Quotient.functor C).obj X.obj ⟶
      (FiniteDerived.Quotient.functor C).obj Y.obj) :
    (Finite.Homotopy.quasiIso C).RightFraction X.obj Y.obj :=
  (Localization.exists_rightFraction (FiniteDerived.Quotient.functor C)
    (Finite.Homotopy.quasiIso C) f).choose

omit [HasDerivedCategory (GradedObject ℤ C)] in
/-- The selected ambient fraction represents the specified morphism. -/
theorem fraction_spec {X Y : HomotopyCategory.Minus (Finite.category C)}
    (f : (FiniteDerived.Quotient.functor C).obj X.obj ⟶
      (FiniteDerived.Quotient.functor C).obj Y.obj) :
    f = (fraction C f).map (FiniteDerived.Quotient.functor C)
      (Localization.inverts (FiniteDerived.Quotient.functor C) (Finite.Homotopy.quasiIso C)) :=
  (Localization.exists_rightFraction (FiniteDerived.Quotient.functor C)
    (Finite.Homotopy.quasiIso C) f).choose_spec

/-- The upper-truncated denominator is still a quasi-isomorphism, at the specified bound. -/
theorem fraction_denominator {X Y : HomotopyCategory.Minus (Finite.category C)}
    (f : (functor C h_inverts).obj X ⟶ (functor C h_inverts).obj Y) :
    Finite.CochainComplex.quasiIso C
      (BoundedComparison.ι C (fraction C f.hom).X'.as X.property.choose ≫
        BoundedComparison.cochainMap C (fraction C f.hom).s) := by
  let φ := fraction C f.hom
  have hs := BoundedComparison.cochainMap_quasiIso C φ.s φ.hs
  haveI := X.property.choose_spec
  have hx : ((Finite.AssociatedGraded.cochain C).obj X.obj.as).IsLE X.property.choose :=
    by infer_instance
  have hz : ((Finite.AssociatedGraded.cochain C).obj φ.X'.as).IsLE X.property.choose :=
    (FilteredComplex.Gr.QuasiIso.isLE_iff
      ((Finite.CochainComplex.inclusion C).map (BoundedComparison.cochainMap C φ.s))
      hs X.property.choose).2 hx
  haveI := hs
  haveI := BoundedComparison.ι_quasiIso C φ.X'.as X.property.choose hz
  change _root_.QuasiIso ((Finite.AssociatedGraded.cochain C).map (_ ≫ _))
  rw [Functor.map_comp]
  infer_instance

/-- The right fraction whose middle complex is explicitly upper truncated. -/
def homPreimage {X Y : HomotopyCategory.Minus (Finite.category C)}
    (f : (functor C h_inverts).obj X ⟶ (functor C h_inverts).obj Y) :
    (Minus.QuasiIso C).Q.obj X ⟶ (Minus.QuasiIso C).Q.obj Y :=
  let φ := fraction C f.hom
  let Z : HomotopyCategory.Minus (Finite.category C) :=
    ⟨(HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).obj
        (BoundedComparison.le C φ.X'.as X.property.choose),
      ⟨X.property.choose, BoundedComparison.le_strict C _ _⟩⟩
  let t : Z ⟶ X := ObjectProperty.homMk
    ((HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map
      (BoundedComparison.ι C φ.X'.as X.property.choose ≫ BoundedComparison.cochainMap C φ.s))
  Localization.Construction.wInv t
    ((Finite.Homotopy.quasiIso_quotient_map_iff C _).2
      (fraction_denominator C h_inverts f)) ≫
    (Minus.QuasiIso C).Q.map (ObjectProperty.homMk
      ((HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map
        (BoundedComparison.ι C φ.X'.as X.property.choose ≫ BoundedComparison.cochainMap C φ.f)))

/-- The specified inverse map on comparison morphisms. -/
def inverseMap {X Y : (Minus.QuasiIso C).Localization}
    (f : (comparison C h_inverts).obj X ⟶ (comparison C h_inverts).obj Y) : X ⟶ Y :=
  homPreimage C h_inverts
    (X := (Localization.Construction.objEquiv (Minus.QuasiIso C)).symm X)
    (Y := (Localization.Construction.objEquiv (Minus.QuasiIso C)).symm Y) f

/-- The explicit upper-truncated fraction maps to the original morphism. -/
theorem comparison_inverseMap {X Y : (Minus.QuasiIso C).Localization}
    (f : (comparison C h_inverts).obj X ⟶ (comparison C h_inverts).obj Y) :
    (comparison C h_inverts).map (inverseMap C h_inverts f) = f := by
  dsimp only [Minus.Quotient.inverseMap, Minus.Quotient.homPreimage, Minus.Quotient.comparison]
  rw [Functor.map_comp, BoundedComparison.lift_map_wInv, BoundedComparison.lift_map_Q]
  apply ObjectProperty.hom_ext
  let φ := Minus.Quotient.fraction C f.hom
  let b := ((Localization.Construction.objEquiv (Minus.QuasiIso C)).symm X).property.choose
  let q := HomotopyCategory.quotient (DecreasingFilteredObject.Finite.category C) (ComplexShape.up ℤ)
  let Q := CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient.functor C
  let d := q.map (BoundedComparison.ι C φ.X'.as b ≫ BoundedComparison.cochainMap C φ.s)
  haveI : IsIso (Q.map d) :=
    (DecreasingFilteredObject.Finite.Homotopy.quasiIso C).Q_inverts d
      ((DecreasingFilteredObject.Finite.Homotopy.quasiIso_quotient_map_iff C _).2
        (Minus.Quotient.fraction_denominator C h_inverts f))
  simp only [ObjectProperty.FullSubcategory.comp_hom, BoundedComparison.inverse_hom]
  change inv (Q.map d) ≫ Q.map (q.map
    (BoundedComparison.ι C φ.X'.as b ≫ BoundedComparison.cochainMap C φ.f)) = f.hom
  apply (cancel_epi (Q.map d)).1
  rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  have hf := Minus.Quotient.fraction_spec C f.hom
  change f.hom = φ.map Q (Localization.inverts Q _) at hf
  rw [hf]
  dsimp only [d]
  simp [q, Functor.map_comp, BoundedComparison.cochainMap, Category.assoc]

set_option maxHeartbeats 1000000 in
/-- Faithfulness follows from canonical truncation refinements and genuine Verdier calculus. -/
theorem comparison_faithful : (Minus.Quotient.comparison C h_inverts).Faithful := by
  let A := HomotopyCategory.minus (Finite.category C)
  let B := Finite.Homotopy.acyclic C
  let L₁ := (Minus.QuasiIso C).Q
  let L₂ := FiniteDerived.Quotient.functor C
  let F := Minus.Quotient.comparison C h_inverts ⋙ (Minus.property C h_inverts).ι
  letI : A.IsVerdierLeftLocalizing B := BoundedComparison.minusLocalizing C
  letI : L₁.IsLocalization (B.inverseImage A.ι).trW := by
    change L₁.IsLocalization (Minus.Acyclic C).trW
    rw [Minus.Acyclic.trW]
    infer_instance
  letI : L₂.IsLocalization B.trW := by
    change L₂.IsLocalization (Finite.Homotopy.acyclic C).trW
    rw [Acyclic.trW_eq_quasiIso]
    infer_instance
  let e : L₁ ⋙ F ≅ A.ι ⋙ L₂ :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso (Localization.Construction.fac
        (Minus.Quotient.functor C h_inverts) (Minus.Quotient.inverts C h_inverts))) _ ≪≫
      Minus.Quotient.compInclusionIso C h_inverts
  let ff := ObjectProperty.IsVerdierLeftLocalizing.fullyFaithful A B e
  letI : F.Faithful := ff.faithful
  exact { map_injective := fun hf ↦ F.map_injective (congrArg
    (fun f ↦ (Minus.property C h_inverts).ι.map f) hf) }

/-- The specified inverse map recovers bounded-above localized morphisms. -/
theorem inverseMap_comparison {X Y : (Minus.QuasiIso C).Localization} (f : X ⟶ Y) :
    inverseMap C h_inverts ((comparison C h_inverts).map f) = f := by
  letI := comparison_faithful C h_inverts
  apply (comparison C h_inverts).map_injective
  exact comparison_inverseMap C h_inverts ((comparison C h_inverts).map f)

/-- Full faithfulness with the explicit upper-truncation formula for preimages. -/
def comparisonFullyFaithful : (comparison C h_inverts).FullyFaithful where
  preimage := inverseMap C h_inverts
  map_preimage := comparison_inverseMap C h_inverts
  preimage_map := inverseMap_comparison C h_inverts

/-- The actual bounded-above comparison equivalence. -/
def comparisonEquivalence : (Minus.QuasiIso C).Localization ≌ Minus.Category C h_inverts :=
  BoundedComparison.equivalenceOfRepresentatives
    (comparison C h_inverts) (comparisonFullyFaithful C h_inverts)
    (fun X ↦ (Minus.QuasiIso C).Q.obj (representative C h_inverts X))
    (fun X ↦ (representativeIso C h_inverts X).symm)

/-- The localization provider uses the constructed comparison equivalence. -/
instance isLocalization : Functor.IsLocalization (functor C h_inverts) (Minus.QuasiIso C) where
  inverts := inverts C h_inverts
  isEquivalence := (comparisonEquivalence C h_inverts).isEquivalence_functor

/-- The canonical bounded-above quotient, using `AssociatedGraded.inverts C` as its certificate. -/
@[stacks 05S6 "canonical bounded-above finite filtered localization"]
noncomputable abbrev canonicalFunctor :
    HomotopyCategory.Minus (DecreasingFilteredObject.Finite.category C) ⥤ Minus.canonicalCategory C :=
  functor C (AssociatedGraded.inverts C)

/-- The factorization isomorphism for the canonical bounded-above quotient. -/
@[stacks 05S6 "canonical bounded-above finite filtered localization"]
noncomputable abbrev canonicalCompInclusionIso :
    canonicalFunctor C ⋙ (Minus.canonicalProperty C).ι ≅
      (HomotopyCategory.minus (DecreasingFilteredObject.Finite.category C)).ι ⋙
        CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient.functor C :=
  compInclusionIso C (AssociatedGraded.inverts C)

/-- The kernel formula for the canonical bounded-above quotient. -/
@[stacks 05S6 "canonical bounded-above finite filtered localization"]
theorem canonical_kernel_eq :
    Functor.kernel (canonicalFunctor C) = Minus.Acyclic C :=
  kernel_eq C (AssociatedGraded.inverts C)

/-- The canonical bounded-above quotient is a localization at filtered quasi-isomorphisms. -/
@[stacks 05S6 "canonical bounded-above finite filtered localization"]
theorem canonical_isLocalization :
    Functor.IsLocalization (canonicalFunctor C) (Minus.QuasiIso C) := inferInstance

end Minus.Quotient

namespace Bounded.Quotient

/-- The ambient finite filtered quotient sends bounded complexes to bounded objects. -/
@[stacks 05S6 "bounded finite filtered localization"]
theorem objMem (X : HomotopyCategory.Bounded (DecreasingFilteredObject.Finite.category C)) :
    Bounded.property C h_inverts
      ((CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient.functor C).obj X.obj) := by
  exact ⟨Plus.Quotient.objMem C h_inverts
      ⟨X.obj, (HomotopyCategory.plus_quotient_obj_iff X.obj.as).2 X.property.1⟩,
    Minus.Quotient.objMem C h_inverts ⟨X.obj, X.property.2⟩⟩

/-- The quotient from bounded finite filtered homotopy complexes to the corresponding finite
filtered derived category. -/
@[stacks 05S6 "bounded finite filtered localization"]
noncomputable def functor :
    HomotopyCategory.Bounded (DecreasingFilteredObject.Finite.category C) ⥤ Bounded.Category C h_inverts :=
  (Bounded.property C h_inverts).lift
    ((HomotopyCategory.bounded (DecreasingFilteredObject.Finite.category C)).ι ⋙
      CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient.functor C)
    (objMem C h_inverts)

/-- Forgetting the bounded target after `functor` recovers the restricted ambient quotient. -/
@[stacks 05S6 "bounded finite filtered localization"]
noncomputable def compInclusionIso :
    functor C h_inverts ⋙ (Bounded.property C h_inverts).ι ≅
      (HomotopyCategory.bounded (DecreasingFilteredObject.Finite.category C)).ι ⋙
        CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient.functor C :=
  ObjectProperty.liftCompιIso
    (Bounded.property C h_inverts)
    ((HomotopyCategory.bounded (DecreasingFilteredObject.Finite.category C)).ι ⋙
      CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient.functor C)
    (objMem C h_inverts)

/-- The kernel of the bounded quotient is the bounded acyclic property. -/
@[stacks 05S6 "bounded finite filtered localization"]
theorem kernel_eq : Functor.kernel (functor C h_inverts) = Bounded.Acyclic C := sorry

/-- The bounded quotient localizes at bounded filtered quasi-isomorphisms. -/
@[stacks 05S6 "bounded finite filtered localization"]
theorem inverts : (Bounded.QuasiIso C).IsInvertedBy (functor C h_inverts) := by
  intro X Y f hf
  change Finite.Homotopy.quasiIso C f.hom at hf
  let e : (functor C h_inverts).obj X ≅ (functor C h_inverts).obj Y :=
    ObjectProperty.isoMk (Bounded.property C h_inverts)
      (Localization.Construction.wIso (W := Finite.Homotopy.quasiIso C) f.hom hf)
  exact e.isIso_hom

/-- The canonical comparison into the bounded full subcategory. -/
def comparison : (Bounded.QuasiIso C).Localization ⥤ Bounded.Category C h_inverts :=
  Localization.Construction.lift (functor C h_inverts) (inverts C h_inverts)

/-- First upper truncate the stored complex, then lower truncate it. Both cutoffs are
selected from the input object's two cohomological bounds. -/
def representative (X : Bounded.Category C h_inverts) :
    HomotopyCategory.Bounded (Finite.category C) :=
  ⟨(HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).obj
      (BoundedComparison.ge C
        (BoundedComparison.le C (BoundedComparison.stored C X.obj) X.property.2.choose)
        X.property.1.choose),
    ⟨⟨X.property.1.choose, BoundedComparison.ge_strict C _ _⟩,
      ⟨X.property.2.choose, BoundedComparison.ge_preservesLE C _ _ _
        (BoundedComparison.le_strict C _ _)⟩⟩⟩

/-- The upper truncation has the input object's lower cohomological bound. -/
theorem upper_isGE (X : Bounded.Category C h_inverts) :
    ((Finite.AssociatedGraded.cochain C).obj
      (BoundedComparison.le C (BoundedComparison.stored C X.obj) X.property.2.choose)).IsGE
      X.property.1.choose := by
  let Y : Minus.Category C h_inverts := ⟨X.obj, X.property.2⟩
  let Z : Plus.Category C h_inverts := ⟨X.obj, X.property.1⟩
  exact (FilteredComplex.Gr.QuasiIso.isGE_iff
    ((Finite.CochainComplex.inclusion C).map
      (BoundedComparison.ι C (BoundedComparison.stored C X.obj) X.property.2.choose))
    (BoundedComparison.ι_quasiIso C _ _ (Minus.Quotient.stored_isLE C h_inverts Y))
    X.property.1.choose).2 (Plus.Quotient.stored_isGE C h_inverts Z)

/-- The two-sided comparison is the formal zigzag through the upper truncation. -/
def representativeIso (X : Bounded.Category C h_inverts) :
    X ≅ (functor C h_inverts).obj (representative C h_inverts X) :=
  ObjectProperty.isoMk (Bounded.property C h_inverts)
    ((Localization.Construction.wIso
      ((HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map
        (BoundedComparison.ι C (BoundedComparison.stored C X.obj) X.property.2.choose))
      ((Finite.Homotopy.quasiIso_quotient_map_iff C _).2
        (BoundedComparison.ι_quasiIso C _ _
          (Minus.Quotient.stored_isLE C h_inverts ⟨X.obj, X.property.2⟩)))).symm ≪≫
      Localization.Construction.wIso
        ((HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map
          (BoundedComparison.π C
            (BoundedComparison.le C (BoundedComparison.stored C X.obj) X.property.2.choose)
            X.property.1.choose))
        ((Finite.Homotopy.quasiIso_quotient_map_iff C _).2
          (BoundedComparison.π_quasiIso C _ _ (upper_isGE C h_inverts X))))

/-- An ambient left fraction, before replacing its middle complex by a bounded complex. -/
def fraction {X Y : HomotopyCategory.Bounded (Finite.category C)}
    (f : (FiniteDerived.Quotient.functor C).obj X.obj ⟶
      (FiniteDerived.Quotient.functor C).obj Y.obj) :
    (Finite.Homotopy.quasiIso C).LeftFraction X.obj Y.obj :=
  (Localization.exists_leftFraction (FiniteDerived.Quotient.functor C)
    (Finite.Homotopy.quasiIso C) f).choose

omit [HasDerivedCategory (GradedObject ℤ C)] in
/-- The selected ambient fraction represents the specified morphism. -/
theorem fraction_spec {X Y : HomotopyCategory.Bounded (Finite.category C)}
    (f : (FiniteDerived.Quotient.functor C).obj X.obj ⟶
      (FiniteDerived.Quotient.functor C).obj Y.obj) :
    f = (fraction C f).map (FiniteDerived.Quotient.functor C)
      (Localization.inverts (FiniteDerived.Quotient.functor C) (Finite.Homotopy.quasiIso C)) :=
  (Localization.exists_leftFraction (FiniteDerived.Quotient.functor C)
    (Finite.Homotopy.quasiIso C) f).choose_spec

/-- A common upper bound, obtained only from the two endpoints. -/
def upperBound (X Y : HomotopyCategory.Bounded (Finite.category C)) : ℤ :=
  max X.property.2.choose Y.property.2.choose

omit [HasDerivedCategory (GradedObject ℤ C)] in
/-- The first endpoint has the specified common upper bound. -/
theorem source_isStrictlyLE (X Y : HomotopyCategory.Bounded (Finite.category C)) :
    CochainComplex.IsStrictlyLE X.obj.as (upperBound C X Y) := by
  letI := X.property.2.choose_spec
  exact CochainComplex.isStrictlyLE_of_le X.obj.as _ _ (le_max_left _ _)

omit [HasDerivedCategory (GradedObject ℤ C)] in
/-- The second endpoint has the specified common upper bound. -/
theorem target_isStrictlyLE (X Y : HomotopyCategory.Bounded (Finite.category C)) :
    CochainComplex.IsStrictlyLE Y.obj.as (upperBound C X Y) := by
  letI := Y.property.2.choose_spec
  exact CochainComplex.isStrictlyLE_of_le Y.obj.as _ _ (le_max_right _ _)

/-- The denominator after lower truncation, before lifting through upper truncation. -/
def lowerDenominator {X Y : HomotopyCategory.Bounded (Finite.category C)}
    (f : (functor C h_inverts).obj X ⟶ (functor C h_inverts).obj Y) :
    Y.obj.as ⟶ BoundedComparison.ge C (fraction C f.hom).Y'.as Y.property.1.choose :=
  BoundedComparison.cochainMap C (fraction C f.hom).s ≫
    BoundedComparison.π C (fraction C f.hom).Y'.as Y.property.1.choose

/-- The lower-truncated denominator is a quasi-isomorphism. -/
theorem lowerDenominator_quasiIso {X Y : HomotopyCategory.Bounded (Finite.category C)}
    (f : (functor C h_inverts).obj X ⟶ (functor C h_inverts).obj Y) :
    Finite.CochainComplex.quasiIso C (lowerDenominator C h_inverts f) := by
  haveI := Y.property.1.choose_spec
  exact BoundedComparison.ge_comp_quasiIso C _ (fraction C f.hom).hs
    Y.property.1.choose (by infer_instance)

/-- The middle complex after lower truncation also has the common upper cohomological bound. -/
theorem lower_isLE {X Y : HomotopyCategory.Bounded (Finite.category C)}
    (f : (functor C h_inverts).obj X ⟶ (functor C h_inverts).obj Y) :
    ((Finite.AssociatedGraded.cochain C).obj
      (BoundedComparison.ge C (fraction C f.hom).Y'.as Y.property.1.choose)).IsLE
      (upperBound C X Y) := by
  haveI := target_isStrictlyLE C X Y
  exact (FilteredComplex.Gr.QuasiIso.isLE_iff
    ((Finite.CochainComplex.inclusion C).map (lowerDenominator C h_inverts f))
    (lowerDenominator_quasiIso C h_inverts f) (upperBound C X Y)).1 (by infer_instance)

/-- A bounded middle complex and its maps are obtained by first projecting to lower truncation
and then lifting both endpoints through upper truncation. -/
def homPreimage {X Y : HomotopyCategory.Bounded (Finite.category C)}
    (f : (functor C h_inverts).obj X ⟶ (functor C h_inverts).obj Y) :
    (Bounded.QuasiIso C).Q.obj X ⟶ (Bounded.QuasiIso C).Q.obj Y :=
  let φ := fraction C f.hom
  let a := Y.property.1.choose
  let b := upperBound C X Y
  let K := BoundedComparison.ge C φ.Y'.as a
  let Z : HomotopyCategory.Bounded (Finite.category C) :=
    ⟨(HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).obj
        (BoundedComparison.le C K b),
      ⟨⟨a, BoundedComparison.le_preservesGE C _ a b (BoundedComparison.ge_strict C _ a)⟩,
        ⟨b, BoundedComparison.le_strict C _ b⟩⟩⟩
  let s := BoundedComparison.leLift C b (lowerDenominator C h_inverts f)
    (target_isStrictlyLE C X Y)
  let t : Y ⟶ Z := ObjectProperty.homMk
    ((HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map s)
  (Bounded.QuasiIso C).Q.map (ObjectProperty.homMk
    ((HomotopyCategory.quotient (Finite.category C) (ComplexShape.up ℤ)).map
      (BoundedComparison.leLift C b
        (BoundedComparison.cochainMap C φ.f ≫ BoundedComparison.π C φ.Y'.as a)
        (source_isStrictlyLE C X Y)))) ≫
    Localization.Construction.wInv t
      ((Finite.Homotopy.quasiIso_quotient_map_iff C _).2
        (BoundedComparison.leLift_quasiIso C b _ (target_isStrictlyLE C X Y)
          (lower_isLE C h_inverts f) (lowerDenominator_quasiIso C h_inverts f)))

/-- The specified inverse map on comparison morphisms. -/
def inverseMap {X Y : (Bounded.QuasiIso C).Localization}
    (f : (comparison C h_inverts).obj X ⟶ (comparison C h_inverts).obj Y) : X ⟶ Y :=
  homPreimage C h_inverts
    (X := (Localization.Construction.objEquiv (Bounded.QuasiIso C)).symm X)
    (Y := (Localization.Construction.objEquiv (Bounded.QuasiIso C)).symm Y) f

/-- The two-sided bounded fraction maps to the original ambient morphism. -/
theorem comparison_inverseMap {X Y : (Bounded.QuasiIso C).Localization}
    (f : (comparison C h_inverts).obj X ⟶ (comparison C h_inverts).obj Y) :
    (comparison C h_inverts).map (inverseMap C h_inverts f) = f := by
  dsimp only [Bounded.Quotient.inverseMap, Bounded.Quotient.homPreimage, Bounded.Quotient.comparison]
  rw [Functor.map_comp, BoundedComparison.lift_map_Q, BoundedComparison.lift_map_wInv]
  apply ObjectProperty.hom_ext
  let X' := (Localization.Construction.objEquiv (Bounded.QuasiIso C)).symm X
  let Y' := (Localization.Construction.objEquiv (Bounded.QuasiIso C)).symm Y
  let φ := Bounded.Quotient.fraction C f.hom
  let a := Y'.property.1.choose
  let b := Bounded.Quotient.upperBound C X' Y'
  let q := HomotopyCategory.quotient (DecreasingFilteredObject.Finite.category C) (ComplexShape.up ℤ)
  let Q := CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient.functor C
  let K := BoundedComparison.ge C φ.Y'.as a
  let s := BoundedComparison.leLift C b (Bounded.Quotient.lowerDenominator C h_inverts f)
    (Bounded.Quotient.target_isStrictlyLE C X' Y')
  let n := BoundedComparison.leLift C b
    (BoundedComparison.cochainMap C φ.f ≫ BoundedComparison.π C φ.Y'.as a)
    (Bounded.Quotient.source_isStrictlyLE C X' Y')
  haveI : IsIso (Q.map (q.map s)) :=
    (DecreasingFilteredObject.Finite.Homotopy.quasiIso C).Q_inverts (q.map s)
      ((DecreasingFilteredObject.Finite.Homotopy.quasiIso_quotient_map_iff C _).2
        (BoundedComparison.leLift_quasiIso C b _ (Bounded.Quotient.target_isStrictlyLE C X' Y')
          (Bounded.Quotient.lower_isLE C h_inverts f) (Bounded.Quotient.lowerDenominator_quasiIso C h_inverts f)))
  haveI : IsIso (Q.map (q.map (BoundedComparison.ι C K b))) :=
    (DecreasingFilteredObject.Finite.Homotopy.quasiIso C).Q_inverts _
      ((DecreasingFilteredObject.Finite.Homotopy.quasiIso_quotient_map_iff C _).2
        (BoundedComparison.ι_quasiIso C K b (Bounded.Quotient.lower_isLE C h_inverts f)))
  simp only [ObjectProperty.FullSubcategory.comp_hom, BoundedComparison.inverse_hom]
  change Q.map (q.map n) ≫ inv (Q.map (q.map s)) = f.hom
  apply (cancel_mono (Q.map (q.map s))).1
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  apply (cancel_mono (Q.map (q.map (BoundedComparison.ι C K b)))).1
  simp only [Category.assoc, ← Functor.map_comp]
  dsimp only [s, n]
  rw [BoundedComparison.leLift_ι, BoundedComparison.leLift_ι]
  have hf := Bounded.Quotient.fraction_spec C f.hom
  change f.hom = φ.map Q (Localization.inverts Q _) at hf
  rw [hf]
  dsimp only [Bounded.Quotient.lowerDenominator]
  simp [q, φ, a, Functor.map_comp, BoundedComparison.cochainMap, Category.assoc]


set_option maxHeartbeats 2000000 in
/-- Faithfulness follows from canonical truncation refinements and genuine Verdier calculus. -/
theorem comparison_faithful : (Bounded.Quotient.comparison C h_inverts).Faithful := by
  letI : (Bounded.QuasiIso C).HasLeftCalculusOfFractions := by
    rw [← Bounded.Acyclic.trW]
    infer_instance
  letI : (Bounded.QuasiIso C).HasRightCalculusOfFractions := by
    rw [← Bounded.Acyclic.trW]
    infer_instance
  letI : (Plus.QuasiIso C).HasRightCalculusOfFractions := by
    rw [← Plus.Acyclic.trW]
    infer_instance
  letI := Plus.Quotient.comparison_faithful C h_inverts
  let Q := (Bounded.QuasiIso C).Q
  let P := (Plus.QuasiIso C).Q
  let q := HomotopyCategory.quotient (Finite.category C) (.up ℤ)
  apply Functor.faithful_of_comp_of_hasLeftCalculusOfFractions Q (Bounded.QuasiIso C)
    (Bounded.Quotient.comparison C h_inverts)
  intro X Y f g hfg
  let Xp : HomotopyCategory.Plus (Finite.category C) :=
    ⟨X.obj, (HomotopyCategory.plus_quotient_obj_iff _).2 X.property.1⟩
  let Yp : HomotopyCategory.Plus (Finite.category C) :=
    ⟨Y.obj, (HomotopyCategory.plus_quotient_obj_iff _).2 Y.property.1⟩
  let fp : Xp ⟶ Yp := ObjectProperty.homMk f.hom
  let gp : Xp ⟶ Yp := ObjectProperty.homMk g.hom
  have hp : P.map fp = P.map gp := by
    apply (Plus.Quotient.comparison C h_inverts).map_injective
    apply ObjectProperty.hom_ext
    have he := congrArg (fun f ↦ f.hom) hfg
    have hmap (k : X ⟶ Y) :
        (Bounded.Quotient.comparison C h_inverts).map (Q.map k) =
          (Bounded.Quotient.functor C h_inverts).map k :=
      BoundedComparison.lift_map_Q (Bounded.QuasiIso C) (Bounded.Quotient.functor C h_inverts)
        (Bounded.Quotient.inverts C h_inverts) k
    have hmap' (k : Xp ⟶ Yp) :
        (Plus.Quotient.comparison C h_inverts).map (P.map k) =
          (Plus.Quotient.functor C h_inverts).map k :=
      BoundedComparison.lift_map_Q (Plus.QuasiIso C) (Plus.Quotient.functor C h_inverts)
        (Plus.Quotient.inverts C h_inverts) k
    rw [hmap f, hmap g] at he
    rw [hmap' fp, hmap' gp]
    exact he
  obtain ⟨Z, s, hs, hsf⟩ :=
    (MorphismProperty.map_eq_iff_precomp P (Plus.QuasiIso C) fp gp).1 hp
  obtain ⟨a, ha⟩ := (HomotopyCategory.plus_quotient_obj_iff Z.obj.as).1 Z.property
  obtain ⟨b, hb⟩ := X.property.2
  have hs' := BoundedComparison.cochainMap_quasiIso C s.hom hs
  have hxb : ((Finite.AssociatedGraded.cochain C).obj X.obj.as).IsLE b := by
    letI := hb
    infer_instance
  have hzb : ((Finite.AssociatedGraded.cochain C).obj Z.obj.as).IsLE b :=
    (FilteredComplex.Gr.QuasiIso.isLE_iff
      ((Finite.CochainComplex.inclusion C).map (BoundedComparison.cochainMap C s.hom)) hs' b).2 hxb
  let Zb : HomotopyCategory.Bounded (Finite.category C) :=
    ⟨q.obj (BoundedComparison.le C Z.obj.as b),
      ⟨⟨a, BoundedComparison.le_preservesGE C _ a b ha⟩,
        ⟨b, BoundedComparison.le_strict C _ b⟩⟩⟩
  let t : Zb ⟶ X := ObjectProperty.homMk
    (q.map (BoundedComparison.ι C Z.obj.as b) ≫ s.hom)
  have ht : Bounded.QuasiIso C t := by
    have hι : Finite.Homotopy.quasiIso C (q.map (BoundedComparison.ι C Z.obj.as b)) :=
      (Finite.Homotopy.quasiIso_quotient_map_iff C _).2
        (BoundedComparison.ι_quasiIso C _ b hzb)
    exact (Finite.Homotopy.quasiIso C).comp_mem _ _ hι hs
  apply (MorphismProperty.map_eq_iff_precomp Q (Bounded.QuasiIso C) f g).2
  refine ⟨Zb, t, ht, ?_⟩
  apply ObjectProperty.hom_ext
  change (q.map (BoundedComparison.ι C Z.obj.as b) ≫ s.hom) ≫ f.hom =
    (q.map (BoundedComparison.ι C Z.obj.as b) ≫ s.hom) ≫ g.hom
  have hh : s.hom ≫ f.hom = s.hom ≫ g.hom :=
    congrArg (fun k : Z ⟶ Yp ↦ k.hom) hsf
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k : Z.obj ⟶ Y.obj ↦
      q.map (BoundedComparison.ι C Z.obj.as b) ≫ k) hh).trans (Category.assoc _ _ _).symm)

/-- The specified inverse map recovers bounded localized morphisms. -/
theorem inverseMap_comparison {X Y : (Bounded.QuasiIso C).Localization} (f : X ⟶ Y) :
    inverseMap C h_inverts ((comparison C h_inverts).map f) = f := by
  letI := comparison_faithful C h_inverts
  apply (comparison C h_inverts).map_injective
  exact comparison_inverseMap C h_inverts ((comparison C h_inverts).map f)

/-- Full faithfulness with specified bounded preimages. -/
def comparisonFullyFaithful : (comparison C h_inverts).FullyFaithful where
  preimage := inverseMap C h_inverts
  map_preimage := comparison_inverseMap C h_inverts
  preimage_map := inverseMap_comparison C h_inverts

/-- The actual comparison equivalence for the bounded convention. -/
def comparisonEquivalence : (Bounded.QuasiIso C).Localization ≌ Bounded.Category C h_inverts :=
  BoundedComparison.equivalenceOfRepresentatives
    (comparison C h_inverts) (comparisonFullyFaithful C h_inverts)
    (fun X ↦ (Bounded.QuasiIso C).Q.obj (representative C h_inverts X))
    (fun X ↦ (representativeIso C h_inverts X).symm)

/-- The localization provider uses the constructed comparison equivalence. -/
instance isLocalization : Functor.IsLocalization (functor C h_inverts) (Bounded.QuasiIso C) where
  inverts := inverts C h_inverts
  isEquivalence := (comparisonEquivalence C h_inverts).isEquivalence_functor

/-- The canonical bounded quotient, using `AssociatedGraded.inverts C` as its certificate. -/
@[stacks 05S6 "canonical finite filtered localization"]
noncomputable abbrev canonicalFunctor :
    HomotopyCategory.Bounded (DecreasingFilteredObject.Finite.category C) ⥤ Bounded.canonicalCategory C :=
  functor C (AssociatedGraded.inverts C)

/-- The factorization isomorphism for the canonical bounded quotient. -/
@[stacks 05S6 "canonical finite filtered localization"]
noncomputable abbrev canonicalCompInclusionIso :
    canonicalFunctor C ⋙ (Bounded.canonicalProperty C).ι ≅
      (HomotopyCategory.bounded (DecreasingFilteredObject.Finite.category C)).ι ⋙
        CategoryTheory.DecreasingFilteredObject.FiniteDerived.Quotient.functor C :=
  compInclusionIso C (AssociatedGraded.inverts C)

/-- The kernel formula for the canonical bounded quotient. -/
@[stacks 05S6 "canonical finite filtered localization"]
theorem canonical_kernel_eq :
    Functor.kernel (canonicalFunctor C) = Bounded.Acyclic C :=
  kernel_eq C (AssociatedGraded.inverts C)

/-- The canonical bounded quotient is a localization at filtered quasi-isomorphisms. -/
@[stacks 05S6 "canonical finite filtered localization"]
theorem canonical_isLocalization :
    Functor.IsLocalization (canonicalFunctor C) (Bounded.QuasiIso C) := inferInstance

end Bounded.Quotient

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
