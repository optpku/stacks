module

public import ReasLib.Algebra.Homology.HomotopyCategory.Limits
public import ReasLib.Algebra.Homology.HomologicalComplex.Colimit
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Coproducts in Derived Categories

This module owns the shape-generic coproduct API for derived categories.  Exact coproducts in
the ambient abelian category are preserved by localization, and Grothendieck abelian categories
supply the resulting derived coproducts for every available universe level.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe w v u uJ wB vB uB

namespace CategoryTheory.DerivedCategory.Coproduct

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
variable {J : Type uJ}

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- A family of complexes, viewed as one complex in the discrete functor category. -/
abbrev complexDiagram (K : J → CochainComplex A ℤ) : CochainComplex (Discrete J ⥤ A) ℤ where
  X i := Discrete.functor (fun j => (K j).X i)
  d i k := Discrete.natTrans (fun j => (K j.as).d i k)
  shape i k h := by ext j; exact (K j.as).shape i k h
  d_comp_d' i k l _ _ := by ext j; exact (K j.as).d_comp_d i k l

/-- A family of chain maps, viewed as a chain map of discrete diagrams. -/
abbrev complexDiagramMap {K L : J → CochainComplex A ℤ} (f : ∀ j, K j ⟶ L j) :
    complexDiagram K ⟶ complexDiagram L where
  f i := Discrete.natTrans (fun j => (f j.as).f i)
  comm' i k _ := by ext j; exact (f j.as).comm i k

/-- The canonical degreewise comparison of the coproduct complex. -/
def coproductDegreeIso [HasCoproductsOfShape J A] (K : J → CochainComplex A ℤ) (i : ℤ) :
    (∐ K).X i ≅ ∐ (fun j => (K j).X i) :=
  (HomotopyCategory.coproductEvalIsColimit (ComplexShape.up ℤ) J K i).coconePointUniqueUpToIso
    (coproductIsCoproduct (fun j => (K j).X i))

omit [HasDerivedCategory A] in
@[reassoc (attr := simp)]
theorem coproductDegreeIso_fac [HasCoproductsOfShape J A]
    (K : J → CochainComplex A ℤ) (i : ℤ) (j : J) :
    (Sigma.ι K j).f i ≫ (coproductDegreeIso K i).hom = Sigma.ι (fun j => (K j).X i) j :=
  (HomotopyCategory.coproductEvalIsColimit (ComplexShape.up ℤ) J K i).comp_coconePointUniqueUpToIso_hom
    (coproductIsCoproduct (fun j => (K j).X i)) (Discrete.mk j)

/-- The termwise coproduct is obtained by applying the exact coproduct functor to a complex
of discrete diagrams. -/
def coproductComplexIso [HasCoproductsOfShape J A] (K : J → CochainComplex A ℤ) :
    ∐ K ≅ ((colim : (Discrete J ⥤ A) ⥤ A).mapHomologicalComplex _).obj (complexDiagram K) :=
  HomologicalComplex.Hom.isoOfComponents (coproductDegreeIso K)
    (by
      intro i k h
      apply (HomotopyCategory.coproductEvalIsColimit (ComplexShape.up ℤ) J K i).hom_ext
      rintro ⟨j⟩
      change (Sigma.ι K j).f i ≫
          ((coproductDegreeIso K i).hom ≫ colim.map ((complexDiagram K).d i k)) =
        (Sigma.ι K j).f i ≫ ((∐ K).d i k ≫ (coproductDegreeIso K k).hom)
      rw [coproductDegreeIso_fac_assoc, (Sigma.ι K j).comm_assoc, coproductDegreeIso_fac]
      exact colimit.ι_map ((complexDiagram K).d i k) ⟨j⟩)

omit [HasDerivedCategory A] in
/-- The degreewise coproduct comparison commutes with maps of families. -/
theorem coproductComplexIso_naturality [HasCoproductsOfShape J A]
    {K L : J → CochainComplex A ℤ} (f : ∀ j, K j ⟶ L j) :
    Limits.Sigma.map f ≫ (coproductComplexIso L).hom =
      (coproductComplexIso K).hom ≫
        ((colim : (Discrete J ⥤ A) ⥤ A).mapHomologicalComplex _).map (complexDiagramMap f) := by
  apply HomologicalComplex.hom_ext
  intro i
  apply (HomotopyCategory.coproductEvalIsColimit (ComplexShape.up ℤ) J K i).hom_ext
  rintro ⟨j⟩
  change (Sigma.ι K j).f i ≫ ((Limits.Sigma.map f).f i ≫ (coproductDegreeIso L i).hom) =
    (Sigma.ι K j).f i ≫ ((coproductDegreeIso K i).hom ≫ colim.map ((complexDiagramMap f).f i))
  have hh : (Sigma.ι K j).f i ≫ (Limits.Sigma.map f).f i =
      (f j).f i ≫ (Sigma.ι L j).f i := HomologicalComplex.congr_hom (Sigma.ι_map f j) i
  rw [← Category.assoc, hh, Category.assoc, coproductDegreeIso_fac, coproductDegreeIso_fac_assoc]
  exact (colimit.ι_map ((complexDiagramMap f).f i) ⟨j⟩).symm

omit [HasDerivedCategory A] in
/-- Exactness of the coproduct functor preserves pointwise quasi-isomorphisms. -/
theorem complex_quasiIso_sigmaMap
    [HasCoproductsOfShape J A] [HasExactColimitsOfShape (Discrete J) A]
    {K L : J → CochainComplex A ℤ} (f : ∀ j, K j ⟶ L j)
    [∀ j, QuasiIso (f j)] : QuasiIso (Limits.Sigma.map f) := by
  haveI : QuasiIso (complexDiagramMap f) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro j
    change QuasiIso (f j.as)
    infer_instance
  letI : (colim : (Discrete J ⥤ A) ⥤ A).Additive :=
    Functor.additive_of_preserves_binary_products _
  haveI : QuasiIso (((colim : (Discrete J ⥤ A) ⥤ A).mapHomologicalComplex _).map
      (complexDiagramMap f)) := inferInstance
  rw [← quasiIso_iff_comp_right _ (coproductComplexIso L).hom, coproductComplexIso_naturality]
  infer_instance

omit [HasDerivedCategory A] in
/-- Exact coproducts preserve quasi-isomorphisms between homotopy classes. -/
theorem homotopy_quasiIso_sigmaMap
    [HasCoproductsOfShape J A] [HasExactColimitsOfShape (Discrete J) A]
    (K L : J → HomotopyCategory A (ComplexShape.up ℤ)) (s : ∀ j, K j ⟶ L j)
    (hs : ∀ j, HomotopyCategory.quasiIso A (ComplexShape.up ℤ) (s j)) :
    HomotopyCategory.quasiIso A (ComplexShape.up ℤ) (Limits.Sigma.map s) := by
  let Q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let k := fun j => (K j).as
  let l := fun j => (L j).as
  let f := fun j => (s j).out
  haveI (j : J) : QuasiIso (f j) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff (f j)).mp (by
      simpa only [f, HomotopyCategory.quotient_map_out] using hs j)
  have hsum : HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
      (Q.map (Limits.Sigma.map f)) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr (complex_quasiIso_sigmaMap f)
  have h : sigmaComparison Q k ≫ Q.map (Limits.Sigma.map f) =
      Limits.Sigma.map s ≫ sigmaComparison Q l := by
    apply Sigma.hom_ext
    intro j
    calc
      _ = Q.map (f j) ≫ Q.map (Sigma.ι l j) := by
        rw [ι_comp_sigmaComparison_assoc, ← Q.map_comp, Sigma.ι_map, Q.map_comp]
      _ = s j ≫ Q.map (Sigma.ι l j) := by
        rw [show Q.map (f j) = s j from HomotopyCategory.quotient_map_out _]
      _ = _ := by
        rw [Sigma.ι_map_assoc]
        exact congrArg (fun t => s j ≫ t) (ι_comp_sigmaComparison Q l j).symm
  intro i
  let H := HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) i
  haveI : IsIso (H.map (Q.map (Limits.Sigma.map f))) := hsum i
  haveI : IsIso (H.map (Limits.Sigma.map s) ≫ H.map (sigmaComparison Q l)) := by
    rw [← Functor.map_comp, ← h, Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right (H.map (Limits.Sigma.map s))
    (H.map (sigmaComparison Q l))

/-- The specified restriction map on Hom types, induced by the coproduct injections. -/
def homotopyHomRestriction [HasCoproductsOfShape J A]
    (K : J → HomotopyCategory A (ComplexShape.up ℤ)) (Y : DerivedCategory A) :
    ULift.{uJ} (DerivedCategory.Qh.obj (∐ K) ⟶ Y) ⟶
      (∀ j, DerivedCategory.Qh.obj (K j) ⟶ Y) :=
  TypeCat.ofHom (fun f j => DerivedCategory.Qh.map (Sigma.ι K j) ≫ f.down)

/-- The calculus of fractions and exactness of coproducts prove the universal Hom bijection.
Choices of roofs occur only in this proposition; the data below invert the specified map. -/
theorem homotopyHomRestriction_bijective
    [HasCoproductsOfShape J A] [HasExactColimitsOfShape (Discrete J) A]
    (K : J → HomotopyCategory A (ComplexShape.up ℤ)) (Y : DerivedCategory A) :
    Function.Bijective (homotopyHomRestriction K Y) := by
  let L := (DerivedCategory.Qh : _ ⥤ DerivedCategory A)
  let W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
  let e := L.objObjPreimageIso Y
  constructor
  · intro f g h
    apply ULift.ext
    apply sub_eq_zero.mp
    let z := f.down - g.down
    obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction L W (z ≫ e.inv)
    change z ≫ e.inv = L.map φ.f ≫ inv (L.map φ.s) at hφ
    have hzero (j : J) : L.map (Sigma.ι K j ≫ φ.f) = L.map 0 := by
      have hj : L.map (Sigma.ι K j) ≫ (z ≫ e.inv) = 0 := by
        dsimp [z]
        rw [← Category.assoc, Preadditive.comp_sub]
        have hh := congrFun h j
        change L.map (Sigma.ι K j) ≫ f.down = L.map (Sigma.ι K j) ≫ g.down at hh
        rw [hh, sub_self, Limits.zero_comp]
      haveI : IsIso (L.map φ.s) := Localization.inverts L W _ φ.hs
      rw [Functor.map_comp, Functor.map_zero]
      apply (cancel_mono (inv (L.map φ.s))).1
      simpa only [Category.assoc, Limits.zero_comp, ← hφ] using hj
    choose T s hs hz using
      fun j => (MorphismProperty.map_eq_iff_precomp L W _ _).mp (hzero j)
    haveI : IsIso (L.map (Limits.Sigma.map s)) :=
      Localization.inverts L W _ (homotopy_quasiIso_sigmaMap T K s hs)
    have heq : Limits.Sigma.map s ≫ φ.f = 0 := by
      apply Sigma.hom_ext
      intro j
      simpa only [Sigma.ι_map_assoc, Limits.comp_zero, Category.assoc] using hz j
    have hφzero : L.map φ.f = 0 := by
      apply (cancel_epi (L.map (Limits.Sigma.map s))).1
      rw [← Functor.map_comp, heq, Functor.map_zero, Limits.comp_zero]
    have hz : z ≫ e.inv = 0 := by
      simpa only [MorphismProperty.LeftFraction.map, hφzero, Limits.zero_comp] using hφ
    apply (cancel_mono e.inv).1
    simpa only [Limits.zero_comp] using hz
  · intro f
    let Y' := L.objPreimage Y
    have hf (j : J) := Localization.exists_rightFraction L W (f j ≫ e.inv)
    choose φ hφ using hf
    haveI : IsIso (L.map (Limits.Sigma.map (fun j => (φ j).s))) :=
      Localization.inverts L W _
        (homotopy_quasiIso_sigmaMap (fun j => (φ j).X') K (fun j => (φ j).s)
          (fun j => (φ j).hs))
    refine ⟨ULift.up (inv (L.map (Limits.Sigma.map (fun j => (φ j).s))) ≫
      L.map (Sigma.desc (fun j => (φ j).f)) ≫ e.hom), ?_⟩
    funext j
    change L.map (Sigma.ι K j) ≫
      (inv (L.map (Limits.Sigma.map (fun j => (φ j).s))) ≫
        L.map (Sigma.desc (fun j => (φ j).f)) ≫ e.hom) = f j
    haveI : IsIso (L.map (φ j).s) := Localization.inverts L W _ (φ j).hs
    apply (cancel_epi (L.map (φ j).s)).1
    calc
      _ = L.map (Sigma.ι (fun j => (φ j).X') j) ≫
          L.map (Sigma.desc (fun j => (φ j).f)) ≫ e.hom := by
        rw [← Category.assoc, ← Functor.map_comp,
          ← Sigma.ι_map (fun j => (φ j).s) j, Functor.map_comp]
        simp only [Category.assoc, IsIso.hom_inv_id_assoc]
      _ = L.map (φ j).f ≫ e.hom := by
        rw [← L.map_comp_assoc, Sigma.ι_desc]
      _ = _ := by
        have hh := (φ j).map_s_comp_map L (Localization.inverts L W)
        rw [← hφ j] at hh
        rw [← hh]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Invertibility of the specified restriction map, rather than a choice of colimit data. -/
theorem homotopyHomRestriction_isIso
    [HasCoproductsOfShape J A] [HasExactColimitsOfShape (Discrete J) A]
    (K : J → HomotopyCategory A (ComplexShape.up ℤ)) (Y : DerivedCategory A) :
    IsIso (homotopyHomRestriction K Y) :=
  (CategoryTheory.isIso_iff_bijective _).mpr (homotopyHomRestriction_bijective K Y)

/-- Descent is the unique inverse of the specified restriction map on Hom types. -/
def homotopyCofanIsColimit
    [HasCoproductsOfShape J A] [HasExactColimitsOfShape (Discrete J) A]
    (K : J → HomotopyCategory A (ComplexShape.up ℤ)) :
    IsColimit (Cofan.mk (DerivedCategory.Qh.obj (∐ K))
      (fun j => DerivedCategory.Qh.map (Sigma.ι K j))) := by
  letI (Y : DerivedCategory A) := homotopyHomRestriction_isIso K Y
  exact Cofan.IsColimit.mk _
    (fun s => ((asIso (homotopyHomRestriction K s.pt)).toEquiv.symm (fun j => s.inj j)).down)
    (by
      intro s j
      exact congrFun ((asIso (homotopyHomRestriction K s.pt)).toEquiv.apply_symm_apply
        (fun j => s.inj j)) j)
    (by
      intro s m hm
      have hh : homotopyHomRestriction K s.pt (ULift.up m) = (fun j => s.inj j) :=
        funext hm
      have he := (asIso (homotopyHomRestriction K s.pt)).toEquiv.symm_apply_apply
        (ULift.up m)
      change (asIso (homotopyHomRestriction K s.pt)).toEquiv.symm
        (homotopyHomRestriction K s.pt (ULift.up m)) = _ at he
      rw [hh] at he
      exact (congrArg ULift.down he).symm)

/-- The homotopy localization preserves exactly the coproducts used below. -/
instance qh_preservesCoproductsOfShape_of_exact
    [HasCoproductsOfShape J A] [HasExactColimitsOfShape (Discrete J) A] :
    PreservesColimitsOfShape (Discrete J) (DerivedCategory.Qh (C := A)) := by
  letI (K : J → HomotopyCategory A (ComplexShape.up ℤ)) :
      PreservesColimit (Discrete.functor K) DerivedCategory.Qh :=
    preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct K)
      ((isColimitMapCoconeCofanMkEquiv DerivedCategory.Qh K _).symm
        (homotopyCofanIsColimit K))
  exact preservesColimitsOfShape_of_discrete _


/-- Localization to the derived category preserves a coproduct of complexes whenever that
discrete coproduct is exact in the ambient abelian category. -/
@[stacks 0A5L]
instance q_preservesCoproduct_of_exact
    [HasCoproductsOfShape J A] [HasExactColimitsOfShape (Discrete J) A]
    (K : J → CochainComplex A ℤ) :
    PreservesColimit (Discrete.functor K) DerivedCategory.Q := by
  haveI : PreservesColimit (Discrete.functor K)
      (HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) :=
    comp_preservesColimit _ _
  exact preservesColimit_of_natIso _ (DerivedCategory.quotientCompQhIso A)

/-- A termwise coproduct of complexes realizes the coproduct of its images whenever the chosen
derived localization preserves that particular coproduct. Keeping preservation explicit makes
this data constructor independent of how preservation is proved. -/
@[stacks 0A5L, stacks 07D9 "termwise coproduct model"]
noncomputable def cofanIsColimit_of_termwise
    (K : J → CochainComplex A ℤ) [HasCoproduct K]
    [PreservesColimit (Discrete.functor K) DerivedCategory.Q] :
    IsColimit
      (Cofan.mk
        (DerivedCategory.Q.obj (∐ K))
        (fun j ↦ DerivedCategory.Q.map (Sigma.ι K j))) :=
  Limits.isColimitOfHasCoproductOfPreservesColimit DerivedCategory.Q K

/-- The discrete diagram of localized representative complexes is isomorphic to the prescribed
derived diagram. -/
@[stacks 0A5L]
noncomputable def modelDiagramIso
    (X : J → DerivedCategory A) (K : J → CochainComplex A ℤ)
    (eK : ∀ j, DerivedCategory.Q.obj (K j) ≅ X j) :
    Discrete.functor (fun j ↦ DerivedCategory.Q.obj (K j)) ≅ Discrete.functor X :=
  Discrete.natIso fun j ↦ eK j.as

/-- The cofan on a derived diagram obtained from a coproduct of chosen representative
complexes. -/
@[stacks 0A5L]
noncomputable def modelCofan
    (X : J → DerivedCategory A) (K : J → CochainComplex A ℤ)
    [HasCoproduct K] (eK : ∀ j, DerivedCategory.Q.obj (K j) ≅ X j) :
    Cofan X :=
  (Cocone.precompose (modelDiagramIso X K eK).inv).obj
    (Cofan.mk (DerivedCategory.Q.obj (∐ K))
      (fun j ↦ DerivedCategory.Q.map (Sigma.ι K j)))

/-- The inclusion of a chosen derived object into its representative-model cofan. -/
@[stacks 0A5L]
theorem modelCofan_inj
    (X : J → DerivedCategory A) (K : J → CochainComplex A ℤ)
    [HasCoproduct K] (eK : ∀ j, DerivedCategory.Q.obj (K j) ≅ X j) (j : J) :
    (modelCofan X K eK).inj j =
      (eK j).inv ≫ DerivedCategory.Q.map (Sigma.ι K j) := rfl

/-- A coproduct of representative complexes realizes the coproduct of their images in the
derived category whenever localization preserves that coproduct. -/
@[stacks 0A5L]
noncomputable def modelCofanIsColimit
    (X : J → DerivedCategory A) (K : J → CochainComplex A ℤ)
    [HasCoproduct K] [PreservesColimit (Discrete.functor K) DerivedCategory.Q]
    (eK : ∀ j, DerivedCategory.Q.obj (K j) ≅ X j) :
    IsColimit (modelCofan X K eK) :=
  (IsColimit.precomposeInvEquiv
    (modelDiagramIso X K eK)
    (Cofan.mk (DerivedCategory.Q.obj (∐ K))
      (fun j ↦ DerivedCategory.Q.map (Sigma.ι K j)))).invFun
    (Limits.isColimitOfHasCoproductOfPreservesColimit DerivedCategory.Q K)

/-- Exact coproducts of a prescribed discrete shape in an abelian category induce coproducts of
that shape in its derived category. -/
@[stacks 0A5L]
instance hasCoproductsOfShape_of_exact
    [HasCoproductsOfShape J A] [HasExactColimitsOfShape (Discrete J) A] :
    HasCoproductsOfShape J (DerivedCategory A) where
  has_colimit F := by
    let X := F.obj ∘ Discrete.mk
    let K := fun j => DerivedCategory.Q.objPreimage (X j)
    let eK := fun j => DerivedCategory.Q.objObjPreimageIso (X j)
    letI : HasColimit (Discrete.functor X) :=
      ⟨⟨⟨modelCofan X K eK, modelCofanIsColimit X K eK⟩⟩⟩
    exact hasColimit_of_iso (Discrete.natIsoFunctor (F := F))

/-- The representative already stored in an object of the standard localization.
No essential-surjectivity choice is needed in this model. -/
def standardRepresentative
    (X : @DerivedCategory A _ _ (HasDerivedCategory.standard A)) : CochainComplex A ℤ :=
  X.as.obj

omit [HasDerivedCategory A] in
/-- In the standard model the stored representative localizes back to the given object. -/
theorem standardRepresentative_obj
    (X : @DerivedCategory A _ _ (HasDerivedCategory.standard A)) :
    (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A)).obj
      (standardRepresentative X) = X := rfl

/-- The standard-model cofan uses the representatives stored in its inputs. -/
def standardCofan [HasCoproductsOfShape J A]
    (X : J → @DerivedCategory A _ _ (HasDerivedCategory.standard A)) : Cofan X := by
  letI := HasDerivedCategory.standard A
  exact modelCofan X (fun j => standardRepresentative (X j)) (fun _ => Iso.refl _)

/-- The explicit universal property of the standard-model cofan. -/
def standardCofanIsColimit
    [HasCoproductsOfShape J A] [HasExactColimitsOfShape (Discrete J) A]
    (X : J → @DerivedCategory A _ _ (HasDerivedCategory.standard A)) :
    IsColimit (standardCofan X) := by
  letI := HasDerivedCategory.standard A
  exact modelCofanIsColimit X (fun j => standardRepresentative (X j)) (fun _ => Iso.refl _)

omit [HasDerivedCategory A] in
/-- Coproduct existence in the standard model is witnessed by `standardCofan`.
This is the producer used for chaotic module sheaves. -/
theorem standardHasCoproductsOfShape
    [HasCoproductsOfShape J A] [HasExactColimitsOfShape (Discrete J) A] :
    HasCoproductsOfShape J (@DerivedCategory A _ _ (HasDerivedCategory.standard A)) where
  has_colimit F := by
    letI : HasColimit (Discrete.functor (F.obj ∘ Discrete.mk)) :=
      ⟨⟨⟨standardCofan _, standardCofanIsColimit _⟩⟩⟩
    exact hasColimit_of_iso (Discrete.natIsoFunctor (F := F))

/-- Descent out of a representative-model coproduct. -/
def modelDesc
    (X : J → DerivedCategory A) (K : J → CochainComplex A ℤ)
    [HasCoproduct K] [PreservesColimit (Discrete.functor K) DerivedCategory.Q]
    (eK : ∀ j, DerivedCategory.Q.obj (K j) ≅ X j)
    {Y : DerivedCategory A} (f : ∀ j, X j ⟶ Y) : (modelCofan X K eK).pt ⟶ Y :=
  (modelCofanIsColimit X K eK).desc (Cofan.mk Y f)

@[reassoc (attr := simp)]
theorem modelCofan_inj_desc
    (X : J → DerivedCategory A) (K : J → CochainComplex A ℤ)
    [HasCoproduct K] [PreservesColimit (Discrete.functor K) DerivedCategory.Q]
    (eK : ∀ j, DerivedCategory.Q.obj (K j) ≅ X j)
    {Y : DerivedCategory A} (f : ∀ j, X j ⟶ Y) (j : J) :
    (modelCofan X K eK).inj j ≫ modelDesc X K eK f = f j :=
  (modelCofanIsColimit X K eK).fac _ ⟨j⟩

/-- The representative-model descent map is determined by its injection equations. -/
theorem modelDesc_unique
    (X : J → DerivedCategory A) (K : J → CochainComplex A ℤ)
    [HasCoproduct K] [PreservesColimit (Discrete.functor K) DerivedCategory.Q]
    (eK : ∀ j, DerivedCategory.Q.obj (K j) ≅ X j)
    {Y : DerivedCategory A} (f : ∀ j, X j ⟶ Y) (g : (modelCofan X K eK).pt ⟶ Y)
    (hg : ∀ j, (modelCofan X K eK).inj j ≫ g = f j) :
    g = modelDesc X K eK f :=
  (modelCofanIsColimit X K eK).uniq (Cofan.mk Y f) g (fun j => hg j.as)

/-- For a family of actual chain maps, model descent is localization of their direct sum. -/
theorem modelDesc_Q_map
    (K : J → CochainComplex A ℤ) [HasCoproduct K]
    [PreservesColimit (Discrete.functor K) DerivedCategory.Q]
    {L : CochainComplex A ℤ} (f : ∀ j, K j ⟶ L) :
    modelDesc (fun j => DerivedCategory.Q.obj (K j)) K (fun _ => Iso.refl _)
      (fun j => DerivedCategory.Q.map (f j)) = DerivedCategory.Q.map (Sigma.desc f) := by
  symm
  apply modelDesc_unique
  intro j
  simp only [modelCofan_inj, Iso.refl_inv, Category.id_comp, ← Functor.map_comp,
    Sigma.ι_desc]

/-- An exact functor preserving the coefficient coproducts preserves the corresponding
derived coproducts. The proof uses the same representative cofan as the existence producer. -/
theorem exactFunctor_preservesCoproductsOfShape
    {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
    [HasCoproductsOfShape J A] [HasExactColimitsOfShape (Discrete J) A]
    [HasCoproductsOfShape J B] [HasExactColimitsOfShape (Discrete J) B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesColimitsOfShape (Discrete J) F] :
    PreservesColimitsOfShape (Discrete J) F.mapDerivedCategory := by
  let D := F.mapDerivedCategory
  haveI : PreservesColimitsOfShape (Discrete J) (DerivedCategory.Q (C := B)) :=
    preservesColimitsOfShape_of_discrete _
  haveI : PreservesColimitsOfShape (Discrete J) (F.mapHomologicalComplex (ComplexShape.up ℤ)) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ (fun i => by
      change PreservesColimitsOfShape (Discrete J)
        (HomologicalComplex.eval A (ComplexShape.up ℤ) i ⋙ F)
      infer_instance)
  haveI : PreservesColimitsOfShape (Discrete J) (DerivedCategory.Q ⋙ D) :=
    preservesColimitsOfShape_of_natIso F.mapDerivedCategoryFactors.symm
  letI (K : J → CochainComplex A ℤ) :
      PreservesColimit (Discrete.functor (fun j => DerivedCategory.Q.obj (K j))) D :=
    preservesColimit_of_preserves_colimit_cocone (cofanIsColimit_of_termwise K)
      ((isColimitMapCoconeCofanMkEquiv D _ _).symm
        (isColimitOfHasCoproductOfPreservesColimit (DerivedCategory.Q ⋙ D) K))
  letI (X : J → DerivedCategory A) : PreservesColimit (Discrete.functor X) D := by
    let K := fun j => DerivedCategory.Q.objPreimage (X j)
    exact preservesColimit_of_iso_diagram D
      (modelDiagramIso X K (fun j => DerivedCategory.Q.objObjPreimageIso (X j)))
  exact preservesColimitsOfShape_of_discrete _

/-- A Grothendieck abelian category has coproducts of every prescribed shape in its derived
category. -/
@[stacks 07D9 "derived coproducts"]
instance hasCoproductsOfShape_of_grothendieck
    [IsGrothendieckAbelian.{uJ} A] :
    HasCoproductsOfShape J (DerivedCategory A) :=
  hasCoproductsOfShape_of_exact

end CategoryTheory.DerivedCategory.Coproduct
