module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.CohomologicalDimension
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CohomologicalDimension
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Truncation
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Coefficients
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ChangeOfRings
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.InverseImage
public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.FilteredColimit
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Unbounded.RightDerived.Bounds
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.HigherDirectImage.ModuleFilteredColimit
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Injective
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Preservation
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.CategoryTheory.Quotient.LocallySmall
public import Mathlib.CategoryTheory.Localization.LocallySmall
public import Mathlib.GroupTheory.Torsion

/-!
# Coproducts of derived étale sections
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

-- Use the given coproduct shape before searching for specialized colimit instances.
attribute [local instance 1100] hasColimitOfHasColimitsOfShape
open CategoryTheory.Functor
open AlgebraicGeometry
open scoped GrothendieckTopologyDerivedSections
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [Functor.HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      (siteAbelianSectionsFunctor X.smallEtaleTopology (globalEtale X)))
    (HomologicalComplex.quasiIso
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (ComplexShape.up ℤ))]
variable {I : Type u}
variable (K : I → DerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))
variable [HasCoproductsOfShape I (DerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))]
variable [HasCoproductsOfShape I (DerivedCategory AddCommGrpCat.{u})]

/-- For a quasi-compact, quasi-separated scheme, derived étale sections commute with coproducts of
a uniformly bounded-below family of derived objects. -/
theorem etaleDerivedSections_preservesCoproduct (a : ℤ) (hK : ∀ i : I, (K i).IsGE a) :
    IsIso
      (sigmaComparison (siteAbelianSectionsDerived X.smallEtaleTopology (globalEtale X)) K) := sorry

/-- The homology map induced by the derived sections coproduct comparison is an isomorphism in
every integer degree. -/
theorem etaleDerivedSections_preservesCoproduct_homology
    (a : ℤ) (hK : ∀ i : I, (K i).IsGE a) (p : ℤ)
    [HasCoproductsOfShape I AddCommGrpCat.{u}] :
    IsIso
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} p).map
        (sigmaComparison (siteAbelianSectionsDerived X.smallEtaleTopology (globalEtale X)) K)) := by
  letI := etaleDerivedSections_preservesCoproduct K a hK
  infer_instance

end AlgebraicGeometry.Scheme.Etale

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}}

/-- For a quasi-compact, quasi-separated scheme with finite étale cohomological dimension and
positive coefficient modulus, derived étale global sections preserve coproducts. -/
theorem sections_preservesCoproducts_of_finiteCohomologicalDimension
    [CompactSpace X] [QuasiSeparatedSpace X] (n : ℕ) (hn : 0 < n)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (hcd : cohomologicalDimension X ≠ ⊤)
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
    [HasDerivedCategory (ModuleCat.{u} (ZMod n))]
    [((sheafSections X.smallEtaleTopology (ModuleCat.{u} (ZMod n))).obj
        (op (globalEtale X))).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((sheafSections X.smallEtaleTopology (ModuleCat.{u} (ZMod n))).obj
          (op (globalEtale X))))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (ComplexShape.up ℤ))]
    (I : Type u)
    [HasColimitsOfShape (Discrete I)
      (DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))))]
    [HasColimitsOfShape (Discrete I) (DerivedCategory (ModuleCat.{u} (ZMod n)))] :
    PreservesColimitsOfShape (Discrete I)
      (RightDerived.Cochain.functor
        ((sheafSections X.smallEtaleTopology (ModuleCat.{u} (ZMod n))).obj
          (op (globalEtale X)))) := sorry

/-! Termwise finite subsums used in the bounded-below coproduct calculation.
The indexing category includes the empty subset, so the construction also
applies to empty families. No representatives of derived objects are chosen. -/
namespace BoundedBelowCoproduct

open CoproductsFromFiniteFiltered

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

-- Prefer the degreewise colimit instances to searches through derived categories.
attribute [local instance 1200] HomologicalComplex.instHasColimitsOfShape
  HomologicalComplex.instHasFiniteColimits hasFiniteCoproducts_of_hasFiniteColimits
  hasColimitsOfShape_discrete
  DerivedCategory.Coproduct.hasCoproductsOfShape_of_exact
  DerivedCategory.Coproduct.q_preservesCoproduct_of_exact

universe vA uA uI

variable {A : Type uA} [Category.{vA} A] [Abelian A] {I : Type uI}

/-- A common cohomological lower bound admits representatives with the same
termwise lower bound. Good truncation of localization representatives supplies
the models; the mapped truncation projections give their specified isomorphisms.
No coproduct, exactness, or Grothendieck hypothesis is needed. -/
theorem exists_commonLowerBound_representatives [HasDerivedCategory A]
    (K : I → DerivedCategory A) (a : ℤ) (hK : ∀ i, (K i).IsGE a) :
    ∃ L : I → CochainComplex A ℤ,
      (∀ i, (L i).IsStrictlyGE a) ∧ Nonempty (∀ i, DerivedCategory.Q.obj (L i) ≅ K i) := by
  classical
  let Q := DerivedCategory.Q (C := A)
  let L := fun i => (Q.objPreimage (K i)).truncGE a
  have hL : ∀ i, (L i).IsStrictlyGE a := fun i => inferInstance
  letI (i : I) : QuasiIso ((Q.objPreimage (K i)).πTruncGE a) := by
    haveI := hK i
    haveI : (Q.obj (Q.objPreimage (K i))).IsGE a :=
      DerivedCategory.TStructure.t.isGE_of_iso (Q.objObjPreimageIso (K i)).symm a
    haveI : (Q.objPreimage (K i)).IsGE a :=
      (DerivedCategory.isGE_Q_obj_iff _ _).mp inferInstance
    infer_instance
  exact ⟨L, hL, ⟨fun i =>
    (asIso (Q.map ((Q.objPreimage (K i)).πTruncGE a))).symm ≪≫ Q.objObjPreimageIso (K i)⟩⟩

/-- The canonical diagram of finite termwise subsums of a family of complexes. -/
abbrev finiteSubsumDiagram (L : I → CochainComplex A ℤ) :
    Finset (Discrete I) ⥤ CochainComplex A ℤ :=
  liftToFinsetObj (Discrete.functor L)

/-- A coproduct of complexes with a common termwise lower bound retains that
same bound; exactness of coproducts is not needed for this termwise statement. -/
theorem coproduct_isStrictlyGE [HasCoproductsOfShape I A]
    (L : I → CochainComplex A ℤ) (a : ℤ)
    (hL : ∀ i, (L i).IsStrictlyGE a) : (∐ L).IsStrictlyGE a := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro p hp
  apply (isColimitOfPreserves (HomologicalComplex.eval A (ComplexShape.up ℤ) p)
    (coproductIsCoproduct L)).isZero_pt
  apply Functor.isZero
  intro i
  letI := hL i.as
  exact (L i.as).isZero_of_isStrictlyGE a p hp

/-- Every finite subsum retains the given common lower bound, including the
empty subsum. -/
theorem finiteSubsumDiagram_isStrictlyGE
    (L : I → CochainComplex A ℤ) (a : ℤ)
    (hL : ∀ i, (L i).IsStrictlyGE a) (s : Finset (Discrete I)) :
    ((finiteSubsumDiagram L).obj s).IsStrictlyGE a := by
  classical
  exact coproduct_isStrictlyGE (fun i : s => L i.val.as) a (fun i => hL i.val.as)

variable [HasCoproductsOfShape I A]
variable [HasColimitsOfShape (Finset (Discrete I)) A]

/-- The termwise coproduct is the filtered colimit of its finite subsums,
with the actual coproduct injections as cocone legs. -/
def finiteSubsumCoconeIsColimit (L : I → CochainComplex A ℤ) :
    IsColimit (finiteSubcoproductsCocone L) :=
  isColimitFiniteSubproductsCocone L

/-- The colimit identification is induced by the canonical finite-subsums
cocone, rather than an unspecified isomorphism. -/
def finiteSubsumColimitIso (L : I → CochainComplex A ℤ) :
    colimit (finiteSubsumDiagram L) ≅ ∐ L :=
  (colimit.isColimit (finiteSubsumDiagram L)).coconePointUniqueUpToIso
    (finiteSubsumCoconeIsColimit L)

/-- The colimit identification carries each finite-subsum injection to the
sum of the specified coproduct injections. -/
@[reassoc]
theorem finiteSubsumColimitIso_ι (L : I → CochainComplex A ℤ)
    (s : Finset (Discrete I)) :
    colimit.ι (finiteSubsumDiagram L) s ≫ (finiteSubsumColimitIso L).hom =
      Sigma.desc (fun i : s => Sigma.ι L i.val.as) :=
  (colimit.isColimit (finiteSubsumDiagram L)).comp_coconePointUniqueUpToIso_hom
    (finiteSubsumCoconeIsColimit L) s

omit [HasCoproductsOfShape I A] in
/-- The filtered-colimit complex also has the same termwise lower bound. -/
theorem finiteSubsumColimit_isStrictlyGE (L : I → CochainComplex A ℤ)
    (a : ℤ) (hL : ∀ i, (L i).IsStrictlyGE a) :
    (colimit (finiteSubsumDiagram L)).IsStrictlyGE a := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro p hp
  apply (isColimitOfPreserves (HomologicalComplex.eval A (ComplexShape.up ℤ) p)
    (colimit.isColimit (finiteSubsumDiagram L))).isZero_pt
  apply Functor.isZero
  intro s
  letI := finiteSubsumDiagram_isStrictlyGE L a hL s
  exact ((finiteSubsumDiagram L).obj s).isZero_of_isStrictlyGE a p hp

/-- Localization identifies this explicit termwise model with the derived
coproduct. The inverse here is only the inverse of the specified localization
coproduct comparison, whose invertibility follows from exact coproducts. -/
def localizedFiniteSubsumColimitIso [HasDerivedCategory A]
    [HasExactColimitsOfShape (Discrete I) A] (L : I → CochainComplex A ℤ) :
    DerivedCategory.Q.obj (colimit (finiteSubsumDiagram L)) ≅
      ∐ (fun i => DerivedCategory.Q.obj (L i)) :=
  DerivedCategory.Q.mapIso (finiteSubsumColimitIso L) ≪≫
    (asIso (sigmaComparison DerivedCategory.Q L)).symm

/-- Each derived coproduct injection is the localization of the corresponding
injection into the explicit finite-subsum colimit model. -/
@[reassoc]
theorem ι_localizedFiniteSubsumColimitIso_inv [HasDerivedCategory A]
    [HasExactColimitsOfShape (Discrete I) A] (L : I → CochainComplex A ℤ) (i : I) :
    Sigma.ι (fun j => DerivedCategory.Q.obj (L j)) i ≫
        (localizedFiniteSubsumColimitIso L).inv =
      DerivedCategory.Q.map (Sigma.ι L i ≫ (finiteSubsumColimitIso L).inv) := by
  change Sigma.ι (fun j => DerivedCategory.Q.obj (L j)) i ≫
      (sigmaComparison DerivedCategory.Q L ≫
        DerivedCategory.Q.map (finiteSubsumColimitIso L).inv) = _
  rw [ι_comp_sigmaComparison_assoc, ← DerivedCategory.Q.map_comp]

section Comparison

variable {B : Type*} [Category B] [Abelian B]
variable [HasColimitsOfShape (Finset (Discrete I)) B] [HasCoproductsOfShape I B]

/-- Finite coproduct comparisons give a natural map on the actual finite-subsum
 diagrams; each component is the specified `sigmaComparison`. -/
def finiteSubsumComparison (H : CochainComplex A ℤ ⥤ B)
    (L : I → CochainComplex A ℤ) :
    liftToFinsetObj (Discrete.functor (fun i => H.obj (L i))) ⟶
      finiteSubsumDiagram L ⋙ H where
  app s := sigmaComparison H (fun i : s => L i.val.as)
  naturality {s t} h := by
    apply Sigma.hom_ext
    intro i
    change Sigma.ι (fun j : s => H.obj (L j.val.as)) i ≫
        (Sigma.desc (fun j : s =>
          Sigma.ι (fun k : t => H.obj (L k.val.as)) ⟨j.val, h.down.down j.property⟩) ≫
            sigmaComparison H (fun k : t => L k.val.as)) =
      Sigma.ι (fun j : s => H.obj (L j.val.as)) i ≫
        (sigmaComparison H (fun j : s => L j.val.as) ≫
          H.map (Sigma.desc (fun j : s =>
            Sigma.ι (fun k : t => L k.val.as) ⟨j.val, h.down.down j.property⟩)))
    rw [Sigma.ι_desc_assoc, ι_comp_sigmaComparison,
      ι_comp_sigmaComparison_assoc, ← H.map_comp, Sigma.ι_desc]

/-- The finite-subsum calculation identifies the resulting map with the
specified coproduct comparison, by checking the original injections. -/
theorem finiteSubsumComparison_fac (H : CochainComplex A ℤ ⥤ B)
    (L : I → CochainComplex A ℤ) :
    colimMap (finiteSubsumComparison H L) ≫
        colimit.post (finiteSubsumDiagram L) H ≫ H.map (finiteSubsumColimitIso L).hom =
      colimit.desc (liftToFinsetObj (Discrete.functor (fun i => H.obj (L i))))
          (finiteSubcoproductsCocone (fun i => H.obj (L i))) ≫ sigmaComparison H L := by
  apply colimit.hom_ext
  intro s
  rw [ι_colimMap_assoc, colimit.ι_post_assoc, colimit.ι_desc_assoc]
  apply Sigma.hom_ext
  intro i
  change Sigma.ι (fun j : s => H.obj (L j.val.as)) i ≫
        (sigmaComparison H (fun j : s => L j.val.as) ≫
          H.map (colimit.ι (finiteSubsumDiagram L) s) ≫
            H.map (finiteSubsumColimitIso L).hom) =
      Sigma.ι (fun j : s => H.obj (L j.val.as)) i ≫
        (Sigma.desc (fun j : s => Sigma.ι (fun k => H.obj (L k)) j.val.as) ≫
          sigmaComparison H L)
  rw [ι_comp_sigmaComparison_assoc, ← H.map_comp, ← H.map_comp,
    finiteSubsumColimitIso_ι, Sigma.ι_desc, Sigma.ι_desc_assoc, ι_comp_sigmaComparison]

/-- Preservation of the filtered colimit of finite subsums, together with
finite coproduct preservation, computes the original coproduct comparison. -/
theorem sigmaComparison_isIso_of_finiteSubsumComparison
    (H : CochainComplex A ℤ ⥤ B) [H.Additive]
    (L : I → CochainComplex A ℤ)
    (hH : IsIso (colimit.post (finiteSubsumDiagram L) H)) :
    IsIso (sigmaComparison H L) := by
  letI := hH
  haveI (s : Finset (Discrete I)) : IsIso ((finiteSubsumComparison H L).app s) := by
    change IsIso (sigmaComparison H (fun i : s => L i.val.as))
    infer_instance
  haveI : IsIso (finiteSubsumComparison H L) := NatIso.isIso_of_isIso_app _
  have hcalc : IsIso (colimMap (finiteSubsumComparison H L) ≫
      colimit.post (finiteSubsumDiagram L) H ≫ H.map (finiteSubsumColimitIso L).hom) :=
    inferInstance
  haveI : IsIso (colimit.desc
      (liftToFinsetObj (Discrete.functor (fun i => H.obj (L i))))
      (finiteSubcoproductsCocone (fun i => H.obj (L i)))) := by
    change IsIso (((colimit.isColimit _).coconePointUniqueUpToIso
      (isColimitFiniteSubproductsCocone (fun i => H.obj (L i)))).hom)
    infer_instance
  rw [finiteSubsumComparison_fac] at hcalc
  letI := hcalc
  exact IsIso.of_isIso_comp_left
    (colimit.desc (liftToFinsetObj (Discrete.functor (fun i => H.obj (L i))))
      (finiteSubcoproductsCocone (fun i => H.obj (L i)))) (sigmaComparison H L)

/-- Joint conservativity of homology turns the finite-subsum calculations
on complexes into invertibility of the specified derived comparison. -/
theorem derived_sigmaComparison_isIso_of_finiteSubsumComparison
    [HasDerivedCategory A] [HasDerivedCategory B]
    [HasExactColimitsOfShape (Discrete I) A]
    [HasExactColimitsOfShape (Discrete I) B]
    (R : DerivedCategory A ⥤ DerivedCategory B)
    [∀ p : ℤ, (DerivedCategory.Q ⋙ R ⋙ DerivedCategory.homologyFunctor B p).Additive]
    (L : I → CochainComplex A ℤ)
    (hH : ∀ p : ℤ, IsIso (colimit.post (finiteSubsumDiagram L)
      (DerivedCategory.Q ⋙ R ⋙ DerivedCategory.homologyFunctor B p))) :
    IsIso (sigmaComparison R (fun i => DerivedCategory.Q.obj (L i))) := by
  rw [DerivedCategory.isIso_iff]
  intro p
  let H := DerivedCategory.homologyFunctor B p
  let Q := DerivedCategory.Q (C := A)
  have hSigma := sigmaComparison_isIso_of_finiteSubsumComparison
    (Q ⋙ R ⋙ H) L (hH p)
  have hfac : sigmaComparison (Q ⋙ R ⋙ H) L =
      sigmaComparison H (fun i => R.obj (Q.obj (L i))) ≫
        H.map (sigmaComparison R (fun i => Q.obj (L i))) ≫
          H.map (R.map (sigmaComparison Q L)) := by
    apply Sigma.hom_ext
    intro i
    rw [ι_comp_sigmaComparison]
    change H.map (R.map (Q.map (Sigma.ι L i))) =
      Sigma.ι (fun i => H.obj (R.obj (Q.obj (L i)))) i ≫
        sigmaComparison H (fun i => R.obj (Q.obj (L i))) ≫
          H.map (sigmaComparison R (fun i => Q.obj (L i))) ≫
            H.map (R.map (sigmaComparison Q L))
    rw [ι_comp_sigmaComparison_assoc, ← H.map_comp_assoc,
      ι_comp_sigmaComparison, ← H.map_comp, ← R.map_comp, ι_comp_sigmaComparison]
  haveI : IsIso (sigmaComparison H (fun i => R.obj (Q.obj (L i))) ≫
      H.map (sigmaComparison R (fun i => Q.obj (L i))) ≫
        H.map (R.map (sigmaComparison Q L))) := by
    rw [← hfac]
    exact hSigma
  haveI : IsIso (H.map (sigmaComparison R (fun i => Q.obj (L i))) ≫
      H.map (R.map (sigmaComparison Q L))) :=
    IsIso.of_isIso_comp_left (sigmaComparison H (fun i => R.obj (Q.obj (L i)))) _
  exact IsIso.of_isIso_comp_right
    (H.map (sigmaComparison R (fun i => Q.obj (L i))))
    (H.map (R.map (sigmaComparison Q L)))

end Comparison

section LowerBound

universe wG

variable {B : Type*} [Category B] [Abelian B]
variable [HasDerivedCategory A] [HasDerivedCategory B] [IsGrothendieckAbelian.{wG} A]

omit [HasCoproductsOfShape I A] [HasColimitsOfShape (Finset (Discrete I)) A] in
/-- Source-defined right derivation preserves lower bounds independently of
the two universes chosen for the source and target derived categories. -/
theorem cochainFunctor_preservesLowerBounds
    (F : A ⥤ B) [F.Additive]
    [Functor.HasRightDerivedFunctor (RightDerived.Cochain.toDerived F)
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))]
    [Functor.RightDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (E : DerivedCategory A) (a : ℤ) (hE : E.IsGE a) :
    ((RightDerived.Cochain.functor F).obj E).IsGE a := by
  let R := RightDerived.Cochain.functor F
  let η := RightDerived.Cochain.homotopyUnit F
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A) E
  haveI := hE
  haveI : (DerivedCategory.Q.obj K).IsGE a :=
    DerivedCategory.TStructure.t.isGE_of_iso e.symm a
  have hK : K.IsGE a := (DerivedCategory.isGE_Q_obj_iff K a).mp inferInstance
  let W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
  let Qh : HomotopyCategory A (ComplexShape.up ℤ) ⥤ DerivedCategory A := DerivedCategory.Qh
  let eloc := Localization.compUniqFunctor W.Q Qh W
  let M := (Localization.uniq W.Q Qh W).functor
  let β : Functor.Homotopy.toDerived F ⟶ W.Q ⋙ (M ⋙ R) :=
    η ≫ Functor.whiskerRight eloc.inv R ≫ (Functor.associator W.Q M R).hom
  letI : R.IsLeftKanExtension η :=
    Functor.IsRightDerivedFunctor.isLeftKanExtension R η W
  letI : (M ⋙ R).IsLeftKanExtension β :=
    (Functor.isLeftKanExtension_iff_postcomp₁ M eloc η).mp inferInstance
  letI : (M ⋙ R).IsRightDerivedFunctor β W :=
    (Functor.isRightDerivedFunctor_iff_isLeftKanExtension (M ⋙ R) β W).mpr inferInstance
  let qK := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K
  haveI := RightDerived.Value.isGE F K a hK
  let eK : R.obj (DerivedCategory.Q.obj K) ≅
      RightDerived.Value.obj (Functor.Homotopy.toDerived F) W qK :=
    (R.mapIso ((DerivedCategory.quotientCompQhIso A).app K)).symm ≪≫
      (R.mapIso (eloc.app qK)).symm ≪≫
        RightDerived.Value.modelIso (Functor.Homotopy.toDerived F) W (M ⋙ R) β qK
  haveI : (R.obj (DerivedCategory.Q.obj K)).IsGE a :=
    DerivedCategory.TStructure.t.isGE_of_iso eK.symm a
  exact DerivedCategory.TStructure.t.isGE_of_iso (R.mapIso e) a

end LowerBound

/-- K-injective replacements identify derived morphisms with homotopy
classes of actual cochain maps, hence retain the Grothendieck Hom universe. -/
theorem derivedCategory_locallySmall [hGroth : IsGrothendieckAbelian.{uI} A]
    [HasDerivedCategory A] : LocallySmall.{uI} (DerivedCategory A) := by
  constructor
  intro E F
  let Q := DerivedCategory.Q (C := A)
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let K := Q.objPreimage E
  let L := (CochainComplex.KInjectiveResolution.Construction.replacement.{uI} A).obj
    (Q.objPreimage F)
  letI : L.IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective A _
  let η := (CochainComplex.KInjectiveResolution.Construction.augmentation.{uI} A).app
    (Q.objPreimage F)
  letI : QuasiIso η :=
    CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso A _
  let eK := (DerivedCategory.quotientCompQhIso A).app K ≪≫ Q.objObjPreimageIso E
  let eL := (DerivedCategory.quotientCompQhIso A).app L ≪≫
    (asIso (Q.map η)).symm ≪≫ Q.objObjPreimageIso F
  let hloc : LocallySmall.{uI} A :=
    @IsGrothendieckAbelian.locallySmall A _ _ hGroth
  letI : LocallySmall.{uI} (CochainComplex A ℤ) :=
    @HomologicalComplex.locallySmall A _ ℤ (ComplexShape.up ℤ) _
      hloc (inferInstance : Small.{uI} ℤ)
  haveI : Small.{uI} (q.obj K ⟶ q.obj L) :=
    small_of_surjective (show Function.Surjective
      (q.map : (K ⟶ L) → (q.obj K ⟶ q.obj L)) from
        (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_surjective)
  let H := DerivedCategory.Qh (C := A)
  haveI hsmallHom : Small.{uI} (H.obj (q.obj K) ⟶ H.obj (q.obj L)) :=
    small_of_surjective (show Function.Surjective
      (H.map : (q.obj K ⟶ q.obj L) → (H.obj (q.obj K) ⟶ H.obj (q.obj L))) from
        (CochainComplex.IsKInjective.Qh_map_bijective (q.obj K) L).surjective)
  exact @small_of_injective.{uI} (E ⟶ F) (H.obj (q.obj K) ⟶ H.obj (q.obj L))
    hsmallHom (Iso.homCongr eK eL).symm (Iso.homCongr eK eL).symm.injective

/-- A specified small-Hom localization, obtained by shrinking the morphisms
of the standard derived category. Its smallness is proved using the actual
K-injective replacements, rather than assumed as localization data. -/
@[implicit_reducible]
def smallDerivedCategory [IsGrothendieckAbelian.{uI} A] : HasDerivedCategory.{uI} A := by
  letI := HasDerivedCategory.standard A
  letI := (derivedCategory_locallySmall (A := A) : LocallySmall.{uI} (DerivedCategory A))
  exact (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).hasLocalizationOfLocallySmall
    DerivedCategory.Q

section Transport

universe κ w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

set_option backward.isDefEq.respectTransparency false in
/-- Transport coproduct preservation between specified derived models along
exact equivalences of the underlying abelian categories. The comparison is
computed on the same actual K-injective models. -/
theorem rightDerived_preservesCoproducts_of_equivalence
    {A₁ : Type u₁} [Category.{v₁} A₁] [Abelian A₁]
    {A₂ : Type u₂} [Category.{v₂} A₂] [Abelian A₂]
    {A₃ : Type u₃} [Category.{v₃} A₃] [Abelian A₃]
    {A₄ : Type u₄} [Category.{v₄} A₄] [Abelian A₄]
    [hA₁ : HasDerivedCategory.{w₁} A₁] [hA₂ : HasDerivedCategory.{w₂} A₂]
    [hA₃ : HasDerivedCategory.{w₃} A₃] [hA₄ : HasDerivedCategory.{w₄} A₄]
    [IsGrothendieckAbelian.{κ} A₁] [IsGrothendieckAbelian.{κ} A₃]
    (F : A₁ ⥤ A₂) [F.Additive] (G : A₃ ⥤ A₄) [G.Additive]
    [hRF : HasRightDerivedFunctor (RightDerived.Cochain.toDerived F)
      (HomologicalComplex.quasiIso A₁ (ComplexShape.up ℤ))]
    [hRG : HasRightDerivedFunctor (RightDerived.Cochain.toDerived G)
      (HomologicalComplex.quasiIso A₃ (ComplexShape.up ℤ))]
    (e : A₁ ≌ A₃) (e' : A₂ ≌ A₄)
    [e.functor.Additive] [e'.functor.Additive]
    (ordinary : F ⋙ e'.functor ≅ e.functor ⋙ G) (I : Type uI)
    (hG : PreservesColimitsOfShape (Discrete I) (RightDerived.Cochain.functor G)) :
    PreservesColimitsOfShape (Discrete I) (RightDerived.Cochain.functor F) := by
  let E := e.functor.mapDerivedCategory
  let E' := e'.functor.mapDerivedCategory
  letI : E.IsEquivalence := e.mapDerivedCategory.isEquivalence_functor
  letI : E'.IsEquivalence := e'.mapDerivedCategory.isEquivalence_functor
  letI : e.symm.inverse.Additive := inferInstanceAs e.functor.Additive
  letI : HasRightDerivedFunctor (RightDerived.Cochain.toDerived (e.functor ⋙ G))
      (HomologicalComplex.quasiIso A₁ (ComplexShape.up ℤ)) :=
    KInjectiveModel.hasRightDerived.{κ} (e.functor ⋙ G)
  let comparison : RightDerived.Cochain.functor F ⋙ E' ≅
      E ⋙ RightDerived.Cochain.functor G :=
    isoWhiskerRight (KInjectiveModel.totalRightDerivedIso.{κ} F).symm E' ≪≫
      KInjectiveModel.postcomposeIso.{κ} F e'.functor ≪≫
      KInjectiveModel.mapIso.{κ} (F ⋙ e'.functor) ordinary ≪≫
      KInjectiveModel.totalRightDerivedIso.{κ} (e.functor ⋙ G) ≪≫
      (RightDerived.Cochain.ExactFirst.isoOfPreservesKInjectives
        (ExactFunctor.of e.functor) G (fun L hL => by
          letI := hL
          exact CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint L
            e.symm.toAdjunction
            (Adjunction.exactLeftAdjoint e.symm.toAdjunction).property)).symm
  letI := hG
  letI : PreservesColimitsOfShape (Discrete I)
      (RightDerived.Cochain.functor F ⋙ E') :=
    preservesColimitsOfShape_of_natIso comparison.symm
  exact preservesColimitsOfShape_of_reflects_of_preserves
    (RightDerived.Cochain.functor F) E'

end Transport

end BoundedBelowCoproduct

/-- Continuous module pushforward with an independent coefficient universe.
The existing same-universe interface is unchanged. -/
def etaleModulePushforwardOfCoefficients {X Y : Scheme.{u}} (f : X ⟶ Y)
    (R : Type*) [Ring R] :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} R) ⥤
      Sheaf Y.smallEtaleTopology (ModuleCat.{u} R) :=
  (smallEtalePullback f).sheafPushforwardContinuous
    (ModuleCat.{u} R) Y.smallEtaleTopology X.smallEtaleTopology

instance etaleModulePushforwardOfCoefficients_additive {X Y : Scheme.{u}} (f : X ⟶ Y)
    (R : Type*) [Ring R] : (etaleModulePushforwardOfCoefficients f R).Additive where
  map_add {F G α β} := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    rfl

/-- The independent-universe certificate also applies to the native
continuous-pushforward spelling used by the finite-dimension interface. -/
instance (priority := 1200) etaleModulePushforwardOfCoefficients_continuous_additive
    {X Y : Scheme.{u}} (f : X ⟶ Y) (R : Type*) [Ring R] :
    ((smallEtalePullback f).sheafPushforwardContinuous
      (ModuleCat.{u} R) Y.smallEtaleTopology X.smallEtaleTopology).Additive :=
  etaleModulePushforwardOfCoefficients_additive f R

/-- Lifting a small coefficient ring leaves module carriers unchanged.
Both directions are the actual sectionwise restrictions of scalars. -/
def etaleSmallCoefficientLift (X : Scheme.{u}) (R : Type) [Ring R] :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} R) ≌
      Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} R)) := by
  let e := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u}
    (ULift.ringEquiv : ULift.{u} R ≃+* R)
  letI : X.smallEtaleTopology.HasSheafCompose e.functor :=
    @hasSheafCompose_of_preservesLimitsOfSize _ _ _ _ _ _ X.smallEtaleTopology
      e.functor e.symm.toAdjunction.rightAdjoint_preservesLimits
  letI : X.smallEtaleTopology.HasSheafCompose e.inverse :=
    @hasSheafCompose_of_preservesLimitsOfSize _ _ _ _ _ _ X.smallEtaleTopology
      e.inverse e.toAdjunction.rightAdjoint_preservesLimits
  exact
    { functor := sheafCompose X.smallEtaleTopology e.functor
      inverse := sheafCompose X.smallEtaleTopology e.inverse
      unitIso := NatIso.ofComponents
        (fun F ↦ ObjectProperty.isoMk _ (isoWhiskerLeft F.obj e.unitIso))
        (by
          intro F G α
          apply ObjectProperty.hom_ext
          apply NatTrans.ext
          funext U
          exact e.unitIso.hom.naturality (α.hom.app U))
      counitIso := NatIso.ofComponents
        (fun F ↦ ObjectProperty.isoMk _ (isoWhiskerLeft F.obj e.counitIso))
        (by
          intro F G α
          apply ObjectProperty.hom_ext
          apply NatTrans.ext
          funext U
          exact e.counitIso.hom.naturality (α.hom.app U))
      functor_unitIso_comp F := by
        apply ObjectProperty.hom_ext
        apply NatTrans.ext
        funext U
        exact e.functor_unit_comp (F.obj.obj U) }

instance etaleSmallCoefficientLift_functor_additive (X : Scheme.{u}) (R : Type) [Ring R] :
    (etaleSmallCoefficientLift X R).functor.Additive where
  map_add {F G α β} := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext V
    rfl

instance etaleSmallCoefficientLift_inverse_additive (X : Scheme.{u}) (R : Type) [Ring R] :
    (etaleSmallCoefficientLift X R).inverse.Additive where
  map_add {F G α β} := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext V
    rfl

section ModulePushforward

attribute [local instance 1200] HomologicalComplex.instHasColimitsOfShape
  HomologicalComplex.instHasFiniteColimits hasFiniteCoproducts_of_hasFiniteColimits
  hasColimitsOfShape_discrete
  DerivedCategory.Coproduct.hasCoproductsOfShape_of_exact
  DerivedCategory.Coproduct.q_preservesCoproduct_of_exact

variable {S T : Scheme.{u}} (f : S ⟶ T) {Λ : Type u} [CommRing Λ]
variable [HasSheafify S.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : S.Etale,
  HasWeakSheafify (S.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasSheafify T.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : T.Etale,
  HasWeakSheafify (T.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [((smallEtalePullback f).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) T.smallEtaleTopology S.smallEtaleTopology).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback f).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) T.smallEtaleTopology S.smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))]

omit [HasSheafify S.smallEtaleTopology (ModuleCat.{u} Λ)]
  [∀ U : S.Etale, HasWeakSheafify (S.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
  [HasDerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))]
  [HasSheafify T.smallEtaleTopology (ModuleCat.{u} Λ)]
  [∀ U : T.Etale, HasWeakSheafify (T.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
  [HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      ((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ) T.smallEtaleTopology S.smallEtaleTopology))
    (HomologicalComplex.quasiIso
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))] in
/-- The actual module pushforward has source-defined derived values. The
specified K-injective replacement supplies the denominator; targetwise full
faithfulness proves the terminal-identity computation criterion. -/
theorem etaleModulePushforward_everywhereDefined :
    Functor.RightDerived.EverywhereDefined
      (Functor.Homotopy.toDerived ((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ) T.smallEtaleTopology S.smallEtaleTopology))
      (HomotopyCategory.quasiIso
        (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ)) := by
  let A := Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)
  haveI : IsGrothendieckAbelian.{u} A :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology S (ModuleCat.{u} Λ)
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
  let M := CochainComplex.KInjectiveResolution.Construction.replacement.{u} A
  apply Functor.RightDerived.EverywhereDefined.of_exists_computesAt
  intro K
  obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  letI := CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective A L
  refine ⟨q.obj (M.obj L),
    q.map ((CochainComplex.KInjectiveResolution.Construction.augmentation.{u} A).app L),
    ?_, ?_⟩
  · exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
      (CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso A L)
  · exact Functor.RightDerived.IdentityDenominator.computesAt
      (CochainComplex.IsKInjective.fullyFaithfulTo W.Q (M.obj L))

omit [∀ U : S.Etale, HasWeakSheafify (S.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
  [∀ U : T.Etale, HasWeakSheafify (T.smallEtaleTopology.over U) (ModuleCat.{u} Λ)] in
/-- The finite-subsum filtered-colimit comparison for the actual derived
pushforward. The structural assumptions concern that functor itself; the
geometric input is the existing ordinary higher-direct-image comparison. -/
theorem etaleDerivedModulePushforward_finiteSubsumComparison
    [QuasiCompact f] [QuasiSeparated f]
    [(RightDerived.Cochain.functor
      ((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ) T.smallEtaleTopology S.smallEtaleTopology)).CommShift ℤ]
    [(RightDerived.Cochain.functor
      ((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ) T.smallEtaleTopology S.smallEtaleTopology)).IsTriangulated]
    (hlower : RightDerived.Cochain.PreservesDerivedLowerBounds
      ((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ) T.smallEtaleTopology S.smallEtaleTopology))
    {I : Type u} (L : I → CochainComplex (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (a : ℤ) (hL : ∀ i, (L i).IsStrictlyGE a) (p : ℤ) :
    IsIso (colimit.post (BoundedBelowCoproduct.finiteSubsumDiagram L)
      (RightDerived.Cochain.homology
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ) T.smallEtaleTopology S.smallEtaleTopology) p)) := by
  let F := (smallEtalePullback f).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) T.smallEtaleTopology S.smallEtaleTopology
  haveI : IsGrothendieckAbelian.{u} (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology S (ModuleCat.{u} Λ)
  haveI : IsGrothendieckAbelian.{u} (Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology T (ModuleCat.{u} Λ)
  have h := RightDerived.Cochain.colimitComparison_isIso_of_common_lower_bound
    F (BoundedBelowCoproduct.finiteSubsumDiagram L) a p
    (BoundedBelowCoproduct.finiteSubsumDiagram_isStrictlyGE L a hL) hlower
    (fun q D => HigherDirectImage.ModuleFilteredColimit.comparison_isIso f Λ D q)
  simpa only [RightDerived.Cochain.colimitComparison_eq_post] using h

omit [∀ U : S.Etale, HasWeakSheafify (S.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
  [∀ U : T.Etale, HasWeakSheafify (T.smallEtaleTopology.over U) (ModuleCat.{u} Λ)] in
/-- For models with a common termwise lower bound, the actual derived
pushforward coproduct comparison is computed by finite subsums. -/
theorem etaleDerivedModulePushforward_preservesCoproduct_Q_obj
    [QuasiCompact f] [QuasiSeparated f] {I : Type u}
    (L : I → CochainComplex (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    [HasCoproductsOfShape I
      (DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)))]
    [HasCoproductsOfShape I
      (DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ)))]
    (a : ℤ) (hL : ∀ i, (L i).IsStrictlyGE a) :
    IsIso (sigmaComparison (etaleDerivedPushforward f)
      (fun i => DerivedCategory.Q.obj (L i))) := by
  let A := Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)
  let B := Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ)
  let F := (smallEtalePullback f).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) T.smallEtaleTopology S.smallEtaleTopology
  change IsIso (sigmaComparison (RightDerived.Cochain.functor F)
    (fun i => DerivedCategory.Q.obj (L i)))
  haveI : IsGrothendieckAbelian.{u} A :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology S (ModuleCat.{u} Λ)
  haveI : IsGrothendieckAbelian.{u} B :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology T (ModuleCat.{u} Λ)
  letI : Functor.RightDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) :=
    etaleModulePushforward_everywhereDefined (Λ := Λ) f
  letI : (RightDerived.Cochain.functor F).CommShift ℤ :=
    Functor.CommShift.ofIso (RightDerived.Cochain.homotopyIso.{u} F) ℤ
  letI : NatTrans.CommShift (RightDerived.Cochain.homotopyIso.{u} F).hom ℤ :=
    Functor.CommShift.ofIso_compatibility (RightDerived.Cochain.homotopyIso.{u} F) ℤ
  letI : (RightDerived.Cochain.functor F).IsTriangulated :=
    Functor.isTriangulated_of_iso (RightDerived.Cochain.homotopyIso.{u} F)
  have hlower : RightDerived.Cochain.PreservesDerivedLowerBounds F :=
    BoundedBelowCoproduct.cochainFunctor_preservesLowerBounds F
  letI : (RightDerived.Cochain.functor F).Additive := inferInstance
  letI : ∀ p : ℤ, (DerivedCategory.Q ⋙ RightDerived.Cochain.functor F ⋙
      DerivedCategory.homologyFunctor B p).Additive := fun p => inferInstance
  letI : HasColimitsOfSize.{u, u} A := IsGrothendieckAbelian.hasColimits (C := A)
  letI : HasColimitsOfSize.{u, u} B := IsGrothendieckAbelian.hasColimits (C := B)
  letI hcoprodA : HasCoproducts.{u} A := fun J =>
    HasColimitsOfSize.has_colimits_of_shape (C := A) (Discrete J)
  letI hcoprodB : HasCoproducts.{u} B := fun J =>
    HasColimitsOfSize.has_colimits_of_shape (C := B) (Discrete J)
  letI : HasCoproductsOfShape I A := hcoprodA I
  letI : HasCoproductsOfShape I B := hcoprodB I
  letI : HasColimitsOfShape (Finset (Discrete I)) A := inferInstance
  letI : HasColimitsOfShape (Finset (Discrete I)) B := inferInstance
  letI : AB4OfSize.{u} A := IsGrothendieckAbelian.ab4OfSize (C := A)
  letI : AB4OfSize.{u} B := IsGrothendieckAbelian.ab4OfSize (C := B)
  letI : HasExactColimitsOfShape (Discrete I) A := AB4OfSize.ofShape I
  letI : HasExactColimitsOfShape (Discrete I) B := AB4OfSize.ofShape I
  exact BoundedBelowCoproduct.derived_sigmaComparison_isIso_of_finiteSubsumComparison
    (A := A) (B := B) (I := I) (RightDerived.Cochain.functor F) L
    (fun p => etaleDerivedModulePushforward_finiteSubsumComparison (Λ := Λ) f hlower L a hL p)

/-- The module-coefficient version of Stacks, Lemma 59.52.2: a common lower
bound suffices for a quasi-compact quasi-separated direct image to commute with
this coproduct. No torsion condition on the modules or the ring is needed.

Good lower truncation gives models with the same termwise lower bound. The
finite-subsum filtered-colimit comparison computes each homology map, and the
coproduct injection formulas identify it with the specified comparison. -/
theorem etaleDerivedModulePushforward_preservesCoproduct
    [QuasiCompact f] [QuasiSeparated f] {I : Type u}
    (K : I → DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)))
    [HasCoproductsOfShape I
      (DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)))]
    [HasCoproductsOfShape I
      (DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ)))]
    (a : ℤ) (hK : ∀ i, DerivedCategory.IsGE (K i) a) :
    IsIso (sigmaComparison (etaleDerivedPushforward f) K) := by
  classical
  let A := Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)
  let R := etaleDerivedPushforward f (Λ := Λ)
  let Q := DerivedCategory.Q (C := A)
  obtain ⟨L, hL, ⟨e⟩⟩ :=
    BoundedBelowCoproduct.exists_commonLowerBound_representatives K a hK
  letI : IsIso (sigmaComparison R (fun i => Q.obj (L i))) :=
    etaleDerivedModulePushforward_preservesCoproduct_Q_obj (Λ := Λ) f L a hL
  have hsquare := DerivedCategory.Coproduct.sigmaComparison_naturality R (fun i => (e i).hom)
  haveI : IsIso (Limits.Sigma.map (fun i => R.map (e i).hom) ≫ sigmaComparison R K) := by
    rw [← hsquare]
    infer_instance
  exact IsIso.of_isIso_comp_left (Limits.Sigma.map (fun i => R.map (e i).hom)) _

/-- The truncation step for unbounded module-coefficient direct image.
A finite upper amplitude bound on the actual derived pushforward, together
with the bounded-below coproduct theorem, suffices. The amplitude and the
triangulated structure are explicit inputs; this theorem does not assert that
they follow merely from existence of a total right derived functor.

For torsion coefficients, the upper amplitude bound is supplied by
`directImage_upperBound_of_finiteCohomologicalDimension` below. -/
theorem etaleDerivedModulePushforward_preservesCoproducts_of_upperAmplitude
    [QuasiCompact f] [QuasiSeparated f]
    [(etaleDerivedPushforward f (Λ := Λ)).CommShift ℤ]
    [(etaleDerivedPushforward f (Λ := Λ)).IsTriangulated]
    (d : ℤ)
    (hupper : ∀ (L : DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)))
      (b : ℤ), L.IsLE b → ((etaleDerivedPushforward f).obj L).IsLE (b + d))
    (I : Type u)
    [HasCoproductsOfShape I (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasExactColimitsOfShape (Discrete I) (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasCoproductsOfShape I (Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasExactColimitsOfShape (Discrete I) (Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ))] :
    PreservesColimitsOfShape (Discrete I) (etaleDerivedPushforward f (Λ := Λ)) := by
  exact DerivedCategory.Coproduct.preservesCoproducts_of_boundedBelow_of_amplitude
    (etaleDerivedPushforward f) d hupper
    (fun L a hL ↦ etaleDerivedModulePushforward_preservesCoproduct f L a hL)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The common-lower-bound coproduct theorem for native small coefficient
rings. Restriction along `ULift.ringEquiv` transports both the ordinary
pushforward and its actual K-injective computation; module carriers do not
change. In particular this applies to the native ring `ZMod n`. -/
theorem etaleDerivedSmallCoefficientPushforward_preservesCoproduct
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] (R : Type) [CommRing R]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} R)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} R)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} R))]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforwardOfCoefficients f R))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) (ComplexShape.up ℤ))]
    {I : Type u} (K : I → DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} R)))
    [HasCoproductsOfShape I (DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} R)))]
    [HasCoproductsOfShape I (DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} R)))]
    (a : ℤ) (hK : ∀ i, (K i).IsGE a) :
    IsIso (sigmaComparison
      (RightDerived.Cochain.functor (etaleModulePushforwardOfCoefficients f R)) K) := by
  letI : PreservesFilteredColimitsOfSize.{u, u}
      (CategoryTheory.forget (ModuleCat.{u} R)) :=
    Limits.comp_preservesFilteredColimits
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
      (CategoryTheory.forget AddCommGrpCat.{u})
  letI : IsGrothendieckAbelian.{u} (ModuleCat.{u} R) :=
    { locallySmall := locallySmall_self _
      ab5OfSize :=
        { ofShape := fun J _ _ =>
            HasExactColimitsOfShape.domain_of_functor J
              (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) }
      hasSeparator :=
        { hasSeparator := ⟨ModuleCat.of R (Shrink.{u} R),
            ModuleCat.isSeparator.{0, u} R⟩ } }
  letI (Z : Scheme.{u}) : IsGrothendieckAbelian.{u}
      (Sheaf Z.smallEtaleTopology (ModuleCat.{u} R)) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology Z (ModuleCat.{u} R)
  letI (Z : Scheme.{u}) : IsGrothendieckAbelian.{u}
      (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ULift.{u} R))) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology Z (ModuleCat.{u} (ULift.{u} R))
  letI (Z : Scheme.{u}) : HasDerivedCategory.{u}
      (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ULift.{u} R))) :=
    BoundedBelowCoproduct.smallDerivedCategory
  letI (Z : Scheme.{u}) : HasColimitsOfSize.{u, u}
      (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ULift.{u} R))) :=
    IsGrothendieckAbelian.hasColimits _
  letI (Z : Scheme.{u}) : HasCoproducts.{u}
      (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ULift.{u} R))) := fun J =>
    HasColimitsOfSize.has_colimits_of_shape
      (C := Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ULift.{u} R))) (Discrete J)
  letI (Z : Scheme.{u}) : AB4OfSize.{u}
      (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ULift.{u} R))) :=
    IsGrothendieckAbelian.ab4OfSize _
  letI (Z : Scheme.{u}) : HasExactColimitsOfShape (Discrete I)
      (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ULift.{u} R))) := AB4OfSize.ofShape I
  letI (Z : Scheme.{u}) : HasCoproductsOfShape I
      (DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ULift.{u} R)))) :=
    DerivedCategory.Coproduct.hasCoproductsOfShape_of_exact
  let eX := etaleSmallCoefficientLift X R
  let eY := etaleSmallCoefficientLift Y R
  let F := etaleModulePushforwardOfCoefficients f R
  let G := etaleModulePushforward f (ULift.{u} R)
  letI : eX.symm.inverse.Additive := etaleSmallCoefficientLift_functor_additive X R
  let EX := eX.functor.mapDerivedCategory
  let EY := eY.functor.mapDerivedCategory
  letI : EX.IsEquivalence := eX.mapDerivedCategory.isEquivalence_functor
  letI : EY.IsEquivalence := eY.mapDerivedCategory.isEquivalence_functor
  letI hG : HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived.{_, _, _, _, u}
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} (ULift.{u} R)) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} R))) (ComplexShape.up ℤ)) :=
    KInjectiveModel.hasRightDerived.{u} G
  letI : HasRightDerivedFunctor (RightDerived.Cochain.toDerived (eX.functor ⋙ G))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) (ComplexShape.up ℤ)) :=
    KInjectiveModel.hasRightDerived.{u} (eX.functor ⋙ G)
  let ordinary : F ⋙ eY.functor ≅ eX.functor ⋙ G := Iso.refl _
  let comparison : RightDerived.Cochain.functor F ⋙ EY ≅
      EX ⋙ RightDerived.Cochain.functor G :=
    isoWhiskerRight (KInjectiveModel.totalRightDerivedIso.{u} F).symm EY ≪≫
      KInjectiveModel.postcomposeIso.{u} F eY.functor ≪≫
      KInjectiveModel.mapIso.{u} (F ⋙ eY.functor) ordinary ≪≫
      KInjectiveModel.totalRightDerivedIso.{u} (eX.functor ⋙ G) ≪≫
      (RightDerived.Cochain.ExactFirst.isoOfPreservesKInjectives
        (ExactFunctor.of eX.functor) G (fun L hL => by
          letI := hL
          exact CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint L
            eX.symm.toAdjunction
            (Adjunction.exactLeftAdjoint eX.symm.toAdjunction).property)).symm
  have hEK : ∀ i, (EX.obj (K i)).IsGE a := by
    intro i
    letI := hK i
    exact ExactFunctor.Derived.isGE (ExactFunctor.of eX.functor) (K i) a
  -- Use the representative-level theorem directly: the legacy derived-object
  -- wrapper carries unused weak-sheafification binders on every slice site.
  have hbelow : IsIso
      (sigmaComparison (RightDerived.Cochain.functor G) (fun i => EX.obj (K i))) := by
    classical
    let Q := DerivedCategory.Q
      (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} R)))
    let H := RightDerived.Cochain.functor G
    obtain ⟨L, hL, ⟨e⟩⟩ := BoundedBelowCoproduct.exists_commonLowerBound_representatives
      (fun i => EX.obj (K i)) a hEK
    letI : IsIso (sigmaComparison H (fun i => Q.obj (L i))) :=
      @etaleDerivedModulePushforward_preservesCoproduct_Q_obj.{u, u, u}
        X Y f (ULift.{u} R) _ _ _ _ _ _ hG _ _ I L _ _ a hL
    have hsquare := DerivedCategory.Coproduct.sigmaComparison_naturality H
      (fun i => (e i).hom)
    haveI : IsIso (Limits.Sigma.map (fun i => H.map (e i).hom) ≫
        sigmaComparison H (fun i => EX.obj (K i))) := by
      rw [← hsquare]
      infer_instance
    exact IsIso.of_isIso_comp_left (Limits.Sigma.map (fun i => H.map (e i).hom)) _
  letI : IsIso (sigmaComparison (RightDerived.Cochain.functor G) (EX.obj ∘ K)) := hbelow
  letI : PreservesColimit (Discrete.functor (EX.obj ∘ K))
      (RightDerived.Cochain.functor G) := PreservesCoproduct.of_iso_comparison _ _
  letI : PreservesColimit (Discrete.functor K ⋙ EX) (RightDerived.Cochain.functor G) :=
    preservesColimit_of_iso_diagram _ (Discrete.compNatIsoDiscrete K EX).symm
  letI : PreservesColimit (Discrete.functor K)
      (RightDerived.Cochain.functor F ⋙ EY) :=
    preservesColimit_of_natIso (Discrete.functor K) comparison.symm
  letI : PreservesColimit (Discrete.functor K) (RightDerived.Cochain.functor F) :=
    preservesColimit_of_reflects_of_preserves (RightDerived.Cochain.functor F) EY
  infer_instance

/-- Finite relative torsion cohomological dimension bounds the actual
unbounded derived pushforward on every cohomologically upper-bounded object. -/
theorem directImage_upperBound_of_finiteCohomologicalDimension
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] (n : ℕ) (hn : 0 < n)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasInjectiveResolutions (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (hcd : Hom.cohomologicalDimension f ≠ ⊤)
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasDerivedCategory.{u} (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
    [HasDerivedCategory.{u} (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (ComplexShape.up ℤ))]
    : ∃ d : ℤ, ∀ (L : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))))
      (b : ℤ), L.IsLE b → ((RightDerived.Cochain.functor
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology)).obj L).IsLE (b + d) := by
  let A := Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))
  let B := Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod n))
  let F := (smallEtalePullback f).sheafPushforwardContinuous
    (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology
  letI : PreservesFilteredColimitsOfSize.{u, u}
      (CategoryTheory.forget (ModuleCat.{u} (ZMod n))) :=
    Limits.comp_preservesFilteredColimits
      (forget₂ (ModuleCat.{u} (ZMod n)) AddCommGrpCat.{u})
      (CategoryTheory.forget AddCommGrpCat.{u})
  letI : IsGrothendieckAbelian.{u} (ModuleCat.{u} (ZMod n)) :=
    { locallySmall := locallySmall_self _
      ab5OfSize :=
        { ofShape := fun J _ _ =>
            HasExactColimitsOfShape.domain_of_functor J
              (forget₂ (ModuleCat.{u} (ZMod n)) AddCommGrpCat.{u}) }
      hasSeparator :=
        { hasSeparator := ⟨ModuleCat.of (ZMod n) (Shrink.{u} (ZMod n)),
            ModuleCat.isSeparator.{0, u} (ZMod n)⟩ } }
  letI : IsGrothendieckAbelian.{u} A :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X (ModuleCat.{u} (ZMod n))
  letI : HasInjectiveResolutions A := inferInstance
  let P := sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod n))
  letI : PreservesFiniteLimits (F ⋙ P) :=
    preservesFiniteLimits_of_natIso
      ((smallEtalePullback f).sheafPushforwardContinuousCompSheafToPresheafIso
        (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology).symm
  letI : P.Full := (fullyFaithfulSheafToPresheaf
    Y.smallEtaleTopology (ModuleCat.{u} (ZMod n))).full
  letI : P.Faithful := (fullyFaithfulSheafToPresheaf
    Y.smallEtaleTopology (ModuleCat.{u} (ZMod n))).faithful
  letI : ReflectsLimitsOfSize.{0, 0} P := fullyFaithful_reflectsLimits P
  letI : ReflectsFiniteLimits P := ReflectsLimitsOfSize.reflectsFiniteLimits.{0, 0} P
  letI : PreservesFiniteLimits F :=
    preservesFiniteLimits_of_reflects_of_preserves F P
  letI : (RightAcyclic.Bounded F).HasMonoEmbedding :=
    RightAcyclic.Bounded.hasMonoEmbedding.{u} F
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hcd
  have hv : RightDerived.Bounded.Vanishes.inDegree F (d + 1) := by
    apply (RightDerived.Bounded.Vanishes.inDegree_iff F (d + 1)).mpr
    intro M
    have ht : Sheaf.IsLocallyTorsion
        (HigherDirectImage.ModuleCoefficientComparison.underlyingAbelian
          X.smallEtaleTopology (ZMod n) M) := by
      apply Sheaf.IsLocallyTorsion.ofSectionwise
      intro U x
      letI : NeZero n := ⟨by omega⟩
      exact AddMonoid.IsTorsion.module_of_finite (ZMod n) (M.obj.obj (op U)) x
    have hz := Hom.cohomologicalDimension_isBound f (d + 1) (by rw [← hd]; exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self d)) _ ht
    have hm : IsZero ((F.rightDerived (d + 1)).obj M) :=
      HigherDirectImage.ModuleCoefficientComparison.ordinary_isZero_of_underlying_higherDirectImage_isZero
        f (ZMod n) M (d + 1) hz
    obtain ⟨e⟩ := RightDerived.Bounded.degree.isIsomorphic_rightDerived.{u} F (d + 1)
    exact hm.of_iso (e.app M)
  exact ⟨((d + 1 : ℕ) : ℤ) - 1,
    (RightDerived.Cochain.hasAmplitude_of_inDegree F (d + 1) hv).2⟩

set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- For a quasi-compact, quasi-separated morphism of schemes with finite étale cohomological
dimension and positive coefficient modulus, derived étale direct image preserves coproducts. -/
theorem directImage_preservesCoproducts_of_finiteCohomologicalDimension
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] (n : ℕ) (hn : 0 < n)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasInjectiveResolutions (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    (hcd : Hom.cohomologicalDimension f ≠ ⊤)
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [hDerivedX : HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
    [hDerivedY : HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [hRf : HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (ComplexShape.up ℤ))]
    (I : Type u)
    [HasColimitsOfShape (Discrete I)
      (DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))))]
    [HasColimitsOfShape (Discrete I)
      (DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod n))))] :
    PreservesColimitsOfShape (Discrete I)
      (RightDerived.Cochain.functor
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology)) := by
  let A := Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))
  let B := Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod n))
  let F := (smallEtalePullback f).sheafPushforwardContinuous
    (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology
  letI : PreservesFilteredColimitsOfSize.{u, u}
      (CategoryTheory.forget (ModuleCat.{u} (ZMod n))) :=
    Limits.comp_preservesFilteredColimits
      (forget₂ (ModuleCat.{u} (ZMod n)) AddCommGrpCat.{u})
      (CategoryTheory.forget AddCommGrpCat.{u})
  letI : IsGrothendieckAbelian.{u} (ModuleCat.{u} (ZMod n)) :=
    { locallySmall := locallySmall_self _
      ab5OfSize :=
        { ofShape := fun J _ _ =>
            HasExactColimitsOfShape.domain_of_functor J
              (forget₂ (ModuleCat.{u} (ZMod n)) AddCommGrpCat.{u}) }
      hasSeparator :=
        { hasSeparator := ⟨ModuleCat.of (ZMod n) (Shrink.{u} (ZMod n)),
            ModuleCat.isSeparator.{0, u} (ZMod n)⟩ } }
  letI : IsGrothendieckAbelian.{u} A :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X (ModuleCat.{u} (ZMod n))
  letI : IsGrothendieckAbelian.{u} B :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology Y (ModuleCat.{u} (ZMod n))
  letI : HasColimitsOfSize.{u, u} A := IsGrothendieckAbelian.hasColimits (C := A)
  letI : HasColimitsOfSize.{u, u} B := IsGrothendieckAbelian.hasColimits (C := B)
  letI : HasCoproductsOfShape I A :=
    HasColimitsOfSize.has_colimits_of_shape (C := A) (Discrete I)
  letI : HasCoproductsOfShape I B :=
    HasColimitsOfSize.has_colimits_of_shape (C := B) (Discrete I)
  letI : HasCoproducts.{u} A := fun J =>
    HasColimitsOfSize.has_colimits_of_shape (C := A) (Discrete J)
  letI : HasCoproducts.{u} B := fun J =>
    HasColimitsOfSize.has_colimits_of_shape (C := B) (Discrete J)
  letI : AB4OfSize.{u} A := IsGrothendieckAbelian.ab4OfSize (C := A)
  letI : AB4OfSize.{u} B := IsGrothendieckAbelian.ab4OfSize (C := B)
  letI : HasExactColimitsOfShape (Discrete I) A := AB4OfSize.ofShape I
  letI : HasExactColimitsOfShape (Discrete I) B := AB4OfSize.ofShape I
  let originalA := hDerivedX
  let originalB := hDerivedY
  let smallA : HasDerivedCategory.{u} A := BoundedBelowCoproduct.smallDerivedCategory
  let smallB : HasDerivedCategory.{u} B := BoundedBelowCoproduct.smallDerivedCategory
  let smallRf : letI := smallB;
      HasRightDerivedFunctor (RightDerived.Cochain.toDerived.{_, _, _, _, u} F)
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) := by
    letI := smallB
    exact KInjectiveModel.hasRightDerived.{u} F
  letI := smallRf
  have hsmall : letI := smallA; letI := smallB;
      letI : HasRightDerivedFunctor (RightDerived.Cochain.toDerived.{_, _, _, _, u} F)
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) := KInjectiveModel.hasRightDerived.{u} F;
      PreservesColimitsOfShape (Discrete I)
        (RightDerived.Cochain.functor.{_, _, u, _, _, u} F) := by
    letI := smallA
    letI := smallB
    letI : HasRightDerivedFunctor (RightDerived.Cochain.toDerived.{_, _, _, _, u} F)
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) := KInjectiveModel.hasRightDerived.{u} F
    letI : Functor.RightDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
      let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
      let W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
      let M := CochainComplex.KInjectiveResolution.Construction.replacement.{u} A
      apply Functor.RightDerived.EverywhereDefined.of_exists_computesAt
      intro K
      obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
      letI := CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective A L
      refine ⟨q.obj (M.obj L),
        q.map ((CochainComplex.KInjectiveResolution.Construction.augmentation.{u} A).app L),
        ?_, ?_⟩
      · exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
          (CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso A L)
      · exact Functor.RightDerived.IdentityDenominator.computesAt
          (CochainComplex.IsKInjective.fullyFaithfulTo W.Q (M.obj L))
    letI : (RightDerived.Cochain.functor.{_, _, u, _, _, u} F).CommShift ℤ :=
      Functor.CommShift.ofIso (RightDerived.Cochain.homotopyIso.{u} F) ℤ
    letI : NatTrans.CommShift (RightDerived.Cochain.homotopyIso.{u} F).hom ℤ :=
      Functor.CommShift.ofIso_compatibility (RightDerived.Cochain.homotopyIso.{u} F) ℤ
    letI : (RightDerived.Cochain.functor.{_, _, u, _, _, u} F).IsTriangulated :=
      Functor.isTriangulated_of_iso (RightDerived.Cochain.homotopyIso.{u} F)
    obtain ⟨d, hd⟩ := directImage_upperBound_of_finiteCohomologicalDimension f n hn hcd
    exact DerivedCategory.Coproduct.preservesCoproducts_of_boundedBelow_of_amplitude
      (RightDerived.Cochain.functor.{_, _, u, _, _, u} F) d hd
      (fun K a hK => etaleDerivedSmallCoefficientPushforward_preservesCoproduct f (ZMod n) K a hK)
  letI : (CategoryTheory.Equivalence.refl (C := A)).functor.Additive := by
    change (𝟭 A).Additive
    infer_instance
  letI : (CategoryTheory.Equivalence.refl (C := B)).functor.Additive := by
    change (𝟭 B).Additive
    infer_instance
  exact BoundedBelowCoproduct.rightDerived_preservesCoproducts_of_equivalence
    (hA₁ := originalA) (hA₂ := originalB) (hA₃ := smallA) (hA₄ := smallB)
    F F (hRF := hRf) (hRG := smallRf)
    (CategoryTheory.Equivalence.refl (C := A))
    (CategoryTheory.Equivalence.refl (C := B)) (Iso.refl _) I hsmall

namespace NeighbourhoodRestriction

/- Native coefficients in `Type 0`, with module carriers in the scheme
universe. The forward comparison uses the same cartesian chart map and
K-injective model descent as the same-universe interface. -/
namespace SmallCoefficients

section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {S T S' T' : Scheme.{u}}
variable (f : T ⟶ S) (j : S' ⟶ S) (f' : T' ⟶ S') (j' : T' ⟶ T)
variable [Etale j] [Etale j']
variable (hcart : IsPullback j' f' f j)

variable (R : Type) [Ring R]

/-- Ordinary `j* f* ≅ f'* j'*`. Both maps act by the canonical
cartesian chart identification, contravariantly on sections. -/
def pushforwardSheafIso :
    etaleModulePushforwardOfCoefficients f R ⋙ etaleRestrictionSheaf j (ModuleCat.{u} R) ≅
      etaleRestrictionSheaf j' (ModuleCat.{u} R) ⋙ etaleModulePushforwardOfCoefficients f' R := by
  letI := pushforwardCharts_isIso f j f' j' hcart
  letI := Functor.isContinuous_comp (smallEtalePullback f') (etaleRestriction j')
    S'.smallEtaleTopology T'.smallEtaleTopology T.smallEtaleTopology
  letI := Functor.isContinuous_comp (etaleRestriction j) (smallEtalePullback f)
    S'.smallEtaleTopology S.smallEtaleTopology T.smallEtaleTopology
  exact (Functor.sheafPushforwardContinuousIso
    (asIso (pushforwardCharts f j f' j' hcart)) (ModuleCat.{u} R)
      S'.smallEtaleTopology T.smallEtaleTopology).symm

variable [HasSheafify T.smallEtaleTopology (ModuleCat.{u} R)]
variable [HasSheafify S.smallEtaleTopology (ModuleCat.{u} R)]
variable [HasSheafify T'.smallEtaleTopology (ModuleCat.{u} R)]
variable [HasSheafify S'.smallEtaleTopology (ModuleCat.{u} R)]
variable [HasDerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} R))]
variable [HasDerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} R))]
variable [HasDerivedCategory (Sheaf T'.smallEtaleTopology (ModuleCat.{u} R))]
variable [HasDerivedCategory (Sheaf S'.smallEtaleTopology (ModuleCat.{u} R))]
variable [IsGrothendieckAbelian.{u} (Sheaf T.smallEtaleTopology (ModuleCat.{u} R))]
variable [IsGrothendieckAbelian.{u} (Sheaf T'.smallEtaleTopology (ModuleCat.{u} R))]
variable [HasRightDerivedFunctor (RightDerived.Cochain.toDerived (etaleModulePushforwardOfCoefficients f R))
  (HomologicalComplex.quasiIso (Sheaf T.smallEtaleTopology (ModuleCat.{u} R))
    (ComplexShape.up ℤ))]
variable [HasRightDerivedFunctor (RightDerived.Cochain.toDerived (etaleModulePushforwardOfCoefficients f' R))
  (HomologicalComplex.quasiIso (Sheaf T'.smallEtaleTopology (ModuleCat.{u} R))
    (ComplexShape.up ℤ))]

/-- Small coefficients may be lifted without changing module carriers.
Restriction preserves K-injectives by the existing same-universe theorem
and the two exact coefficient equivalences. -/
theorem restriction_preservesKInjectives
    (I : CochainComplex (Sheaf T.smallEtaleTopology (ModuleCat.{u} R)) ℤ)
    (hI : I.IsKInjective) :
    CochainComplex.IsKInjective
      (((etaleRestrictionSheaf j' (ModuleCat.{u} R)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) := by
  let e := etaleSmallCoefficientLift T R
  let e' := etaleSmallCoefficientLift T' R
  letI : e.functor.Additive := ExactFunctor.additive (ExactFunctor.of e.functor)
  letI : e'.inverse.Additive := ExactFunctor.additive (ExactFunctor.of e'.inverse)
  letI : HasDerivedCategory
      (Sheaf T.smallEtaleTopology (ModuleCat.{u} (ULift.{u} R))) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory
      (Sheaf T'.smallEtaleTopology (ModuleCat.{u} (ULift.{u} R))) :=
    HasDerivedCategory.standard _
  let adj : e.inverse ⊣ e.functor := e.symm.toAdjunction
  letI := hI
  let L := (e.functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  haveI : CochainComplex.IsKInjective L :=
    CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint I
      adj (Adjunction.exactLeftAdjoint adj).property
  let M := ((etaleRestrictionSheaf j' (ModuleCat.{u} (ULift.{u} R))).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj L
  haveI : CochainComplex.IsKInjective M :=
    NeighbourhoodRestriction.restriction_preservesKInjectives j' (ULift.{u} R) L inferInstance
  have h : CochainComplex.IsKInjective
      ((e'.inverse.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) :=
    CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint M
      e'.toAdjunction (Adjunction.exactLeftAdjoint e'.toAdjunction).property
  exact h

/-- First compute `j* Rf*` on the actual source K-injective replacement,
then apply the specified ordinary cartesian comparison on that same model. -/
def pushforwardToModelIso :
    RightDerived.Cochain.functor (etaleModulePushforwardOfCoefficients f R) ⋙ derived j R ≅
      KInjectiveModel.derived.{u}
        (etaleRestrictionSheaf j' (ModuleCat.{u} R) ⋙ etaleModulePushforwardOfCoefficients f' R) :=
  isoWhiskerRight
      (KInjectiveModel.totalRightDerivedIso.{u} (etaleModulePushforwardOfCoefficients f R)).symm
      (derived j R) ≪≫
    KInjectiveModel.postcomposeIso.{u} (etaleModulePushforwardOfCoefficients f R)
      (etaleRestrictionSheaf j (ModuleCat.{u} R)) ≪≫
    KInjectiveModel.mapIso.{u} _ (pushforwardSheafIso f j f' j' hcart R)

/-- The model structure map is the iterated derivation unit. Its source is
the ordinary composite, and its target is `Q ⋙ j'* ⋙ Rf'*`. -/
def pushforwardModelUnit :=
  RightDerived.Cochain.ExactFirst.unit
    (ExactFunctor.of (etaleRestrictionSheaf j' (ModuleCat.{u} R)))
    (etaleModulePushforwardOfCoefficients f' R)

/-- The actual model descent gives the forward comparison `j* Rf* → Rf'* j'*`.
The notation on the right means: restrict first, then derive pushforward. -/
def pushforwardComparison :
    RightDerived.Cochain.functor (etaleModulePushforwardOfCoefficients f R) ⋙ derived j R ⟶
      derived j' R ⋙ RightDerived.Cochain.functor (etaleModulePushforwardOfCoefficients f' R) :=
  (pushforwardToModelIso f j f' j' hcart R).hom ≫
    KInjectiveModel.extensionDesc
      (etaleRestrictionSheaf j' (ModuleCat.{u} R) ⋙ etaleModulePushforwardOfCoefficients f' R)
      (derived j' R ⋙ RightDerived.Cochain.functor (etaleModulePushforwardOfCoefficients f' R))
      (pushforwardModelUnit f' j' R)

/-- Invertibility of the specified model descent, using restriction of actual
K-injectives; no base-change isomorphism is supplied as an input. -/
theorem pushforwardComparison_isIso :
    IsIso (pushforwardComparison f j f' j' hcart R) := by
  let F := ExactFunctor.of (etaleRestrictionSheaf j' (ModuleCat.{u} R))
  let G := etaleModulePushforwardOfCoefficients f' R
  let H := F.obj ⋙ G
  let B := derived j' R ⋙ RightDerived.Cochain.functor G
  let β := pushforwardModelUnit f' j' R
  letI : HasRightDerivedFunctor (RightDerived.Cochain.toDerived H)
      (HomologicalComplex.quasiIso (Sheaf T.smallEtaleTopology (ModuleCat.{u} R))
        (ComplexShape.up ℤ)) := KInjectiveModel.hasRightDerived.{u} H
  letI : B.IsRightDerivedFunctor β
      (HomologicalComplex.quasiIso (Sheaf T.smallEtaleTopology (ModuleCat.{u} R))
        (ComplexShape.up ℤ)) := by
    apply RightDerived.Cochain.ExactFirst.isRightDerived F G (fun I ↦ I.IsKInjective)
    · intro K
      exact ⟨(CochainComplex.KInjectiveResolution.Construction.replacement.{u} _).obj K,
        (CochainComplex.KInjectiveResolution.Construction.augmentation.{u} _).app K,
        CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso _ K,
        CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective _ K⟩
    · intro I hI
      letI := hI
      exact RightDerived.Cochain.ExactFirst.cochainUnit_isIso_of_isKInjective H I
    · intro I hI
      letI : CochainComplex.IsKInjective
          ((F.obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
        restriction_preservesKInjectives j' R I hI
      letI := RightDerived.Cochain.ExactFirst.cochainUnit_isIso_of_isKInjective G
        ((F.obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
      change IsIso ((RightDerived.Cochain.ExactFirst.unit F G).app I)
      dsimp only [RightDerived.Cochain.ExactFirst.unit,
        RightDerived.Composition.iteratedUnit, NatTrans.comp_app,
        Functor.whiskerLeft_app, Functor.whiskerRight_app]
      infer_instance
  let d := KInjectiveModel.isoOfModel.{u} H B β
  have hd : KInjectiveModel.unit H ≫ whiskerLeft DerivedCategory.Q d.hom = β := by
    simpa only [d, KInjectiveModel.isoOfModel, Functor.rightDerivedUnique,
      Functor.rightDerivedNatIso_hom, Iso.refl_hom, Category.id_comp] using
      Functor.rightDerivedNatTrans_fac (KInjectiveModel.derived H) B
        (KInjectiveModel.unit H) β
        (HomologicalComplex.quasiIso (Sheaf T.smallEtaleTopology (ModuleCat.{u} R))
          (ComplexShape.up ℤ)) (𝟙 _)
  have he : KInjectiveModel.extensionDesc H B β = d.hom := by
    apply Functor.rightDerived_ext _ (KInjectiveModel.unit H)
      (HomologicalComplex.quasiIso (Sheaf T.smallEtaleTopology (ModuleCat.{u} R))
        (ComplexShape.up ℤ))
    exact (KInjectiveModel.extensionDesc_fac H B β).trans hd.symm
  change IsIso ((pushforwardToModelIso f j f' j' hcart R).hom ≫
    KInjectiveModel.extensionDesc H B β)
  rw [he]
  infer_instance

/-- The comparison commutes with every coproduct comparison by naturality. -/
theorem pushforwardComparison_sigmaComparison {ι : Type*}
    (K : ι → DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} R)))
    [HasCoproduct K]
    [HasCoproduct (fun i ↦
      (RightDerived.Cochain.functor (etaleModulePushforwardOfCoefficients f R) ⋙ derived j R).obj (K i))]
    [HasCoproduct (fun i ↦
      (derived j' R ⋙ RightDerived.Cochain.functor (etaleModulePushforwardOfCoefficients f' R)).obj (K i))] :
    sigmaComparison (RightDerived.Cochain.functor (etaleModulePushforwardOfCoefficients f R) ⋙ derived j R) K ≫
        (pushforwardComparison f j f' j' hcart R).app (∐ K) =
      Limits.Sigma.map (fun i ↦ (pushforwardComparison f j f' j' hcart R).app (K i)) ≫
        sigmaComparison (derived j' R ⋙
          RightDerived.Cochain.functor (etaleModulePushforwardOfCoefficients f' R)) K := by
  apply Limits.Sigma.hom_ext
  intro i
  simp only [ι_comp_sigmaComparison_assoc, Limits.Sigma.ι_map_assoc,
    ι_comp_sigmaComparison]
  exact (pushforwardComparison f j f' j' hcart R).naturality (Limits.Sigma.ι K i)

end

end SmallCoefficients

end NeighbourhoodRestriction

section ProperZModDescent

attribute [local instance 1300] hasColimitsOfShapeOfHasColimitsOfSize
attribute [local instance 1200] DerivedCategory.Coproduct.hasCoproductsOfShape_of_exact

set_option maxHeartbeats 600000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Proper direct image with positive `ZMod` coefficients commutes with the
specified coproduct over an arbitrary target. Finiteness of cohomological
dimension is used separately on each affine étale chart, with no uniform
bound on the target. -/
theorem properZMod_sigmaComparison_isIso
    (f : X ⟶ Y) [IsProper f] (n : ℕ) (hn : 0 < n)
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
    [hRf : HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (ComplexShape.up ℤ))]
    {I : Type u}
    (K : I → DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))))
    [HasCoproductsOfShape I
      (DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))))]
    [HasCoproductsOfShape I
      (DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod n))))] :
    IsIso (sigmaComparison (RightDerived.Cochain.functor
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology)) K) := by
  letI : HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforwardOfCoefficients f (ZMod n)))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (ComplexShape.up ℤ)) := hRf
  letI : PreservesFilteredColimitsOfSize.{u, u}
      (CategoryTheory.forget (ModuleCat.{u} (ZMod n))) :=
    Limits.comp_preservesFilteredColimits
      (forget₂ (ModuleCat.{u} (ZMod n)) AddCommGrpCat.{u})
      (CategoryTheory.forget AddCommGrpCat.{u})
  letI : IsGrothendieckAbelian.{u} (ModuleCat.{u} (ZMod n)) :=
    { locallySmall := locallySmall_self _
      ab5OfSize :=
        { ofShape := fun J _ _ =>
            HasExactColimitsOfShape.domain_of_functor J
              (forget₂ (ModuleCat.{u} (ZMod n)) AddCommGrpCat.{u}) }
      hasSeparator :=
        { hasSeparator := ⟨ModuleCat.of (ZMod n) (Shrink.{u} (ZMod n)),
            ModuleCat.isSeparator.{0, u} (ZMod n)⟩ } }
  letI (Z : Scheme.{u}) : IsGrothendieckAbelian.{u}
      (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology Z (ModuleCat.{u} (ZMod n))
  letI (Z : Scheme.{u}) : HasColimitsOfSize.{u, u}
      (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    IsGrothendieckAbelian.hasColimits _
  letI (Z : Scheme.{u}) : HasCoproductsOfShape I
      (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    HasColimitsOfSize.has_colimits_of_shape
      (C := Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (Discrete I)
  let V : Y.affineCover.I₀ → Y.Etale := fun i ↦
    MorphismProperty.Over.mk ⊤ (Y.affineCover.f i) inferInstance
  letI (i : Y.affineCover.I₀) : HasDerivedCategory
      (Sheaf (V i).left.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    HasDerivedCategory.standard _
  letI (i : Y.affineCover.I₀) : HasCoproductsOfShape I
      (DerivedCategory (Sheaf (V i).left.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :=
    DerivedCategory.Coproduct.hasCoproductsOfShape_of_exact
  have hV : Y.smallEtaleTopology.CoversTop V :=
    NeighbourhoodRestriction.coversTop_of_jointlySurjective V
      (fun y ↦ Y.affineCover.exists_eq y)
  let RF := RightDerived.Cochain.functor
    ((smallEtalePullback f).sheafPushforwardContinuous
      (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology)
  apply NeighbourhoodRestriction.derived_isIso_of_coversTop (ZMod n) V hV
  intro i
  let j : (V i).left ⟶ Y := (V i).hom
  letI : Etale j := (V i).prop
  let T := pullback f j
  let f' : T ⟶ (V i).left := pullback.snd f j
  let j' : T ⟶ X := pullback.fst f j
  letI : HasDerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    HasDerivedCategory.standard _
  letI : HasCoproductsOfShape I
      (DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :=
    DerivedCategory.Coproduct.hasCoproductsOfShape_of_exact
  letI hRf' : HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f').sheafPushforwardContinuous
          (ModuleCat.{u} (ZMod n)) (V i).left.smallEtaleTopology T.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf T.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (ComplexShape.up ℤ)) :=
    KInjectiveModel.hasRightDerived.{u}
      ((smallEtalePullback f').sheafPushforwardContinuous
        (ModuleCat.{u} (ZMod n)) (V i).left.smallEtaleTopology T.smallEtaleTopology)
  letI : HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforwardOfCoefficients f' (ZMod n)))
      (HomologicalComplex.quasiIso
        (Sheaf T.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (ComplexShape.up ℤ)) := hRf'
  letI : CompactSpace (V i).left :=
    inferInstanceAs (CompactSpace (Y.affineCover.X i))
  letI : PreservesColimitsOfShape (Discrete I)
      (RightDerived.Cochain.functor (etaleModulePushforwardOfCoefficients f' (ZMod n))) :=
    directImage_preservesCoproducts_of_finiteCohomologicalDimension f' n hn
      (Hom.cohomologicalDimension_ne_top_of_isProper_on_quasiCompact_etale f (V i)) I
  letI : PreservesColimitsOfShape (Discrete I)
      (etaleRestrictionSheaf j (ModuleCat.{u} (ZMod n))) :=
    (etaleSheafRestrictionAdjunction j (ModuleCat.{u} (ZMod n))).leftAdjoint_preservesColimits
      |>.preservesColimitsOfShape
  letI : PreservesColimitsOfShape (Discrete I)
      (etaleRestrictionSheaf j' (ModuleCat.{u} (ZMod n))) :=
    (etaleSheafRestrictionAdjunction j' (ModuleCat.{u} (ZMod n))).leftAdjoint_preservesColimits
      |>.preservesColimitsOfShape
  letI : PreservesColimitsOfShape (Discrete I)
      (NeighbourhoodRestriction.derived j (ZMod n)) :=
    DerivedCategory.Coproduct.exactFunctor_preservesCoproductsOfShape _
  letI : PreservesColimitsOfShape (Discrete I)
      (NeighbourhoodRestriction.derived j' (ZMod n)) :=
    DerivedCategory.Coproduct.exactFunctor_preservesCoproductsOfShape _
  let α := NeighbourhoodRestriction.SmallCoefficients.pushforwardComparison f j f' j'
    (IsPullback.of_hasPullback f j) (ZMod n)
  letI : IsIso α := NeighbourhoodRestriction.SmallCoefficients.pushforwardComparison_isIso
    f j f' j' (IsPullback.of_hasPullback f j) (ZMod n)
  haveI : IsIso (sigmaComparison (RF ⋙ NeighbourhoodRestriction.derived j (ZMod n)) K ≫
      α.app (∐ K)) := by
    have hα : sigmaComparison (RF ⋙ NeighbourhoodRestriction.derived j (ZMod n)) K ≫
        α.app (∐ K) = Limits.Sigma.map (fun k ↦ α.app (K k)) ≫
          sigmaComparison (NeighbourhoodRestriction.derived j' (ZMod n) ⋙
            RightDerived.Cochain.functor (etaleModulePushforwardOfCoefficients f' (ZMod n))) K := by
      simpa only [RF, α, etaleModulePushforwardOfCoefficients] using
        (NeighbourhoodRestriction.SmallCoefficients.pushforwardComparison_sigmaComparison
          f j f' j' (IsPullback.of_hasPullback f j) (ZMod n) K)
    exact hα.symm ▸ (inferInstance : IsIso
      (Limits.Sigma.map (fun k ↦ α.app (K k)) ≫
        sigmaComparison (NeighbourhoodRestriction.derived j' (ZMod n) ⋙
          RightDerived.Cochain.functor (etaleModulePushforwardOfCoefficients f' (ZMod n))) K))
  haveI : IsIso (sigmaComparison (RF ⋙ NeighbourhoodRestriction.derived j (ZMod n)) K) :=
    IsIso.of_isIso_comp_right _ (α.app (∐ K))
  haveI : IsIso (sigmaComparison (NeighbourhoodRestriction.derived j (ZMod n))
      (fun k ↦ RF.obj (K k)) ≫
        (NeighbourhoodRestriction.derived j (ZMod n)).map (sigmaComparison RF K)) := by
    exact (NeighbourhoodRestriction.derived_sigmaComparison_comp j (ZMod n) RF K) ▸
      (inferInstance : IsIso (sigmaComparison (RF ⋙ NeighbourhoodRestriction.derived j (ZMod n)) K))
  exact IsIso.of_isIso_comp_left
    (sigmaComparison (NeighbourhoodRestriction.derived j (ZMod n)) (fun k ↦ RF.obj (K k))) _

end ProperZModDescent

omit [∀ U : S.Etale,
  HasWeakSheafify (S.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
  [∀ U : T.Etale,
  HasWeakSheafify (T.smallEtaleTopology.over U) (ModuleCat.{u} Λ)] in
/-- Proper direct image preserves arbitrary unbounded coproducts over any
additively torsion coefficient ring. This is the module-coefficient form of
Stacks, Lemma 59.96.3 used in More Étale Cohomology, Lemma 63.10.1 (2).

The proof restricts coefficients along the canonical positive modulus, applies
the native `ZMod` result on each affine target chart, and transports the
comparison back through the specified modulus and pushforward isomorphisms. -/
theorem etaleDerivedModulePushforward_preservesCoproducts_of_isProper_withoutSliceSheafification
    [IsProper f] (hΛ : AddMonoid.IsTorsion Λ) (I : Type u)
    [HasCoproductsOfShape I
      (DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)))]
    [HasCoproductsOfShape I
      (DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ)))] :
    PreservesColimitsOfShape (Discrete I)
      (etaleDerivedPushforward f :
        DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) ⥤
          DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ))) := by
  let n := etaleCoefficientModulus Λ
  have hn : 0 < n := etaleCoefficientModulus_pos (Λ := Λ) hΛ
  letI : S.smallEtaleTopology.HasSheafCompose
      (ModuleCat.restrictScalars (etaleCoefficientModulusMap Λ)) := by
    letI := (ModuleCat.extendRestrictScalarsAdj
      (etaleCoefficientModulusMap Λ)).isRightAdjoint
    exact hasSheafCompose_of_preservesLimitsOfSize S.smallEtaleTopology
  letI : T.smallEtaleTopology.HasSheafCompose
      (ModuleCat.restrictScalars (etaleCoefficientModulusMap Λ)) := by
    letI := (ModuleCat.extendRestrictScalarsAdj
      (etaleCoefficientModulusMap Λ)).isRightAdjoint
    exact hasSheafCompose_of_preservesLimitsOfSize T.smallEtaleTopology
  letI : IsGrothendieckAbelian.{u}
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    ModulusRestriction.sheaves_isGrothendieckAbelian Λ S
  letI : IsGrothendieckAbelian.{u}
      (Sheaf T.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    ModulusRestriction.sheaves_isGrothendieckAbelian Λ T
  letI : HasDerivedCategory
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory
      (Sheaf T.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    HasDerivedCategory.standard _
  letI : HasCoproductsOfShape I
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    IsGrothendieckAbelian.hasColimits (C :=
      Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n))) |>.has_colimits_of_shape
        (Discrete I)
  letI : HasCoproductsOfShape I
      (Sheaf T.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    IsGrothendieckAbelian.hasColimits (C :=
      Sheaf T.smallEtaleTopology (ModuleCat.{u} (ZMod n))) |>.has_colimits_of_shape
        (Discrete I)
  letI : HasExactColimitsOfShape (Discrete I)
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    Sheaf.hasExactColimitsOfShape S.smallEtaleTopology
  letI : HasExactColimitsOfShape (Discrete I)
      (Sheaf T.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    Sheaf.hasExactColimitsOfShape T.smallEtaleTopology
  letI : HasCoproductsOfShape I
      (DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :=
    DerivedCategory.Coproduct.hasCoproductsOfShape_of_exact
  letI : HasCoproductsOfShape I
      (DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :=
    DerivedCategory.Coproduct.hasCoproductsOfShape_of_exact
  letI : HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (ModulusRestriction.sheafPushforward Λ f))
      (HomologicalComplex.quasiIso
        (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (ComplexShape.up ℤ)) :=
    KInjectiveModel.hasRightDerived.{u} (ModulusRestriction.sheafPushforward Λ f)
  let RF := etaleDerivedPushforward f (Λ := Λ)
  let RFn := ModulusRestriction.derivedPushforward Λ f
  let Eₛ := ModulusRestriction.derived Λ T
  let Eᵣ := ModulusRestriction.derived Λ S
  letI (K : I → DerivedCategory
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :
      IsIso (sigmaComparison RFn K) := by
    exact properZMod_sigmaComparison_isIso f n hn K
  letI (K : I → DerivedCategory
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :
      PreservesColimit (Discrete.functor K) RFn :=
    PreservesCoproduct.of_iso_comparison RFn _
  letI : PreservesColimitsOfShape (Discrete I) RFn := by
    exact preservesColimitsOfShape_of_discrete RFn
  letI : PreservesColimitsOfShape (Discrete I) Eᵣ :=
    ModulusRestriction.derived_preservesCoproductsOfShape Λ S I
  letI : PreservesColimitsOfShape (Discrete I) Eₛ :=
    ModulusRestriction.derived_preservesCoproductsOfShape Λ T I
  letI : PreservesColimitsOfShape (Discrete I) (Eᵣ ⋙ RFn) :=
    comp_preservesColimitsOfShape Eᵣ RFn
  let α := ModulusRestriction.pushforwardComparison Λ f
  letI : IsIso α := ModulusRestriction.pushforwardComparison_isIso Λ f
  letI (K : I → DerivedCategory
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))) :
      IsIso (sigmaComparison (RF ⋙ Eₛ) K) := by
    haveI : IsIso (sigmaComparison (RF ⋙ Eₛ) K ≫ α.app (∐ K)) := by
      change IsIso (sigmaComparison (etaleDerivedPushforward (Λ := Λ) f ⋙
        ModulusRestriction.derived Λ T) K ≫
          (ModulusRestriction.pushforwardComparison Λ f).app (∐ K))
      rw [ModulusRestriction.pushforwardComparison_sigmaComparison]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (α.app (∐ K))
  letI (K : I → DerivedCategory
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))) :
      IsIso (sigmaComparison RF K) := by
    have hcomp : IsIso (sigmaComparison (RF ⋙ Eₛ) K) := inferInstance
    exact (ModulusRestriction.derived_sigmaComparison_isIso_iff
      (Λ := Λ) (X := T) RF K).mpr hcomp
  letI (K : I → DerivedCategory
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))) :
      PreservesColimit (Discrete.functor K) RF :=
    PreservesCoproduct.of_iso_comparison RF _
  change PreservesColimitsOfShape (Discrete I) RF
  exact preservesColimitsOfShape_of_discrete RF

theorem etaleDerivedModulePushforward_preservesCoproducts_of_isProper
    [IsProper f] (hΛ : AddMonoid.IsTorsion Λ) (I : Type u)
    [HasCoproductsOfShape I
      (DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)))]
    [HasCoproductsOfShape I
      (DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ)))] :
    PreservesColimitsOfShape (Discrete I)
      (etaleDerivedPushforward f :
        DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) ⥤
          DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ))) := by
  -- The native positive-modulus comparison is already established on every
  -- affine target chart; the remaining lines transport it canonically.
  let n := etaleCoefficientModulus Λ
  have hn : 0 < n := etaleCoefficientModulus_pos (Λ := Λ) hΛ
  letI : S.smallEtaleTopology.HasSheafCompose
      (ModuleCat.restrictScalars (etaleCoefficientModulusMap Λ)) := by
    letI := (ModuleCat.extendRestrictScalarsAdj
      (etaleCoefficientModulusMap Λ)).isRightAdjoint
    exact hasSheafCompose_of_preservesLimitsOfSize S.smallEtaleTopology
  letI : T.smallEtaleTopology.HasSheafCompose
      (ModuleCat.restrictScalars (etaleCoefficientModulusMap Λ)) := by
    letI := (ModuleCat.extendRestrictScalarsAdj
      (etaleCoefficientModulusMap Λ)).isRightAdjoint
    exact hasSheafCompose_of_preservesLimitsOfSize T.smallEtaleTopology
  letI : IsGrothendieckAbelian.{u}
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    ModulusRestriction.sheaves_isGrothendieckAbelian Λ S
  letI : IsGrothendieckAbelian.{u}
      (Sheaf T.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    ModulusRestriction.sheaves_isGrothendieckAbelian Λ T
  letI : HasDerivedCategory
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory
      (Sheaf T.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    HasDerivedCategory.standard _
  letI : HasCoproductsOfShape I
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    IsGrothendieckAbelian.hasColimits (C :=
      Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n))) |>.has_colimits_of_shape
        (Discrete I)
  letI : HasCoproductsOfShape I
      (Sheaf T.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    IsGrothendieckAbelian.hasColimits (C :=
      Sheaf T.smallEtaleTopology (ModuleCat.{u} (ZMod n))) |>.has_colimits_of_shape
        (Discrete I)
  letI : HasExactColimitsOfShape (Discrete I)
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    Sheaf.hasExactColimitsOfShape S.smallEtaleTopology
  letI : HasExactColimitsOfShape (Discrete I)
      (Sheaf T.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
    Sheaf.hasExactColimitsOfShape T.smallEtaleTopology
  letI : HasCoproductsOfShape I
      (DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :=
    DerivedCategory.Coproduct.hasCoproductsOfShape_of_exact
  letI : HasCoproductsOfShape I
      (DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :=
    DerivedCategory.Coproduct.hasCoproductsOfShape_of_exact
  letI : HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (ModulusRestriction.sheafPushforward Λ f))
      (HomologicalComplex.quasiIso
        (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (ComplexShape.up ℤ)) :=
    KInjectiveModel.hasRightDerived.{u} (ModulusRestriction.sheafPushforward Λ f)
  let RF := etaleDerivedPushforward f (Λ := Λ)
  let RFn := ModulusRestriction.derivedPushforward Λ f
  let Eₛ := ModulusRestriction.derived Λ T
  let Eᵣ := ModulusRestriction.derived Λ S
  letI (K : I → DerivedCategory
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :
      IsIso (sigmaComparison RFn K) := by
    exact properZMod_sigmaComparison_isIso f n hn K
  letI (K : I → DerivedCategory
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :
      PreservesColimit (Discrete.functor K) RFn :=
    PreservesCoproduct.of_iso_comparison RFn _
  letI : PreservesColimitsOfShape (Discrete I) RFn := by
    exact preservesColimitsOfShape_of_discrete RFn
  letI : PreservesColimitsOfShape (Discrete I) Eᵣ :=
    ModulusRestriction.derived_preservesCoproductsOfShape Λ S I
  letI : PreservesColimitsOfShape (Discrete I) Eₛ :=
    ModulusRestriction.derived_preservesCoproductsOfShape Λ T I
  letI : PreservesColimitsOfShape (Discrete I) (Eᵣ ⋙ RFn) :=
    comp_preservesColimitsOfShape Eᵣ RFn
  letI : PreservesColimitsOfShape (Discrete I) (RF ⋙ Eₛ) := by
    exact preservesColimitsOfShape_of_natIso
      (ModulusRestriction.pushforwardIso Λ f).symm
  letI (K : I → DerivedCategory
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))) :
      IsIso (sigmaComparison RF K) := by
    have hcomp : IsIso (sigmaComparison (RF ⋙ Eₛ) K) := by
      letI : PreservesColimit (Discrete.functor K) (RF ⋙ Eₛ) :=
        PreservesColimitsOfShape.preservesColimit
      exact inferInstance
    exact (ModulusRestriction.derived_sigmaComparison_isIso_iff
      (Λ := Λ) (X := T) RF K).mpr hcomp
  letI (K : I → DerivedCategory
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))) :
      PreservesColimit (Discrete.functor K) RF :=
    PreservesCoproduct.of_iso_comparison RF _
  change PreservesColimitsOfShape (Discrete I) RF
  exact preservesColimitsOfShape_of_discrete RF
end ModulePushforward


/-- On a quasi-compact target, properness supplies a finite relative
cohomological-dimension bound, hence the native `ZMod` sigma comparison is
invertible. This is the compact-target local input used by proper descent. -/
theorem properZMod_sigmaComparison_isIso_of_compactTarget
    (f : X ⟶ Y) [IsProper f] [CompactSpace Y] (n : ℕ) (hn : 0 < n)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [HasInjectiveResolutions (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (ComplexShape.up ℤ))]
    {I : Type u}
    (K : I → DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))))
    [HasCoproductsOfShape I
      (DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))))]
    [HasCoproductsOfShape I
      (DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod n))))] :
    IsIso (sigmaComparison (RightDerived.Cochain.functor
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology)) K) := by
  letI : PreservesColimitsOfShape (Discrete I)
      (RightDerived.Cochain.functor
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology)) :=
    directImage_preservesCoproducts_of_finiteCohomologicalDimension f n hn
      (Hom.cohomologicalDimension_ne_top_of_isProper_of_compactSpace f) I
  letI : PreservesColimit (Discrete.functor K)
      (RightDerived.Cochain.functor
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology)) :=
    PreservesCoproduct.of_iso_comparison _ K
  exact inferInstance






end AlgebraicGeometry.Scheme.Etale

end
