module

public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import ReasLib.Algebra.Homology.HomologicalComplex.Colimit
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.UpperResolution

/-!
# Colimits of Upper-Truncation Resolution Towers

This leaf proves the property-neutral stabilization statements for an upper-
truncation resolution and exposes two interfaces for recognizing its colimit
comparison as a quasi-isomorphism.  No sheaf, module, or ringed-site model is
fixed here. The `Construction` namespace supplies replacements from explicit
covers and refines homotopy denominators inside that replacement class.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe v u

namespace CochainComplex.UpperTruncation.Resolution

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {P : ObjectProperty A} {K : CochainComplex A ℤ}

/-- Once the cutoff contains degree `i`, the stage-to-target map is a
quasi-isomorphism at `i`. -/
theorem toTarget_quasiIsoAt_of_le_index
    (S : UpperTruncation.Resolution P K) (i : ℤ) {n : ℕ}
    (h : i ≤ UpperTruncation.index n) : QuasiIsoAt (S.toTarget n) i := by
  letI := K.quasiIsoAt_ιTruncLE (UpperTruncation.index n) i h
  dsimp [toTarget]
  infer_instance

/-- Once a cutoff contains degree `i`, the induced diagram on `i`th homology
is eventually constant from that stage. -/
theorem homologyDiagram_isEventuallyConstantFrom_of_le_index
    (S : UpperTruncation.Resolution P K) (i : ℤ) {n : ℕ}
    (h : i ≤ UpperTruncation.index n) :
    Functor.IsEventuallyConstantFrom
      (S.tower ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) i) n := by
  intro m f
  have hm : i ≤ UpperTruncation.index m := by
    have hnm := leOfHom f
    dsimp [UpperTruncation.index] at *
    omega
  letI := S.toTarget_quasiIsoAt_of_le_index i h
  letI := S.toTarget_quasiIsoAt_of_le_index i hm
  have he : S.tower.map f ≫ S.toTarget m = S.toTarget n := by
    simpa using S.cocone.w f
  have he' := congrArg (fun g => HomologicalComplex.homologyMap g i) he
  rw [HomologicalComplex.homologyMap_comp] at he'
  exact IsIso.of_isIso_fac_right he'


/-- The canonical leg at `stageForDegree i` of the mapped homology cocone is
an isomorphism. -/
noncomputable instance toTarget_homologyCocone_leg_isIso
    (S : UpperTruncation.Resolution P K) (i : ℤ) :
    IsIso (((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) i).mapCocone
      S.cocone).ι.app (UpperTruncation.stageForDegree i)) := by
  letI := S.toTarget_quasiIsoAt_of_le_index i
    (UpperTruncation.le_index_stageForDegree i)
  change IsIso (HomologicalComplex.homologyMap
    (S.toTarget (UpperTruncation.stageForDegree i)) i)
  infer_instance

/-- The legs of the target cocone after applying homology are the maps on
homology induced by the stage-to-target morphisms. -/
@[simp]
theorem toTargetHomologyCocone_ι_app
    (S : UpperTruncation.Resolution P K) (i : ℤ) (n : ℕ) :
    ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) i).mapCocone
      S.cocone).ι.app n = HomologicalComplex.homologyMap (S.toTarget n) i := rfl

/-- For every degree, applying homology to the target cocone yields a colimit
cocone because the tower is eventually constant in that degree. -/
noncomputable def toTargetHomologyCoconeIsColimit
    (S : UpperTruncation.Resolution P K) (i : ℤ) :
    IsColimit
      ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) i).mapCocone S.cocone) :=
  (homologyDiagram_isEventuallyConstantFrom_of_le_index S i
    (UpperTruncation.le_index_stageForDegree i)).isColimitOfIsIso _

/-- If degreewise homology-colimit comparisons for this resolving tower have
the canonical formula on every colimit inclusion, then the map from its
colimit to the target complex is a quasi-isomorphism. -/
theorem fromColimit_quasiIso_of_colimitHomologyIso
    (S : UpperTruncation.Resolution P K) [HasColimit S.tower]
    [∀ i : ℤ, HasColimit
      (S.tower ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) i)]
    (colimitHomologyIso : ∀ i : ℤ,
      colimit (S.tower ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) i) ≅
        (colimit S.tower).homology i)
    (colimitHomologyIso_hom_ι : ∀ (i : ℤ) (n : ℕ),
        colimit.ι
            (S.tower ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) i) n ≫
            (colimitHomologyIso i).hom =
          HomologicalComplex.homologyMap (colimit.ι S.tower n) i) :
    QuasiIso S.fromColimit := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let e := (colimit.isColimit
    (S.tower ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) i)).coconePointUniqueUpToIso
      (S.toTargetHomologyCoconeIsColimit i)
  have he : (colimitHomologyIso i).hom ≫
      HomologicalComplex.homologyMap S.fromColimit i = e.hom := by
    apply colimit.hom_ext
    intro n
    rw [← Category.assoc, colimitHomologyIso_hom_ι,
      ← HomologicalComplex.homologyMap_comp, S.ι_comp_fromColimit]
    exact (IsColimit.comp_coconePointUniqueUpToIso_hom _
      (S.toTargetHomologyCoconeIsColimit i) n).symm
  have he' : HomologicalComplex.homologyMap S.fromColimit i =
      (colimitHomologyIso i).inv ≫ e.hom := by
    rw [← he, Iso.inv_hom_id_assoc]
  rw [he']
  infer_instance

/-- If every homology functor preserves the colimit of the resolving tower,
then the canonical map from that colimit to the target is a quasi-isomorphism.
-/
theorem fromColimit_quasiIso_of_preservesColimit
    (S : UpperTruncation.Resolution P K) [HasColimit S.tower]
    [∀ i : ℤ, PreservesColimit S.tower
      (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) i)] :
    QuasiIso S.fromColimit := by
  exact HomologicalComplex.quasiIso_colimitDesc_of_mapCocone_isColimit
    S.tower S.cocone S.toTargetHomologyCoconeIsColimit

section

variable [HasColimitsOfShape ℕ A]

/-- Exact sequential colimits make the canonical map from an upper-resolution
colimit to its target a quasi-isomorphism. -/
theorem fromColimit_quasiIso_of_exactColimits
    [HasExactColimitsOfShape ℕ A] (S : UpperTruncation.Resolution P K) :
    QuasiIso S.fromColimit := by
  exact S.fromColimit_quasiIso_of_preservesColimit

attribute [instance] fromColimit_quasiIso_of_exactColimits

/-- Under the standard object-property hypotheses and exact sequential
colimits, there exists an upper-truncation resolution whose canonical colimit
map is a quasi-isomorphism. -/
theorem exists_with_quasiIso_fromColimit
    (P : ObjectProperty A) [P.ContainsZero]
    [P.IsClosedUnderFiniteCoproducts] [P.HasEpiCover]
    [HasExactColimitsOfShape ℕ A] (K : CochainComplex A ℤ) :
    ∃ S : UpperTruncation.Resolution P K, QuasiIso S.fromColimit := by
  obtain ⟨S⟩ := UpperTruncation.exists_resolution P K
  exact ⟨S, S.fromColimit_quasiIso_of_exactColimits⟩

end

section Comparison

variable {Q : ObjectProperty A} {L : CochainComplex A ℤ}
variable (S : UpperTruncation.Resolution P K) (T : UpperTruncation.Resolution Q L)
variable [HasColimit S.tower] [HasColimit T.tower]

/-- A specified map of resolving towers induces a map of their colimits.
No replacement object or tower morphism is selected from an existence theorem. -/
def colimitMap (a : S.tower ⟶ T.tower) : colimit S.tower ⟶ colimit T.tower :=
  colimit.desc S.tower ((Cocone.precompose a).obj (colimit.cocone T.tower))

/-- The induced comparison has the prescribed restriction at every stage. -/
@[reassoc (attr := simp)]
theorem ι_colimitMap (a : S.tower ⟶ T.tower) (n : ℕ) :
    colimit.ι S.tower n ≫ S.colimitMap T a =
      a.app n ≫ colimit.ι T.tower n := by
  exact colimit.ι_desc ((Cocone.precompose a).obj (colimit.cocone T.tower)) n

/-- Compatible stage maps give a commutative square with the actual
replacement-to-target morphisms. -/
@[reassoc]
theorem colimitMap_comp_fromColimit (a : S.tower ⟶ T.tower) (f : K ⟶ L)
    (ha : ∀ n, a.app n ≫ T.toTarget n = S.toTarget n ≫ f) :
    S.colimitMap T a ≫ T.fromColimit = S.fromColimit ≫ f := by
  apply colimit.hom_ext
  intro n
  simp only [ι_colimitMap_assoc, ι_comp_fromColimit,
    ι_comp_fromColimit_assoc]
  simpa only [toTarget, Category.assoc] using ha n

/-- A compatible map over a quasi-isomorphism of targets is itself a
quasi-isomorphism once both replacement comparisons are quasi-isomorphisms.
This is the denominator comparison for a supplied map of towers. -/
theorem colimitMap_quasiIso (a : S.tower ⟶ T.tower) (f : K ⟶ L)
    (ha : ∀ n, a.app n ≫ T.toTarget n = S.toTarget n ≫ f)
    [QuasiIso S.fromColimit] [QuasiIso T.fromColimit] [QuasiIso f] :
    QuasiIso (S.colimitMap T a) := by
  haveI : QuasiIso (S.colimitMap T a ≫ T.fromColimit) := by
    rw [S.colimitMap_comp_fromColimit T a f ha]
    infer_instance
  exact quasiIso_of_comp_right _ T.fromColimit

end Comparison

end CochainComplex.UpperTruncation.Resolution

universe q

namespace CochainComplex.UpperTruncation.Construction

variable {A : Type u} [Category.{v} A] [Abelian A]
variable (P : ObjectProperty A)
variable (covers : ∀ X : A, CochainComplex.Minus.TermsIn.Construction.Cover P X)
variable [P.IsClosedUnderFiniteCoproducts] [HasColimitsOfShape ℕ A]

/-- A replacement built from explicit covers, with no selection of a tower. -/
def replacement (K : CochainComplex A ℤ) : CochainComplex A ℤ :=
  colimit (resolution P covers K).tower

/-- The specified comparison of the explicitly constructed replacement. -/
abbrev replacementπ (K : CochainComplex A ℤ) : replacement P covers K ⟶ K :=
  (resolution P covers K).fromColimit

theorem replacementπ_quasiIso [HasExactColimitsOfShape ℕ A] (K : CochainComplex A ℤ) :
    QuasiIso (replacementπ P covers K) :=
  (resolution P covers K).fromColimit_quasiIso_of_exactColimits

attribute [instance] replacementπ_quasiIso

variable [HasExactColimitsOfShape ℕ A] [HasDerivedCategory.{q} A]

/-- A general denominator has a common source in the constructed replacement
class. The square is required only up to chain homotopy. No strict map of
resolving towers is assumed. -/
theorem exists_replacement_rightFraction
    {K L M : CochainComplex A ℤ} (f : K ⟶ M) (s : L ⟶ M) [QuasiIso s] :
    ∃ (R : CochainComplex A ℤ) (a : replacement P covers R ⟶ K)
      (b : replacement P covers R ⟶ L),
      QuasiIso a ∧ Nonempty (Homotopy (a ≫ f) (b ≫ s)) := by
  let H := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
  have hs : W (H.map s) := (HomotopyCategory.quotient_map_mem_quasiIso_iff s).2
    (show QuasiIso s from inferInstance)
  let φ : W.LeftFraction (H.obj K) (H.obj L) := .mk (H.map f) (H.map s) hs
  obtain ⟨ψ, hψ⟩ := φ.exists_rightFraction
  obtain ⟨X, a, ha, b, rfl⟩ := ψ.cases
  obtain ⟨R, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  obtain ⟨a, rfl⟩ := H.map_surjective a
  obtain ⟨b, rfl⟩ := H.map_surjective b
  haveI : QuasiIso a := (HomotopyCategory.quotient_map_mem_quasiIso_iff a).1 ha
  refine ⟨R, replacementπ P covers R ≫ a, replacementπ P covers R ≫ b,
    inferInstance, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  have h : H.map a ≫ H.map f = H.map b ≫ H.map s := hψ
  simpa only [Functor.map_comp, Category.assoc] using
    congrArg (fun g => H.map (replacementπ P covers R) ≫ g) h

/-- If both arrows into the target are denominators, both arrows out of the
new common replacement source are denominators as well. -/
theorem exists_replacement_common_denominator
    {K L M : CochainComplex A ℤ} (f : K ⟶ M) (s : L ⟶ M)
    [QuasiIso f] [QuasiIso s] :
    ∃ (R : CochainComplex A ℤ) (a : replacement P covers R ⟶ K)
      (b : replacement P covers R ⟶ L),
      QuasiIso a ∧ QuasiIso b ∧ Nonempty (Homotopy (a ≫ f) (b ≫ s)) := by
  obtain ⟨R, a, b, ha, ⟨h⟩⟩ := exists_replacement_rightFraction P covers f s
  letI := ha
  haveI : QuasiIso (b ≫ s) := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap, ← h.homologyMap_eq i]
    infer_instance
  exact ⟨R, a, b, ha, quasiIso_of_comp_right b s, ⟨h⟩⟩

/-- The equalizing part of the right calculus of fractions can also be
refined inside the explicitly constructed replacement class. -/
theorem exists_replacement_equalizer
    {K L M : CochainComplex A ℤ} (f g : K ⟶ L) (s : L ⟶ M) [QuasiIso s]
    (h : Nonempty (Homotopy (f ≫ s) (g ≫ s))) :
    ∃ (R : CochainComplex A ℤ) (a : replacement P covers R ⟶ K),
      QuasiIso a ∧ Nonempty (Homotopy (a ≫ f) (a ≫ g)) := by
  let H := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
  have hs : W (H.map s) := (HomotopyCategory.quotient_map_mem_quasiIso_iff s).2
    (show QuasiIso s from inferInstance)
  obtain ⟨h⟩ := h
  have he : H.map f ≫ H.map s = H.map g ≫ H.map s := by
    simpa only [Functor.map_comp] using HomotopyCategory.eq_of_homotopy _ _ h
  obtain ⟨X, a, ha, he⟩ :=
    MorphismProperty.HasRightCalculusOfFractions.ext
      (W := W) (H.map f) (H.map g) (H.map s) hs he
  obtain ⟨R, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  obtain ⟨a, rfl⟩ := H.map_surjective a
  haveI : QuasiIso a := (HomotopyCategory.quotient_map_mem_quasiIso_iff a).1 ha
  refine ⟨R, replacementπ P covers R ≫ a, inferInstance,
    ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  simpa only [Functor.map_comp, Category.assoc] using
    congrArg (fun k => H.map (replacementπ P covers R) ≫ k) he

end CochainComplex.UpperTruncation.Construction
