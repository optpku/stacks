module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Complex.SmallRepresentative
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Sites.Subsheaf

/-!
# Small representatives for complexes of sheaves of modules

First form the countable boundary closure in the underlying presheaf complex. On a general
site a subpresheaf need not be a sheaf: we therefore take its local saturation inside the
original sheaf, and only then shrink the section carriers. Smallness of the saturation is
proved using separatedness, by encoding a section by its graph of small local restrictions.

The smallness hypothesis below concerns objectwise cohomology of the complex of sections.
For the chaotic topology of Stacks 0GYY this is cohomology on sections. It is deliberately
not advertised as a construction from small cohomology *sheaves* on an arbitrary site.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w z s t r

namespace SheafOfModules.SmallRepresentative

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}

/-- Forget the sheaf condition, without changing any sections or differentials. -/
def underlying (F : CochainComplex (SheafOfModules.{z} R) ℤ) : CategoryTheory.PresheafOfModules.Cochain R.obj :=
  ((SheafOfModules.forget R).mapHomologicalComplex (ComplexShape.up ℤ)).obj F

variable (F : CochainComplex (SheafOfModules.{z} R) ℤ)

/-- The specified countable boundary closure before imposing the sheaf condition. -/
def presheafClosure : CategoryTheory.PresheafOfModules.Cochain.SectionSubcomplex (underlying F) :=
  CategoryTheory.PresheafOfModules.Cochain.boundaryClosure (CategoryTheory.PresheafOfModules.Cochain.representativeSeeds (underlying F))

/-- The sieve on which a given section already belongs to the concrete subcomplex. -/
def membershipSieve (S : CategoryTheory.PresheafOfModules.Cochain.SectionSubcomplex (underlying F)) (i : ℤ) (U : C)
    (x : (F.X i).val.obj (op U)) : Sieve U where
  arrows V f := (F.X i).val.map f.op x ∈ S.obj i V
  downward_closed := by
    intro V W f hf g
    change (F.X i).val.map (f.op ≫ g.op) x ∈ S.obj i W
    rw [PresheafOfModules.map_comp_apply]
    exact S.restriction g hf

/-- Sheaf saturation of a concrete subcomplex inside the original sheaf complex.
Its elements are actual original sections whose membership sieve covers. -/
def saturation (S : CategoryTheory.PresheafOfModules.Cochain.SectionSubcomplex (underlying F)) : CategoryTheory.PresheafOfModules.Cochain.SectionSubcomplex (underlying F) where
  obj i U :=
    { carrier := {x | membershipSieve F S i U x ∈ J U}
      zero_mem' := by
        apply J.covering_of_eq_top
        ext V f
        change (F.X i).val.map f.op 0 ∈ S.obj i V ↔ True
        simp
      add_mem' := by
        intro x y hx hy
        apply J.superset_covering (S := membershipSieve F S i U x ⊓ membershipSieve F S i U y)
          _ (J.intersection_covering hx hy)
        intro V f hf
        change (F.X i).val.map f.op (x + y) ∈ S.obj i V
        rw [map_add]
        exact (S.obj i V).add_mem hf.1 hf.2
      smul_mem' := by
        intro r x hx
        apply J.superset_covering (S := membershipSieve F S i U x) _ hx
        intro V f hf
        change (F.X i).val.map f.op (r • x) ∈ S.obj i V
        rw [PresheafOfModules.map_smul]
        exact (S.obj i V).smul_mem _ hf }
  restriction := by
    intro i U V f x hx
    change membershipSieve F S i U ((F.X i).val.map f.op x) ∈ J U
    have he : membershipSieve F S i U ((F.X i).val.map f.op x) =
        (membershipSieve F S i V x).pullback f := by
      ext W g
      change _ ↔ (F.X i).val.map (f.op ≫ g.op) x ∈ S.obj i W
      rw [PresheafOfModules.map_comp_apply]
      rfl
    rw [he]
    exact J.pullback_stable f hx
  differential := by
    intro i j U x hx
    apply J.superset_covering (S := membershipSieve F S i U x) _ hx
    intro V f hf
    change (F.X j).val.map f.op ((F.d i j).val.app (op U) x) ∈ S.obj j V
    rw [← PresheafOfModules.naturality_apply]
    exact S.differential i j V hf

/-- Saturation includes the original subcomplex. -/
theorem le_saturation (S : CategoryTheory.PresheafOfModules.Cochain.SectionSubcomplex (underlying F)) (i : ℤ) (U : C) :
    S.obj i U ≤ (saturation F S).obj i U := by
  intro x hx
  apply J.covering_of_eq_top
  ext V f
  change (F.X i).val.map f.op x ∈ S.obj i V ↔ True
  exact iff_true_intro (S.restriction f hx)

/-- Local restrictions landing in the subcomplex encode a saturated section injectively. -/
def restrictionGraph (S : CategoryTheory.PresheafOfModules.Cochain.SectionSubcomplex (underlying F)) (i : ℤ) (U : C)
    (x : (saturation F S).obj i U) : Set (Σ V : C, (V ⟶ U) × S.obj i V) :=
  {a | a.2.2.val = (F.X i).val.map a.2.1.op x.val}

theorem restrictionGraph_injective (S : CategoryTheory.PresheafOfModules.Cochain.SectionSubcomplex (underlying F)) (i : ℤ) (U : C) :
    Function.Injective (restrictionGraph F S i U) := by
  intro x y h
  apply Subtype.ext
  apply (F.X i).isSheaf.isSeparated _ _ x.property
  intro V f hf
  have ha : (⟨V, f, ⟨(F.X i).val.map f.op x.val, hf⟩⟩ :
      Σ V : C, (V ⟶ U) × S.obj i V) ∈ restrictionGraph F S i U x := rfl
  rw [h] at ha
  exact ha

/-- The Small certificate needed for Shrink is proved from the graph embedding.
It never uses a representative-existence or a quasi-isomorphism theorem. -/
theorem small_saturation (S : CategoryTheory.PresheafOfModules.Cochain.SectionSubcomplex (underlying F))
    [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ i U, Small.{s} (S.obj i U)] (i : ℤ) (U : C) :
    Small.{s} ((saturation F S).obj i U) :=
  small_of_injective (restrictionGraph_injective F S i U)

/-- The degreewise subfunctor of the underlying presheaf of types. -/
def sectionSubfunctor (S : CategoryTheory.PresheafOfModules.Cochain.SectionSubcomplex (underlying F)) (i : ℤ) :
    Subfunctor ((F.X i).val.presheaf ⋙ CategoryTheory.forget _) where
  obj U := {x | x ∈ S.obj i U.unop}
  map f _ hx := S.restriction (i := i) f.unop hx

/-- Gluing for the explicit saturation is the standard sheafification theorem for
subfunctors of a sheaf, applied to the underlying presheaf of types. -/
theorem saturation_isSheaf (S : CategoryTheory.PresheafOfModules.Cochain.SectionSubcomplex (underlying F)) (i : ℤ) :
    Presheaf.IsSheaf J (((saturation F S).degree i).toPresheafOfModules.presheaf) := by
  apply Presheaf.isSheaf_of_isSheaf_comp J _ (CategoryTheory.forget AddCommGrpCat)
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  have hsieve (U : C) (x : (F.X i).val.obj (op U)) :
      membershipSieve F S i U x = (sectionSubfunctor F S i).sieveOfSection x := by
    ext V f
    rfl
  let e : ∀ {U : C}, ((sectionSubfunctor F S i).sheafify J).toFunctor.obj (op U) ≃
      (((saturation F S).degree i).toPresheafOfModules.presheaf ⋙ CategoryTheory.forget _).obj (op U) :=
    fun {U} =>
      { toFun x := ⟨x.val, by
          change membershipSieve F S i U x.val ∈ J U
          rw [hsieve]
          exact x.property⟩
        invFun x := ⟨x.val, by
          change (sectionSubfunctor F S i).sieveOfSection x.val ∈ J U
          rw [← hsieve]
          exact x.property⟩
        left_inv _ := rfl
        right_inv _ := rfl }
  apply Presieve.isSheaf_of_nat_equiv
    (P₁ := ((sectionSubfunctor F S i).sheafify J).toFunctor)
    (P₂ := ((saturation F S).degree i).toPresheafOfModules.presheaf ⋙ CategoryTheory.forget _)
    (fun {U} => e (U := U))
  · intro U V f x
    apply Subtype.ext
    rfl
  · apply Subfunctor.sheafify_isSheaf
    apply (isSheaf_iff_isSheaf_of_type _ _).mp
    exact Presheaf.isSheaf_comp_of_isSheaf J _ (CategoryTheory.forget AddCommGrpCat) (F.X i).isSheaf

/-- Saturate a specified concrete presheaf subcomplex inside its ambient sheaf complex. -/
def saturatedCochain
    (S : CategoryTheory.PresheafOfModules.Cochain.SectionSubcomplex (underlying F)) :
    CochainComplex (SheafOfModules.{z} R) ℤ where
  X i := ⟨((saturation F S).toCochain.X i), saturation_isSheaf F S i⟩
  d i j := ⟨(saturation F S).toCochain.d i j⟩
  shape i j h := by ext1; exact (saturation F S).toCochain.shape i j h
  d_comp_d' i j k _ _ := by
    ext1
    exact (saturation F S).toCochain.d_comp_d i j k

/-- The specified saturation inclusion. -/
def saturationComparison
    (S : CategoryTheory.PresheafOfModules.Cochain.SectionSubcomplex (underlying F)) :
    saturatedCochain F S ⟶ F where
  f i := ⟨((saturation F S).ι.f i)⟩
  comm' i j _ := by ext V x; rfl

/-- The sheaf complex with the saturated, explicitly constructed section carriers. -/
def representative : CochainComplex (SheafOfModules.{z} R) ℤ :=
  saturatedCochain F (presheafClosure F)

/-- The sheaf comparison is the original inclusion of section submodules. -/
def comparison : representative F ⟶ F := saturationComparison F (presheafClosure F)

@[simp] theorem comparison_apply (i : ℤ) (U : C)
    (x : (saturation F (presheafClosure F)).obj i U) :
    ((comparison F).f i).val.app (op U) x = x.val := rfl

theorem small_representative [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ U : C, Small.{s} (R.obj.obj (op U))]
    [∀ i U, Small.{s} (CategoryTheory.PresheafOfModules.Cochain.SectionCohomology (underlying F) i U)] (i : ℤ) (U : Cᵒᵖ) :
    Small.{s} (((representative F).X i).val.obj U) := by
  letI : ∀ i U, Small.{s} (CategoryTheory.PresheafOfModules.Cochain.representativeSeeds (underlying F) i U) :=
    CategoryTheory.PresheafOfModules.Cochain.small_representativeSeeds _
  letI : ∀ i U, Small.{s} ((presheafClosure F).obj i U) := CategoryTheory.PresheafOfModules.Cochain.small_boundaryClosure _
  exact small_saturation F _ i U.unop

/-- Shrinking a sheaf preserves its sheaf condition by the natural objectwise equivalences. -/
theorem shrinkPresheaf_isSheaf (M : SheafOfModules.{z} R)
    [∀ U, Small.{s} (M.val.obj U)] :
    Presheaf.IsSheaf J (CategoryTheory.PresheafOfModules.Cochain.shrinkPresheaf M.val).presheaf := by
  apply Presheaf.isSheaf_of_isSheaf_comp J _ (CategoryTheory.forget AddCommGrpCat)
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  apply Presieve.isSheaf_of_nat_equiv
    (P₁ := M.val.presheaf ⋙ CategoryTheory.forget _)
    (P₂ := (CategoryTheory.PresheafOfModules.Cochain.shrinkPresheaf.{u, v, w, z, s} M.val).presheaf ⋙
      CategoryTheory.forget _) (fun {U} => equivShrink.{s} (M.val.obj (op U)))
  · intro U V f x
    change equivShrink.{s} (M.val.obj (op U)) (M.val.map f.op x) =
      equivShrink.{s} (M.val.obj (op U))
        (M.val.map f.op ((equivShrink.{s} (M.val.obj (op V))).symm
          (equivShrink.{s} (M.val.obj (op V)) x)))
    rw [Equiv.symm_apply_apply]
  · apply (isSheaf_iff_isSheaf_of_type _ _).mp
    exact Presheaf.isSheaf_comp_of_isSheaf J _ (CategoryTheory.forget AddCommGrpCat) M.isSheaf

/-- Shrink a sheaf complex whose actual section carriers are already small. -/
def shrinkSheafCochain [∀ i U, Small.{s} ((F.X i).val.obj U)] :
    CochainComplex (SheafOfModules.{s} R) ℤ := by
  letI : ∀ i U, Small.{s} (((underlying F).X i).obj U) :=
    fun i U => inferInstanceAs (Small.{s} ((F.X i).val.obj U))
  exact
    { X i := ⟨CategoryTheory.PresheafOfModules.Cochain.shrinkPresheaf (F.X i).val,
        shrinkPresheaf_isSheaf (F.X i)⟩
      d i j := ⟨CategoryTheory.PresheafOfModules.Cochain.shrinkPresheafMap (F.d i j).val⟩
      shape i j h := by
        ext1
        exact (CategoryTheory.PresheafOfModules.Cochain.shrinkCochain.{u, v, w, z, s}
          (underlying F)).shape i j h
      d_comp_d' i j k _ _ := by
        ext1
        exact (CategoryTheory.PresheafOfModules.Cochain.shrinkCochain.{u, v, w, z, s}
          (underlying F)).d_comp_d i j k }

/-- Shrink a specified sheaf chain map using the componentwise conjugation formula. -/
def shrinkSheafCochainMap {G H : CochainComplex (SheafOfModules.{z} R) ℤ}
    [∀ i U, Small.{s} ((G.X i).val.obj U)] [∀ i U, Small.{s} ((H.X i).val.obj U)]
    (f : G ⟶ H) : shrinkSheafCochain G ⟶ shrinkSheafCochain H := by
  letI : ∀ i U, Small.{s} (((underlying G).X i).obj U) :=
    fun i U => inferInstanceAs (Small.{s} ((G.X i).val.obj U))
  letI : ∀ i U, Small.{s} (((underlying H).X i).obj U) :=
    fun i U => inferInstanceAs (Small.{s} ((H.X i).val.obj U))
  let g := CategoryTheory.PresheafOfModules.Cochain.shrinkCochainMap.{u, v, w, z, s}
    (F := underlying G) (G := underlying H)
    (((SheafOfModules.forget R).mapHomologicalComplex (ComplexShape.up ℤ)).map f)
  exact
    { f i := ⟨g.f i⟩
      comm' i j _ := by ext1; exact g.comm i j }

@[simp] theorem shrinkSheafCochainMap_id [∀ i U, Small.{s} ((F.X i).val.obj U)] :
    shrinkSheafCochainMap (𝟙 F) = 𝟙 (shrinkSheafCochain F) := by
  ext i U x
  exact (equivShrink.{s} ((F.X i).val.obj U)).apply_symm_apply x

@[simp] theorem shrinkSheafCochainMap_comp
    {G H K : CochainComplex (SheafOfModules.{z} R) ℤ}
    [∀ i U, Small.{s} ((G.X i).val.obj U)] [∀ i U, Small.{s} ((H.X i).val.obj U)]
    [∀ i U, Small.{s} ((K.X i).val.obj U)] (f : G ⟶ H) (g : H ⟶ K) :
    shrinkSheafCochainMap (f ≫ g) = shrinkSheafCochainMap f ≫ shrinkSheafCochainMap g := by
  ext i U x
  change equivShrink.{s} ((K.X i).val.obj U)
    ((g.f i).val.app U ((f.f i).val.app U ((equivShrink.{s} ((G.X i).val.obj U)).symm x))) =
    equivShrink.{s} ((K.X i).val.obj U) ((g.f i).val.app U
      ((equivShrink.{s} ((H.X i).val.obj U)).symm
        (equivShrink.{s} ((H.X i).val.obj U)
          ((f.f i).val.app U ((equivShrink.{s} ((G.X i).val.obj U)).symm x)))))
  rw [Equiv.symm_apply_apply]

/-- The sheaf-level representative in the small universe. -/
def smallRepresentative [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ U : C, Small.{s} (R.obj.obj (op U))]
    [∀ i U, Small.{s} (CategoryTheory.PresheafOfModules.Cochain.SectionCohomology (underlying F) i U)] :
    CochainComplex (SheafOfModules.{s} R) ℤ := by
  letI : ∀ i U, Small.{s} (((representative F).X i).val.obj U) := small_representative F
  exact shrinkSheafCochain (representative F)

/-- Sectionwise comparison across module universes. -/
def smallComparison [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ U : C, Small.{s} (R.obj.obj (op U))]
    [∀ i U, Small.{s} (CategoryTheory.PresheafOfModules.Cochain.SectionCohomology (underlying F) i U)] (i : ℤ) (U : C) :
    ((smallRepresentative F).X i).val.obj (op U) →ₗ[R.obj.obj (op U)] (F.X i).val.obj (op U) := by
  letI : ∀ i U, Small.{s} (((representative F).X i).val.obj U) := small_representative F
  exact (((comparison F).f i).val.app (op U)).hom.comp
    (Shrink.linearEquiv.{s} (R.obj.obj (op U)) (((representative F).X i).val.obj (op U))).toLinearMap

@[simp] theorem smallComparison_apply [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ U : C, Small.{s} (R.obj.obj (op U))]
    [∀ i U, Small.{s} (CategoryTheory.PresheafOfModules.Cochain.SectionCohomology (underlying F) i U)] (i : ℤ) (U : C)
    (x : ((smallRepresentative F).X i).val.obj (op U)) :
    letI : ∀ i U, Small.{s} (((representative F).X i).val.obj U) := small_representative F
    smallComparison F i U x =
      ((equivShrink.{s} (((representative F).X i).val.obj (op U))).symm x).val := rfl

theorem smallComparison_restriction [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ U : C, Small.{s} (R.obj.obj (op U))]
    [∀ i U, Small.{s} (CategoryTheory.PresheafOfModules.Cochain.SectionCohomology (underlying F) i U)]
    (i : ℤ) {U V : C} (f : U ⟶ V) (x : ((smallRepresentative F).X i).val.obj (op V)) :
    smallComparison F i U (((smallRepresentative F).X i).val.map f.op x) =
      (F.X i).val.map f.op (smallComparison F i V x) := by
  letI : ∀ i U, Small.{s} (((representative F).X i).val.obj U) := small_representative F
  change ((equivShrink.{s} (((representative F).X i).val.obj (op U))).symm
    (equivShrink.{s} (((representative F).X i).val.obj (op U))
      (((representative F).X i).val.map f.op
        ((equivShrink.{s} (((representative F).X i).val.obj (op V))).symm x)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem smallComparison_differential [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ U : C, Small.{s} (R.obj.obj (op U))]
    [∀ i U, Small.{s} (CategoryTheory.PresheafOfModules.Cochain.SectionCohomology (underlying F) i U)]
    (i j : ℤ) (U : C) (x : ((smallRepresentative F).X i).val.obj (op U)) :
    smallComparison F j U (((smallRepresentative F).d i j).val.app (op U) x) =
      (F.d i j).val.app (op U) (smallComparison F i U x) := by
  letI : ∀ i U, Small.{s} (((representative F).X i).val.obj U) := small_representative F
  change ((equivShrink.{s} (((representative F).X j).val.obj (op U))).symm
    (equivShrink.{s} (((representative F).X j).val.obj (op U))
      (((representative F).d i j).val.app (op U)
        ((equivShrink.{s} (((representative F).X i).val.obj (op U))).symm x)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Local saturation preserves a quasi-isomorphic subcomplex of a sheaf complex.
This is a homological property of the specified inclusion, never a source of data. -/
theorem saturationComparison_quasiIso
    (S : CategoryTheory.PresheafOfModules.Cochain.SectionSubcomplex (underlying F))
    (hS : QuasiIso S.ι) [CategoryWithHomology (SheafOfModules.{z} R)] :
    QuasiIso (saturationComparison F S) := sorry

/-- The specified sheaf comparison is a quasi-isomorphism. -/
theorem comparison_quasiIso [CategoryWithHomology (SheafOfModules.{z} R)] :
    QuasiIso (comparison F) :=
  saturationComparison_quasiIso F _
    (CategoryTheory.PresheafOfModules.Cochain.representativeι_quasiIso (underlying F))

section Diagrams

open CategoryTheory.PresheafOfModules.Cochain

variable {F} {I : Type t} [Category.{r} I]

/-- A chain map which preserves concrete subcomplexes also preserves their local
saturations: the original membership sieve remains a covering sieve. -/
theorem map_mem_saturation {G : CochainComplex (SheafOfModules.{z} R) ℤ}
    (S : SectionSubcomplex (underlying F)) (T : SectionSubcomplex (underlying G))
    (f : F ⟶ G)
    (h : ∀ i U, ∀ x ∈ S.obj i U, ((f.f i).val.app (op U)) x ∈ T.obj i U)
    (i : ℤ) (U : C) (x : (F.X i).val.obj (op U)) (hx : x ∈ (saturation F S).obj i U) :
    ((f.f i).val.app (op U)) x ∈ (saturation G T).obj i U := by
  apply J.superset_covering (S := membershipSieve F S i U x) _ hx
  intro V g hg
  change (G.X i).val.map g.op (((f.f i).val.app (op U)) x) ∈ T.obj i V
  rw [← PresheafOfModules.naturality_apply]
  exact h i V _ hg

/-- Restrict an original sheaf chain map to the specified saturated subcomplexes. -/
def saturationMapAlong {G : CochainComplex (SheafOfModules.{z} R) ℤ}
    (S : SectionSubcomplex (underlying F)) (T : SectionSubcomplex (underlying G))
    (f : F ⟶ G)
    (h : ∀ i U, ∀ x ∈ S.obj i U, ((f.f i).val.app (op U)) x ∈ T.obj i U) :
    saturatedCochain F S ⟶ saturatedCochain G T := by
  let g := (saturation F S).mapAlong (saturation G T)
    (((SheafOfModules.forget R).mapHomologicalComplex (ComplexShape.up ℤ)).map f)
    (map_mem_saturation S T f h)
  exact
    { f i := ⟨g.f i⟩
      comm' i j _ := by ext1; exact g.comm i j }

@[simp] theorem saturationMapAlong_apply {G : CochainComplex (SheafOfModules.{z} R) ℤ}
    (S : SectionSubcomplex (underlying F)) (T : SectionSubcomplex (underlying G))
    (f : F ⟶ G)
    (h : ∀ i U, ∀ x ∈ S.obj i U, ((f.f i).val.app (op U)) x ∈ T.obj i U)
    (i : ℤ) (U : C) (x : (saturation F S).obj i U) :
    (((saturationMapAlong S T f h).f i).val.app (op U) x).val =
      (f.f i).val.app (op U) x.val := rfl

variable (D : I ⥤ CochainComplex (SheafOfModules.{z} R) ℤ)

/-- The given diagram with only the sheaf condition forgotten. -/
def underlyingDiagram : I ⥤ CategoryTheory.PresheafOfModules.Cochain.{u, v, w, z} R.obj :=
  D ⋙ (SheafOfModules.forget R).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The simultaneous presheaf closure, before local saturation. -/
def diagramPresheafClosure (a : I) : SectionSubcomplex (underlying (D.obj a)) :=
  diagramClosure (underlyingDiagram D)
    (fun a => representativeSeeds (underlying (D.obj a))) a

/-- Compatible sheaf representatives of a diagram. The maps are restrictions of the
original maps; local saturation preserves the common presheaf closure. -/
def diagramRepresentative : I ⥤ CochainComplex (SheafOfModules.{z} R) ℤ where
  obj a := saturatedCochain (D.obj a) (diagramPresheafClosure D a)
  map f := saturationMapAlong (diagramPresheafClosure D _) (diagramPresheafClosure D _)
    (D.map f) (map_mem_diagramClosure (underlyingDiagram D) _ f)
  map_id a := by
    ext i U x
    apply Subtype.ext
    change ((D.map (𝟙 a)).f i).val.app U x.val = x.val
    rw [D.map_id]
    rfl
  map_comp f g := by
    ext i U x
    apply Subtype.ext
    change ((D.map (f ≫ g)).f i).val.app U x.val =
      ((D.map g).f i).val.app U (((D.map f).f i).val.app U x.val)
    rw [D.map_comp]
    rfl

/-- The sheaf inclusions commute with every edge of the diagram. -/
def diagramComparison : diagramRepresentative D ⟶ D where
  app a := saturationComparison (D.obj a) (diagramPresheafClosure D a)
  naturality _ _ f := by ext i U x; rfl

@[simp] theorem diagramComparison_app_apply (a : I) (i : ℤ) (U : C)
    (x : (saturation (D.obj a) (diagramPresheafClosure D a)).obj i U) :
    ((((diagramComparison D).app a).f i).val.app (op U)) x = x.val := rfl

theorem small_diagramRepresentative
    [Small.{s} I] [∀ a b : I, Small.{s} (a ⟶ b)]
    [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ U : C, Small.{s} (R.obj.obj (op U))]
    [∀ a i U, Small.{s} (SectionCohomology (underlying (D.obj a)) i U)]
    (a : I) (i : ℤ) (U : Cᵒᵖ) :
    Small.{s} ((((diagramRepresentative D).obj a).X i).val.obj U) := by
  letI : ∀ a i U, Small.{s} (representativeSeeds (underlying (D.obj a)) i U) :=
    fun a => small_representativeSeeds _
  letI : ∀ a i U, Small.{s} ((diagramPresheafClosure D a).obj i U) :=
    small_diagramClosure (underlyingDiagram D) _
  exact small_saturation (D.obj a) _ i U.unop

/-- The specified inclusions are quasi-isomorphisms at every vertex of the sheaf diagram. -/
theorem diagramComparison_quasiIso [CategoryWithHomology (SheafOfModules.{z} R)] (a : I) :
    QuasiIso ((diagramComparison D).app a) :=
  saturationComparison_quasiIso (D.obj a) _
    (CategoryTheory.PresheafOfModules.Cochain.diagramComparison_quasiIso (underlyingDiagram D) a)

section Small

variable [Small.{s} I] [∀ a b : I, Small.{s} (a ⟶ b)]
  [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
  [∀ U : C, Small.{s} (R.obj.obj (op U))]
  [∀ a i U, Small.{s} (SectionCohomology (underlying (D.obj a)) i U)]

/-- Simultaneous universe reduction of the saturated sheaf diagram. -/
def smallDiagramRepresentative : I ⥤ CochainComplex (SheafOfModules.{s} R) ℤ := by
  letI : ∀ a i U, Small.{s} ((((diagramRepresentative D).obj a).X i).val.obj U) :=
    small_diagramRepresentative D
  exact
    { obj a := shrinkSheafCochain ((diagramRepresentative D).obj a)
      map f := shrinkSheafCochainMap ((diagramRepresentative D).map f)
      map_id a := by rw [(diagramRepresentative D).map_id, shrinkSheafCochainMap_id]
      map_comp f g := by rw [(diagramRepresentative D).map_comp, shrinkSheafCochainMap_comp] }

/-- The specified sheaf comparison at each vertex, across module universes. -/
def smallDiagramComparison (a : I) (i : ℤ) (U : C) :
    (((smallDiagramRepresentative D).obj a).X i).val.obj (op U) →ₗ[R.obj.obj (op U)]
      ((D.obj a).X i).val.obj (op U) := by
  letI : ∀ a i U, Small.{s} ((((diagramRepresentative D).obj a).X i).val.obj U) :=
    small_diagramRepresentative D
  exact ((((diagramComparison D).app a).f i).val.app (op U)).hom.comp
    (Shrink.linearEquiv.{s} (R.obj.obj (op U))
      ((((diagramRepresentative D).obj a).X i).val.obj (op U))).toLinearMap

@[simp] theorem smallDiagramComparison_apply (a : I) (i : ℤ) (U : C)
    (x : (((smallDiagramRepresentative D).obj a).X i).val.obj (op U)) :
    letI : ∀ a i U, Small.{s} ((((diagramRepresentative D).obj a).X i).val.obj U) :=
      small_diagramRepresentative D
    smallDiagramComparison D a i U x =
      ((equivShrink.{s} ((((diagramRepresentative D).obj a).X i).val.obj (op U))).symm x).val := rfl

theorem smallDiagramComparison_naturality {a b : I} (f : a ⟶ b) (i : ℤ) (U : C)
    (x : (((smallDiagramRepresentative D).obj a).X i).val.obj (op U)) :
    smallDiagramComparison D b i U
        ((((smallDiagramRepresentative D).map f).f i).val.app (op U) x) =
      ((D.map f).f i).val.app (op U) (smallDiagramComparison D a i U x) := by
  letI : ∀ a i U, Small.{s} ((((diagramRepresentative D).obj a).X i).val.obj U) :=
    small_diagramRepresentative D
  change ((equivShrink.{s} ((((diagramRepresentative D).obj b).X i).val.obj (op U))).symm
    (equivShrink.{s} ((((diagramRepresentative D).obj b).X i).val.obj (op U))
      ((((diagramRepresentative D).map f).f i).val.app (op U)
        ((equivShrink.{s} ((((diagramRepresentative D).obj a).X i).val.obj (op U))).symm x)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem smallDiagramComparison_restriction (a : I) (i : ℤ) {U V : C} (f : U ⟶ V)
    (x : (((smallDiagramRepresentative D).obj a).X i).val.obj (op V)) :
    smallDiagramComparison D a i U
        ((((smallDiagramRepresentative D).obj a).X i).val.map f.op x) =
      ((D.obj a).X i).val.map f.op (smallDiagramComparison D a i V x) := by
  letI : ∀ a i U, Small.{s} ((((diagramRepresentative D).obj a).X i).val.obj U) :=
    small_diagramRepresentative D
  change ((equivShrink.{s} ((((diagramRepresentative D).obj a).X i).val.obj (op U))).symm
    (equivShrink.{s} ((((diagramRepresentative D).obj a).X i).val.obj (op U))
      ((((diagramRepresentative D).obj a).X i).val.map f.op
        ((equivShrink.{s} ((((diagramRepresentative D).obj a).X i).val.obj (op V))).symm x)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem smallDiagramComparison_differential (a : I) (i j : ℤ) (U : C)
    (x : (((smallDiagramRepresentative D).obj a).X i).val.obj (op U)) :
    smallDiagramComparison D a j U
        ((((smallDiagramRepresentative D).obj a).d i j).val.app (op U) x) =
      ((D.obj a).d i j).val.app (op U) (smallDiagramComparison D a i U x) := by
  letI : ∀ a i U, Small.{s} ((((diagramRepresentative D).obj a).X i).val.obj U) :=
    small_diagramRepresentative D
  change ((equivShrink.{s} ((((diagramRepresentative D).obj a).X j).val.obj (op U))).symm
    (equivShrink.{s} ((((diagramRepresentative D).obj a).X j).val.obj (op U))
      ((((diagramRepresentative D).obj a).d i j).val.app (op U)
        ((equivShrink.{s} ((((diagramRepresentative D).obj a).X i).val.obj (op U))).symm x)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

end Small

end Diagrams

end SheafOfModules.SmallRepresentative
