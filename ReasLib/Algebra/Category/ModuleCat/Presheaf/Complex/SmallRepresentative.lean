module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Complex.SmallSubcomplex
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Derived
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Small representatives in the derived category of presheaf modules

The size of a derived object is the least section-cardinality of a representing cochain complex.
This file records the resulting small-representative theorem using an actual subobject of any
chosen representative.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w z s t r

namespace CategoryTheory.PresheafOfModules.Cochain

variable {C : Type u} [Category.{v} C]
variable (O : Cᵒᵖ ⥤ RingCat.{w})

section Derived

variable [HasDerivedCategory (PresheafOfModules.{z} O)]

/-- The least section-cardinality among cochain complexes representing a derived object. -/
@[stacks 0GYY "cardinality of a derived presheaf module"]
def derivedObjectCardinal (K : DerivedCategory (PresheafOfModules.{z} O)) :
    Cardinal.{max (max u v) (max w z)} :=
  sInf {kappa : Cardinal.{max (max u v) (max w z)} |
    ∃ (F : Cochain.{u, v, w, z} O) (_ : DerivedCategory.Q.obj F ≅ K),
      sectionsCardinal F ≤ kappa}

scoped[ModulesOnCategoryCardinal] notation:max "sizeD[" O "](" K ")" =>
  CategoryTheory.PresheafOfModules.Cochain.derivedObjectCardinal O K

/-- Every chosen representative bounds the least representative cardinal from above. -/
theorem derivedObjectCardinal_le_of_representation
    {K : DerivedCategory (PresheafOfModules.{z} O)}
    (F : Cochain.{u, v, w, z} O) (e : DerivedCategory.Q.obj F ≅ K) :
    derivedObjectCardinal O K ≤ sectionsCardinal F := by
  apply csInf_le
  · exact ⟨0, fun _ _ => zero_le⟩
  · exact ⟨F, e, le_rfl⟩

/-- The canonical isomorphism from a subcomplex representative to the represented derived
object, obtained from an invertible localized inclusion. -/
noncomputable def representationIsoOfSubcomplex
    {K : DerivedCategory (PresheafOfModules.{z} O)}
    {F : Cochain.{u, v, w, z} O} (e : DerivedCategory.Q.obj F ≅ K)
    {G : Subobject F} (hG : IsIso (DerivedCategory.Q.map G.arrow)) :
    DerivedCategory.Q.obj (G : Cochain.{u, v, w, z} O) ≅ K :=
  @asIso _ _ _ _ (DerivedCategory.Q.map G.arrow) hG ≪≫ e

/-- The forward map of `representationIsoOfSubcomplex` is the localized inclusion followed by
the chosen representation isomorphism. -/
theorem representationIsoOfSubcomplex_hom
    {K : DerivedCategory (PresheafOfModules.{z} O)}
    {F : Cochain.{u, v, w, z} O} (e : DerivedCategory.Q.obj F ≅ K)
    {G : Subobject F} (hG : IsIso (DerivedCategory.Q.map G.arrow)) :
    (representationIsoOfSubcomplex O e hG).hom =
      DerivedCategory.Q.map G.arrow ≫ e.hom := rfl

/-- Lemma 21.43.7 (0GYY): one cardinal uniformly bounds a subcomplex of any chosen
representative which still represents the same derived object. -/
@[stacks 0GYY]
theorem exists_small_representative_subcomplex :
    ∃ kappa : Cardinal.{max (max u v) (max w z)},
      ∀ (K : DerivedCategory (PresheafOfModules.{z} O))
        (F : Cochain.{u, v, w, z} O) (_ : DerivedCategory.Q.obj F ≅ K),
        ∃ G : Subobject F,
          IsIso (DerivedCategory.Q.map G.arrow) ∧
            subcomplexCardinal G ≤ max kappa (derivedObjectCardinal O K) := sorry

/-- A subcomplex which remains a representative also bounds the least representative cardinal. -/
theorem derivedObjectCardinal_le_of_subcomplex
    {K : DerivedCategory (PresheafOfModules.{z} O)}
    {F : Cochain.{u, v, w, z} O} (e : DerivedCategory.Q.obj F ≅ K)
    {G : Subobject F} (hG : IsIso (DerivedCategory.Q.map G.arrow)) :
    derivedObjectCardinal O K ≤ subcomplexCardinal G :=
  derivedObjectCardinal_le_of_representation O _ (representationIsoOfSubcomplex O e hG)

end Derived

section Construction

variable {O} (F : Cochain.{u, v, w, z} O)

/-- Cycles of the complex of sections, before taking any sheafification. -/
def sectionCycles (i : ℤ) (U : C) :=
  LinearMap.ker ((F.d i (i + 1)).app (op U)).hom

/-- The differential with its codomain restricted to cycles. -/
def boundaryToCycles (i : ℤ) (U : C) :
    (F.X (i - 1)).obj (op U) →ₗ[O.obj (op U)] sectionCycles F i U where
  toFun x := ⟨(F.d (i - 1) i).app (op U) x, by
    exact congrArg (fun f : F.X (i - 1) ⟶ F.X (i + 1) => f.app (op U) x)
      (F.d_comp_d (i - 1) i (i + 1))⟩
  map_add' := by intros; apply Subtype.ext; exact ((F.d (i - 1) i).app (op U)).hom.map_add _ _
  map_smul' := by intros; apply Subtype.ext; exact ((F.d (i - 1) i).app (op U)).hom.map_smul _ _

/-- Objectwise cohomology. On the chaotic site this is precisely cohomology on sections;
on a general site it must not be confused with sections of the cohomology sheaf. -/
abbrev SectionCohomology (i : ℤ) (U : C) :=
  sectionCycles F i U ⧸ LinearMap.range (boundaryToCycles F i U)

/-- A cycle lifting a specified quotient class. The existence proof is the proved surjectivity
of the quotient map, not the small-representative existence theorem. -/
def cycleRepresentative (i : ℤ) (U : C) (a : SectionCohomology F i U) : sectionCycles F i U :=
  Classical.choose (Submodule.Quotient.mk_surjective (LinearMap.range (boundaryToCycles F i U)) a)

@[simp] theorem cycleRepresentative_class (i : ℤ) (U : C) (a : SectionCohomology F i U) :
    Submodule.Quotient.mk (cycleRepresentative F i U a) = a :=
  Classical.choose_spec (Submodule.Quotient.mk_surjective
    (LinearMap.range (boundaryToCycles F i U)) a)

/-- One actual cycle per objectwise cohomology class. -/
def representativeSeeds : SectionFamily F := fun i U =>
  Set.range (fun a : SectionCohomology F i U => (cycleRepresentative F i U a).val)

theorem small_representativeSeeds [∀ i U, Small.{s} (SectionCohomology F i U)] (i : ℤ) (U : C) :
    Small.{s} (representativeSeeds F i U) := by
  unfold representativeSeeds
  infer_instance

variable {F}

/-- Index only the sections already present which are boundaries in the original complex.
Indexing all their preimages instead would destroy smallness. -/
abbrev BoundaryIndex (S : SectionSubcomplex F) (i : ℤ) (U : C) :=
  {y : S.obj (i + 1) U //
    ∃ x : (F.X i).obj (op U), (F.d i (i + 1)).app (op U) x = y.val}

/-- One preimage in the original complex of a specified boundary. -/
def boundaryPreimage (S : SectionSubcomplex F) (i : ℤ) (U : C)
    (b : BoundaryIndex S i U) : (F.X i).obj (op U) := b.property.choose

@[simp] theorem differential_boundaryPreimage (S : SectionSubcomplex F) (i : ℤ) (U : C)
    (b : BoundaryIndex S i U) :
    (F.d i (i + 1)).app (op U) (boundaryPreimage S i U b) = b.val.val := b.property.choose_spec

/-- The countable construction: close under module operations, restriction and differential,
then adjoin one original preimage for each boundary currently present. -/
def boundaryStages (Omega : SectionFamily F) : ℕ → SectionFamily F
  | 0 => Omega
  | n + 1 => fun i U => (generatedSubmodule (boundaryStages Omega n) i U : Set _) ∪
      Set.range (boundaryPreimage (generatedSections (boundaryStages Omega n)) i U)

@[simp] theorem boundaryStages_zero (Omega : SectionFamily F) : boundaryStages Omega 0 = Omega := rfl

@[simp] theorem boundaryStages_succ (Omega : SectionFamily F) (n : ℕ) (i : ℤ) (U : C) :
    boundaryStages Omega (n + 1) i U =
      (generatedSubmodule (boundaryStages Omega n) i U : Set _) ∪
        Set.range (boundaryPreimage (generatedSections (boundaryStages Omega n)) i U) := rfl

theorem boundaryStages_le_succ (Omega : SectionFamily F) (n : ℕ) (i : ℤ) (U : C) :
    boundaryStages Omega n i U ⊆ boundaryStages Omega (n + 1) i U :=
  fun _ hx => Or.inl (seed_mem_generated _ i U hx)

theorem generated_boundaryStages_mono (Omega : SectionFamily F) (i : ℤ) (U : C) :
    Monotone (fun n => generatedSubmodule (boundaryStages Omega n) i U) := by
  apply monotone_nat_of_le_succ
  intro n
  exact generatedSubmodule_mono (boundaryStages_le_succ Omega n) i U

/-- The increasing union of the generated stages. -/
def boundaryClosure (Omega : SectionFamily F) : SectionSubcomplex F where
  obj i U :=
    { carrier := {x | ∃ n, x ∈ generatedSubmodule (boundaryStages Omega n) i U}
      zero_mem' := ⟨0, (generatedSubmodule (boundaryStages Omega 0) i U).zero_mem⟩
      add_mem' := by
        rintro x y ⟨n, hn⟩ ⟨m, hm⟩
        exact ⟨max n m, (generatedSubmodule (boundaryStages Omega (max n m)) i U).add_mem
          (generated_boundaryStages_mono Omega i U (le_max_left n m) hn)
          (generated_boundaryStages_mono Omega i U (le_max_right n m) hm)⟩
      smul_mem' := by
        rintro r x ⟨n, hn⟩
        exact ⟨n, (generatedSubmodule (boundaryStages Omega n) i U).smul_mem r hn⟩ }
  restriction f := by
    rintro x ⟨n, hn⟩
    exact ⟨n, generated_restriction _ f hn⟩
  differential i j U := by
    rintro x ⟨n, hn⟩
    exact ⟨n, generated_differential _ i j U hn⟩

@[simp] theorem mem_boundaryClosure (Omega : SectionFamily F) (i : ℤ) (U : C)
    (x : (F.X i).obj (op U)) :
    x ∈ (boundaryClosure Omega).obj i U ↔
      ∃ n, x ∈ generatedSubmodule (boundaryStages Omega n) i U := Iff.rfl

theorem seed_mem_boundaryClosure (Omega : SectionFamily F) (i : ℤ) (U : C)
    {x : (F.X i).obj (op U)} (hx : x ∈ Omega i U) :
    x ∈ (boundaryClosure Omega).obj i U := ⟨0, seed_mem_generated Omega i U hx⟩

/-- Every boundary present in the union has an original preimage in the next stage, hence
in the union. This is the injectivity half missing from seed closure alone. -/
theorem boundaryClosure_has_preimage (Omega : SectionFamily F) (i : ℤ) (U : C)
    {x : (F.X (i + 1)).obj (op U)} (hx : x ∈ (boundaryClosure Omega).obj (i + 1) U)
    (hb : ∃ y : (F.X i).obj (op U), (F.d i (i + 1)).app (op U) y = x) :
    ∃ y ∈ (boundaryClosure Omega).obj i U, (F.d i (i + 1)).app (op U) y = x := by
  obtain ⟨n, hn⟩ := hx
  let b : BoundaryIndex (generatedSections (boundaryStages Omega n)) i U := ⟨⟨x, hn⟩, hb⟩
  refine ⟨boundaryPreimage _ i U b, ⟨n + 1, seed_mem_generated _ i U ?_⟩, ?_⟩
  · exact Or.inr ⟨b, rfl⟩
  · exact differential_boundaryPreimage _ i U b

theorem small_boundaryStages (Omega : SectionFamily F)
    [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ U : C, Small.{s} (O.obj (op U))] [∀ i U, Small.{s} (Omega i U)] :
    ∀ n i U, Small.{s} (boundaryStages Omega n i U) := by
  intro n
  induction n with
  | zero => exact fun i U => inferInstanceAs (Small.{s} (Omega i U))
  | succ n ih =>
    letI : ∀ i U, Small.{s} (boundaryStages Omega n i U) := ih
    letI : ∀ i U, Small.{s} (generatedSubmodule (boundaryStages Omega n) i U) :=
      small_generatedSubmodule _
    intro i U
    letI : Small.{s} (BoundaryIndex (generatedSections (boundaryStages Omega n)) i U) :=
      small_subtype (generatedSubmodule (boundaryStages Omega n) (i + 1) U) _
    rw [boundaryStages_succ]
    infer_instance

theorem small_boundaryClosure (Omega : SectionFamily F)
    [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ U : C, Small.{s} (O.obj (op U))] [∀ i U, Small.{s} (Omega i U)] (i : ℤ) (U : C) :
    Small.{s} ((boundaryClosure Omega).obj i U) := by
  letI : ∀ n i U, Small.{s} (boundaryStages Omega n i U) := small_boundaryStages Omega
  letI : ∀ n, Small.{s} (generatedSubmodule (boundaryStages Omega n) i U) :=
    fun n => small_generatedSubmodule _ i U
  let f : (Σ n, generatedSubmodule (boundaryStages Omega n) i U) →
      (boundaryClosure Omega).obj i U := fun a => ⟨a.2.val, a.1, a.2.property⟩
  apply small_of_surjective (f := f)
  rintro ⟨x, n, hn⟩
  exact ⟨⟨n, ⟨x, hn⟩⟩, rfl⟩

/-- Universe reduction of an actually small presheaf. All maps are conjugated by
`equivShrink`; this operation makes no choice of a representative complex. -/
def shrinkPresheaf (M : PresheafOfModules.{z} O) [∀ U, Small.{s} (M.obj U)] :
    PresheafOfModules.{s} O where
  obj U := ModuleCat.of (O.obj U) (Shrink.{s} (M.obj U))
  map {U V} f := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (O.map f).hom).obj
      (ModuleCat.of (O.obj V) (Shrink.{s} (M.obj V))))
    { toFun x := equivShrink.{s} (M.obj V) (M.map f ((equivShrink.{s} (M.obj U)).symm x))
      map_add' := by intros; simp only [equivShrink_symm_add, map_add, equivShrink_add]
      map_smul' := by
        intro r x
        change equivShrink.{s} (M.obj V) (M.map f
          ((equivShrink.{s} (M.obj U)).symm (r • x))) =
            (O.map f).hom r • equivShrink.{s} (M.obj V)
              (M.map f ((equivShrink.{s} (M.obj U)).symm x))
        simp only [equivShrink_symm_smul, PresheafOfModules.map_smul, equivShrink_smul] }
  map_id := by
    intro U
    ext x
    change equivShrink.{s} (M.obj U) (M.map (𝟙 U) ((equivShrink.{s} (M.obj U)).symm x)) = x
    simp
  map_comp := by
    intro U V W f g
    ext x
    change equivShrink.{s} (M.obj W) (M.map (f ≫ g) ((equivShrink.{s} (M.obj U)).symm x)) =
      equivShrink.{s} (M.obj W) (M.map g ((equivShrink.{s} (M.obj V)).symm
        (equivShrink.{s} (M.obj V) (M.map f ((equivShrink.{s} (M.obj U)).symm x)))))
    rw [M.map_comp_apply]
    simp only [Equiv.symm_apply_apply]

/-- Universe reduction of a specified morphism. -/
def shrinkPresheafMap {M N : PresheafOfModules.{z} O}
    [∀ U, Small.{s} (M.obj U)] [∀ U, Small.{s} (N.obj U)] (f : M ⟶ N) :
    shrinkPresheaf M ⟶ shrinkPresheaf N where
  app U := ModuleCat.ofHom
    { toFun x := equivShrink.{s} (N.obj U) (f.app U ((equivShrink.{s} (M.obj U)).symm x))
      map_add' := by intros; simp only [equivShrink_symm_add, map_add, equivShrink_add]
      map_smul' := by
        intros
        simp only [equivShrink_symm_smul, map_smul, equivShrink_smul, RingHom.id_apply] }
  naturality := by
    intro U V g
    ext x
    change equivShrink.{s} (N.obj V) (f.app V ((equivShrink.{s} (M.obj V)).symm
      (equivShrink.{s} (M.obj V) (M.map g ((equivShrink.{s} (M.obj U)).symm x))))) =
      equivShrink.{s} (N.obj V) (N.map g ((equivShrink.{s} (N.obj U)).symm
        (equivShrink.{s} (N.obj U) (f.app U ((equivShrink.{s} (M.obj U)).symm x)))))
    simp only [Equiv.symm_apply_apply, PresheafOfModules.naturality_apply]

@[simp] theorem shrinkPresheafMap_apply {M N : PresheafOfModules.{z} O}
    [∀ U, Small.{s} (M.obj U)] [∀ U, Small.{s} (N.obj U)] (f : M ⟶ N)
    (U : Cᵒᵖ) (x : Shrink.{s} (M.obj U)) :
    (shrinkPresheafMap f).app U x =
      equivShrink.{s} (N.obj U) (f.app U ((equivShrink.{s} (M.obj U)).symm x)) := rfl

/-- Shrink a complex only after providing genuine objectwise smallness certificates. -/
def shrinkCochain (G : Cochain.{u, v, w, z} O)
    [∀ i U, Small.{s} ((G.X i).obj U)] : Cochain.{u, v, w, s} O where
  X i := shrinkPresheaf (G.X i)
  d i j := shrinkPresheafMap (G.d i j)
  shape i j h := by
    ext U x
    change equivShrink.{s} ((G.X j).obj U)
      ((G.d i j).app U ((equivShrink.{s} ((G.X i).obj U)).symm x)) = 0
    rw [G.shape i j h]
    rfl
  d_comp_d' i j k _ _ := by
    ext U x
    simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply, shrinkPresheafMap_apply,
      Equiv.symm_apply_apply]
    change equivShrink.{s} ((G.X k).obj U) ((G.d j k).app U
      ((G.d i j).app U ((equivShrink.{s} ((G.X i).obj U)).symm x))) = 0
    have h := congrArg (fun f : G.X i ⟶ G.X k =>
      f.app U ((equivShrink.{s} ((G.X i).obj U)).symm x))
      (G.d_comp_d i j k)
    change (G.d j k).app U ((G.d i j).app U ((equivShrink.{s} ((G.X i).obj U)).symm x)) = 0 at h
    rw [h]
    rfl

/-- Shrinking a specified chain map conjugates every component by the same equivalences
used in `shrinkCochain`. -/
def shrinkCochainMap {F G : Cochain.{u, v, w, z} O}
    [∀ i U, Small.{s} ((F.X i).obj U)] [∀ i U, Small.{s} ((G.X i).obj U)] (f : F ⟶ G) :
    shrinkCochain F ⟶ shrinkCochain G where
  f i := shrinkPresheafMap (f.f i)
  comm' i j _ := by
    ext U x
    change equivShrink.{s} ((G.X j).obj U) ((G.d i j).app U
      ((equivShrink.{s} ((G.X i).obj U)).symm
        (equivShrink.{s} ((G.X i).obj U)
          ((f.f i).app U ((equivShrink.{s} ((F.X i).obj U)).symm x))))) =
      equivShrink.{s} ((G.X j).obj U) ((f.f j).app U
        ((equivShrink.{s} ((F.X j).obj U)).symm
          (equivShrink.{s} ((F.X j).obj U)
            ((F.d i j).app U ((equivShrink.{s} ((F.X i).obj U)).symm x)))))
    simp only [Equiv.symm_apply_apply]
    exact congrArg (equivShrink.{s} ((G.X j).obj U))
      (congrArg (fun g : F.X i ⟶ G.X j =>
        g.app U ((equivShrink.{s} ((F.X i).obj U)).symm x)) (f.comm i j))

@[simp] theorem shrinkCochainMap_id (F : Cochain.{u, v, w, z} O)
    [∀ i U, Small.{s} ((F.X i).obj U)] :
    shrinkCochainMap (𝟙 F) = 𝟙 (shrinkCochain F) := by
  ext i U x
  exact (equivShrink.{s} ((F.X i).obj U)).apply_symm_apply x

@[simp] theorem shrinkCochainMap_comp {F G H : Cochain.{u, v, w, z} O}
    [∀ i U, Small.{s} ((F.X i).obj U)] [∀ i U, Small.{s} ((G.X i).obj U)]
    [∀ i U, Small.{s} ((H.X i).obj U)] (f : F ⟶ G) (g : G ⟶ H) :
    shrinkCochainMap (f ≫ g) = shrinkCochainMap f ≫ shrinkCochainMap g := by
  ext i U x
  change equivShrink.{s} ((H.X i).obj U)
    ((g.f i).app U ((f.f i).app U ((equivShrink.{s} ((F.X i).obj U)).symm x))) =
    equivShrink.{s} ((H.X i).obj U) ((g.f i).app U
      ((equivShrink.{s} ((G.X i).obj U)).symm
        (equivShrink.{s} ((G.X i).obj U)
          ((f.f i).app U ((equivShrink.{s} ((F.X i).obj U)).symm x)))))
  rw [Equiv.symm_apply_apply]

/-- The representative inside the original complex. -/
def representative (F : Cochain.{u, v, w, z} O) : Cochain.{u, v, w, z} O :=
  (boundaryClosure (representativeSeeds F)).toCochain

/-- Its specified comparison map is the inclusion, not a selected quasi-isomorphism. -/
def representativeι (F : Cochain.{u, v, w, z} O) : representative F ⟶ F :=
  (boundaryClosure (representativeSeeds F)).ι

/-- The same specified representative as a categorical subobject. -/
def representativeSubobject (F : Cochain.{u, v, w, z} O) : Subobject F :=
  (boundaryClosure (representativeSeeds F)).subobject

@[simp] theorem representativeι_apply (F : Cochain.{u, v, w, z} O) (i : ℤ) (U : C)
    (x : (boundaryClosure (representativeSeeds F)).obj i U) :
    ((representativeι F).f i).app (op U) x = x.val := rfl

theorem small_representative (F : Cochain.{u, v, w, z} O)
    [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ U : C, Small.{s} (O.obj (op U))]
    [∀ i U, Small.{s} (SectionCohomology F i U)] (i : ℤ) (U : Cᵒᵖ) :
    Small.{s} (((representative F).X i).obj U) := by
  letI : ∀ i U, Small.{s} (representativeSeeds F i U) := small_representativeSeeds F
  exact small_boundaryClosure _ i U.unop

/-- A representative with section carriers in the requested small universe. The input complex
is not required to have small terms. Only its objectwise cohomology and the site data are small. -/
def smallRepresentative (F : Cochain.{u, v, w, z} O)
    [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ U : C, Small.{s} (O.obj (op U))]
    [∀ i U, Small.{s} (SectionCohomology F i U)] : Cochain.{u, v, w, s} O := by
  letI : ∀ i U, Small.{s} (((representative F).X i).obj U) := small_representative F
  exact shrinkCochain (representative F)

/-- The sectionwise comparison across universes: unshrink, then include in the original
complex. It is a linear map even when the two complexes belong to different categories. -/
def smallRepresentativeComparison (F : Cochain.{u, v, w, z} O)
    [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ U : C, Small.{s} (O.obj (op U))]
    [∀ i U, Small.{s} (SectionCohomology F i U)] (i : ℤ) (U : C) :
    ((smallRepresentative F).X i).obj (op U) →ₗ[O.obj (op U)] (F.X i).obj (op U) := by
  letI : ∀ i U, Small.{s} (((representative F).X i).obj U) := small_representative F
  exact ((representativeι F).f i).app (op U) |>.hom.comp
    (Shrink.linearEquiv.{s} (O.obj (op U)) (((representative F).X i).obj (op U))).toLinearMap

@[simp] theorem smallRepresentativeComparison_apply (F : Cochain.{u, v, w, z} O)
    [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ U : C, Small.{s} (O.obj (op U))]
    [∀ i U, Small.{s} (SectionCohomology F i U)] (i : ℤ) (U : C)
    (x : ((smallRepresentative F).X i).obj (op U)) :
    letI : ∀ i U, Small.{s} (((representative F).X i).obj U) := small_representative F
    smallRepresentativeComparison F i U x =
      ((equivShrink.{s} (((representative F).X i).obj (op U))).symm x).val := rfl

theorem smallRepresentativeComparison_restriction (F : Cochain.{u, v, w, z} O)
    [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ U : C, Small.{s} (O.obj (op U))]
    [∀ i U, Small.{s} (SectionCohomology F i U)] (i : ℤ) {U V : C} (f : U ⟶ V)
    (x : ((smallRepresentative F).X i).obj (op V)) :
    smallRepresentativeComparison F i U (((smallRepresentative F).X i).map f.op x) =
      (F.X i).map f.op (smallRepresentativeComparison F i V x) := by
  letI : ∀ i U, Small.{s} (((representative F).X i).obj U) := small_representative F
  change ((equivShrink.{s} (((representative F).X i).obj (op U))).symm
    (equivShrink.{s} (((representative F).X i).obj (op U))
      (((representative F).X i).map f.op
        ((equivShrink.{s} (((representative F).X i).obj (op V))).symm x)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem smallRepresentativeComparison_differential (F : Cochain.{u, v, w, z} O)
    [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ U : C, Small.{s} (O.obj (op U))]
    [∀ i U, Small.{s} (SectionCohomology F i U)] (i j : ℤ) (U : C)
    (x : ((smallRepresentative F).X i).obj (op U)) :
    smallRepresentativeComparison F j U (((smallRepresentative F).d i j).app (op U) x) =
      (F.d i j).app (op U) (smallRepresentativeComparison F i U x) := by
  letI : ∀ i U, Small.{s} (((representative F).X i).obj U) := small_representative F
  change ((equivShrink.{s} (((representative F).X j).obj (op U))).symm
    (equivShrink.{s} (((representative F).X j).obj (op U))
      (((representative F).d i j).app (op U)
        ((equivShrink.{s} (((representative F).X i).obj (op U))).symm x)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem moduleQuasiIso_of_cycles {A : Type*} [Ring A]
    {S T : ShortComplex (ModuleCat.{z} A)} (f : S ⟶ T)
    (hinj : ∀ x : S.X₂, S.g x = 0 →
      (∃ y : T.X₁, T.f y = f.τ₂ x) → ∃ y : S.X₁, S.f y = x)
    (hsurj : ∀ y : T.X₂, T.g y = 0 →
      ∃ x : S.X₂, S.g x = 0 ∧ ∃ b : T.X₁, T.f b = f.τ₂ x - y) :
    ShortComplex.QuasiIso f := by
  let hS := S.moduleCatLeftHomologyData
  let hT := T.moduleCatLeftHomologyData
  let g := ShortComplex.leftHomologyMapData f hS hT
  have hK (x : LinearMap.ker S.g.hom) : (g.φK x).val = f.τ₂ x.val :=
    congrArg (fun k : hS.K ⟶ T.X₂ => k x) g.commi
  have hπ (x : LinearMap.ker S.g.hom) :
      g.φH (Submodule.Quotient.mk x) = Submodule.Quotient.mk (g.φK x) :=
    congrArg (fun k : hS.K ⟶ hT.H => k x) g.commπ
  apply g.quasiIso_iff.mpr
  have hi : Function.Injective g.φH := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    apply (Submodule.Quotient.eq _).mpr
    obtain ⟨b, hb⟩ := (Submodule.Quotient.eq _).mp ((hπ x).symm.trans (hxy.trans (hπ y)))
    have hb' : T.f b = f.τ₂ (x.val - y.val) := by
      have e := congrArg Subtype.val hb
      change T.f b = (g.φK x).val - (g.φK y).val at e
      rw [hK, hK, ← map_sub] at e
      exact e
    obtain ⟨a, ha⟩ := hinj (x.val - y.val) (by
      change S.g (x - y).val = 0
      exact (x - y).property) ⟨b, hb'⟩
    exact ⟨a, Subtype.ext ha⟩
  have hs : Function.Surjective g.φH := by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, hx, b, hb⟩ := hsurj y.val y.property
    let x' : LinearMap.ker S.g.hom := ⟨x, hx⟩
    refine ⟨Submodule.Quotient.mk x', ?_⟩
    rw [hπ]
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨b, Subtype.ext ?_⟩
    change T.f b = (g.φK x').val - y.val
    rw [hK]
    exact hb
  letI : Mono g.φH := (ModuleCat.mono_iff_injective _).mpr hi
  letI : Epi g.φH := (ModuleCat.epi_iff_surjective _).mpr hs
  exact isIso_of_mono_of_epi _

/-- Containing cycle representatives and original preimages of all boundaries makes the
specified subcomplex inclusion a quasi-isomorphism. -/
theorem sectionSubcomplex_ι_quasiIso {F : Cochain.{u, v, w, z} O} (S : SectionSubcomplex F)
    (hcycles : ∀ i U a, (cycleRepresentative F i U a).val ∈ S.obj i U)
    (hboundary : ∀ i U (x : (F.X (i + 1)).obj (op U)), x ∈ S.obj (i + 1) U →
      (∃ y : (F.X i).obj (op U), (F.d i (i + 1)).app (op U) y = x) →
      ∃ y ∈ S.obj i U, (F.d i (i + 1)).app (op U) y = x) :
    QuasiIso S.ι := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff' S.ι (i - 1) i (i + 1) (by simp) (by simp)]
  let f := (HomologicalComplex.shortComplexFunctor' _ _ (i - 1) i (i + 1)).map S.ι
  have hf (U : Cᵒᵖ) : ShortComplex.QuasiIso ((_root_.PresheafOfModules.evaluation O U).mapShortComplex.map f) := by
    apply moduleQuasiIso_of_cycles
    · intro x _ hb
      obtain ⟨b, hb⟩ := hb
      have hbnd := hboundary (i - 1) U.unop
      rw [show i - 1 + 1 = i by omega] at hbnd
      obtain ⟨y, hy, e⟩ := hbnd x.val x.property ⟨b, hb⟩
      refine ⟨⟨y, hy⟩, ?_⟩
      apply Subtype.ext
      change (F.d (i - 1) i).app U y = x.val
      exact e
    · intro y hy
      let y' : sectionCycles F i U.unop := ⟨y, hy⟩
      let x := cycleRepresentative F i U.unop (Submodule.Quotient.mk y')
      have hx := hcycles i U.unop (Submodule.Quotient.mk y')
      refine ⟨⟨x.val, hx⟩, ?_, ?_⟩
      · apply Subtype.ext
        exact x.property
      · obtain ⟨b, hb⟩ := (Submodule.Quotient.eq _).mp
          (cycleRepresentative_class F i U.unop (Submodule.Quotient.mk y'))
        exact ⟨b, congrArg Subtype.val hb⟩
  rw [ShortComplex.quasiIso_iff]
  have hU (U : Cᵒᵖ) : IsIso ((_root_.PresheafOfModules.evaluation O U).map (ShortComplex.homologyMap f)) := by
    let E : PresheafOfModules.{z} O ⥤ ModuleCat.{z} (O.obj U) :=
      _root_.PresheafOfModules.evaluation O U
    exact ((MorphismProperty.isomorphisms (ModuleCat.{z} (O.obj U))).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso
        (ShortComplex.homologyFunctorIso E)).app (Arrow.mk f))).mp
      ((ShortComplex.quasiIso_iff _).mp (hf U))
  letI : Mono (ShortComplex.homologyMap f) := _root_.PresheafOfModules.mono_of_injective (fun {U} => by
    letI : IsIso ((ShortComplex.homologyMap f).app U) := hU U
    exact (ModuleCat.mono_iff_injective _).mp inferInstance)
  letI : Epi (ShortComplex.homologyMap f) := _root_.PresheafOfModules.epi_of_surjective (fun {U} => by
    letI : IsIso ((ShortComplex.homologyMap f).app U) := hU U
    exact (ModuleCat.epi_iff_surjective _).mp inferInstance)
  exact isIso_of_mono_of_epi _

/-- The specified inclusion is a quasi-isomorphism. -/
theorem representativeι_quasiIso (F : Cochain.{u, v, w, z} O) :
    QuasiIso (representativeι F) :=
  sectionSubcomplex_ι_quasiIso _
    (fun i U a => seed_mem_boundaryClosure _ i U ⟨a, rfl⟩)
    (fun i U _ hx hb => boundaryClosure_has_preimage _ i U hx hb)

end Construction

section Diagrams

variable {O} {I : Type t} [Category.{r} I] (D : I ⥤ Cochain.{u, v, w, z} O)

/-- Images along every incoming edge of a diagram. The index uses the small source
submodules, rather than all sections of the original complexes. -/
def diagramMapSections (Omega : ∀ a, SectionFamily (D.obj a)) (a : I) (i : ℤ) (U : C) :
    Set (((D.obj a).X i).obj (op U)) :=
  Set.range fun b : Σ b : I, (b ⟶ a) × generatedSubmodule (Omega b) i U =>
    ((D.map b.2.1).f i).app (op U) b.2.2.val

/-- Simultaneously adjoin module generators, boundary preimages, and images of all diagram
edges. Countably many stages suffice even when the diagram has cycles. -/
def diagramStages (Omega : ∀ a, SectionFamily (D.obj a)) : ℕ → ∀ a, SectionFamily (D.obj a)
  | 0 => Omega
  | n + 1 => fun a i U =>
      ((generatedSubmodule (diagramStages Omega n a) i U : Set _) ∪
        Set.range (boundaryPreimage (generatedSections (diagramStages Omega n a)) i U)) ∪
      diagramMapSections D (diagramStages Omega n) a i U

theorem diagramStages_le_succ (Omega : ∀ a, SectionFamily (D.obj a)) (n : ℕ) (a : I)
    (i : ℤ) (U : C) : diagramStages D Omega n a i U ⊆ diagramStages D Omega (n + 1) a i U :=
  fun _ hx => Or.inl (Or.inl (seed_mem_generated _ i U hx))

theorem generated_diagramStages_mono (Omega : ∀ a, SectionFamily (D.obj a)) (a : I)
    (i : ℤ) (U : C) :
    Monotone (fun n => generatedSubmodule (diagramStages D Omega n a) i U) := by
  apply monotone_nat_of_le_succ
  intro n
  exact generatedSubmodule_mono (diagramStages_le_succ D Omega n a) i U

/-- The concrete subcomplex at a vertex of the simultaneous closure. -/
def diagramClosure (Omega : ∀ a, SectionFamily (D.obj a)) (a : I) :
    SectionSubcomplex (D.obj a) where
  obj i U :=
    { carrier := {x | ∃ n, x ∈ generatedSubmodule (diagramStages D Omega n a) i U}
      zero_mem' := ⟨0, (generatedSubmodule (diagramStages D Omega 0 a) i U).zero_mem⟩
      add_mem' := by
        rintro x y ⟨n, hn⟩ ⟨m, hm⟩
        exact ⟨max n m, (generatedSubmodule (diagramStages D Omega (max n m) a) i U).add_mem
          (generated_diagramStages_mono D Omega a i U (le_max_left n m) hn)
          (generated_diagramStages_mono D Omega a i U (le_max_right n m) hm)⟩
      smul_mem' := by
        rintro c x ⟨n, hn⟩
        exact ⟨n, (generatedSubmodule (diagramStages D Omega n a) i U).smul_mem c hn⟩ }
  restriction f := by
    rintro x ⟨n, hn⟩
    exact ⟨n, generated_restriction _ f hn⟩
  differential i j U := by
    rintro x ⟨n, hn⟩
    exact ⟨n, generated_differential _ i j U hn⟩

theorem seed_mem_diagramClosure (Omega : ∀ a, SectionFamily (D.obj a)) (a : I) (i : ℤ)
    (U : C) {x : ((D.obj a).X i).obj (op U)} (hx : x ∈ Omega a i U) :
    x ∈ (diagramClosure D Omega a).obj i U := ⟨0, seed_mem_generated _ i U hx⟩

/-- A diagram edge preserves the simultaneous closure, by its contribution at the next stage. -/
theorem map_mem_diagramClosure (Omega : ∀ a, SectionFamily (D.obj a)) {a b : I}
    (f : a ⟶ b) (i : ℤ) (U : C) (x : ((D.obj a).X i).obj (op U))
    (hx : x ∈ (diagramClosure D Omega a).obj i U) :
    ((D.map f).f i).app (op U) x ∈ (diagramClosure D Omega b).obj i U := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n + 1, seed_mem_generated _ i U (Or.inr ⟨⟨a, f, ⟨x, hn⟩⟩, rfl⟩)⟩

theorem diagramClosure_has_preimage (Omega : ∀ a, SectionFamily (D.obj a)) (a : I)
    (i : ℤ) (U : C) {x : ((D.obj a).X (i + 1)).obj (op U)}
    (hx : x ∈ (diagramClosure D Omega a).obj (i + 1) U)
    (hb : ∃ y : ((D.obj a).X i).obj (op U), ((D.obj a).d i (i + 1)).app (op U) y = x) :
    ∃ y ∈ (diagramClosure D Omega a).obj i U,
      ((D.obj a).d i (i + 1)).app (op U) y = x := by
  obtain ⟨n, hn⟩ := hx
  let b : BoundaryIndex (generatedSections (diagramStages D Omega n a)) i U := ⟨⟨x, hn⟩, hb⟩
  refine ⟨boundaryPreimage _ i U b, ⟨n + 1, seed_mem_generated _ i U ?_⟩, ?_⟩
  · exact Or.inl (Or.inr ⟨b, rfl⟩)
  · exact differential_boundaryPreimage _ i U b

theorem small_diagramStages (Omega : ∀ a, SectionFamily (D.obj a))
    [Small.{s} I] [∀ a b : I, Small.{s} (a ⟶ b)]
    [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ U : C, Small.{s} (O.obj (op U))] [∀ a i U, Small.{s} (Omega a i U)] :
    ∀ n a i U, Small.{s} (diagramStages D Omega n a i U) := by
  intro n
  induction n with
  | zero => exact fun a i U => inferInstanceAs (Small.{s} (Omega a i U))
  | succ n ih =>
    letI : ∀ a i U, Small.{s} (diagramStages D Omega n a i U) := ih
    letI : ∀ a i U, Small.{s} (generatedSubmodule (diagramStages D Omega n a) i U) :=
      fun a => small_generatedSubmodule _
    intro a i U
    letI : Small.{s} (BoundaryIndex (generatedSections (diagramStages D Omega n a)) i U) :=
      small_subtype (generatedSubmodule (diagramStages D Omega n a) (i + 1) U) _
    letI : Small.{s} (diagramMapSections D (diagramStages D Omega n) a i U) := by
      unfold diagramMapSections
      infer_instance
    change Small.{s} (↥(((generatedSubmodule (diagramStages D Omega n a) i U : Set _) ∪
      Set.range (boundaryPreimage (generatedSections (diagramStages D Omega n a)) i U)) ∪
      diagramMapSections D (diagramStages D Omega n) a i U))
    infer_instance

theorem small_diagramClosure (Omega : ∀ a, SectionFamily (D.obj a))
    [Small.{s} I] [∀ a b : I, Small.{s} (a ⟶ b)]
    [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ U : C, Small.{s} (O.obj (op U))] [∀ a i U, Small.{s} (Omega a i U)]
    (a : I) (i : ℤ) (U : C) : Small.{s} ((diagramClosure D Omega a).obj i U) := by
  letI : ∀ n a i U, Small.{s} (diagramStages D Omega n a i U) := small_diagramStages D Omega
  letI : ∀ n, Small.{s} (generatedSubmodule (diagramStages D Omega n a) i U) :=
    fun n => small_generatedSubmodule _ i U
  let f : (Σ n, generatedSubmodule (diagramStages D Omega n a) i U) →
      (diagramClosure D Omega a).obj i U := fun x => ⟨x.2.val, x.1, x.2.property⟩
  apply small_of_surjective (f := f)
  rintro ⟨x, n, hn⟩
  exact ⟨⟨n, ⟨x, hn⟩⟩, rfl⟩

/-- Compatible representatives for a diagram, with the original edge maps restricted to
the simultaneous closures. Functor laws retain all relations in the original diagram. -/
def diagramRepresentative : I ⥤ Cochain.{u, v, w, z} O where
  obj a := (diagramClosure D (fun a => representativeSeeds (D.obj a)) a).toCochain
  map f := (diagramClosure D _ _).mapAlong (diagramClosure D _ _) (D.map f)
    (map_mem_diagramClosure D _ f)
  map_id a := by
    ext i U x
    apply Subtype.ext
    change ((D.map (𝟙 a)).f i).app U x.val = x.val
    rw [D.map_id]
    rfl
  map_comp f g := by
    ext i U x
    apply Subtype.ext
    change ((D.map (f ≫ g)).f i).app U x.val =
      ((D.map g).f i).app U (((D.map f).f i).app U x.val)
    rw [D.map_comp]
    rfl

/-- The specified inclusions form a natural transformation of diagrams. -/
def diagramComparison : diagramRepresentative D ⟶ D where
  app a := (diagramClosure D _ a).ι
  naturality _ _ f := by ext i U x; rfl

@[simp] theorem diagramComparison_app_apply (a : I) (i : ℤ) (U : C)
    (x : (diagramClosure D (fun a => representativeSeeds (D.obj a)) a).obj i U) :
    (((diagramComparison D).app a).f i).app (op U) x = x.val := rfl

theorem small_diagramRepresentative
    [Small.{s} I] [∀ a b : I, Small.{s} (a ⟶ b)]
    [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
    [∀ U : C, Small.{s} (O.obj (op U))]
    [∀ a i U, Small.{s} (SectionCohomology (D.obj a) i U)] (a : I) (i : ℤ) (U : Cᵒᵖ) :
    Small.{s} ((((diagramRepresentative D).obj a).X i).obj U) := by
  letI : ∀ a i U, Small.{s} (representativeSeeds (D.obj a) i U) :=
    fun a => small_representativeSeeds _
  exact small_diagramClosure D _ a i U.unop

/-- Every component of the specified inclusion of diagrams is a quasi-isomorphism. -/
theorem diagramComparison_quasiIso (a : I) : QuasiIso ((diagramComparison D).app a) :=
  sectionSubcomplex_ι_quasiIso _
    (fun i U c => seed_mem_diagramClosure D _ a i U ⟨c, rfl⟩)
    (fun i U _ hx hb => diagramClosure_has_preimage D _ a i U hx hb)

section Small

variable [Small.{s} I] [∀ a b : I, Small.{s} (a ⟶ b)]
  [Small.{s} C] [∀ U V : C, Small.{s} (U ⟶ V)]
  [∀ U : C, Small.{s} (O.obj (op U))]
  [∀ a i U, Small.{s} (SectionCohomology (D.obj a) i U)]

/-- A diagram of genuine small complexes. In particular this simultaneously shrinks any
finite diagram; smallness of the shape, rather than finiteness, is sufficient. -/
def smallDiagramRepresentative : I ⥤ Cochain.{u, v, w, s} O := by
  letI : ∀ a i U, Small.{s} ((((diagramRepresentative D).obj a).X i).obj U) :=
    small_diagramRepresentative D
  exact
    { obj a := shrinkCochain ((diagramRepresentative D).obj a)
      map f := shrinkCochainMap ((diagramRepresentative D).map f)
      map_id a := by rw [(diagramRepresentative D).map_id, shrinkCochainMap_id]
      map_comp f g := by rw [(diagramRepresentative D).map_comp, shrinkCochainMap_comp] }

/-- Unshrink and include at a vertex. This is sectionwise so that the source and target
module universes can be different. -/
def smallDiagramComparison (a : I) (i : ℤ) (U : C) :
    (((smallDiagramRepresentative D).obj a).X i).obj (op U) →ₗ[O.obj (op U)]
      ((D.obj a).X i).obj (op U) := by
  letI : ∀ a i U, Small.{s} ((((diagramRepresentative D).obj a).X i).obj U) :=
    small_diagramRepresentative D
  exact ((((diagramComparison D).app a).f i).app (op U)).hom.comp
    (Shrink.linearEquiv.{s} (O.obj (op U))
      ((((diagramRepresentative D).obj a).X i).obj (op U))).toLinearMap

@[simp] theorem smallDiagramComparison_apply (a : I) (i : ℤ) (U : C)
    (x : (((smallDiagramRepresentative D).obj a).X i).obj (op U)) :
    letI : ∀ a i U, Small.{s} ((((diagramRepresentative D).obj a).X i).obj U) :=
      small_diagramRepresentative D
    smallDiagramComparison D a i U x =
      ((equivShrink.{s} ((((diagramRepresentative D).obj a).X i).obj (op U))).symm x).val := rfl

/-- The comparison square for every edge of the original diagram commutes. -/
theorem smallDiagramComparison_naturality {a b : I} (f : a ⟶ b) (i : ℤ) (U : C)
    (x : (((smallDiagramRepresentative D).obj a).X i).obj (op U)) :
    smallDiagramComparison D b i U ((((smallDiagramRepresentative D).map f).f i).app (op U) x) =
      ((D.map f).f i).app (op U) (smallDiagramComparison D a i U x) := by
  letI : ∀ a i U, Small.{s} ((((diagramRepresentative D).obj a).X i).obj U) :=
    small_diagramRepresentative D
  change ((equivShrink.{s} ((((diagramRepresentative D).obj b).X i).obj (op U))).symm
    (equivShrink.{s} ((((diagramRepresentative D).obj b).X i).obj (op U))
      ((((diagramRepresentative D).map f).f i).app (op U)
        ((equivShrink.{s} ((((diagramRepresentative D).obj a).X i).obj (op U))).symm x)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem smallDiagramComparison_restriction (a : I) (i : ℤ) {U V : C} (f : U ⟶ V)
    (x : (((smallDiagramRepresentative D).obj a).X i).obj (op V)) :
    smallDiagramComparison D a i U ((((smallDiagramRepresentative D).obj a).X i).map f.op x) =
      ((D.obj a).X i).map f.op (smallDiagramComparison D a i V x) := by
  letI : ∀ a i U, Small.{s} ((((diagramRepresentative D).obj a).X i).obj U) :=
    small_diagramRepresentative D
  change ((equivShrink.{s} ((((diagramRepresentative D).obj a).X i).obj (op U))).symm
    (equivShrink.{s} ((((diagramRepresentative D).obj a).X i).obj (op U))
      ((((diagramRepresentative D).obj a).X i).map f.op
        ((equivShrink.{s} ((((diagramRepresentative D).obj a).X i).obj (op V))).symm x)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem smallDiagramComparison_differential (a : I) (i j : ℤ) (U : C)
    (x : (((smallDiagramRepresentative D).obj a).X i).obj (op U)) :
    smallDiagramComparison D a j U ((((smallDiagramRepresentative D).obj a).d i j).app (op U) x) =
      ((D.obj a).d i j).app (op U) (smallDiagramComparison D a i U x) := by
  letI : ∀ a i U, Small.{s} ((((diagramRepresentative D).obj a).X i).obj U) :=
    small_diagramRepresentative D
  change ((equivShrink.{s} ((((diagramRepresentative D).obj a).X j).obj (op U))).symm
    (equivShrink.{s} ((((diagramRepresentative D).obj a).X j).obj (op U))
      ((((diagramRepresentative D).obj a).d i j).app (op U)
        ((equivShrink.{s} ((((diagramRepresentative D).obj a).X i).obj (op U))).symm x)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

end Small

end Diagrams

end CategoryTheory.PresheafOfModules.Cochain
