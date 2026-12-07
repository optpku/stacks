module

public import ReasLib.Topology.Counterexamples.TwoClosedPoints.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.Topology.Sheaf.Skyscraper

/-!
# The two-closed-points sheaf system

This module packages the filtered system of tail sheaves on
`TopCat.Counterexample.TwoClosedPoints.space`.  The system is parameterized by its value object in
`AddCommGrpCat`; the integer-valued construction in the Stacks Project is a specialization.

The section objects are categorical products and all reindexing maps use `Pi.map'`, so the API
does not duplicate the additive-function implementation already provided by `AddCommGrpCat`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat.Sheaf

noncomputable section

universe u

namespace TopCat.Counterexample.TwoClosedPoints

/-- The stalk functor at a point of the two-closed-points space. -/
abbrev stalkFunctor {C : Type u} [Category.{0} C] [HasColimits C]
    (x : space) : space.Sheaf C ⥤ C :=
  TopCat.Sheaf.forget C space ⋙ TopCat.Presheaf.stalkFunctor C x

/-- The global-sections functor on the two-closed-points space. -/
abbrev globalSections {C : Type u} [Category.{0} C] : space.Sheaf C ⥤ C :=
  (sheafSections (Opens.grothendieckTopology space) C).obj (op ⊤)

namespace Tail

variable (A : AddCommGrpCat)

include A

/-- The generic indices in the tail beginning at `n` which lie in an ambient open `U`. -/
abbrev index (n : ℕ) (U : Opens space) : Type :=
  {m : ℕ // n ≤ m ∧ Point.generic m ∈ U}

/-- The map of tail indices induced by restricting an ambient open. -/
def indexMap (n : ℕ) {U V : Opens space} (i : U ≤ V) :
    index n U → index n V :=
  fun x ↦ ⟨x.1, x.2.1, i x.2.2⟩

/-- The `A`-valued sections of the tail beginning at `n` over an ambient open `U`. -/
abbrev sections (n : ℕ) (U : Opens space) : AddCommGrpCat :=
  ∏ᶜ fun _ : index n U ↦ A

/-- Restriction of tail sections along an inclusion of ambient opens. -/
def restrict (n : ℕ) {U V : Opens space} (i : U ≤ V) :
    sections A n V ⟶ sections A n U :=
  Pi.map' (indexMap n i) (fun _ ↦ 𝟙 A)

/-- Tail restriction along an identity inclusion is the identity. -/
theorem restrict_id (n : ℕ) (U : Opens space) :
    restrict A n (le_refl U) = 𝟙 (sections A n U) := by
  have hmap : indexMap n (le_refl U) = id := by
    funext x
    apply Subtype.ext
    rfl
  rw [restrict, hmap]
  exact Pi.map'_id_id

/-- Tail restrictions compose along nested ambient opens. -/
theorem restrict_comp (n : ℕ) {U V W : Opens space} (i : U ≤ V) (j : V ≤ W) :
    restrict A n (i.trans j) = restrict A n j ≫ restrict A n i := by
  ext x
  simp [restrict, indexMap, Function.comp_def]

/-- The identity law in the opposite category of ambient opens for tail restrictions. -/
theorem restrict_op_id (n : ℕ) (U : (Opens space)ᵒᵖ) :
    restrict A n (𝟙 U).unop.le = 𝟙 (sections A n U.unop) := by
  simpa using restrict_id A n U.unop

/-- The composition law in the opposite category of ambient opens for tail restrictions. -/
theorem restrict_op_comp (n : ℕ) {U V W : (Opens space)ᵒᵖ}
    (i : U ⟶ V) (j : V ⟶ W) :
    restrict A n (i ≫ j).unop.le =
      restrict A n i.unop.le ≫ restrict A n j.unop.le := by
  apply restrict_comp A n j.unop.le i.unop.le

/-- The presheaf whose sections are `A`-valued functions on the generic tail. -/
def presheaf (n : ℕ) : space.Presheaf AddCommGrpCat where
  obj U := sections A n U.unop
  map {_ _} i := restrict A n i.unop.le
  map_id U := restrict_op_id A n U
  map_comp i j := restrict_op_comp A n i j

set_option backward.isDefEq.respectTransparency false in
/-- The tail presheaf satisfies the sheaf condition. -/
theorem presheaf_isSheaf (n : ℕ) : (presheaf A n).IsSheaf := by
  classical
  let e (U : Opens space) : sections A n U ≅ AddCommGrpCat.of (index n U → A) :=
    limit.isoLimitCone (AddCommGrpCat.HasLimit.productLimitCone (fun _ : index n U ↦ A))
  have hinv (U : Opens space) (s : index n U → A) (x : index n U) :
      Pi.π (fun _ : index n U ↦ A) x ((e U).inv s) = s x := by
    exact ConcreteCategory.congr_hom
      (limit.isoLimitCone_inv_π
        (AddCommGrpCat.HasLimit.productLimitCone (fun _ : index n U ↦ A)) ⟨x⟩) s
  have hr {U V : Opens space} (i : U ≤ V) (s : sections A n V) (x : index n U) :
      Pi.π (fun _ : index n U ↦ A) x (restrict A n i s) =
        Pi.π (fun _ : index n V ↦ A) (indexMap n i x) s := by
    change (restrict A n i ≫ Pi.π _ x) s = _
    simp [restrict]
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U sf hsf
  have hc (x : index n (iSup U)) : ∃ i, Point.generic x.1 ∈ U i :=
    Opens.mem_iSup.mp x.2.2
  let c (x : index n (iSup U)) := (hc x).choose
  have hc' (x : index n (iSup U)) : Point.generic x.1 ∈ U (c x) := (hc x).choose_spec
  let s : index n (iSup U) → A := fun x ↦
    Pi.π (fun _ : index n (U (c x)) ↦ A) ⟨x.1, x.2.1, hc' x⟩ (sf (c x))
  have hs (i : ι) (x : index n (U i)) : s (indexMap n (le_iSup U i) x) =
      Pi.π (fun _ : index n (U i) ↦ A) x (sf i) := by
    let y := indexMap n (le_iSup U i) x
    have heq := congrArg
      (Pi.π (fun _ : index n (U (c y) ⊓ U i) ↦ A)
        ⟨x.1, x.2.1, hc' y, x.2.2⟩) (hsf (c y) i)
    change Pi.π (fun _ : index n (U (c y) ⊓ U i) ↦ A)
        ⟨x.1, x.2.1, hc' y, x.2.2⟩ (restrict A n inf_le_left (sf (c y))) =
      Pi.π (fun _ : index n (U (c y) ⊓ U i) ↦ A)
        ⟨x.1, x.2.1, hc' y, x.2.2⟩ (restrict A n inf_le_right (sf i)) at heq
    simpa only [hr, s, indexMap, y] using heq
  refine ⟨(e (iSup U)).inv s, ?_, ?_⟩
  · intro i
    apply Concrete.limit_ext
    rintro ⟨x⟩
    change Pi.π (fun _ : index n (U i) ↦ A) x
        (restrict A n (le_iSup U i) ((e (iSup U)).inv s)) =
      Pi.π (fun _ : index n (U i) ↦ A) x (sf i)
    rw [hr, hinv]
    exact hs i x
  · intro t ht
    apply Concrete.limit_ext
    rintro ⟨x⟩
    change Pi.π (fun _ : index n (iSup U) ↦ A) x t =
      Pi.π (fun _ : index n (iSup U) ↦ A) x ((e (iSup U)).inv s)
    rw [hinv]
    have heq := congrArg
      (Pi.π (fun _ : index n (U (c x)) ↦ A) ⟨x.1, x.2.1, hc' x⟩) (ht (c x))
    change Pi.π (fun _ : index n (U (c x)) ↦ A) ⟨x.1, x.2.1, hc' x⟩
      (restrict A n (le_iSup U (c x)) t) = _ at heq
    simpa only [hr, s, indexMap] using heq

/-- The sheaf of `A`-valued sections supported on the generic tail beginning at `n`. -/
def sheaf (n : ℕ) : space.Sheaf AddCommGrpCat :=
  ⟨presheaf A n, presheaf_isSheaf A n⟩

/-- The constant `A`-sheaf on the tail subspace. -/
abbrev constantSheaf (n : ℕ) : (tailSpace n).Sheaf AddCommGrpCat :=
  (CategoryTheory.constantSheaf (Opens.grothendieckTopology (tailSpace n)) AddCommGrpCat).obj A

/-- The canonical pushforward of the constant `A`-sheaf from the tail subspace. -/
abbrev canonicalSheaf (n : ℕ) : space.Sheaf AddCommGrpCat :=
  (pushforward AddCommGrpCat (tailInclusion n)).obj (constantSheaf A n)

/-- The explicit tail sheaf is isomorphic to the canonical pushforward of the constant tail sheaf. -/
theorem sheaf_isIsomorphic_canonical (n : ℕ) :
    IsIsomorphic (sheaf A n) (canonicalSheaf A n) := sorry

/-- The map of tail indices induced by discarding the first part of a tail. -/
def stageIndexMap {i j : ℕ} (h : i ≤ j) (U : Opens space) :
    index j U → index i U :=
  fun x ↦ ⟨x.1, le_trans h x.2.1, x.2.2⟩

/-- The stage transition on sections obtained by discarding the initial part of a tail. -/
def sectionMap {i j : ℕ} (h : i ≤ j) (U : Opens space) :
    sections A i U ⟶ sections A j U :=
  Pi.map' (stageIndexMap h U) (fun _ ↦ 𝟙 A)

/-- Stage transitions commute with restriction of ambient opens. -/
theorem sectionMap_naturality {i j : ℕ} (h : i ≤ j)
    {U V : (Opens space)ᵒᵖ} (f : U ⟶ V) :
    (presheaf A i).map f ≫ sectionMap A h V.unop =
      sectionMap A h U.unop ≫ (presheaf A j).map f := by
  ext x
  simp [presheaf, sectionMap, restrict, stageIndexMap, indexMap, Function.comp_def]

/-- The transition from the sheaf on tail `i` to the sheaf on tail `j` for `i ≤ j`. -/
def transition {i j : ℕ} (h : i ≤ j) : sheaf A i ⟶ sheaf A j :=
  ObjectProperty.homMk
    { app := fun U ↦ sectionMap A h U.unop
      naturality := fun _ _ f ↦ sectionMap_naturality A h f }

/-- Tail transitions are identities at equal stages. -/
theorem transition_id (n : ℕ) :
    transition A (le_refl n) = 𝟙 (sheaf A n) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  change sectionMap A (le_refl n) U.unop = 𝟙 (sections A n U.unop)
  apply Pi.hom_ext
  intro x
  simp [sectionMap, stageIndexMap]

/-- Tail transitions compose according to transitivity of their stage inequalities. -/
theorem transition_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    transition A (hij.trans hjk) = transition A hij ≫ transition A hjk := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  change sectionMap A (hij.trans hjk) U.unop =
    sectionMap A hij U.unop ≫ sectionMap A hjk U.unop
  apply Pi.hom_ext
  intro x
  simp [sectionMap, stageIndexMap]

/-- The product of copies of `A` indexed by the tail beginning at `n`. -/
abbrev product (n : ℕ) : AddCommGrpCat :=
  ∏ᶜ fun _ : {m : ℕ // n ≤ m} ↦ A

/-- The reindexing map between tail products induced by an inequality of stages. -/
def productMap {i j : ℕ} (h : i ≤ j) : product A i ⟶ product A j :=
  Pi.map' (fun x : {m : ℕ // j ≤ m} ↦ ⟨x.1, le_trans h x.2⟩) (fun _ ↦ 𝟙 A)

/-- Tail-product transitions are identities at equal stages. -/
theorem productMap_id (n : ℕ) :
    productMap A (le_refl n) = 𝟙 (product A n) := by
  ext x
  simp [productMap]

/-- Tail-product transitions compose according to transitivity. -/
theorem productMap_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    productMap A (hij.trans hjk) = productMap A hij ≫ productMap A hjk := by
  ext x
  simp [productMap, Function.comp_def]

/-- The direct system of tail products. -/
def productFunctor : ℕ ⥤ AddCommGrpCat where
  obj n := product A n
  map h := productMap A h.down.down
  map_id n := productMap_id A n
  map_comp f g := productMap_comp A f.down.down g.down.down

/-- The eventual-value colimit of the tail-product system. -/
abbrev eventualColimit : AddCommGrpCat :=
  colimit (productFunctor A)

/-- The direct system of tail sheaves. -/
@[stacks 01BT "filtered diagram"]
def sheafFunctor : ℕ ⥤ space.Sheaf AddCommGrpCat where
  obj n := sheaf A n
  map h := transition A h.down.down
  map_id n := transition_id A n
  map_comp f g := transition_comp A f.down.down g.down.down

/-- Global sections identify the tail-sheaf system with the tail-product system. -/
theorem globalSectionsSystem_isIsomorphic_productFunctor :
    IsIsomorphic (sheafFunctor A ⋙ globalSections) (productFunctor A) := by
  let e (n : ℕ) : sections A n ⊤ ≅ product A n :=
    { hom := Pi.map' (fun x : {m : ℕ // n ≤ m} ↦ ⟨x.1, x.2, True.intro⟩) (fun _ ↦ 𝟙 A)
      inv := Pi.map' (fun x : index n ⊤ ↦ ⟨x.1, x.2.1⟩) (fun _ ↦ 𝟙 A)
      hom_inv_id := by ext x; simp
      inv_hom_id := by ext x; simp }
  refine ⟨NatIso.ofComponents e ?_⟩
  intro i j h
  change sectionMap A h.down.down ⊤ ≫ (e j).hom = (e i).hom ≫ productMap A h.down.down
  apply Pi.hom_ext
  intro x
  simp [sectionMap, productMap, stageIndexMap, e]

/-- The colimit sheaf of the direct system of tail sheaves. -/
abbrev sheafColimit : space.Sheaf AddCommGrpCat :=
  colimit (sheafFunctor A)

/-- The binary biproduct of skyscraper sheaves at the two closed points with eventual value `A`. -/
abbrev skyscraperPair : space.Sheaf AddCommGrpCat :=
  biprod
    (TopCat.Sheaf.Skyscraper.atPoint firstPoint (eventualColimit A))
    (TopCat.Sheaf.Skyscraper.atPoint secondPoint (eventualColimit A))

set_option backward.isDefEq.respectTransparency false in
/-- A tail sheaf has zero stalk at a generic point before that point enters the tail. -/
theorem sheaf_stalk_generic_isZero {m n : ℕ} (h : m < n) :
    IsZero ((stalkFunctor (genericPoint m)).obj (sheaf A n)) := by
  let S : Opens space := ⟨{Point.generic m}, isOpen_genericSingleton m⟩
  have hS : genericPoint m ∈ S := Set.mem_singleton _
  have hempty : IsEmpty (index n S) := ⟨by
    rintro ⟨k, hnk, hk⟩
    have hkm : k = m := Point.generic.inj (Set.mem_singleton_iff.mp hk)
    exact (Nat.not_le_of_lt h) (hkm ▸ hnk)⟩
  have hzero : IsZero (sections A n S) := by
    rw [IsZero.iff_id_eq_zero]
    apply Pi.hom_ext
    intro k
    exact isEmptyElim k
  change IsZero ((presheaf A n).stalk (genericPoint m))
  rw [IsZero.iff_id_eq_zero]
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hU
  have i : S ⟶ U := homOfLE (by
    intro x hx
    exact (Set.mem_singleton_iff.mp hx) ▸ hU)
  have hg := hzero.eq_zero_of_src ((presheaf A n).germ S (genericPoint m) hS)
  simp only [Category.comp_id, comp_zero]
  rw [← (presheaf A n).germ_res i (genericPoint m) hS, hg, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Every generic-point stalk of the tail-sheaf colimit is zero. -/
theorem sheafColimit_stalk_generic_isZero (m : ℕ) :
    IsZero ((stalkFunctor (genericPoint m)).obj (sheafColimit A)) := by
  let D := sheafFunctor A ⋙ stalkFunctor (genericPoint m)
  have hz : IsZero (colimit D) := by
    rw [IsZero.iff_id_eq_zero]
    apply colimit.hom_ext
    intro n
    let k := max n (m + 1)
    have hk : IsZero (D.obj k) :=
      sheaf_stalk_generic_isZero A (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _))
    have hι : colimit.ι D k = 0 := hk.eq_zero_of_src _
    have hw : D.map (homOfLE (le_max_left n (m + 1))) ≫ colimit.ι D k =
        colimit.ι D n := colimit.w D (homOfLE (le_max_left n (m + 1)))
    simpa only [Category.comp_id, comp_zero, hι] using hw.symm
  exact hz.of_iso (preservesColimitIso (stalkFunctor (genericPoint m)) (sheafFunctor A))

/-- The eventual tail-product colimit is nonzero whenever its value object is nonzero. -/
theorem eventualColimit_not_isZero_of_not_isZero (hA : ¬ IsZero A) :
    ¬ IsZero (eventualColimit A) := by
  intro hz
  apply hA
  have hzero (a : A) : a = 0 := by
    let d : A ⟶ product A 0 := Pi.lift (fun _ ↦ 𝟙 A)
    have heq : colimit.ι (productFunctor A) 0 (d a) =
        colimit.ι (productFunctor A) 0 0 :=
      (AddCommGrpCat.subsingleton_of_isZero hz).elim _ _
    obtain ⟨k, f, g, hfg⟩ := (colimit_eq_iff (productFunctor A)).mp heq
    have hp := congrArg (Pi.π (fun _ : {m : ℕ // k ≤ m} ↦ A) ⟨k, le_refl k⟩) hfg
    change (d ≫ productMap A f.down.down ≫ Pi.π _ ⟨k, le_refl k⟩) a =
      (((productFunctor A).map g) ≫ Pi.π _ ⟨k, le_refl k⟩) 0 at hp
    have hd : d ≫ productMap A f.down.down ≫ Pi.π _ ⟨k, le_refl k⟩ = 𝟙 A := by
      simp [d, productMap, Pi.lift_π]
    rw [hd] at hp
    exact hp.trans ((((productFunctor A).map g) ≫ Pi.π _ ⟨k, le_refl k⟩).hom.map_zero)
  letI : Subsingleton A := ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton A

/-- A nontrivial coefficient group has a nonzero eventual tail-product colimit. -/
theorem eventualColimit_not_isZero_of_nontrivial [Nontrivial A] :
    ¬ IsZero (eventualColimit A) := by
  apply eventualColimit_not_isZero_of_not_isZero A
  intro h
  letI := AddCommGrpCat.subsingleton_of_isZero h
  exact false_of_nontrivial_of_subsingleton A

set_option backward.isDefEq.respectTransparency false in
/-- A stagewise global section is determined by its germ at a point all of whose neighborhoods
contain every generic point. -/
theorem sheaf_globalSectionsGerm_isIso_of_generic_mem (n : ℕ) (x : space)
    (hx : ∀ (U : Opens space), x ∈ U → ∀ m, Point.generic m ∈ U) :
    IsIso ((presheaf A n).Γgerm x) := by
  let D := (OpenNhds.inclusion x).op ⋙ presheaf A n
  letI (U V : (OpenNhds x)ᵒᵖ) (f : U ⟶ V) : IsIso (D.map f) := by
    change IsIso (restrict A n f.unop.le)
    let t : sections A n V.unop.1 ⟶ sections A n U.unop.1 :=
      Pi.map' (fun i : index n U.unop.1 ↦ ⟨i.1, i.2.1, hx V.unop.1 V.unop.2 i.1⟩)
        (fun _ ↦ 𝟙 A)
    refine ⟨⟨t, ?_, ?_⟩⟩
    · apply Pi.hom_ext
      intro i
      simp [restrict, t, indexMap]
    · apply Pi.hom_ext
      intro i
      simp [restrict, t, indexMap]
  change IsIso (colimit.ι D (op (⊤ : OpenNhds x)))
  exact isIso_ι_of_isInitial
    (IsInitial.ofUniqueHom (fun U ↦ (homOfLE (show U.unop ≤ ⊤ from le_top)).op)
      (by intros; apply Subsingleton.elim)) D

set_option backward.isDefEq.respectTransparency false in
/-- At a point whose every neighborhood contains all generic points, the colimit stalk is
its eventual tail-product colimit. -/
theorem sheafColimit_stalk_isIsomorphic_of_generic_mem (x : space)
    (hx : ∀ (U : Opens space), x ∈ U → ∀ m, Point.generic m ∈ U) :
    IsIsomorphic ((stalkFunctor x).obj (sheafColimit A)) (eventualColimit A) := by
  letI (n : ℕ) : IsIso ((presheaf A n).Γgerm x) :=
    sheaf_globalSectionsGerm_isIso_of_generic_mem A n x hx
  let E : sheafFunctor A ⋙ globalSections ≅ sheafFunctor A ⋙ stalkFunctor x :=
    NatIso.ofComponents (fun n ↦ asIso ((presheaf A n).Γgerm x)) (by
      intro i j f
      change (transition A f.down.down).hom.app (op ⊤) ≫ (presheaf A j).germ ⊤ x True.intro =
        (presheaf A i).germ ⊤ x True.intro ≫
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (transition A f.down.down).hom
      exact (TopCat.Presheaf.stalkFunctor_map_germ ⊤ x True.intro
        (transition A f.down.down).hom).symm)
  obtain ⟨P⟩ := globalSectionsSystem_isIsomorphic_productFunctor A
  exact ⟨preservesColimitIso (stalkFunctor x) (sheafFunctor A) ≪≫
    HasColimit.isoOfNatIso (E.symm ≪≫ P)⟩

/-- The first closed-point stalk of the tail-sheaf colimit is its eventual tail-product colimit. -/
theorem sheafColimit_stalk_first_isIsomorphic :
    IsIsomorphic ((stalkFunctor firstPoint).obj (sheafColimit A)) (eventualColimit A) := by
  apply sheafColimit_stalk_isIsomorphic_of_generic_mem A firstPoint
  intro U hU m
  exact firstBasicOpen_subset_of_mem hU (Or.inr ⟨m, rfl⟩)

/-- The second closed-point stalk of the tail-sheaf colimit is its eventual tail-product colimit. -/
theorem sheafColimit_stalk_second_isIsomorphic :
    IsIsomorphic ((stalkFunctor secondPoint).obj (sheafColimit A)) (eventualColimit A) := by
  apply sheafColimit_stalk_isIsomorphic_of_generic_mem A secondPoint
  intro U hU m
  exact secondBasicOpen_subset_of_mem hU (Or.inr ⟨m, rfl⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The tail-sheaf colimit is the pair of skyscraper sheaves at the two closed points. -/
theorem sheafColimit_isIsomorphic_skyscraperPair :
    IsIsomorphic (sheafColimit A) (skyscraperPair A) := by
  classical
  letI (x : space) : (stalkFunctor (C := AddCommGrpCat) x).Additive := {
    map_add := by
      intro F G f g
      change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (f.hom + g.hom) =
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map f.hom +
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map g.hom
      exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map_add }
  letI (x : space) : PreservesBinaryBiproducts (stalkFunctor (C := AddCommGrpCat) x) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  have hunit (x : space) (F : space.Sheaf AddCommGrpCat) :
      IsIso ((stalkFunctor x).map ((TopCat.Sheaf.Skyscraper.stalkAdjunction x).unit.app F)) := by
    let adj := TopCat.Sheaf.Skyscraper.stalkAdjunction (C := AddCommGrpCat) x
    haveI : IsIso (adj.counit.app ((stalkFunctor x).obj F)) := by
      change IsIso (skyscraperPresheafStalkOfSpecializes x ((stalkFunctor x).obj F)
        specializes_rfl).hom
      infer_instance
    exact isIso_of_comp_hom_eq_id _ (adj.left_triangle_components F)
  have hzero (x y : space) (B : AddCommGrpCat) (h : ¬ x ⤳ y) :
      IsZero ((stalkFunctor y).obj (TopCat.Sheaf.Skyscraper.atPoint x B)) :=
    (isZero_zero AddCommGrpCat).of_iso
      (TopCat.Sheaf.Skyscraper.stalkIsoOfNotSpecializes x B h ≪≫
        HasZeroObject.zeroIsoTerminal.symm)
  have hfst (x y : space) (B D : AddCommGrpCat) (h : ¬ y ⤳ x) :
      IsIso ((stalkFunctor x).map (biprod.fst :
        TopCat.Sheaf.Skyscraper.atPoint x B ⊞ TopCat.Sheaf.Skyscraper.atPoint y D ⟶
          TopCat.Sheaf.Skyscraper.atPoint x B)) := by
    haveI : IsIso (biprod.fst :
        (stalkFunctor x).obj (TopCat.Sheaf.Skyscraper.atPoint x B) ⊞
          (stalkFunctor x).obj (TopCat.Sheaf.Skyscraper.atPoint y D) ⟶
        (stalkFunctor x).obj (TopCat.Sheaf.Skyscraper.atPoint x B)) :=
      (isoBiprodZero (hzero y x D h)).isIso_inv
    have he : ((stalkFunctor x).mapBiprod
        (TopCat.Sheaf.Skyscraper.atPoint x B) (TopCat.Sheaf.Skyscraper.atPoint y D)).hom ≫
        biprod.fst = (stalkFunctor x).map biprod.fst := by
      simp only [Functor.mapBiprod_hom, biprod.lift_fst]
    rw [← he]
    infer_instance
  have hsnd (x y : space) (B D : AddCommGrpCat) (h : ¬ x ⤳ y) :
      IsIso ((stalkFunctor y).map (biprod.snd :
        TopCat.Sheaf.Skyscraper.atPoint x B ⊞ TopCat.Sheaf.Skyscraper.atPoint y D ⟶
          TopCat.Sheaf.Skyscraper.atPoint y D)) := by
    haveI : IsIso (biprod.snd :
        (stalkFunctor y).obj (TopCat.Sheaf.Skyscraper.atPoint x B) ⊞
          (stalkFunctor y).obj (TopCat.Sheaf.Skyscraper.atPoint y D) ⟶
        (stalkFunctor y).obj (TopCat.Sheaf.Skyscraper.atPoint y D)) :=
      (isoZeroBiprod (hzero x y B h)).isIso_inv
    have he : ((stalkFunctor y).mapBiprod
        (TopCat.Sheaf.Skyscraper.atPoint x B) (TopCat.Sheaf.Skyscraper.atPoint y D)).hom ≫
        biprod.snd = (stalkFunctor y).map biprod.snd := by
      simp only [Functor.mapBiprod_hom, biprod.lift_snd]
    rw [← he]
    infer_instance
  let F := sheafColimit A
  let P₁ := TopCat.Sheaf.Skyscraper.atPoint firstPoint ((stalkFunctor firstPoint).obj F)
  let P₂ := TopCat.Sheaf.Skyscraper.atPoint secondPoint ((stalkFunctor secondPoint).obj F)
  let f : F ⟶ P₁ ⊞ P₂ := biprod.lift
    ((TopCat.Sheaf.Skyscraper.stalkAdjunction firstPoint).unit.app F)
    ((TopCat.Sheaf.Skyscraper.stalkAdjunction secondPoint).unit.app F)
  letI (x : space) : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map f.hom) := by
    change IsIso ((stalkFunctor x).map f)
    cases x with
    | first =>
      have hns : ¬ secondPoint ⤳ firstPoint := by
        intro h
        have hh : secondPoint ∈ firstBasicOpen := h.mem_open isOpen_firstBasicOpen (Or.inl rfl)
        simpa [firstBasicOpen, genericSet, secondPoint] using hh
      haveI : IsIso ((stalkFunctor firstPoint).map (biprod.fst : P₁ ⊞ P₂ ⟶ P₁)) :=
        hfst _ _ _ _ hns
      haveI := hunit firstPoint F
      have hc : (stalkFunctor firstPoint).map f ≫
          (stalkFunctor firstPoint).map (biprod.fst : P₁ ⊞ P₂ ⟶ P₁) =
          (stalkFunctor firstPoint).map
            ((TopCat.Sheaf.Skyscraper.stalkAdjunction firstPoint).unit.app F) := by
        rw [← (stalkFunctor firstPoint).map_comp]
        simp only [f, biprod.lift_fst]
      exact IsIso.of_isIso_fac_right hc
    | second =>
      have hns : ¬ firstPoint ⤳ secondPoint := by
        intro h
        have hh : firstPoint ∈ secondBasicOpen := h.mem_open isOpen_secondBasicOpen (Or.inl rfl)
        simpa [secondBasicOpen, genericSet, firstPoint] using hh
      haveI : IsIso ((stalkFunctor secondPoint).map (biprod.snd : P₁ ⊞ P₂ ⟶ P₂)) :=
        hsnd _ _ _ _ hns
      haveI := hunit secondPoint F
      have hc : (stalkFunctor secondPoint).map f ≫
          (stalkFunctor secondPoint).map (biprod.snd : P₁ ⊞ P₂ ⟶ P₂) =
          (stalkFunctor secondPoint).map
            ((TopCat.Sheaf.Skyscraper.stalkAdjunction secondPoint).unit.app F) := by
        rw [← (stalkFunctor secondPoint).map_comp]
        simp only [f, biprod.lift_snd]
      exact IsIso.of_isIso_fac_right hc
    | generic m =>
      have h₁ : ¬ firstPoint ⤳ genericPoint m := by
        intro h
        have hh : firstPoint ∈ ({Point.generic m} : Set space) :=
          h.mem_open (isOpen_genericSingleton m) (Set.mem_singleton _)
        simpa [firstPoint] using hh
      have h₂ : ¬ secondPoint ⤳ genericPoint m := by
        intro h
        have hh : secondPoint ∈ ({Point.generic m} : Set space) :=
          h.mem_open (isOpen_genericSingleton m) (Set.mem_singleton _)
        simpa [secondPoint] using hh
      have hz : IsZero ((stalkFunctor (genericPoint m)).obj (P₁ ⊞ P₂)) :=
        ((biprod_isZero_iff _ _).mpr
          ⟨hzero firstPoint (genericPoint m) _ h₁, hzero secondPoint (genericPoint m) _ h₂⟩).of_iso
            ((stalkFunctor (genericPoint m)).mapBiprod P₁ P₂)
      exact (sheafColimit_stalk_generic_isZero A m).isIso hz _
  letI : IsIso f := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso f
  obtain ⟨e₁⟩ := sheafColimit_stalk_first_isIsomorphic A
  obtain ⟨e₂⟩ := sheafColimit_stalk_second_isIsomorphic A
  exact ⟨asIso f ≪≫ biprod.mapIso
    ((TopCat.Sheaf.Skyscraper.functor firstPoint).mapIso e₁)
    ((TopCat.Sheaf.Skyscraper.functor secondPoint).mapIso e₂)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Global sections of the tail-sheaf colimit are the binary biproduct of the eventual colimit. -/
theorem sheafColimit_globalSections_isIsomorphic :
    IsIsomorphic (globalSections.obj (sheafColimit A))
      (eventualColimit A ⊞ eventualColimit A) := by
  classical
  letI : globalSections.IsRightAdjoint :=
    (constantSheafAdj (Opens.grothendieckTopology space) AddCommGrpCat
      (isTerminalTop (α := Opens space))).isRightAdjoint
  have hsk (x : space) :
      globalSections.obj (TopCat.Sheaf.Skyscraper.atPoint x (eventualColimit A)) =
        eventualColimit A := by
    change (if x ∈ (⊤ : Opens space) then eventualColimit A else ⊤_ AddCommGrpCat) = _
    exact if_pos (show x ∈ (⊤ : Opens space) from True.intro)
  obtain ⟨e⟩ := sheafColimit_isIsomorphic_skyscraperPair A
  exact ⟨globalSections.mapIso e ≪≫
    globalSections.mapIso (biprod.isoProd _ _) ≪≫
    asIso (prodComparison globalSections _ _) ≪≫
    prod.mapIso (eqToIso (hsk firstPoint)) (eqToIso (hsk secondPoint)) ≪≫
    (biprod.isoProd _ _).symm⟩

/-- The direct system obtained by taking global sections of tail sheaves. -/
abbrev globalSectionsFunctor : ℕ ⥤ AddCommGrpCat :=
  sheafFunctor A ⋙ globalSections

/-- The colimit of the stagewise global sections is the eventual tail-product colimit. -/
theorem globalSectionsColimit_isIsomorphic :
    IsIsomorphic (colimit (globalSectionsFunctor A)) (eventualColimit A) := by
  obtain ⟨e⟩ := globalSectionsSystem_isIsomorphic_productFunctor A
  exact ⟨HasColimit.isoOfNatIso e⟩

/-- The canonical comparison from the colimit of global sections to global sections of the sheaf
colimit. -/
@[stacks 01BT "comparison morphism"]
abbrev globalSectionsComparison :
    colimit (globalSectionsFunctor A) ⟶
      globalSections.obj (sheafColimit A) :=
  colimit.post (sheafFunctor A) globalSections

set_option backward.isDefEq.respectTransparency false in
/-- The global-sections comparison followed by a germ is an isomorphism whenever every
neighborhood of the point contains all generic points. -/
theorem globalSectionsComparison_germ_isIso_of_generic_mem (x : space)
    (hx : ∀ (U : Opens space), x ∈ U → ∀ m, Point.generic m ∈ U) :
    IsIso (globalSectionsComparison A ≫ (sheafColimit A).presheaf.Γgerm x) := by
  letI (n : ℕ) : IsIso ((presheaf A n).Γgerm x) :=
    sheaf_globalSectionsGerm_isIso_of_generic_mem A n x hx
  let E : globalSectionsFunctor A ≅ sheafFunctor A ⋙ stalkFunctor x :=
    NatIso.ofComponents (fun n ↦ asIso ((presheaf A n).Γgerm x)) (by
      intro i j f
      change (transition A f.down.down).hom.app (op ⊤) ≫ (presheaf A j).germ ⊤ x True.intro =
        (presheaf A i).germ ⊤ x True.intro ≫
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (transition A f.down.down).hom
      exact (TopCat.Presheaf.stalkFunctor_map_germ ⊤ x True.intro
        (transition A f.down.down).hom).symm)
  have heq : globalSectionsComparison A ≫ (sheafColimit A).presheaf.Γgerm x =
      colim.map E.hom ≫ colimit.post (sheafFunctor A) (stalkFunctor x) := by
    apply colimit.hom_ext
    intro n
    simp only [globalSectionsComparison, colimit.ι_post_assoc,
      colimit.ι_map_assoc, colimit.ι_post]
    change globalSections.map (colimit.ι (sheafFunctor A) n) ≫
        (sheafColimit A).presheaf.germ ⊤ x True.intro =
      (presheaf A n).germ ⊤ x True.intro ≫
        (stalkFunctor x).map (colimit.ι (sheafFunctor A) n)
    exact (TopCat.Presheaf.stalkFunctor_map_germ ⊤ x True.intro
      (colimit.ι (sheafFunctor A) n).hom).symm
  rw [heq]
  infer_instance


set_option backward.isDefEq.respectTransparency false in
/-- If the eventual tail-product colimit is nonzero, global sections do not preserve this filtered
colimit of tail sheaves. -/
theorem globalSectionsComparison_not_isIso (hA : ¬ IsZero (eventualColimit A)) :
    ¬ IsIso (globalSectionsComparison A) := by
  classical
  intro hi
  letI := hi
  let γ (F : space.Sheaf AddCommGrpCat) :
      globalSections.obj F ⟶ (stalkFunctor firstPoint).obj F := F.presheaf.Γgerm firstPoint
  have hγ {F G : space.Sheaf AddCommGrpCat} (f : F ⟶ G) :
      globalSections.map f ≫ γ G = γ F ≫ (stalkFunctor firstPoint).map f :=
    (TopCat.Presheaf.stalkFunctor_map_germ ⊤ firstPoint True.intro f.hom).symm
  haveI : IsIso (γ (sheafColimit A)) := by
    haveI : IsIso (globalSectionsComparison A ≫ γ (sheafColimit A)) := by
      apply globalSectionsComparison_germ_isIso_of_generic_mem A firstPoint
      intro U hU m
      exact firstBasicOpen_subset_of_mem hU (Or.inr ⟨m, rfl⟩)
    have he : γ (sheafColimit A) = inv (globalSectionsComparison A) ≫
        (globalSectionsComparison A ≫ γ (sheafColimit A)) := by simp
    rw [he]
    infer_instance
  obtain ⟨e⟩ := sheafColimit_isIsomorphic_skyscraperPair A
  haveI : IsIso (γ (skyscraperPair A)) := by
    have he : γ (skyscraperPair A) =
        globalSections.map e.inv ≫ γ (sheafColimit A) ≫ (stalkFunctor firstPoint).map e.hom := by
      rw [← hγ e.hom]
      simp only [← Category.assoc, ← globalSections.map_comp, e.inv_hom_id,
        globalSections.map_id, Category.id_comp]
    rw [he]
    infer_instance
  let P₂ : space.Sheaf AddCommGrpCat :=
    TopCat.Sheaf.Skyscraper.atPoint secondPoint (eventualColimit A)
  have hns : ¬ secondPoint ⤳ firstPoint := by
    intro h
    have hh : secondPoint ∈ firstBasicOpen :=
      h.mem_open isOpen_firstBasicOpen (Or.inl rfl)
    simpa [firstBasicOpen, genericSet, secondPoint] using hh
  have hz : IsZero ((stalkFunctor firstPoint).obj P₂) :=
    (isZero_zero AddCommGrpCat).of_iso
      (TopCat.Sheaf.Skyscraper.stalkIsoOfNotSpecializes secondPoint (eventualColimit A) hns ≪≫
        HasZeroObject.zeroIsoTerminal.symm)
  have hj : globalSections.map (biprod.inr : P₂ ⟶ skyscraperPair A) = 0 := by
    apply (cancel_mono (γ (skyscraperPair A))).1
    rw [zero_comp, hγ, hz.eq_zero_of_tgt (γ P₂), zero_comp]
  have hzeroΓ : IsZero (globalSections.obj P₂) := by
    rw [IsZero.iff_id_eq_zero]
    calc
      𝟙 _ = globalSections.map (biprod.inr : P₂ ⟶ skyscraperPair A) ≫
          globalSections.map (biprod.snd : skyscraperPair A ⟶ P₂) := by
        rw [← globalSections.map_comp, biprod.inr_snd, globalSections.map_id]
      _ = 0 := by rw [hj, zero_comp]
  have e₂ : globalSections.obj P₂ ≅ eventualColimit A := eqToIso (by
    change (if secondPoint ∈ (⊤ : Opens space) then eventualColimit A else ⊤_ AddCommGrpCat) = _
    exact if_pos True.intro)
  exact hA (hzeroΓ.of_iso e₂.symm)

/-- Global sections fail to preserve the tail-sheaf colimit for every nontrivial coefficient
group. -/
@[stacks 01BT "counterexample"]
theorem globalSectionsComparison_not_isIso_of_nontrivial [Nontrivial A] :
    ¬ IsIso (globalSectionsComparison A) := by
  exact globalSectionsComparison_not_isIso A (eventualColimit_not_isZero_of_nontrivial A)

end Tail

end TopCat.Counterexample.TwoClosedPoints

end
