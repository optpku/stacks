module

public import Mathlib.Order.Lattice.Nat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Affine.Diagonal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.Acyclicity
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology.MayerVietoris
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AffineOpenCover

variable {X : Scheme.{u}}

/-- `HasCard X t` means that `X` has an affine open cover indexed by `Fin t`. -/
def HasCard (X : Scheme.{u}) (t : ℕ) : Prop :=
  ∃ 𝒰 : Fin t → X.Opens, IsOpenCover 𝒰 ∧ ∀ i, IsAffineOpen (𝒰 i)

/-- `HasCard X t` is equivalently an affine-open-cover bundle whose index type is equivalent to
`Fin t`. -/
theorem hasCard_iff_nonempty (X : Scheme.{u}) (t : ℕ) :
    HasCard X t ↔ ∃ 𝒰 : X.AffineOpenCover, Nonempty (𝒰.I₀ ≃ Fin t) := by
  constructor
  · rintro ⟨𝒰, h𝒰, hAffine⟩
    refine ⟨ofIsOpenCover (fun i : ULift (Fin t) ↦ 𝒰 i.down) ?_
      (fun i ↦ hAffine i.down), ⟨Equiv.ulift⟩⟩
    change (⨆ i : ULift (Fin t), 𝒰 i.down) = ⊤
    simpa only [iSup_ulift] using h𝒰.iSup_eq_top
  · rintro ⟨𝒰, ⟨e⟩⟩
    refine ⟨fun i ↦ (𝒰.f (e.symm i)).opensRange, ?_,
      fun i ↦ isAffineOpen_opensRange (𝒰.f (e.symm i))⟩
    change (⨆ i, (𝒰.f (e.symm i)).opensRange) = ⊤
    exact (e.symm.iSup_comp (g := fun i ↦ (𝒰.f i).opensRange)).trans
      𝒰.openCover.iSup_opensRange

/-- A quasi-compact scheme has an affine open cover indexed by some finite type. -/
theorem exists_hasCard (X : Scheme.{u}) [CompactSpace X] : ∃ t, HasCard X t := by
  classical
  obtain ⟨s, hs⟩ := X.isBasis_affineOpens.isOpenCover.exists_finite_of_compactSpace
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s, (fun i ↦ (e.symm i).1.1), ?_,
    fun i ↦ (e.symm i).1.2⟩
  change (⨆ i, (e.symm i).1.1) = ⊤
  exact (e.symm.iSup_comp (g := fun i : s ↦ i.1.1)).trans hs

/-- Stacks 01XI: the minimal number of affine opens in a cover of `X`. -/
@[stacks 01XI] def number (X : Scheme.{u}) : ℕ := sInf {t | HasCard X t}

/-- On a quasi-compact scheme, the minimal affine-cover number is attained. -/
theorem number_hasCard (X : Scheme.{u}) [CompactSpace X] : HasCard X (number X) := by
  exact Nat.sInf_mem (exists_hasCard X)

/-- Every affine-open-cover cardinality bounds the minimal affine-cover number. -/
theorem number_le {X : Scheme.{u}} {t : ℕ} (ht : HasCard X t) : number X ≤ t := by
  exact Nat.sInf_le ht

/-- The affine-cover number is the least cardinality of an affine open cover. -/
theorem number_isLeast (X : Scheme.{u}) [CompactSpace X] :
    IsLeast {t | HasCard X t} (number X) := by
  exact ⟨number_hasCard X, fun _ ht ↦ number_le ht⟩

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing on a finite union from the intersection-wise degree bounds.
The empty-open hypothesis includes degree zero; no positivity assumption on `p` is needed. -/
private theorem cohomology_isZero_on_finite_union (F : X.Modules)
    (hEmpty : ∀ q, IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj F).H' q ⊥))
    (m : ℕ) (U : Fin m → X.Opens) (p : ℕ)
    (hLocal : ∀ (I : Finset (Fin m)), I.Nonempty → ∀ q,
      p + 1 ≤ q + I.card → IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj F).H' q (I.inf U))) :
    IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj F).H' p (⨆ i, U i)) := by
  classical
  induction m generalizing p with
  | zero =>
    have hbot : (⨆ i : Fin 0, U i) = ⊥ := by
      apply le_antisymm (iSup_le fun i ↦ Fin.elim0 i) bot_le
    rw [hbot]
    exact hEmpty p
  | succ m ih =>
    let A : X.Opens := ⨆ i : Fin m, U i.castSucc
    let B := U (Fin.last m)
    have hA : IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj F).H' p A) := by
      apply ih (fun i ↦ U i.castSucc) p
      intro I hI q hq
      have h := hLocal (I.image Fin.castSucc) (hI.image _) q
      simpa only [Finset.inf_image, Function.comp_def,
        Finset.card_image_of_injective _ (Fin.castSucc_injective _)] using
        h (by simpa only [Finset.card_image_of_injective _ (Fin.castSucc_injective _)] using hq)
    have hB : IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj F).H' p B) := by
      simpa [B] using hLocal {Fin.last m} (by simp) p (by simp)
    let S := Opens.mayerVietorisSquare A B
    have hUnion : (⨆ i, U i) = A ⊔ B := by
      apply le_antisymm
      · apply iSup_le
        intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · exact le_sup_right
        · exact (le_iSup (fun j : Fin m ↦ U j.castSucc) j).trans le_sup_left
      · exact sup_le (iSup_le fun i ↦ le_iSup U i.castSucc) (le_iSup U (Fin.last m))
    rw [hUnion]
    cases p with
    | zero =>
      haveI : Mono (S.toBiprod ((SheafOfModules.toSheaf X.ringCatSheaf).obj F) 0) := by
        apply (AddCommGrpCat.mono_iff_injective _).2
        intro x y hxy
        apply Abelian.Ext.precomp_mk₀_injective_of_epi ((SheafOfModules.toSheaf X.ringCatSheaf).obj F) S.shortComplex.g
        change (Abelian.Ext.mk₀ S.shortComplex.g).comp x (zero_add 0) =
          (Abelian.Ext.mk₀ S.shortComplex.g).comp y (zero_add 0)
        rw [← S.biprodAddEquiv_symm_biprodIsoProd_hom_toBiprod_apply,
          ← S.biprodAddEquiv_symm_biprodIsoProd_hom_toBiprod_apply, hxy]
      exact IsZero.of_mono (S.toBiprod ((SheafOfModules.toSheaf X.ringCatSheaf).obj F) 0)
        ((biprod_isZero_iff _ _).2 ⟨hA, hB⟩)
    | succ p =>
      have hInter : IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj F).H' p (A ⊓ B)) := by
        rw [show A ⊓ B = ⨆ i : Fin m, U i.castSucc ⊓ B from iSup_inf_eq _ _]
        apply ih (fun i ↦ U i.castSucc ⊓ B) p
        intro I hI q hq
        have hlast : Fin.last m ∉ I.image Fin.castSucc := by
          simp only [Finset.mem_image]
          rintro ⟨i, _, hi⟩
          have hv := congrArg Fin.val hi
          have hiLt := i.isLt
          simp only [Fin.val_castSucc, Fin.val_last] at hv
          omega
        have hcard : (insert (Fin.last m) (I.image Fin.castSucc)).card = I.card + 1 := by
          rw [Finset.card_insert_of_notMem hlast,
            Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
        have h := hLocal (insert (Fin.last m) (I.image Fin.castSucc))
          (by simp) q (by rw [hcard]; omega)
        have hinf : I.inf (fun i ↦ U i.castSucc ⊓ B) =
            B ⊓ I.inf (fun i ↦ U i.castSucc) := by
          apply le_antisymm
          · obtain ⟨i, hi⟩ := hI
            exact le_inf ((Finset.inf_le hi).trans inf_le_right)
              (Finset.le_inf fun j hj ↦ (Finset.inf_le hj).trans inf_le_left)
          · apply Finset.le_inf
            intro i hi
            exact le_inf (inf_le_right.trans (Finset.inf_le hi)) inf_le_left
        rw [hinf]
        simpa only [Finset.inf_insert, Finset.inf_image, Function.comp_def, B] using h
      exact ((S.sequence_exact ((SheafOfModules.toSheaf X.ringCatSheaf).obj F) p (p + 1) rfl).exact 2).isZero_of_both_isZero
        hInter ((biprod_isZero_iff _ _).2 ⟨hA, hB⟩)

/-- Cohomology on the empty open vanishes, including in degree zero. -/
theorem cohomology_isZero_on_empty (ℱ : X.Modules) (q : ℕ) :
    IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H' q ⊥) := by
  let M := Modules.moduleCohomologyAtOpen (⊥ : X.Opens) ℱ q
  letI : Subsingleton (RingedSpace.sectionsRingOnOpen X.toRingedSpace ⊥) :=
    CommRingCat.subsingleton_of_isTerminal X.sheaf.isTerminalOfEmpty
  letI : Subsingleton M := ⟨fun x y ↦ by
    have hz (z : M) : z = 0 := by
      calc
        z = (1 : RingedSpace.sectionsRingOnOpen X.toRingedSpace ⊥) • z := (one_smul _ _).symm
        _ = (0 : RingedSpace.sectionsRingOnOpen X.toRingedSpace ⊥) • z :=
          congrArg (fun r : RingedSpace.sectionsRingOnOpen X.toRingedSpace ⊥ ↦ r • z)
            (Subsingleton.elim _ _)
        _ = 0 := zero_smul _ _
    exact (hz x).trans (hz y).symm⟩
  have hM : IsZero M := ModuleCat.isZero_of_subsingleton M
  exact (Functor.map_isZero
    (forget₂ (ModuleCat (RingedSpace.sectionsRingOnOpen X.toRingedSpace ⊥))
      AddCommGrpCat) hM).of_iso
        (Modules.moduleCohomologyAtOpenForgetIso ⊥ ℱ q).symm

/-- Nonempty finite intersections of affine opens are affine when the diagonal is affine. -/
theorem isAffineOpen_finset_inf_of_affineDiagonal
    [IsAffineHom (prod.lift (𝟙 X) (𝟙 X))]
    {ι : Type*} (𝒰 : ι → X.Opens) (hAffine : ∀ i, IsAffineOpen (𝒰 i))
    (I : Finset ι) (hI : I.Nonempty) : IsAffineOpen (I.inf 𝒰) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp at hI
  | @insert i I hi ih =>
    by_cases h : I.Nonempty
    · rw [Finset.inf_insert]
      exact (affineDiagonal_iff_affineOpenIntersections X).mp inferInstance
        ⟨𝒰 i, hAffine i⟩ ⟨I.inf 𝒰, ih h⟩
    · have hIempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst I
      simpa using hAffine i

/-- An affine cover of an open with affine diagonal bounds ambient-sheaf cohomology there.
The coefficient module stays on `X`, so no restriction comparison is needed. -/
theorem cohomology_isZero_on_open_of_hasCard
    (W : X.Opens) [IsAffineHom (prod.lift (𝟙 (W : Scheme)) (𝟙 (W : Scheme)))]
    {t : ℕ} (ht : HasCard (W : Scheme) t)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (n : ℕ) (hn : t ≤ n) :
    IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H' n W) := by
  classical
  obtain ⟨𝒱, h𝒱, hAffine⟩ := ht
  let 𝒰 : Fin t → X.Opens := fun i ↦ W.ι ''ᵁ 𝒱 i
  have hUnion : (⨆ i, 𝒰 i) = W := by
    rw [← Scheme.Hom.image_iSup, h𝒱.iSup_eq_top,
      Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
  rw [← hUnion]
  apply cohomology_isZero_on_finite_union ℱ
    (cohomology_isZero_on_empty ℱ) t 𝒰 n
  intro I hI q hq
  have hImage : W.ι ''ᵁ I.inf 𝒱 = I.inf 𝒰 := by
    clear hq
    induction I using Finset.induction_on with
    | empty => simp at hI
    | @insert i I hi ih =>
      by_cases h : I.Nonempty
      · rw [Finset.inf_insert, Finset.inf_insert, ← ih h]
        apply Opens.ext
        exact Set.image_inter W.ι.isOpenEmbedding.injective
      · have hIempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        subst I
        simp [𝒰]
  have hInter : IsAffineOpen (I.inf 𝒰) := by
    rw [← hImage]
    exact (isAffineOpen_finset_inf_of_affineDiagonal 𝒱 hAffine I hI).image_of_isOpenImmersion W.ι
  have hcard : I.card ≤ t := (Finset.card_le_card (Finset.subset_univ I)).trans_eq
    (by simp)
  exact higherCohomology_isZero_on_affineOpen ℱ _ hInter q (by omega)

/-- A finite affine open cover bounds the degree in which global cohomology of a
quasi-coherent module vanishes when the diagonal is affine. -/
theorem globalCohomology_isZero_of_cover
    [IsAffineHom (prod.lift (𝟙 X) (𝟙 X))]
    (t : ℕ) (𝒰 : Fin t → X.Opens) (h𝒰 : IsOpenCover 𝒰)
    (hAffine : ∀ i, IsAffineOpen (𝒰 i))
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (n : ℕ) (hn : t ≤ n) :
    IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H' n (⊤ : Opens X)) := by
  classical
  rw [← h𝒰.iSup_eq_top]
  apply cohomology_isZero_on_finite_union ℱ
    (cohomology_isZero_on_empty ℱ) t 𝒰 n
  intro I hI q hq
  have hcard : I.card ≤ t := (Finset.card_le_card (Finset.subset_univ I)).trans_eq
    (by simp)
  exact higherCohomology_isZero_on_affineOpen ℱ _
    (isAffineOpen_finset_inf_of_affineDiagonal 𝒰 hAffine I hI) q (by omega)

/-- The affine-cover cardinality of `X` bounds the vanishing degree of global cohomology. -/
theorem globalCohomology_isZero_of_hasCard
    [IsAffineHom (prod.lift (𝟙 X) (𝟙 X))]
    {t : ℕ} (ht : HasCard X t)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (n : ℕ) (hn : t ≤ n) :
    IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H' n (⊤ : Opens X)) := by
  obtain ⟨𝒰, h𝒰, hAffine⟩ := ht
  exact globalCohomology_isZero_of_cover t 𝒰 h𝒰 hAffine ℱ n hn

/-- Stacks 01XI: on a quasi-compact scheme with affine diagonal, global cohomology of every
quasi-coherent module vanishes in degrees at least `number X`. -/
@[stacks 01XI] theorem globalCohomology_isZero_of_number
    (X : Scheme.{u}) [CompactSpace X] [IsAffineHom (prod.lift (𝟙 X) (𝟙 X))]
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (n : ℕ) (hn : number X ≤ n) :
    IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H' n (⊤ : Opens X)) := by
  exact globalCohomology_isZero_of_hasCard (number_hasCard X) ℱ n hn

/-- Stacks 071L: the maximal intersection-wise affine-cover bound for a finite open cover. -/
@[stacks 071L] def cohomologyBound {m : ℕ} (U : Fin m → X.Opens) : ℕ :=
  Finset.univ.sup (fun I : Finset (Fin m) ↦
    I.card + number ((I.inf U : X.Opens) : Scheme) - 1)

/-- Split a finite cover into its first opens and its last open.  Their intersection
is covered by the intersections with that last open, including when `m = 0`. -/
theorem finiteCover_split_cover {m : ℕ} (U : Fin (m + 1) → X.Opens)
    (hcover : IsOpenCover U) :
    (⨆ i : Fin m, U i.castSucc) ⊔ U (Fin.last m) = ⊤ ∧
      (⨆ i : Fin m, U i.castSucc) ⊓ U (Fin.last m) =
        ⨆ i : Fin m, U i.castSucc ⊓ U (Fin.last m) := by
  constructor
  · apply top_unique
    rw [← hcover.iSup_eq_top]
    apply iSup_le
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact le_sup_right
    · exact (le_iSup (fun j : Fin m ↦ U j.castSucc) j).trans le_sup_left
  · exact iSup_inf_eq _ _

/-- Adjoining the last index raises the cardinality by one.  Thus the original
cover bound controls the intersection terms one degree earlier.  Keeping the last
open outside the finite infimum also makes the statement valid for the empty set. -/
theorem finiteCover_intersection_bound {m : ℕ} (U : Fin (m + 1) → X.Opens)
    (I : Finset (Fin m)) :
    I.card + number ((U (Fin.last m) ⊓ I.inf (fun i ↦ U i.castSucc) : X.Opens) :
      Scheme) ≤ cohomologyBound U := by
  classical
  have hlast : Fin.last m ∉ I.image Fin.castSucc := by
    simp only [Finset.mem_image]
    rintro ⟨i, _, hi⟩
    have hv := congrArg Fin.val hi
    have hiLt := i.isLt
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    omega
  have hcard : (insert (Fin.last m) (I.image Fin.castSucc)).card = I.card + 1 := by
    rw [Finset.card_insert_of_notMem hlast,
      Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
  have hbound := Finset.le_sup
    (f := fun J : Finset (Fin (m + 1)) ↦ J.card + number ((J.inf U : X.Opens) : Scheme) - 1)
    (Finset.mem_univ (insert (Fin.last m) (I.image Fin.castSucc)))
  rw [hcard, Finset.inf_insert, Finset.inf_image] at hbound
  simpa only [cohomologyBound, Function.comp_def, Nat.add_right_comm _ 1,
    Nat.add_sub_cancel] using hbound

/-- A strict intersection bound permits the predecessor degree in Mayer--Vietoris.
The positivity conclusion records the boundary needed for natural-number subtraction. -/
theorem finiteCover_degree_boundary {a d p : ℕ} (hbound : a + 1 ≤ d) (hp : d ≤ p) :
    a ≤ p - 1 ∧ 0 < p ∧ p - 1 + 1 = p := by
  omega

set_option backward.isDefEq.respectTransparency false in
/-- The finite-cover induction step uses the preceding intersection degree and the
current degree on both opens.  The exactness of the specified canonical segment is
retained as an explicit hypothesis. -/
theorem finiteCover_mayerVietoris_step (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (ℱ : X.Modules) (p : ℕ) (hp : 0 < p)
    (hExact : (RingedSpace.Module.Cohomology.MayerVietoris.sequence U V hUV ℱ
      (p - 1)).Exact)
    (hInter : IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H'
      (p - 1) (U ⊓ V)))
    (hU : IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H' p U))
    (hV : IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H' p V)) :
    IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H' p ⊤) := by
  have hdegree : p - 1 + 1 = p := by omega
  have hU' : IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H'
      (p - 1 + 1) U) := by simpa only [hdegree] using hU
  have hV' : IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H'
      (p - 1 + 1) V) := by simpa only [hdegree] using hV
  have hz : IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H'
      (p - 1 + 1) ⊤) :=
    (hExact.exact 2).isZero_of_both_isZero hInter
      ((biprod_isZero_iff _ _).2 ⟨hU', hV'⟩)
  simpa only [hdegree] using hz

/-- Local input to finite-cover induction: the empty open has zero cohomology in
all degrees, and every nonempty finite intersection has the affine-cover vanishing bound.
Only nonempty index sets are asserted to give separated intersections. -/
theorem finiteCover_local_vanishing
    (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    {m : ℕ} (U : Fin m → X.Opens)
    (hUcompact : ∀ i, CompactSpace (U i : Scheme))
    (hUseparated : ∀ i, (U i : Scheme).IsSeparated)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    (∀ q, IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H' q ⊥)) ∧
    (∀ (I : Finset (Fin m)), I.Nonempty → ∀ q,
      number ((I.inf U : X.Opens) : Scheme) ≤ q →
      IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H' q (I.inf U))) := by
  classical
  refine ⟨cohomology_isZero_on_empty ℱ, ?_⟩
  intro I hI q hq
  have hCompact : IsCompact (↑(I.inf U) : Set X) := by
    clear hI hq
    induction I using Finset.induction_on with
    | empty => simpa using (isCompact_univ : IsCompact (Set.univ : Set X))
    | @insert i I hi ih =>
      letI := hUcompact i
      rw [Finset.inf_insert]
      exact (isCompact_iff_compactSpace.mpr (hUcompact i)).inter_of_isOpen ih
        (U i).isOpen (I.inf U).isOpen
  letI : CompactSpace ((I.inf U : X.Opens) : Scheme) := isCompact_iff_compactSpace.mp hCompact
  obtain ⟨i, hi⟩ := hI
  letI := hUseparated i
  let f : ((I.inf U : X.Opens) : Scheme) ⟶ (U i : Scheme) :=
    X.homOfLE (Finset.inf_le hi)
  letI : ((I.inf U : X.Opens) : Scheme).IsSeparated := ⟨by
    rw [← terminal.comp_from f]
    infer_instance⟩
  exact cohomology_isZero_on_open_of_hasCard (I.inf U)
    (number_hasCard ((I.inf U : X.Opens) : Scheme)) ℱ q hq

/-- Finite-cover Mayer--Vietoris induction, with the local intersection bounds
converted into the degree inequalities needed at every recursive step. -/
theorem globalCohomology_isZero_of_finiteCover_induction
    (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    {m : ℕ} (U : Fin m → X.Opens) (hcover : IsOpenCover U)
    (hUcompact : ∀ i, CompactSpace (U i : Scheme))
    (hUseparated : ∀ i, (U i : Scheme).IsSeparated)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (p : ℕ) (hp : cohomologyBound U ≤ p) :
    IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H' p (⊤ : Opens X)) := by
  classical
  obtain ⟨hEmpty, hLocal⟩ := finiteCover_local_vanishing X U hUcompact hUseparated ℱ
  rw [← hcover.iSup_eq_top]
  apply cohomology_isZero_on_finite_union ℱ hEmpty m U p
  intro I hI q hq
  apply hLocal I hI q
  have hb : I.card + number ((I.inf U : X.Opens) : Scheme) - 1 ≤ cohomologyBound U :=
    Finset.le_sup (f := fun J : Finset (Fin m) ↦
      J.card + number ((J.inf U : X.Opens) : Scheme) - 1) (Finset.mem_univ I)
  have hc := hI.card_pos
  omega

/-- Stacks 071L: on a quasi-compact quasi-separated scheme, global cohomology of every
quasi-coherent module vanishes in degrees at least the finite-cover intersection bound. -/
@[stacks 071L] theorem globalCohomology_isZero_of_finiteCover
    (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    {m : ℕ} (U : Fin m → X.Opens) (hcover : IsOpenCover U)
    (hUcompact : ∀ i, CompactSpace (U i : Scheme))
    (hUseparated : ∀ i, (U i : Scheme).IsSeparated)
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (p : ℕ) (hp : cohomologyBound U ≤ p) :
    IsZero (((SheafOfModules.toSheaf X.ringCatSheaf).obj ℱ).H' p (⊤ : Opens X)) := by
  exact globalCohomology_isZero_of_finiteCover_induction X U hcover hUcompact hUseparated ℱ p hp

end AlgebraicGeometry.Scheme.AffineOpenCover
