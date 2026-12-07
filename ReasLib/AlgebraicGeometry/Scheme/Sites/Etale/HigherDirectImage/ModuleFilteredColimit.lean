module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.HigherDirectImage.ModuleCoefficientComparison
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.Composition
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology.FilteredColimitNative
public import ReasLib.CategoryTheory.Sites.HigherDirectImage.Colimits
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-! # Filtered colimits of ordinary higher direct images with module coefficients

The comparison is the canonical `colimit.post`, defined without any geometric
or preservation assumption. Its invertibility is a separate geometric theorem.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.HigherDirectImage.ModuleFilteredColimit

namespace Geometry

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

-- Use the available shape instances before searching through derived diagrams.
attribute [local instance 3000] hasLimitOfHasLimitsOfShape
  PreservesLimitsOfShape.preservesLimit HasColimitsOfShape.has_colimit

/-- Every covering sieve of a quasi-compact étale object contains a finite affine
cover. No compactness or separation condition on the base scheme is used. -/
theorem exists_finite_affine_refinement {X : Scheme.{u}} (U : X.Etale)
    [CompactSpace U.left] (S : Sieve U) (hS : S ∈ X.smallEtaleTopology U) :
    ∃ (n : ℕ) (V : Fin n → X.Etale) (g : ∀ i, V i ⟶ U),
      (∀ i, IsAffine (V i).left) ∧ (∀ i, S (g i)) ∧
      Sieve.ofArrows V g ∈ X.smallEtaleTopology U := by
  classical
  have hpoint (x : U.left) : ∃ (V : X.Etale) (g : V ⟶ U),
      IsAffine V.left ∧ S g ∧ x ∈ Set.range g.left := by
    have hS' : S ∈ (X.smallPretopology (P := @AlgebraicGeometry.Etale)
        (Q := @AlgebraicGeometry.Etale)).toGrothendieck U := by
      change S ∈ X.smallGrothendieckTopology (P := @AlgebraicGeometry.Etale) U at hS
      rw [smallGrothendieckTopology_eq_toGrothendieck_smallPretopology X le_rfl] at hS
      exact hS
    obtain ⟨V, g, y, hg, _, hy⟩ :=
      (mem_toGrothendieck_smallPretopology U S).mp hS' x
    let A := V.left.affineCover
    let W : X.Etale := MorphismProperty.Over.mk _ (A.f (A.idx y) ≫ V.hom) inferInstance
    let k : W ⟶ V := MorphismProperty.Over.homMk (A.f (A.idx y)) rfl
    have hW : IsAffine W.left := by
      dsimp [W, A]
      infer_instance
    refine ⟨W, k ≫ g, hW, S.downward_closed hg k, ?_⟩
    obtain ⟨z, hz⟩ := A.covers y
    exact ⟨z, by change g.left ((A.f (A.idx y)) z) = x; rw [hz, hy]⟩
  choose V g ha hs hx using hpoint
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : U.left => Set.range (g x).left)
    (fun x => (g x).left.isOpenMap.isOpen_range)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let e : Fin t.card ≃ t := (t.equivFin).symm
  refine ⟨t.card, fun i => V (e i), fun i => g (e i),
    fun i => ha (e i), fun i => hs (e i), ?_⟩
  apply (ofArrows_mem_smallEtaleTopology_iff _).mpr
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨y, hyt, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  apply Set.mem_iUnion.mpr
  refine ⟨e.symm ⟨y, hyt⟩, ?_⟩
  rw [e.apply_symm_apply]
  exact hy

/-- Nonempty finite products in the étale slice preserve qcqs objects over a
quasi-separated target. The empty product is not needed for a Čech nerve. -/
theorem qcqs_product {X : Scheme.{u}} (U : X.Etale)
    [QuasiSeparatedSpace U.left] (n : ℕ) (V : Fin (n + 1) → Over U)
    (hV : ∀ i, CompactSpace (V i).left.left ∧ QuasiSeparatedSpace (V i).left.left) :
    CompactSpace (∏ᶜ V).left.left ∧ QuasiSeparatedSpace (∏ᶜ V).left.left := by
  let Q := Etale.forget X ⋙ Over.forget X
  let F := Over.forget U ⋙ Q
  letI : PreservesLimitsOfShape WalkingCospan Q := by
    dsimp [Q]
    infer_instance
  have hbinary (A B : Over U)
      (hA : CompactSpace A.left.left ∧ QuasiSeparatedSpace A.left.left)
      (hB : CompactSpace B.left.left ∧ QuasiSeparatedSpace B.left.left) :
      CompactSpace (A ⨯ B).left.left ∧ QuasiSeparatedSpace (A ⨯ B).left.left := by
    letI := hA.1
    letI := hA.2
    letI := hB.1
    letI := hB.2
    let e : F.obj (A ⨯ B) ≅ pullback A.hom.left B.hom.left :=
      Q.mapIso (Over.prodLeftIsoPullback A B) ≪≫ PreservesPullback.iso Q A.hom B.hom
    letI : QuasiCompact A.hom.left := inferInstance
    letI : QuasiSeparated A.hom.left := inferInstance
    letI : QuasiSeparatedSpace ((pullback A.hom.left B.hom.left : Scheme.{u}).carrier) :=
      quasiSeparatedSpace_of_quasiSeparated (pullback.snd A.hom.left B.hom.left)
    exact ⟨e.inv.homeomorph.compactSpace,
      (quasiSeparatedSpace_congr e.hom.homeomorph).mpr inferInstance⟩
  induction n with
  | zero =>
      letI : Unique (Fin (0 + 1)) :=
        { default := 0, uniq := fun i => Fin.eq_zero i }
      let e : F.obj (∏ᶜ V) ≅ F.obj (V 0) := F.mapIso (productUniqueIso V)
      exact ⟨@Homeomorph.compactSpace _ _ _ _ (hV 0).1 e.inv.homeomorph,
        (quasiSeparatedSpace_congr e.hom.homeomorph).mpr (hV 0).2⟩
  | succ n ih =>
      let W : Fin (n + 1) → Over U := fun i => V i.succ
      have hW := ih W (fun i => hV i.succ)
      have h := hbinary (V 0) (∏ᶜ W) (hV 0) hW
      let e := F.mapIso ((limit.isLimit (Discrete.functor V)).conePointUniqueUpToIso
        (extendFanIsLimit V (limit.isLimit (Discrete.functor W))
          (limit.isLimit (pair (V 0) (∏ᶜ W)))))
      exact ⟨@Homeomorph.compactSpace _ _ _ _ h.1 e.inv.homeomorph,
        (quasiSeparatedSpace_congr e.hom.homeomorph).mpr h.2⟩

open CategoryTheory.Sheaf.Cech.FixedTarget

/-- The controlled objects are precisely the qcqs schemes in the small étale site. -/
def qcqsObjects (X : Scheme.{u}) : Set X.Etale :=
  { U | CompactSpace U.left ∧ QuasiSeparatedSpace U.left }

/-- Selected covers are finite affine covers of a qcqs target. -/
def finiteAffineCovers (X : Scheme.{u}) (U : X.Etale) :
    Set (CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{0} U) :=
  { cover | U ∈ qcqsObjects X ∧ Finite cover.toFormalCoproduct.I ∧
    (∀ i, IsAffine (cover.family i).left.left) ∧
    (X.smallEtaleTopology.over U).CoversTop cover.family }

/-- Finite affine covers form a sieve-cofinal system on the qcqs objects, with
all iterated intersections still qcqs (Stacks 03Q5, proof, step 1). -/
theorem finiteAffineCovers_finiteSieveSystem (X : Scheme.{u}) :
    SheafOfModules.CofinalCech.Native.FiniteSieveSystem X.smallEtaleTopology
      (qcqsObjects X) (finiteAffineCovers X) where
  coversTop {U} {cover} h := h.2.2.2
  target_mem {U} {cover} h := h.1
  members_mem {U} {cover} h i := by
    letI := h.2.2.1 i
    exact ⟨inferInstance, inferInstance⟩
  intersections_mem := by
    intro U cover h n i
    letI := h.1.2
    letI := CategoryTheory.familyHasProduct cover.family n i
    change CompactSpace (∏ᶜ (cover.family ∘ i)).left.left ∧
      QuasiSeparatedSpace (∏ᶜ (cover.family ∘ i)).left.left
    exact qcqs_product U n (cover.family ∘ i) (fun j => by
      dsimp only [Function.comp_apply]
      letI : IsAffine (cover.family (i j)).left.left := h.2.2.1 (i j)
      exact ⟨inferInstance, inferInstance⟩)
  finite {U} {cover} h := h.2.1
  cofinal := by
    intro U hU S hS
    letI := hU.1
    obtain ⟨n, V, g, hV, hg, hcover⟩ := exists_finite_affine_refinement U S hS
    let cover : CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{0} U :=
      ⟨⟨Fin n, fun i => Over.mk (g i)⟩⟩
    refine ⟨cover, ⟨hU, inferInstance, hV, ?_⟩, hg⟩
    apply ((X.smallEtaleTopology.over U).coversTop_iff_of_isTerminal _
      (Over.mkIdTerminal (X := U)) cover.family).mpr
    rw [← Sieve.ofArrows_eq_ofObjects (Over.mkIdTerminal (X := U)) cover.family
      (fun i => Over.homMk (cover.family i).hom (Category.comp_id _))]
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact hcover

/-- A qcqs morphism has qcqs base changes over affine étale test objects. -/
theorem pullback_mem_qcqsObjects {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (U : Y.Etale) [IsAffine U.left] :
    (smallEtalePullback f).obj U ∈ qcqsObjects X := by
  letI : CompactSpace U.left := inferInstance
  letI : QuasiSeparatedSpace U.left := inferInstance
  letI : CompactSpace ((𝟭 Scheme.{u}).obj U.left) := ‹CompactSpace U.left›
  letI : QuasiSeparatedSpace ((𝟭 Scheme.{u}).obj U.left) := ‹QuasiSeparatedSpace U.left›
  change CompactSpace (pullback U.hom f : Scheme.{u}) ∧
    QuasiSeparatedSpace (pullback U.hom f : Scheme.{u})
  letI : QuasiSeparatedSpace (pullback U.hom f : Scheme.{u}) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst U.hom f)
  exact ⟨inferInstance, inferInstance⟩

section Native

variable {X : Scheme.{u}} (R : Sheaf X.smallEtaleTopology RingCat.{u})
variable {J : Type u} [SmallCategory J] [IsFiltered J]
variable (D : J ⥤ SheafOfModules.{u} R) [HasColimit D]

/-- Actual module sections commute with filtered colimits at every qcqs étale object. -/
theorem native_sectionsComparison_isIso (U : X.Etale)
    [CompactSpace U.left] [QuasiSeparatedSpace U.left] :
    IsIso (SheafOfModules.FilteredColimitNative.sectionsComparison R D U) :=
  SheafOfModules.FilteredColimitNative.sectionsComparison_isIso R D
    (finiteAffineCovers_finiteSieveSystem X) ⟨inferInstance, inferInstance⟩

/-- The sections comparison applies to the qcqs base changes used to test pushforward. -/
theorem native_sectionsComparison_baseChange_isIso {Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (U : Y.Etale) [IsAffine U.left] :
    IsIso (SheafOfModules.FilteredColimitNative.sectionsComparison R D
      ((smallEtalePullback f).obj U)) := by
  have h := pullback_mem_qcqsObjects f U
  letI : CompactSpace ((smallEtalePullback f).obj U).left := h.1
  letI : QuasiSeparatedSpace ((smallEtalePullback f).obj U).left := h.2
  exact native_sectionsComparison_isIso R D ((smallEtalePullback f).obj U)

variable [HasInjectiveResolutions (SheafOfModules.{u} R)]

/-- Positive native cohomology of a filtered colimit of injectives vanishes on qcqs objects. -/
theorem native_isZero_cohomology_colimit_of_injective
    (hD : ∀ j, Injective (D.obj j)) (U : X.Etale)
    [CompactSpace U.left] [QuasiSeparatedSpace U.left] (q : ℕ) (hq : 0 < q) :
    IsZero (SheafOfModules.cohomologyOverObject R (colimit D) U q) :=
  SheafOfModules.FilteredColimitNative.isZero_cohomologyOverObject_colimit_of_injective
    R (finiteAffineCovers_finiteSieveSystem X) D hD ⟨inferInstance, inferInstance⟩ q hq

/-- The canonical comparison for ordinary native object cohomology is invertible on qcqs objects. -/
theorem native_cohomologyComparison_isIso (U : X.Etale)
    [CompactSpace U.left] [QuasiSeparatedSpace U.left] (q : ℕ) :
    IsIso (SheafOfModules.FilteredColimitNative.cohomologyComparison R D U q) :=
  SheafOfModules.FilteredColimitNative.cohomologyComparison_isIso R
    (finiteAffineCovers_finiteSieveSystem X) D ⟨inferInstance, inferInstance⟩ q

/-- Positive native cohomology vanishes on the affine-test base changes of a qcqs morphism. -/
theorem native_isZero_cohomology_baseChange_colimit_of_injective
    (hD : ∀ j, Injective (D.obj j)) {Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (U : Y.Etale) [IsAffine U.left]
    (q : ℕ) (hq : 0 < q) :
    IsZero (SheafOfModules.cohomologyOverObject R (colimit D)
      ((smallEtalePullback f).obj U) q) := by
  have h := pullback_mem_qcqsObjects f U
  letI : CompactSpace ((smallEtalePullback f).obj U).left := h.1
  letI : QuasiSeparatedSpace ((smallEtalePullback f).obj U).left := h.2
  exact native_isZero_cohomology_colimit_of_injective R D hD
    ((smallEtalePullback f).obj U) q hq

/-- The specified native derived comparison is invertible on the same qcqs base changes. -/
theorem native_cohomologyComparison_baseChange_isIso {Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (U : Y.Etale) [IsAffine U.left] (q : ℕ) :
    IsIso (SheafOfModules.FilteredColimitNative.cohomologyComparison R D
      ((smallEtalePullback f).obj U) q) := by
  have h := pullback_mem_qcqsObjects f U
  letI : CompactSpace ((smallEtalePullback f).obj U).left := h.1
  letI : QuasiSeparatedSpace ((smallEtalePullback f).obj U).left := h.2
  exact native_cohomologyComparison_isIso R D ((smallEtalePullback f).obj U) q

end Native

end Geometry

namespace DiagramImage

universe v a

variable {I : Type u} [Category.{v} I]
variable {A : Type a} [Category.{u} A] (F : I ⥤ A)

/-- The objects of the image index are the original stages. Morphisms below
are actual images of transition maps, so no representative is chosen as data. -/
structure Index (F : I ⥤ A) : Type u where
  val : I

instance : SmallCategory (Index F) where
  Hom X Y := {h : F.obj X.val ⟶ F.obj Y.val // ∃ f : X.val ⟶ Y.val, F.map f = h}
  id X := ⟨𝟙 _, ⟨𝟙 _, F.map_id _⟩⟩
  comp f g := ⟨f.val ≫ g.val, by
    obtain ⟨f', hf⟩ := f.property
    obtain ⟨g', hg⟩ := g.property
    exact ⟨f' ≫ g', by rw [F.map_comp, hf, hg]⟩⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- The quotient sends each transition to its actual image under the diagram. -/
def quotient : I ⥤ Index F where
  obj i := ⟨i⟩
  map f := ⟨F.map f, ⟨f, rfl⟩⟩
  map_id i := Subtype.ext (F.map_id i)
  map_comp f g := Subtype.ext (F.map_comp f g)

/-- The factored diagram uses the image morphism itself, independently of witnesses. -/
def diagram : Index F ⥤ A where
  obj i := F.obj i.val
  map f := f.val

instance [IsFiltered I] : IsFiltered (Index F) where
  nonempty := by
    obtain ⟨i⟩ := IsFiltered.nonempty (C := I)
    exact ⟨⟨i⟩⟩
  cocone_objs X Y :=
    ⟨⟨IsFiltered.max X.val Y.val⟩,
      (quotient F).map (IsFiltered.leftToMax X.val Y.val),
      (quotient F).map (IsFiltered.rightToMax X.val Y.val), trivial⟩
  cocone_maps {X Y} f g := by
    obtain ⟨f', hf⟩ := f.property
    obtain ⟨g', hg⟩ := g.property
    refine ⟨⟨IsFiltered.coeq f' g'⟩, (quotient F).map (IsFiltered.coeqHom f' g'), ?_⟩
    apply Subtype.ext
    change f.val ≫ F.map _ = g.val ≫ F.map _
    rw [← hf, ← hg, ← F.map_comp, ← F.map_comp, IsFiltered.coeq_condition]

/-- The image quotient is final. Parallel representatives are equalized in the
original filtered index; this proves compatibility with every transition. -/
instance [IsFiltered I] : (quotient F).Final := by
  letI (X : Index F) : IsFiltered (StructuredArrow X (quotient F)) :=
    isFiltered_structuredArrow_of_isFiltered_of_exists (quotient F) X
      ⟨X.val, ⟨𝟙 _⟩⟩ (by
        intro i f g
        obtain ⟨f', hf⟩ := f.property
        obtain ⟨g', hg⟩ := g.property
        refine ⟨IsFiltered.coeq f' g', IsFiltered.coeqHom f' g', ?_⟩
        apply Subtype.ext
        change f.val ≫ F.map _ = g.val ≫ F.map _
        rw [← hf, ← hg, ← F.map_comp, ← F.map_comp, IsFiltered.coeq_condition])
  exact Functor.final_of_isFiltered_structuredArrow (quotient F)

end DiagramImage

/-- Small module-sheaf colimits are the actual sheafifications of pointwise
presheaf colimits. This explicit witness avoids searching through derived diagrams. -/
private theorem moduleSheaf_hasColimitsOfShape
    (S : Scheme.{u}) (Λ : Type u) [Ring Λ]
    [HasSheafify S.smallEtaleTopology (ModuleCat.{u} Λ)]
    (I : Type u) [SmallCategory I] :
    HasColimitsOfShape I (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) := by
  letI : HasWeakSheafify S.smallEtaleTopology (ModuleCat.{u} Λ) := HasSheafify.isRightAdjoint
  letI : HasColimitsOfShape I (ModuleCat.{u} Λ) := inferInstance
  letI : HasColimitsOfShape I (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) := inferInstance
  constructor
  intro F
  exact HasColimit.mk
    ⟨Sheaf.sheafifyCocone (colimit.cocone (F ⋙ sheafToPresheaf _ _)),
      Sheaf.isColimitSheafifyCocone _ (colimit.isColimit _)⟩

attribute [local instance 3000] HasColimitsOfShape.has_colimit

/-- The ordinary derived module evaluation comparison is obtained from the
specified native evaluation comparison by the coefficient equivalence. -/
theorem ordinary_cohomologyComparison_isIso
    {X : Scheme.{u}} (Λ : Type u) [CommRing Λ]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasInjectiveResolutions (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
    {I : Type u} [SmallCategory I] [IsFiltered I]
    (F : I ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) [HasColimit F]
    (U : X.Etale) [CompactSpace U.left] [QuasiSeparatedSpace U.left] (q : ℕ) :
    IsIso (colimit.post F ((sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⋙
      (CategoryTheory.evaluation X.Etaleᵒᵖ (ModuleCat.{u} Λ)).obj (Opposite.op U)).rightDerived q)) := by
  letI : HasSheafify X.smallEtaleTopology AddCommGrpCat.{u} := inferInstance
  letI : HasSheafify X.smallEtaleTopology RingCat.{u} := inferInstance
  letI : HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u} := HasSheafify.isRightAdjoint
  letI : HasWeakSheafify X.smallEtaleTopology RingCat.{u} := HasSheafify.isRightAdjoint
  letI : HasColimitsOfShape I (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    moduleSheaf_hasColimitsOfShape X Λ I
  let R := ModuleCoefficientComparison.ringSheaf X.smallEtaleTopology Λ
  let L := ModuleCoefficientComparison.toNative X.smallEtaleTopology Λ
  let G := ModuleCoefficientComparison.fromNative X.smallEtaleTopology Λ
  let E := sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⋙
    (CategoryTheory.evaluation X.Etaleᵒᵖ (ModuleCat.{u} Λ)).obj (Opposite.op U)
  letI : EnoughInjectives (SheafOfModules.{u} R) :=
    ModuleCoefficientComparison.native_enoughInjectives X.smallEtaleTopology Λ
  letI : HasInjectiveResolutions (SheafOfModules.{u} R) := inferInstance
  let N := (SheafOfModules.evaluation R (Opposite.op U)).rightDerived q
  let T := ModuleCat.restrictScalars
    ((Sheaf.ConstantModule.ringMap (J := X.smallEtaleTopology) (R := Λ)).app
      (Opposite.op U)).hom
  let D := F ⋙ L
  letI : IsIso (colimit.post D N) := Geometry.native_cohomologyComparison_isIso R D U q
  letI : PreservesColimit D N := preservesColimit_of_isIso_post (F := D) (G := N)
  letI : PreservesColimit D (N ⋙ T) := inferInstance
  letI : PreservesColimit D (G ⋙ E.rightDerived q) :=
    preservesColimit_of_natIso D
      (ModuleCoefficientComparison.derivedFromNativeEvaluationIso
        X.smallEtaleTopology Λ (Opposite.op U) q).symm
  letI : PreservesColimit (D ⋙ G) (E.rightDerived q) :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves G (colimit.isColimit D))
      (isColimitOfPreserves (G ⋙ E.rightDerived q) (colimit.isColimit D))
  let e : F ≅ D ⋙ G :=
    Functor.isoWhiskerLeft F
      (ModuleCoefficientComparison.coefficientEquivalence X.smallEtaleTopology Λ).unitIso
  letI : PreservesColimit F (E.rightDerived q) :=
    preservesColimit_of_iso_diagram (E.rightDerived q) e.symm
  exact inferInstanceAs (IsIso (colimit.post F (E.rightDerived q)))

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasInjectiveResolutions (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
  Y.smallEtaleTopology X.smallEtaleTopology).Additive]

/-- Ordinary higher direct image, with arbitrary commutative coefficient ring. -/
abbrev functor (q : ℕ) :=
  ((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology).rightDerived q

variable {J : Type u} [Category J]
variable (D : J ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (q : ℕ)
variable [HasColimit D] [HasColimit (D ⋙ functor f Λ q)]

/-- The actual comparison induced by the higher direct images of the injections. -/
def comparison : colimit (D ⋙ functor f Λ q) ⟶
    (functor f Λ q).obj (colimit D) :=
  colimit.post D (functor f Λ q)

/-- The injection formula fixes the comparison uniquely. -/
@[reassoc]
theorem comparison_ι (j : J) :
    colimit.ι (D ⋙ functor f Λ q) j ≫ comparison f Λ D q =
      (functor f Λ q).map (colimit.ι D j) :=
  colimit.ι_post D (functor f Λ q) j

set_option backward.isDefEq.respectTransparency false in
/-- The original ordinary comparison for a small filtered index. Affine covers
of every target object supply the local input to the sheafification criterion. -/
theorem comparison_isIso_small [QuasiCompact f] [QuasiSeparated f]
    {I : Type u} [SmallCategory I] [IsFiltered I]
    (F : I ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (n : ℕ)
    [HasColimit F] [HasColimit (F ⋙ functor f Λ n)] :
    IsIso (comparison f Λ F n) := by
  letI : HasColimitsOfShape I (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    moduleSheaf_hasColimitsOfShape X Λ I
  letI : HasColimitsOfShape I (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    moduleSheaf_hasColimitsOfShape Y Λ I
  apply CategoryTheory.Sheaf.HigherDirectImage.ModuleCoefficients.colimitComparison_isIso_of_derivedEvaluation_cover Λ (smallEtalePullback f) F n
  intro V
  let A := V.left.affineCover
  let W (i : A.I₀) : Y.Etale :=
    MorphismProperty.Over.mk _ (A.f i ≫ V.hom) inferInstance
  let g (i : A.I₀) : W i ⟶ V := MorphismProperty.Over.homMk (A.f i) rfl
  refine ⟨Presieve.ofArrows W g, ?_, ?_⟩
  · change Sieve.ofArrows W g ∈ Y.smallEtaleTopology V
    apply (ofArrows_mem_smallEtaleTopology_iff _).mpr
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨z, hz⟩ := A.covers x
    exact Set.mem_iUnion.mpr ⟨A.idx x, z, hz⟩
  · rintro Z h ⟨i⟩
    letI : IsAffine (W i).left := by
      change IsAffine (A.X i)
      dsimp only [A]
      infer_instance
    have hqc := Geometry.pullback_mem_qcqsObjects f (W i)
    letI : CompactSpace ((smallEtalePullback f).obj (W i)).left := hqc.1
    letI : QuasiSeparatedSpace ((smallEtalePullback f).obj (W i)).left := hqc.2
    exact ordinary_cohomologyComparison_isIso Λ F ((smallEtalePullback f).obj (W i)) n

/-- On a qcqs morphism, higher direct images commute with filtered colimits.
The geometric proof uses finite affine étale covers of qcqs base changes and
Čech cohomology, then sheafification (Stacks 03Q5 and 09Z1).
No preservation hypothesis is part of this statement. -/
theorem comparison_isIso [QuasiCompact f] [QuasiSeparated f] [IsFiltered J] :
    IsIso (comparison f Λ D q) := by
  let A := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)
  letI : IsGrothendieckAbelian.{u} A :=
    AlgebraicGeometry.Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X (ModuleCat.{u} Λ)
  letI : LocallySmall.{u} A := IsGrothendieckAbelian.locallySmall
  let e := ShrinkHoms.equivalence.{u} A
  let F := D ⋙ e.functor
  let P := DiagramImage.quotient F
  let G := DiagramImage.diagram F ⋙ e.inverse
  let H := functor f Λ q
  letI : HasColimitsOfShape (DiagramImage.Index F) A :=
    moduleSheaf_hasColimitsOfShape X Λ (DiagramImage.Index F)
  letI : HasColimitsOfShape (DiagramImage.Index F) (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    moduleSheaf_hasColimitsOfShape Y Λ (DiagramImage.Index F)
  letI : IsIso (colimit.post G H) := comparison_isIso_small f Λ G q
  letI : PreservesColimit G H := preservesColimit_of_isIso_post (F := G) (G := H)
  letI : PreservesColimit (P ⋙ G) H := inferInstance
  let d : P ⋙ G ≅ D :=
    Functor.isoWhiskerLeft D e.unitIso.symm ≪≫ Functor.rightUnitor D
  letI : PreservesColimit D H := preservesColimit_of_iso_diagram H d
  have hcomparison : comparison f Λ D q = colimit.post D H := by
    apply colimit.hom_ext
    intro j
    rw [comparison_ι, colimit.ι_post]
  rw [hcomparison]
  infer_instance

section CoefficientComparison

variable [HasWeakSheafify Y.smallEtaleTopology RingCat.{u}]
variable [Y.smallEtaleTopology.WEqualsLocallyBijective RingCat.{u}]
variable [HasWeakSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [Y.smallEtaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasColimit ((D ⋙ functor f Λ q) ⋙
  ModuleCoefficientComparison.toNative Y.smallEtaleTopology Λ)]

/-- Transport of the original ordinary comparison to the specified native
coefficient model. Both arrows are canonical colimit/functor maps. -/
def nativeCoefficientComparison :
    colimit ((D ⋙ functor f Λ q) ⋙
        ModuleCoefficientComparison.toNative Y.smallEtaleTopology Λ) ⟶
      (ModuleCoefficientComparison.toNative Y.smallEtaleTopology Λ).obj
        ((functor f Λ q).obj (colimit D)) :=
  ModuleCoefficientComparison.nativeColimitComparison Y.smallEtaleTopology Λ
      (D ⋙ functor f Λ q) ≫
    (ModuleCoefficientComparison.toNative Y.smallEtaleTopology Λ).map
      (comparison f Λ D q)

set_option backward.isDefEq.respectTransparency false in
/-- This is the transport of the original `colimit.post`, as witnessed on
each actual injection, rather than an unrelated native comparison. -/
@[reassoc]
theorem nativeCoefficientComparison_ι (j : J) :
    colimit.ι ((D ⋙ functor f Λ q) ⋙
        ModuleCoefficientComparison.toNative Y.smallEtaleTopology Λ) j ≫
        nativeCoefficientComparison f Λ D q =
      (ModuleCoefficientComparison.toNative Y.smallEtaleTopology Λ).map
        ((functor f Λ q).map (colimit.ι D j)) := by
  rw [nativeCoefficientComparison,
    ModuleCoefficientComparison.nativeColimitComparison_ι_assoc,
    ← Functor.map_comp, comparison_ι]

end CoefficientComparison

section NativeRightDerived

variable [HasWeakSheafify X.smallEtaleTopology RingCat.{u}]
variable [X.smallEtaleTopology.WEqualsLocallyBijective RingCat.{u}]
variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [X.smallEtaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify Y.smallEtaleTopology RingCat.{u}]
variable [Y.smallEtaleTopology.WEqualsLocallyBijective RingCat.{u}]
variable [HasWeakSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [Y.smallEtaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasInjectiveResolutions
  (SheafOfModules.{u} (ModuleCoefficientComparison.ringSheaf X.smallEtaleTopology Λ))]

set_option backward.isDefEq.respectTransparency false in
/-- The actual inverse coefficient equivalence maps a native injective
resolution to an ordinary one. Both injectivity and the augmentation
quasi-isomorphism are proved here, rather than using deferred certificates. -/
def fromNativeResolution
    {M : SheafOfModules.{u}
      (ModuleCoefficientComparison.ringSheaf X.smallEtaleTopology Λ)}
    (I : InjectiveResolution M) :
    InjectiveResolution ((ModuleCoefficientComparison.fromNative X.smallEtaleTopology Λ).obj M) where
  cocomplex := ((ModuleCoefficientComparison.fromNative X.smallEtaleTopology Λ).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj I.cocomplex
  injective n := (ModuleCoefficientComparison.fromNative X.smallEtaleTopology Λ).injective_obj_of_injective
    (I.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex
      (ModuleCoefficientComparison.fromNative X.smallEtaleTopology Λ) (ComplexShape.up ℕ) 0).inv.app M ≫
    ((ModuleCoefficientComparison.fromNative X.smallEtaleTopology Λ).mapHomologicalComplex
      (ComplexShape.up ℕ)).map I.ι
  quasiIso := by
    let R := ModuleCoefficientComparison.fromNative X.smallEtaleTopology Λ
    letI := HomologicalComplex.quasiIso_map_of_preservesHomology I.ι R
    exact _root_.quasiIso_comp _ _

/-- The precomposition comparison uses the genuine mapped resolution above.
Its data do not use the deferred generic mapped-resolution certificates. -/
def rightDerivedPrecompObjIso (n : ℕ)
    (M : SheafOfModules.{u}
      (ModuleCoefficientComparison.ringSheaf X.smallEtaleTopology Λ)) :
    ((ModuleCoefficientComparison.fromNative X.smallEtaleTopology Λ ⋙
      (smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology).rightDerived n).obj M ≅
      (ModuleCoefficientComparison.fromNative X.smallEtaleTopology Λ ⋙ functor f Λ n).obj M :=
  let R := ModuleCoefficientComparison.fromNative X.smallEtaleTopology Λ
  let P := (smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology
  let I := injectiveResolution M
  I.isoRightDerivedObj (R ⋙ P) n ≪≫
    (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).mapIso
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (R ⋙ P)) (ComplexShape.up ℕ)).symm.app
        I.cocomplex) ≪≫
    ((fromNativeResolution (Λ := Λ) I).isoRightDerivedObj P n).symm

/-- Naturality is the existing resolution-comparison naturality statement;
proof irrelevance identifies the mapped resolutions' property fields. -/
@[reassoc]
theorem rightDerivedPrecompObjIso_hom_naturality (n : ℕ)
    {M N : SheafOfModules.{u}
      (ModuleCoefficientComparison.ringSheaf X.smallEtaleTopology Λ)} (h : M ⟶ N) :
    ((ModuleCoefficientComparison.fromNative X.smallEtaleTopology Λ ⋙
      (smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology).rightDerived n).map h ≫
        (rightDerivedPrecompObjIso f Λ n N).hom =
      (rightDerivedPrecompObjIso f Λ n M).hom ≫
        (ModuleCoefficientComparison.fromNative X.smallEtaleTopology Λ ⋙ functor f Λ n).map h :=
  Functor.RightDerived.precompObjIso_hom_naturality
    (ModuleCoefficientComparison.fromNative X.smallEtaleTopology Λ)
    ((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology) n h

/-- The ordinary right-derived functor is identified with the actual native
right-derived pushforward through the specified coefficient square. The source
coefficient equivalence preserves injectives; no additive forgetful functor is
assumed to do so. The two composition comparisons use explicit injective
resolutions. -/
def rightDerivedFromNativeIso (n : ℕ) :
    (ModuleCoefficientComparison.nativePushforward f Λ).rightDerived n ⋙
        ModuleCoefficientComparison.fromNative Y.smallEtaleTopology Λ ≅
      ModuleCoefficientComparison.fromNative X.smallEtaleTopology Λ ⋙ functor f Λ n :=
  (Functor.RightDerived.postcompIso
    (ModuleCoefficientComparison.nativePushforward f Λ)
    (ModuleCoefficientComparison.fromNative Y.smallEtaleTopology Λ) n).symm ≪≫
  NatIso.rightDerived (ModuleCoefficientComparison.pushforwardFromNativeIso f Λ) n ≪≫
  NatIso.ofComponents (rightDerivedPrecompObjIso f Λ n)
    (fun h => rightDerivedPrecompObjIso_hom_naturality f Λ n h)

/-- Forward form of the derived coefficient square, matching `toNative` in
`nativeCoefficientComparison`. Its only inputs are the specified square and
the unit/counit of the actual coefficient equivalences. -/
def rightDerivedToNativeIso (n : ℕ) :
    functor f Λ n ⋙ ModuleCoefficientComparison.toNative Y.smallEtaleTopology Λ ≅
      ModuleCoefficientComparison.toNative X.smallEtaleTopology Λ ⋙
        (ModuleCoefficientComparison.nativePushforward f Λ).rightDerived n := by
  let P := functor f Λ n
  let N := (ModuleCoefficientComparison.nativePushforward f Λ).rightDerived n
  let eX := ModuleCoefficientComparison.coefficientEquivalence X.smallEtaleTopology Λ
  let eY := ModuleCoefficientComparison.coefficientEquivalence Y.smallEtaleTopology Λ
  exact (Functor.leftUnitor (P ⋙ eY.functor)).symm ≪≫
    Functor.isoWhiskerRight eX.unitIso (P ⋙ eY.functor) ≪≫
    Functor.associator eX.functor eX.inverse (P ⋙ eY.functor) ≪≫
    Functor.isoWhiskerLeft eX.functor
      ((Functor.associator eX.inverse P eY.functor).symm ≪≫
        Functor.isoWhiskerRight (rightDerivedFromNativeIso f Λ n).symm eY.functor ≪≫
        Functor.associator N eY.inverse eY.functor ≪≫
        Functor.isoWhiskerLeft N eY.counitIso ≪≫ Functor.rightUnitor _)

/-- The derived coefficient identification is compatible with actual colimit
injections, without assuming that any derived functor preserves this colimit. -/
@[reassoc]
theorem rightDerivedFromNativeIso_colimit_ι {I : Type*} [Category I]
    (E : I ⥤ SheafOfModules.{u}
      (ModuleCoefficientComparison.ringSheaf X.smallEtaleTopology Λ))
    [HasColimit E] (i : I) (n : ℕ) :
    ((ModuleCoefficientComparison.nativePushforward f Λ).rightDerived n ⋙
        ModuleCoefficientComparison.fromNative Y.smallEtaleTopology Λ).map (colimit.ι E i) ≫
        (rightDerivedFromNativeIso f Λ n).hom.app (colimit E) =
      (rightDerivedFromNativeIso f Λ n).hom.app (E.obj i) ≫
        (ModuleCoefficientComparison.fromNative X.smallEtaleTopology Λ ⋙
          functor f Λ n).map (colimit.ι E i) :=
  (rightDerivedFromNativeIso f Λ n).hom.naturality (colimit.ι E i)

/-- The forward derived square identifies the injections of the original
ordinary comparison with the actual native derived maps of those injections. -/
@[reassoc]
theorem nativeCoefficientComparison_rightDerived_ι
    [HasColimit ((D ⋙ functor f Λ q) ⋙
      ModuleCoefficientComparison.toNative Y.smallEtaleTopology Λ)] (j : J) :
    colimit.ι ((D ⋙ functor f Λ q) ⋙
        ModuleCoefficientComparison.toNative Y.smallEtaleTopology Λ) j ≫
        nativeCoefficientComparison f Λ D q ≫
        (rightDerivedToNativeIso f Λ q).hom.app (colimit D) =
      (rightDerivedToNativeIso f Λ q).hom.app (D.obj j) ≫
        (ModuleCoefficientComparison.toNative X.smallEtaleTopology Λ ⋙
          (ModuleCoefficientComparison.nativePushforward f Λ).rightDerived q).map
            (colimit.ι D j) := by
  rw [nativeCoefficientComparison_ι_assoc]
  exact (rightDerivedToNativeIso f Λ q).hom.naturality (colimit.ι D j)

end NativeRightDerived

end AlgebraicGeometry.Scheme.Etale.HigherDirectImage.ModuleFilteredColimit
