module

public import Mathlib.Topology.Sheaves.SheafCondition.PairwiseIntersections
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import ReasLib.Topology.Sheaf.Subset.General
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Kernel

/-!
# Restricting an ambient sheaf supported on a closed subset

An ambient support object can be recovered from its restriction to the closed subspace.
On an open of the subspace, the restriction is modeled by sections on its largest ambient
open. Extension to that open glues the original section with zero on the open complement.
The gluing maps come from the ambient sheaf condition, including for an empty cover.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite

noncomputable section

universe w u

namespace TopCat.Sheaf.ClosedSubset.SectionsWithSupport

variable {X : TopCat.{w}} {Z : Set X}
variable {C : Type u} [Category.{w} C]
variable {FC : C → C → Type w} {CC : C → Type w}
variable [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{w} C FC]
variable [IsAlgebraicStructure C (CategoryTheory.forget C)]
variable [HasColimits C] [HasZeroMorphisms C]

set_option backward.isDefEq.respectTransparency false in
/-- A sheaf pushed forward from the closed subset restricts to zero on its open complement. -/
theorem restrictionPushforward_eq_zero (hZ : IsClosed Z) (F : (TopCat.of Z).Sheaf C) :
    restrictionToComplement hZ
      ((Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj F) = 0 := by
  let G := (Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj F
  let α := ((openComplement hZ).isOpenEmbedding.sheafPullbackIso C).app G
  apply (cancel_mono ((Sheaf.pushforward C (openComplementInclusion hZ)).map α.hom)).mp
  rw [zero_comp]
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply (F.isTerminalOfEqEmpty (U := (Opens.map (TopCat.subsetInclusion Z)).obj
    ((openComplement hZ).isOpenEmbedding.functor.obj
      ((Opens.map (openComplementInclusion hZ)).obj U.unop))) ?_).hom_ext
  ext x
  change (∃ y : openComplement hZ,
    y ∈ (Opens.map (openComplementInclusion hZ)).obj U.unop ∧ y.val = x.val) ↔ False
  constructor
  · rintro ⟨y, _, hy⟩
    exact y.property (hy.symm ▸ x.property)
  · exact False.elim

/-- Factor a morphism vanishing on the open complement through the ambient support object. -/
def liftToObject (hZ : IsClosed Z) {G F : X.Sheaf C} (f : G ⟶ F)
    (hf : f ≫ restrictionToComplement hZ F = 0) : G ⟶ object hZ F :=
  kernel.lift _ f hf ≫
    (PreservesKernel.iso ((evaluation (X.Sheaf C) (X.Sheaf C)).obj F)
      (Sheaf.pullbackPushforwardAdjunction C (openComplementInclusion hZ)).unit).inv

/-- The support factorization recovers the original morphism after inclusion. -/
@[reassoc (attr := simp)]
theorem liftToObject_inclusion (hZ : IsClosed Z) {G F : X.Sheaf C} (f : G ⟶ F)
    (hf : f ≫ restrictionToComplement hZ F = 0) :
    liftToObject hZ f hf ≫ inclusion hZ F = f := by
  let E := (evaluation (X.Sheaf C) (X.Sheaf C)).obj F
  let t := (Sheaf.pullbackPushforwardAdjunction C (openComplementInclusion hZ)).unit
  change (kernel.lift (E.map t) f hf ≫ (PreservesKernel.iso E t).inv) ≫
    E.map (kernel.ι t) = f
  simp only [Category.assoc, PreservesKernel.iso_inv_ι, kernel.lift_ι]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The ambient support object vanishes after pullback to the open complement. -/
theorem objectPullbackComplementIsZero (hZ : IsClosed Z) (F : X.Sheaf C) :
    IsZero ((Sheaf.pullback C (openComplementInclusion hZ)).obj (object hZ F)) := by
  let j := openComplementInclusion hZ
  let hj := (openComplement hZ).isOpenEmbedding
  let L := Sheaf.pullback C j
  let N := hj.sheafPullback C
  let adj := Sheaf.pullbackPushforwardAdjunction C j
  haveI : PreservesLimitsOfShape WalkingParallelPair (Sheaf.forget C X) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingParallelPair
      (sheafToPresheaf (Opens.grothendieckTopology X) C))
  haveI : PreservesLimitsOfShape WalkingParallelPair
      ((Functor.whiskeringLeft _ _ C).obj hj.functor.op) :=
    CategoryTheory.whiskeringLeft_preservesLimitsOfShape WalkingParallelPair hj.functor.op
  haveI : PreservesLimitsOfShape WalkingParallelPair
      (N ⋙ Sheaf.forget C ((Opens.toTopCat X).obj (openComplement hZ))) := by
    change PreservesLimitsOfShape WalkingParallelPair
      (Sheaf.forget C X ⋙ (Functor.whiskeringLeft _ _ C).obj hj.functor.op)
    exact comp_preservesLimitsOfShape (Sheaf.forget C X)
      ((Functor.whiskeringLeft _ _ C).obj hj.functor.op)
  haveI : PreservesLimitsOfShape WalkingParallelPair N :=
    preservesLimitsOfShape_of_reflects_of_preserves N
      (Sheaf.forget C ((Opens.toTopCat X).obj (openComplement hZ)))
  haveI : PreservesLimitsOfShape WalkingParallelPair L :=
    preservesLimitsOfShape_of_natIso (hj.sheafPullbackIso C).symm
  haveI : IsIso adj.counit := TopCat.Sheaf.Subset.counit_isIso (Zᶜ)
  haveI : IsIso (L.map (adj.unit.app F)) :=
    isIso_of_comp_hom_eq_id _ (adj.left_triangle_components F)
  let E := (evaluation (X.Sheaf C) (X.Sheaf C)).obj F
  let β : L.obj (object hZ F) ≅ kernel (L.map (adj.unit.app F)) :=
    L.mapIso (PreservesKernel.iso E adj.unit) ≪≫
      PreservesKernel.iso L (adj.unit.app F)
  exact (isZero_kernel_of_mono _).of_iso β

/-- Adding the open complement to the hulls of a subspace cover covers the hull of its union. -/
theorem hull_iSup_eq_iSup_option (hZ : IsClosed Z) {ι : Type*}
    (U : ι → Opens (TopCat.of Z)) :
    Subset.hull Z (iSup U) = iSup (fun i : Option ι ↦
      match i with
      | none => openComplement hZ
      | some i => Subset.hull Z (U i)) := by
  apply le_antisymm
  · intro x hx
    by_cases hz : x ∈ Z
    · have hx' : (⟨x, hz⟩ : Z) ∈ iSup U := by
        rw [← Subset.map_hull Z (iSup U)]
        exact hx
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx'
      exact Opens.mem_iSup.mpr ⟨some i,
        (TopCat.subsetInclusion_isInducing Z).mem_functorObj_iff (U i) |>.mpr hi⟩
    · exact Opens.mem_iSup.mpr ⟨none, hz⟩
  · apply iSup_le
    rintro (_ | i)
    · apply (TopCat.subsetInclusion_isInducing Z).le_functorObj_iff.mpr
      intro x hx
      exact False.elim (hx x.property)
    · exact ((TopCat.subsetInclusion_isInducing Z).functor.map
        (homOfLE (le_iSup U i))).le

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Sections of the ambient support object on an open contained in the complement are zero. -/
theorem objectSectionsIsZeroOfLeComplement (hZ : IsClosed Z) (F : X.Sheaf C)
    (U : Opens X) (hU : U ≤ openComplement hZ) :
    IsZero ((object hZ F).obj.obj (op U)) := by
  let hj := (openComplement hZ).isOpenEmbedding
  have hN : IsZero ((hj.sheafPullback C).obj (object hZ F)) :=
    (objectPullbackComplementIsZero hZ F).of_iso ((hj.sheafPullbackIso C).app (object hZ F)).symm
  have h := congrArg
    (fun f => f.hom.app (op ((Opens.map (openComplementInclusion hZ)).obj U)))
    (hN.eq_of_src (𝟙 _) 0)
  change 𝟙 ((object hZ F).obj.obj
    (op (hj.functor.obj ((Opens.map (openComplementInclusion hZ)).obj U)))) = 0 at h
  have heq : hj.functor.obj ((Opens.map (openComplementInclusion hZ)).obj U) = U :=
    (Opens.functor_map_eq_inf _ _).trans (inf_eq_left.mpr hU)
  rw [heq] at h
  exact (IsZero.iff_id_eq_zero _).mpr h

/-- For a closed subset, the hull of the trace of an open is its union with the complement. -/
theorem hullMap_eq_sup_openComplement (hZ : IsClosed Z) (V : Opens X) :
    Subset.hull Z ((Opens.map (TopCat.subsetInclusion Z)).obj V) =
      V ⊔ openComplement hZ := by
  apply le_antisymm
  · intro x hx
    by_cases hz : x ∈ Z
    · exact Or.inl
        ((TopCat.subsetInclusion_isInducing Z).mem_functorObj_iff _ |>.mp
          (show (TopCat.subsetInclusion Z) ⟨x, hz⟩ ∈ _ from hx))
    · exact Or.inr hz
  · apply sup_le (Subset.le_hull_map Z V)
    apply (TopCat.subsetInclusion_isInducing Z).le_functorObj_iff.mpr
    intro x hx
    exact False.elim (hx x.property)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction from the hull is monic on the ambient support object. -/
theorem restrictionFromHull_mono (hZ : IsClosed Z) (F : X.Sheaf C) (V : Opens X) :
    Mono ((object hZ F).obj.map (homOfLE (Subset.le_hull_map Z V)).op) := by
  haveI : Mono ((object hZ F).obj.map
      (homOfLE (le_sup_left : V ≤ V ⊔ openComplement hZ)).op) := by
    constructor
    intro T a b hab
    apply PullbackCone.IsLimit.hom_ext
      ((object hZ F).isLimitPullbackCone V (openComplement hZ))
    · exact hab
    · exact (objectSectionsIsZeroOfLeComplement hZ F
        (openComplement hZ) le_rfl).eq_of_tgt _ _
  have heq : (object hZ F).obj.map (homOfLE (Subset.le_hull_map Z V)).op =
      (object hZ F).obj.map (eqToHom (hullMap_eq_sup_openComplement hZ V).symm).op ≫
        (object hZ F).obj.map (homOfLE (le_sup_left : V ≤ V ⊔ openComplement hZ)).op := by
    rw [← Functor.map_comp]
    congr 1
  rw [heq]
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Sections of the ambient support object on the largest open with a prescribed trace.
Its gluing operation is inherited from the ambient sheaf, with a zero section added on the
open complement, so it also handles the empty covering family. -/
def supportedRestriction (hZ : IsClosed Z) (F : X.Sheaf C) :
    (TopCat.of Z).Sheaf C :=
  ⟨(TopCat.subsetInclusion_isInducing Z).functor.op ⋙ (object hZ F).obj,
    (Presheaf.isSheaf_iff_isSheafPairwiseIntersections _).mpr
      (fun ι U ↦ ⟨{
        lift := fun s ↦
          let V : Option ι → Opens X
            | none => openComplement hZ
            | some i => Subset.hull Z (U i)
          let c : Cone ((Pairwise.diagram V).op ⋙ (object hZ F).obj) :=
            { pt := s.pt
              π :=
                { app := by
                    rintro ⟨(_ | ⟨i, j⟩)⟩
                    · rename_i i
                      cases i with
                      | none => exact 0
                      | some i => exact s.π.app (op (.single i))
                    · cases i with
                      | none => exact 0
                      | some i =>
                        exact s.π.app (op (.single i)) ≫
                          (object hZ F).obj.map
                            (homOfLE (inf_le_left : V (some i) ⊓ V j ≤ _)).op
                  naturality := by
                    rintro ⟨i⟩ ⟨j⟩ f
                    let g : j ⟶ i := f.unop
                    have hf : f = g.op := rfl
                    clear_value g
                    subst hf
                    cases g with
                    | id_single i =>
                        dsimp [Pairwise.diagram]
                        simp only [Category.id_comp]
                        rw [(object hZ F).obj.map_id]
                        exact (Category.comp_id _).symm
                    | id_pair i j =>
                        dsimp [Pairwise.diagram]
                        simp only [Category.id_comp]
                        rw [(object hZ F).obj.map_id]
                        exact (Category.comp_id _).symm
                    | left i j =>
                        cases i <;> dsimp [Pairwise.diagram] <;>
                          simp only [Category.id_comp, zero_comp]
                    | right i j =>
                        cases i with
                        | none =>
                            cases j with
                            | none =>
                                dsimp [Pairwise.diagram]
                                simp only [Category.id_comp, zero_comp]
                            | some j =>
                                dsimp [Pairwise.diagram]
                                exact (objectSectionsIsZeroOfLeComplement hZ F
                                  (openComplement hZ ⊓ Subset.hull Z (U j))
                                    inf_le_left).eq_of_tgt _ _
                        | some i =>
                            cases j with
                            | none =>
                                dsimp [Pairwise.diagram]
                                exact (objectSectionsIsZeroOfLeComplement hZ F
                                  (Subset.hull Z (U i) ⊓ openComplement hZ)
                                    inf_le_right).eq_of_tgt _ _
                            | some j =>
                                dsimp [Pairwise.diagram]
                                rw [Category.id_comp]
                                have hh : Subset.hull Z (U i ⊓ U j) =
                                    Subset.hull Z (U i) ⊓ Subset.hull Z (U j) :=
                                  (TopCat.subsetInclusion_isInducing Z).opensGI.gc.u_inf
                                apply (cancel_mono ((object hZ F).obj.map
                                  (eqToHom hh).op)).mp
                                simp only [Category.assoc, ← Functor.map_comp]
                                exact (s.w (Quiver.Hom.op
                                  (show Pairwise.pair i j ⟶ Pairwise.single i from
                                    Pairwise.Hom.left i j))).trans
                                  (s.w (Quiver.Hom.op
                                    (show Pairwise.pair i j ⟶ Pairwise.single j from
                                      Pairwise.Hom.right i j))).symm } }
          ((Presheaf.isSheaf_iff_isSheafPairwiseIntersections (object hZ F).obj |>.mp
              (object hZ F).property) V).some.lift c ≫
            (object hZ F).obj.map
              (eqToHom (hull_iSup_eq_iSup_option hZ U)).op
        fac := by
          rintro s ⟨i | ⟨i, j⟩⟩
          · change (_ ≫ (object hZ F).obj.map _) ≫
                (object hZ F).obj.map
                  ((TopCat.subsetInclusion_isInducing Z).functor.map
                    (homOfLE (le_iSup U i))).op = s.π.app (op (.single i))
            rw [Category.assoc, ← Functor.map_comp]
            exact ((Presheaf.isSheaf_iff_isSheafPairwiseIntersections
              (object hZ F).obj).mp (object hZ F).property _).some.fac _
                (op (.single (some i)))
          · let f : Pairwise.pair i j ⟶ Pairwise.single i := Pairwise.Hom.left i j
            rw [← (((TopCat.subsetInclusion_isInducing Z).functor.op ⋙
                (object hZ F).obj).mapCone (Pairwise.cocone U).op).w
                  f.op,
              ← s.w f.op, ← Category.assoc]
            congr 1
            change (_ ≫ (object hZ F).obj.map _) ≫
                (object hZ F).obj.map
                  ((TopCat.subsetInclusion_isInducing Z).functor.map
                    (homOfLE (le_iSup U i))).op = s.π.app (op (.single i))
            rw [Category.assoc, ← Functor.map_comp]
            exact ((Presheaf.isSheaf_iff_isSheafPairwiseIntersections
              (object hZ F).obj).mp (object hZ F).property _).some.fac _
                (op (.single (some i)))
        uniq := by
          intro s m hm
          let V : Option ι → Opens X
            | none => openComplement hZ
            | some i => Subset.hull Z (U i)
          let L := ((Presheaf.isSheaf_iff_isSheafPairwiseIntersections
            (object hZ F).obj).mp (object hZ F).property V).some
          have h : Subset.hull Z (iSup U) = iSup V := hull_iSup_eq_iSup_option hZ U
          apply (cancel_mono ((object hZ F).obj.map (eqToHom h.symm).op)).mp
          change m ≫ (object hZ F).obj.map (eqToHom h.symm).op =
            (_ ≫ (object hZ F).obj.map (eqToHom h).op) ≫
              (object hZ F).obj.map (eqToHom h.symm).op
          have hi : (object hZ F).obj.map (eqToHom h).op ≫
              (object hZ F).obj.map (eqToHom h.symm).op = 𝟙 _ :=
            ((object hZ F).obj.mapIso (eqToIso h).op).hom_inv_id
          rw [Category.assoc, hi, Category.comp_id]
          apply L.hom_ext
          rintro ⟨i | ⟨i, j⟩⟩
          · cases i with
            | none =>
                exact (objectSectionsIsZeroOfLeComplement hZ F
                  (openComplement hZ) le_rfl).eq_of_tgt _ _
            | some i =>
                rw [L.fac]
                change (m ≫ (object hZ F).obj.map (eqToHom h.symm).op) ≫
                  (object hZ F).obj.map (homOfLE (le_iSup V (some i))).op =
                    s.π.app (op (.single i))
                rw [Category.assoc, ← Functor.map_comp]
                exact hm (op (.single i))
          · let f : Pairwise.pair i j ⟶ Pairwise.single i := Pairwise.Hom.left i j
            rw [← ((object hZ F).obj.mapCone (Pairwise.cocone V).op).w f.op]
            simp only [← Category.assoc]
            congr 1
            cases i with
            | none =>
                exact (objectSectionsIsZeroOfLeComplement hZ F
                  (openComplement hZ) le_rfl).eq_of_tgt _ _
            | some i =>
                rw [L.fac]
                change (m ≫ (object hZ F).obj.map (eqToHom h.symm).op) ≫
                  (object hZ F).obj.map (homOfLE (le_iSup V (some i))).op =
                    s.π.app (op (.single i))
                rw [Category.assoc, ← Functor.map_comp]
                exact hm (op (.single i)) }⟩)⟩

/-- Extend a section of the ambient support object to the largest open with the same trace by
gluing it with zero on the complement. This construction is a morphism in the coefficient
category, rather than a choice of preimages of an asserted bijection. -/
def extendToHull (hZ : IsClosed Z) (F : X.Sheaf C) (V : Opens X) :
    (object hZ F).obj.obj (op V) ⟶
      (object hZ F).obj.obj
        (op (Subset.hull Z ((Opens.map (TopCat.subsetInclusion Z)).obj V))) :=
  ((object hZ F).isLimitPullbackCone V (openComplement hZ)).lift
      (PullbackCone.mk (𝟙 _) 0 (by
        exact (objectSectionsIsZeroOfLeComplement hZ F
          (V ⊓ openComplement hZ) inf_le_right).eq_of_tgt _ _)) ≫
    (object hZ F).obj.map (homOfLE (by
      intro x hx
      by_cases hz : x ∈ Z
      · exact Or.inl
          ((TopCat.subsetInclusion_isInducing Z).mem_functorObj_iff _ |>.mp
            (show (TopCat.subsetInclusion Z) ⟨x, hz⟩ ∈ _ from hx))
      · exact Or.inr hz :
      Subset.hull Z ((Opens.map (TopCat.subsetInclusion Z)).obj V) ≤
        V ⊔ openComplement hZ)).op

set_option backward.isDefEq.respectTransparency false in
/-- Extending by zero and restricting back recovers the original section. -/
@[reassoc (attr := simp)]
theorem extendToHull_restrict (hZ : IsClosed Z) (F : X.Sheaf C) (V : Opens X) :
    extendToHull hZ F V ≫
      (object hZ F).obj.map (homOfLE (Subset.le_hull_map Z V)).op = 𝟙 _ := by
  unfold extendToHull
  rw [Category.assoc, ← Functor.map_comp]
  exact ((object hZ F).isLimitPullbackCone V (openComplement hZ)).fac _
    WalkingCospan.left

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting a hull section and extending by zero recovers that section. -/
@[reassoc (attr := simp)]
theorem restrict_extendToHull (hZ : IsClosed Z) (F : X.Sheaf C) (V : Opens X) :
    (object hZ F).obj.map (homOfLE (Subset.le_hull_map Z V)).op ≫
      extendToHull hZ F V = 𝟙 _ := by
  haveI := restrictionFromHull_mono hZ F V
  apply (cancel_mono ((object hZ F).obj.map
    (homOfLE (Subset.le_hull_map Z V)).op)).mp
  rw [Category.assoc, extendToHull_restrict]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The support object is the pushforward of its explicit restriction model. -/
def supportedRestrictionPushforwardIso (hZ : IsClosed Z) (F : X.Sheaf C) :
    object hZ F ≅
      (Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj (supportedRestriction hZ F) where
  hom := ObjectProperty.homMk
    { app := fun V ↦ extendToHull hZ F V.unop
      naturality := by
        intro V W f
        change (object hZ F).obj.map f ≫ extendToHull hZ F W.unop =
          extendToHull hZ F V.unop ≫ (object hZ F).obj.map
            ((TopCat.subsetInclusion_isInducing Z).functor.map
              ((Opens.map (TopCat.subsetInclusion Z)).map f.unop)).op
        haveI := restrictionFromHull_mono hZ F W.unop
        apply (cancel_mono ((object hZ F).obj.map
          (homOfLE (Subset.le_hull_map Z W.unop)).op)).mp
        have hcomp :
            (object hZ F).obj.map
                ((TopCat.subsetInclusion_isInducing Z).functor.map
                  ((Opens.map (TopCat.subsetInclusion Z)).map f.unop)).op ≫
              (object hZ F).obj.map (homOfLE (Subset.le_hull_map Z W.unop)).op =
            (object hZ F).obj.map (homOfLE (Subset.le_hull_map Z V.unop)).op ≫
              (object hZ F).obj.map f := by
          rw [← Functor.map_comp, ← Functor.map_comp]
          congr 1
        simp only [Category.assoc]
        rw [extendToHull_restrict, Category.comp_id, hcomp,
          ← Category.assoc, extendToHull_restrict]
        exact (Category.id_comp _).symm }
  inv := ObjectProperty.homMk
    { app := fun V ↦ (object hZ F).obj.map
        (homOfLE (Subset.le_hull_map Z V.unop)).op
      naturality := by
        intro V W f
        change (object hZ F).obj.map
            ((TopCat.subsetInclusion_isInducing Z).functor.map
              ((Opens.map (TopCat.subsetInclusion Z)).map f.unop)).op ≫
            (object hZ F).obj.map _ =
          (object hZ F).obj.map _ ≫ (object hZ F).obj.map f
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1 }
  hom_inv_id := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    exact extendToHull_restrict hZ F V.unop
  inv_hom_id := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    exact restrict_extendToHull hZ F V.unop

/-- The inverse of the pullback-pushforward unit on an ambient support object, constructed
using extension by zero and the counit on its explicit restriction model. -/
def supportedUnitInv (hZ : IsClosed Z) (F : X.Sheaf C) :
    (Sheaf.pushforward C (TopCat.subsetInclusion Z)).obj
      ((Sheaf.pullback C (TopCat.subsetInclusion Z)).obj (object hZ F)) ⟶
        object hZ F :=
  (Sheaf.pushforward C (TopCat.subsetInclusion Z)).map
      ((Sheaf.pullback C (TopCat.subsetInclusion Z)).map
          (supportedRestrictionPushforwardIso hZ F).hom ≫
        (Sheaf.pullbackPushforwardAdjunction C (TopCat.subsetInclusion Z)).counit.app
          (supportedRestriction hZ F)) ≫
    (supportedRestrictionPushforwardIso hZ F).inv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem unit_comp_conjugate_counit
    {A B : Type*} [Category A] [Category B] {L : A ⥤ B} {R : B ⥤ A}
    (adj : L ⊣ R) {M : A} {N : B} (α : M ≅ R.obj N) :
    adj.unit.app M ≫ (R.map (L.map α.hom ≫ adj.counit.app N) ≫ α.inv) = 𝟙 M := by
  calc
    _ = α.hom ≫ (adj.unit.app (R.obj N) ≫ R.map (adj.counit.app N)) ≫ α.inv := by
      simpa only [Functor.map_comp, Category.assoc] using
        congrArg (fun f ↦ f ≫ R.map (adj.counit.app N) ≫ α.inv)
          (adj.unit_naturality α.hom)
    _ = α.hom ≫ α.inv :=
      (congrArg (fun f ↦ α.hom ≫ f ≫ α.inv) (adj.right_triangle_components N)).trans
        (congrArg (fun f ↦ α.hom ≫ f) (Category.id_comp α.inv))
    _ = 𝟙 M := α.hom_inv_id

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem conjugate_counit_comp_unit
    {A B : Type*} [Category A] [Category B] {L : A ⥤ B} {R : B ⥤ A}
    (adj : L ⊣ R) [IsIso adj.counit] {M : A} {N : B} (α : M ≅ R.obj N) :
    (R.map (L.map α.hom ≫ adj.counit.app N) ≫ α.inv) ≫ adj.unit.app M = 𝟙 _ := by
  haveI : IsIso (adj.unit.app (R.obj N)) :=
    isIso_of_comp_hom_eq_id _ (adj.right_triangle_components N)
  haveI : IsIso (adj.unit.app M) :=
    (NatTrans.isIso_app_iff_of_iso adj.unit α).mpr inferInstance
  apply (cancel_epi (adj.unit.app M)).mp
  rw [← Category.assoc, unit_comp_conjugate_counit]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The support unit followed by its constructed inverse is the identity. -/
@[reassoc (attr := simp)]
theorem unit_supportedUnitInv (hZ : IsClosed Z) (F : X.Sheaf C) :
    (Sheaf.pullbackPushforwardAdjunction C (TopCat.subsetInclusion Z)).unit.app
        (object hZ F) ≫ supportedUnitInv hZ F = 𝟙 _ := by
  exact unit_comp_conjugate_counit
    (Sheaf.pullbackPushforwardAdjunction C (TopCat.subsetInclusion Z))
      (supportedRestrictionPushforwardIso hZ F)

set_option backward.isDefEq.respectTransparency false in
/-- The constructed inverse followed by the support unit is the identity. -/
@[reassoc (attr := simp)]
theorem supportedUnitInv_unit (hZ : IsClosed Z) (F : X.Sheaf C) :
    supportedUnitInv hZ F ≫
      (Sheaf.pullbackPushforwardAdjunction C (TopCat.subsetInclusion Z)).unit.app
        (object hZ F) = 𝟙 _ := by
  let adj := Sheaf.pullbackPushforwardAdjunction C (TopCat.subsetInclusion Z)
  haveI : IsIso adj.counit := Subset.counit_isIso Z
  exact conjugate_counit_comp_unit adj (supportedRestrictionPushforwardIso hZ F)

end TopCat.Sheaf.ClosedSubset.SectionsWithSupport

end
