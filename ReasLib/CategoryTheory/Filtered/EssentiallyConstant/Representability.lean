module

-- Import decisions:
-- * `Filtered.Basic` supplies filtered and cofiltered indexing categories.
-- * `RepresentedBy` supplies the universal-element formulation.
-- * `TFAE` is public because the source-facing aggregate criteria use `List.TFAE`.
-- * `Types.Colimits` and `FunctorCategory.Basic` support the Hom-colimit natural
--   transformations.
-- * `EssentiallyConstant.Limits` supplies the canonical (co)limit presentations.
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.RepresentedBy
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.Data.List.TFAE
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Limits
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.Tactic.CrossRefAttribute

/-!
# Representability criteria for essentially constant diagrams

For filtered and cofiltered diagrams, essential constancy can be read from the canonical
comparison between a colimit of Hom-presheaves and the Hom-presheaf of a cone vertex. The
source-facing `List.TFAE` results are accompanied by direct equivalences, so applications do not
need to select numbered entries from a TFAE list.
-/

@[expose] public section

open CategoryTheory.Limits CategoryTheory.Functor Opposite
open scoped CategoryTheory

universe uI vI uC vC

namespace CategoryTheory

namespace Limits.Cocone

variable {I : Type uI} {C : Type uC} [Category.{vI} I] [Category.{vC} C]

/-- The canonical comparison `colim_i Hom(-, M.obj i) ⟶ Hom(-, c.pt)` induced by a cocone. -/
noncomputable def comparison {M : I ⥤ C} (c : Cocone M) :
    colimit (M ⋙ uliftYoneda.{uI}) ⟶ uliftYoneda.{uI}.obj c.pt :=
  colimit.desc (M ⋙ uliftYoneda.{uI}) (uliftYoneda.{uI}.mapCocone c)

/-- The Hom-colimit comparison induced by a cocone restricts at each stage to
the corresponding cocone leg after applying the ulifted Yoneda embedding. -/
@[reassoc (attr := simp)]
theorem comparison.ι {M : I ⥤ C} (c : Cocone M) (i : I) :
    colimit.ι (M ⋙ uliftYoneda.{uI}) i ≫ c.comparison =
      (uliftYoneda.{uI}.mapCocone c).ι.app i := by
  exact colimit.ι_desc _ i

/-- The componentwise form of `Cocone.comparison.ι`. -/
@[reassoc (attr := simp)]
theorem comparison.ι.app {M : I ⥤ C} (c : Cocone M) (i : I)
    (X : Cᵒᵖ) :
    (colimit.ι (M ⋙ uliftYoneda.{uI}) i).app X ≫
        c.comparison.app X =
      ((uliftYoneda.{uI}.mapCocone c).ι.app i).app X := by
  exact congrArg (fun f => f.app X) (comparison.ι c i)

/-- The Hom-colimit comparisons of two cocones commute with every morphism of cocones. -/
@[reassoc (attr := simp)]
theorem comparison.naturality {M : I ⥤ C} {c d : Cocone M} (f : c ⟶ d) :
    c.comparison ≫ uliftYoneda.{uI}.map f.hom = d.comparison := by
  apply colimit.hom_ext
  intro i
  rw [← Category.assoc, comparison.ι, comparison.ι]
  change uliftYoneda.map (c.ι.app i) ≫ uliftYoneda.map f.hom =
    uliftYoneda.map (d.ι.app i)
  rw [← Functor.map_comp]
  exact congrArg uliftYoneda.map (f.w i)

/-- Yoneda sends an essentially constant presentation to a colimit presentation,
so its canonical comparison is invertible. -/
theorem IsEssentiallyConstant.isIso_comparison {M : I ⥤ C} {c : Cocone M}
    (hc : c.IsEssentiallyConstant) : IsIso c.comparison := by
  exact (IsColimit.nonempty_isColimit_iff_isIso_desc (colimit.isColimit _)).mp
    ⟨(hc.map uliftYoneda.{uI}).isColimit⟩

/-- A pointwise representable filtered Hom-colimit recovers the split leg and
eventual factorization of the given cocone. -/
theorem isEssentiallyConstant_of_isIso_comparison [IsFiltered I] {M : I ⥤ C}
    (c : Cocone M) [IsIso c.comparison] : c.IsEssentiallyConstant := by
  letI : IsIso ((colimit.isColimit (M ⋙ uliftYoneda.{uI})).desc
      (uliftYoneda.{uI}.mapCocone c)) := ‹IsIso c.comparison›
  have hc : IsColimit (uliftYoneda.{uI}.mapCocone c) :=
    (colimit.isColimit (M ⋙ uliftYoneda.{uI})).ofPointIso
  let ev (W : C) := (evaluation Cᵒᵖ (Type (max uI vC))).obj (Opposite.op W)
  have he (W : C) := isColimitOfPreserves (ev W) hc
  obtain ⟨i, s, hs⟩ := Types.jointly_surjective_of_isColimit (he c.pt) (ULift.up (𝟙 c.pt))
  have hs' : s.down ≫ c.ι.app i = 𝟙 c.pt := congrArg ULift.down hs
  refine ⟨i, { section_ := s.down, id := hs' }, ?_⟩
  intro j
  have hj : ((ev (M.obj j)).mapCocone (uliftYoneda.{uI}.mapCocone c)).ι.app i
        (ULift.up (c.ι.app j ≫ s.down)) =
      ((ev (M.obj j)).mapCocone (uliftYoneda.{uI}.mapCocone c)).ι.app j
        (ULift.up (𝟙 (M.obj j))) := by
    let a : M.obj j ⟶ c.pt := c.ι.app j
    let b : M.obj i ⟶ c.pt := c.ι.app i
    let t : c.pt ⟶ M.obj i := s.down
    change ULift.up ((a ≫ t) ≫ b) = ULift.up (𝟙 (M.obj j) ≫ a)
    apply ULift.ext
    have ht : t ≫ b = 𝟙 c.pt := hs'
    rw [Category.assoc, ht, Category.comp_id, Category.id_comp]
  obtain ⟨k, ik, jk, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff _ (he (M.obj j))).mp hj
  refine ⟨k, ik, jk, ?_⟩
  have hk' := congrArg ULift.down hk
  change (c.ι.app j ≫ s.down) ≫ M.map ik = 𝟙 (M.obj j) ≫ M.map jk at hk'
  simpa only [Category.assoc, Category.id_comp] using hk'.symm

end Limits.Cocone

namespace Limits.Cone

variable {I : Type uI} {C : Type uC} [Category.{vI} I] [Category.{vC} C]

/-- The canonical comparison `colim_i Hom(M.obj i, -) ⟶ Hom(c.pt, -)` induced by a cone. -/
noncomputable def comparison {M : I ⥤ C} (c : Cone M) :
    colimit (M.op ⋙ uliftYoneda.{uI}) ⟶
      uliftYoneda.{uI}.obj (Opposite.op c.pt) :=
  colimit.desc (M.op ⋙ uliftYoneda.{uI}) (uliftYoneda.{uI}.mapCocone c.op)

/-- The dual Hom-colimit comparison induced by a cone restricts at each
opposite stage to the corresponding opposite cocone leg. -/
@[reassoc (attr := simp)]
theorem comparison.ι {M : I ⥤ C} (c : Cone M) (i : Iᵒᵖ) :
    colimit.ι (M.op ⋙ uliftYoneda.{uI}) i ≫ c.comparison =
      (uliftYoneda.{uI}.mapCocone c.op).ι.app i := by
  exact colimit.ι_desc _ i

/-- The componentwise form of `Cone.comparison.ι`. -/
@[reassoc (attr := simp)]
theorem comparison.ι.app {M : I ⥤ C} (c : Cone M) (i : Iᵒᵖ)
    (X : Cᵒᵖᵒᵖ) :
    (colimit.ι (M.op ⋙ uliftYoneda.{uI}) i).app X ≫
        c.comparison.app X =
      ((uliftYoneda.{uI}.mapCocone c.op).ι.app i).app X := by
  exact congrArg (fun f => f.app X) (comparison.ι c i)

/-- The dual Hom-colimit comparisons of two cones commute with every morphism of cones. -/
@[reassoc (attr := simp)]
theorem comparison.naturality {M : I ⥤ C} {c d : Cone M} (f : c ⟶ d) :
    d.comparison ≫ uliftYoneda.{uI}.map f.hom.op = c.comparison := by
  apply colimit.hom_ext
  intro i
  rw [← Category.assoc, comparison.ι, comparison.ι]
  change uliftYoneda.map (d.π.app i.unop).op ≫ uliftYoneda.map f.hom.op =
    uliftYoneda.map (c.π.app i.unop).op
  rw [← Functor.map_comp]
  exact congrArg (fun g => uliftYoneda.map g.op) (f.w i.unop)

end Limits.Cone

namespace IsFiltered

variable {I : Type uI} {C : Type uC} [Category.{vI} I] [Category.{vC} C]
variable [IsFiltered I] (M : I ⥤ C)

/-- Lemma 4.22.9 (Stacks 05PY): for a filtered diagram, essential constancy, invertibility of a
Hom-colimit comparison, and existence of a universal stage map are equivalent. -/
@[stacks 05PY]
theorem IsEssentiallyConstant.tfae :
    List.TFAE [
      IsEssentiallyConstant M,
      ∃ c : Cocone M, IsIso c.comparison,
      ∃ c : ColimitCocone M, IsIso c.cocone.comparison,
      ∃ (X : C) (p : StructuredArrow X M),
        (colimit (M ⋙ uliftYoneda.{uI})).IsRepresentedBy
          ((colimit.ι (M ⋙ uliftYoneda.{uI}) p.right).app
            (Opposite.op X) (ULift.up p.hom))] := by
  let F := colimit (M ⋙ uliftYoneda.{uI})
  have h12 : IsEssentiallyConstant M ↔ ∃ c : Cocone M, IsIso c.comparison := by
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, hc.isIso_comparison⟩
    · rintro ⟨c, hc⟩
      letI := hc
      exact ⟨c, c.isEssentiallyConstant_of_isIso_comparison⟩
  have h13 : IsEssentiallyConstant M ↔
      ∃ c : ColimitCocone M, IsIso c.cocone.comparison := by
    constructor
    · intro hM
      exact ⟨hM.colimitCocone,
        (IsEssentiallyConstant.colimitCocone.isEssentiallyConstant hM).isIso_comparison⟩
    · rintro ⟨c, hc⟩
      exact h12.mpr ⟨c.cocone, hc⟩
  have h14 : IsEssentiallyConstant M ↔
      ∃ (X : C) (p : StructuredArrow X M),
        F.IsRepresentedBy ((colimit.ι (M ⋙ uliftYoneda.{uI}) p.right).app
          (Opposite.op X) (ULift.up p.hom)) := by
    constructor
    · intro hM
      obtain ⟨c, hc⟩ := h12.mp hM
      letI := hc
      let R : F.RepresentableBy c.pt :=
        (RepresentableBy.equivUliftYonedaIso F c.pt).symm (asIso c.comparison).symm
      have hR := R.isRepresentedBy
      let ev := (evaluation Cᵒᵖ (Type (max uI vC))).obj (Opposite.op c.pt)
      obtain ⟨i, s, hs⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves ev (colimit.isColimit (M ⋙ uliftYoneda.{uI})))
        (R.homEquiv (𝟙 c.pt))
      exact ⟨c.pt, StructuredArrow.mk s.down, hs.symm ▸ hR⟩
    · rintro ⟨X, p, hp⟩
      let e : uliftYoneda.{uI}.obj X ≅ F :=
        RepresentableBy.equivUliftYonedaIso F X hp.representableBy
      let c : Cocone M :=
        { pt := X
          ι :=
            { app := fun i => uliftYoneda.preimage (colimit.ι (M ⋙ uliftYoneda.{uI}) i ≫ e.inv)
              naturality := by
                intro i j f
                apply uliftYoneda.{uI}.map_injective
                simp only [Functor.map_comp, Functor.map_preimage, Functor.const_obj_map]
                calc
                  _ = colimit.ι (M ⋙ uliftYoneda.{uI}) i ≫ e.inv :=
                    colimit.w_assoc (M ⋙ uliftYoneda.{uI}) f e.inv
                  _ = (colimit.ι (M ⋙ uliftYoneda.{uI}) i ≫ e.inv) ≫
                      𝟙 (uliftYoneda.{uI}.obj X) := (Category.comp_id _).symm
                  _ = (colimit.ι (M ⋙ uliftYoneda.{uI}) i ≫ e.inv) ≫
                      uliftYoneda.{uI}.map (𝟙 X) :=
                    congrArg (fun g => (colimit.ι (M ⋙ uliftYoneda.{uI}) i ≫ e.inv) ≫ g)
                      (uliftYoneda.{uI}.map_id X).symm } }
      have he : c.comparison = e.inv := by
        apply colimit.hom_ext
        intro i
        rw [Limits.Cocone.comparison.ι]
        exact uliftYoneda.map_preimage _
      exact h12.mpr ⟨c, he.symm ▸ e.isIso_inv⟩
  apply List.tfae_of_forall (IsEssentiallyConstant M)
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact h12.symm
  · exact h13.symm
  · exact h14.symm

/-- A filtered diagram is essentially constant exactly when some cocone has invertible
Hom-colimit comparison. -/
theorem IsEssentiallyConstant.comparison.cocone.iff_exists :
    IsEssentiallyConstant M ↔
      ∃ c : Cocone M, IsIso c.comparison := by
  exact (IsEssentiallyConstant.tfae M).out 0 1

/-- A filtered diagram is essentially constant exactly when some colimit cocone has invertible
Hom-colimit comparison. -/
theorem IsEssentiallyConstant.comparison.colimitCocone.iff_exists :
    IsEssentiallyConstant M ↔
      ∃ c : ColimitCocone M, IsIso c.cocone.comparison := by
  exact (IsEssentiallyConstant.tfae M).out 0 2

/-- A filtered diagram is essentially constant exactly when a map from some object to one stage
is a universal element of its Hom-colimit presheaf. -/
theorem IsEssentiallyConstant.stageMap.iff_exists :
    IsEssentiallyConstant M ↔
      ∃ (X : C) (p : StructuredArrow X M),
        (colimit (M ⋙ uliftYoneda.{uI})).IsRepresentedBy
          ((colimit.ι (M ⋙ uliftYoneda.{uI}) p.right).app
            (Opposite.op X) (ULift.up p.hom)) := by
  exact (IsEssentiallyConstant.tfae M).out 0 3

end IsFiltered

namespace IsCofiltered

variable {I : Type uI} {C : Type uC} [Category.{vI} I] [Category.{vC} C]
variable [IsCofiltered I] (M : I ⥤ C)

/-- Lemma 4.22.10 (Stacks 05PZ): for a cofiltered diagram, essential constancy, invertibility of
a dual Hom-colimit comparison, and existence of a universal stage map are equivalent. -/
@[stacks 05PZ]
theorem IsEssentiallyConstant.tfae :
    List.TFAE [
      IsEssentiallyConstant M,
      ∃ c : Cone M, IsIso c.comparison,
      ∃ c : LimitCone M, IsIso c.cone.comparison,
      ∃ (X : C) (p : CostructuredArrow M X),
        (colimit (M.op ⋙ uliftYoneda.{uI})).IsRepresentedBy
          ((colimit.ι (M.op ⋙ uliftYoneda.{uI}) (Opposite.op p.left)).app
            (Opposite.op (Opposite.op X)) (ULift.up p.hom.op))] := by
  have h := IsFiltered.IsEssentiallyConstant.tfae M.op
  apply List.tfae_of_forall (IsFiltered.IsEssentiallyConstant M.op)
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact isEssentiallyConstant_iff_op M
  · refine (show (∃ c : Cone M, IsIso c.comparison) ↔
        (∃ c : Cocone M.op, IsIso c.comparison) from ?_).trans (h.out 1 0)
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c.op, hc⟩
    · rintro ⟨c, hc⟩
      exact ⟨c.unop, hc⟩
  · refine (show (∃ c : LimitCone M, IsIso c.cone.comparison) ↔
        (∃ c : ColimitCocone M.op, IsIso c.cocone.comparison) from ?_).trans (h.out 2 0)
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨⟨c.cone.op, isColimitOfConeUnopOfCocone M.op c.isLimit⟩, hc⟩
    · rintro ⟨c, hc⟩
      exact ⟨⟨c.cocone.unop, isLimitConeUnopOfCocone M.op c.isColimit⟩, hc⟩
  · refine (show (∃ (X : C) (p : CostructuredArrow M X),
          (colimit (M.op ⋙ uliftYoneda.{uI})).IsRepresentedBy
            ((colimit.ι (M.op ⋙ uliftYoneda.{uI}) (Opposite.op p.left)).app
              (Opposite.op (Opposite.op X)) (ULift.up p.hom.op))) ↔
        (∃ (X : Cᵒᵖ) (p : StructuredArrow X M.op),
          (colimit (M.op ⋙ uliftYoneda.{uI})).IsRepresentedBy
            ((colimit.ι (M.op ⋙ uliftYoneda.{uI}) p.right).app
              (Opposite.op X) (ULift.up p.hom))) from ?_).trans (h.out 3 0)
    constructor
    · rintro ⟨X, p, hp⟩
      exact ⟨Opposite.op X, StructuredArrow.mk (Y := Opposite.op p.left) p.hom.op, hp⟩
    · rintro ⟨X, p, hp⟩
      exact ⟨X.unop, CostructuredArrow.mk (Y := p.right.unop) p.hom.unop, hp⟩

/-- A cofiltered diagram is essentially constant exactly when some cone has invertible
Hom-colimit comparison. -/
theorem IsEssentiallyConstant.comparison.cone.iff_exists :
    IsEssentiallyConstant M ↔
      ∃ c : Cone M, IsIso c.comparison := by
  exact (IsEssentiallyConstant.tfae M).out 0 1

/-- A cofiltered diagram is essentially constant exactly when some limit cone has invertible
Hom-colimit comparison. -/
theorem IsEssentiallyConstant.comparison.limitCone.iff_exists :
    IsEssentiallyConstant M ↔
      ∃ c : LimitCone M, IsIso c.cone.comparison := by
  exact (IsEssentiallyConstant.tfae M).out 0 2

/-- A cofiltered diagram is essentially constant exactly when a map from one stage to some object
is a universal element of the opposite Hom-colimit presheaf. -/
theorem IsEssentiallyConstant.stageMap.iff_exists :
    IsEssentiallyConstant M ↔
      ∃ (X : C) (p : CostructuredArrow M X),
        (colimit (M.op ⋙ uliftYoneda.{uI})).IsRepresentedBy
          ((colimit.ι (M.op ⋙ uliftYoneda.{uI}) (Opposite.op p.left)).app
            (Opposite.op (Opposite.op X)) (ULift.up p.hom.op)) := by
  exact (IsEssentiallyConstant.tfae M).out 0 3

end IsCofiltered

end CategoryTheory
