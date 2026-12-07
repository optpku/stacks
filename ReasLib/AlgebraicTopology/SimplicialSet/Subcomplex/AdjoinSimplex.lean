module

public import ReasLib.AlgebraicTopology.SimplicialSet.Subcomplex.MissingSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
public import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
@stack 018R

# Adjoining one simplex to a simplicial subset

This file packages the canonical boundary map associated to a missing nondegenerate simplex and
the resulting pushout criterion. The construction is owned by the missing-simplex datum
`SSet.Subcomplex.N`, independently of any chapter-level filtration argument.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u

namespace SSet.Subcomplex.N

variable {V : SSet.{u}} {U : V.Subcomplex} (x : U.N)

/-- The canonical map from the boundary of a missing simplex to the old subcomplex. -/
@[stacks 018R "boundary map for a simplex attachment"]
def boundaryMap (hboundary : x.boundaryRangeLE) : ∂Δ[x.dim].toSSet ⟶ U.toSSet :=
  U.lift (∂Δ[x.dim].ι ≫ yonedaEquiv.symm x.simplex) hboundary

/-- Composing the boundary map with the subcomplex inclusion recovers the classified boundary. -/
@[reassoc, stacks 018R, stacks 018S "boundary-map compatibility for a simplex attachment"]
theorem boundaryMap.comp (hboundary : x.boundaryRangeLE) :
    x.boundaryMap hboundary ≫ U.ι =
      ∂Δ[x.dim].ι ≫ yonedaEquiv.symm x.simplex := by
  exact Subcomplex.lift_ι _ _

set_option backward.defeqAttrib.useBackward true in
/-- A simplex with boundary in `U` gives a pushout onto any monomorphic target
covered by `U` and that simplex. -/
theorem boundaryMap.isPushout_of_fac (hboundary : x.boundaryRangeLE)
    {T : SSet.{u}} (f : Δ[x.dim] ⟶ T) (g : U.toSSet ⟶ T) (k : T ⟶ V)
    [Mono k] (hf : f ≫ k = yonedaEquiv.symm x.simplex) (hg : g ≫ k = U.ι)
    (hcover : Subcomplex.range f ⊔ Subcomplex.range g = ⊤) :
    IsPushout ∂Δ[x.dim].ι (x.boundaryMap hboundary) f g := by
  have hpre : U.preimage (yonedaEquiv.symm x.simplex) = ∂Δ[x.dim] := by
    rw [stdSimplex.eq_boundary_iff]
    constructor
    · rw [← Subcomplex.image_le_iff, Subcomplex.image_eq_range]
      exact hboundary
    · intro htop
      apply x.notMem
      rw [Subcomplex.preimage_eq_top_iff, Subcomplex.range_eq_ofSimplex,
        Equiv.apply_symm_apply, Subcomplex.ofSimplex_le_iff] at htop
      exact htop
  have hw : ∂Δ[x.dim].ι ≫ f = x.boundaryMap hboundary ≫ g := by
    apply (cancel_mono k).mp
    simp only [Category.assoc, hf, hg, boundaryMap.comp]
  refine { w := hw, isColimit' := ⟨evaluationJointlyReflectsColimits _ (fun ⟨⟨m⟩⟩ ↦ ?_)⟩ }
  refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
  change IsPushout (∂Δ[x.dim].ι.app (op ⦋m⦌))
    ((x.boundaryMap hboundary).app (op ⦋m⦌)) (f.app (op ⦋m⦌)) (g.app (op ⦋m⦌))
  apply IsPushout.flip
  haveI : Mono (U.ι.app (op ⦋m⦌)) :=
    (mono_iff_injective _).mpr Subtype.val_injective
  haveI : Mono (k.app (op ⦋m⦌)) :=
    (NatTrans.mono_iff_mono_app k).mp inferInstance _
  refine Types.isPushout_of_isPullback_of_mono (k := k.app (op ⦋m⦌))
    (r' := U.ι.app (op ⦋m⦌)) (b' := (yonedaEquiv.symm x.simplex).app (op ⦋m⦌)) ?_ ?_ ?_ ?_ ?_
  · rw [Types.isPullback_iff]
    refine ⟨NatTrans.congr_app (boundaryMap.comp x hboundary) _, ?_, ?_⟩
    · intro a b hab
      exact Subtype.ext hab.2
    · rintro ⟨a, ha⟩ b hab
      have hb : b ∈ ∂Δ[x.dim].obj _ := by
        rw [← hpre]
        change (yonedaEquiv.symm x.simplex).app _ b ∈ U.obj _
        exact hab ▸ ha
      refine ⟨⟨b, hb⟩, ?_, rfl⟩
      exact Subtype.ext hab.symm
  · exact NatTrans.congr_app hg _
  · exact NatTrans.congr_app hf _
  · simpa [sup_comm] using congrArg (fun A : T.Subcomplex ↦ A.obj (op ⦋m⦌)) hcover
  · intro a b ha hb hab
    have ha' : a ∉ ∂Δ[x.dim].obj _ := fun h ↦ ha ⟨⟨a, h⟩, rfl⟩
    have hb' : b ∉ ∂Δ[x.dim].obj _ := fun h ↦ hb ⟨⟨b, h⟩, rfl⟩
    obtain ⟨a, rfl⟩ := stdSimplex.objEquiv.symm.surjective a
    obtain ⟨b, rfl⟩ := stdSimplex.objEquiv.symm.surjective b
    have : Epi a := by simpa [SimplexCategory.epi_iff_surjective, boundary] using! ha'
    have : Epi b := by simpa [SimplexCategory.epi_iff_surjective, boundary] using! hb'
    apply congrArg stdSimplex.objEquiv.{u}.symm
    exact V.unique_nonDegenerate_map _ a ⟨_, x.nonDegenerate⟩ rfl
      b ⟨_, x.nonDegenerate⟩ hab

/-- Lemma 14.21.7 (018R): adjoining one missing nondegenerate simplex whose boundary lies in the
old subcomplex gives the canonical simplex-boundary pushout square. -/
@[stacks 018R "single-simplex attachment pushout"]
theorem boundaryMap.isPushout (hboundary : x.boundaryRangeLE)
    (hgen : U ⊔ Subcomplex.ofSimplex x.simplex = ⊤) :
    IsPushout ∂Δ[x.dim].ι (x.boundaryMap hboundary)
      (yonedaEquiv.symm x.simplex) U.ι := by
  apply boundaryMap.isPushout_of_fac x hboundary _ _ (𝟙 V) (by simp) (by simp)
  simpa [Subcomplex.range_eq_ofSimplex, Subfunctor.range_ι, sup_comm] using hgen

end SSet.Subcomplex.N

namespace SSet.Subcomplex.singleSimplex

variable {V : SSet.{u}} {U W : V.Subcomplex}

/-- Lemma 14.21.7 (018R): the degreewise conditions saying that `V` is obtained from `U` by
adjoining the simplex `x` in degree `n`, with every higher missing simplex degenerate. -/
@[stacks 018R "degreewise conditions for adjoining one simplex"]
structure Degreewise (U : V.Subcomplex) (n : ℕ) (x : V _⦋n⦌) : Prop where
  /-- The simplex being adjoined does not already belong to the subcomplex. -/
  notMem : x ∉ U.obj _
  /-- Below degree `n`, the subcomplex already contains every simplex. -/
  eq_top_of_lt : ∀ i, i < n → U.obj (op ⦋i⦌) = Set.univ
  /-- In degree `n`, adjoining `x` exhausts all simplices. -/
  obj_union_singleton : U.obj (op ⦋n⦌) ∪ {x} = Set.univ
  /-- Above degree `n`, every simplex outside the subcomplex is degenerate. -/
  degenerate_of_lt : ∀ {j}, n < j → ∀ z : V _⦋j⦌,
    z ∉ U.obj _ → z ∈ V.degenerate j

namespace Degreewise

/-- The four defining conditions of a degreewise single-simplex extension. -/
@[stacks 018R "specification of the degreewise single-simplex conditions"]
theorem spec {n : ℕ} {x : V _⦋n⦌} (h : Degreewise U n x) :
    x ∉ U.obj _ ∧
      (∀ i, i < n → U.obj (op ⦋i⦌) = Set.univ) ∧
      U.obj (op ⦋n⦌) ∪ {x} = Set.univ ∧
      ∀ {j}, n < j → ∀ z : V _⦋j⦌,
        z ∉ U.obj _ → z ∈ V.degenerate j := by
  exact ⟨h.notMem, h.eq_top_of_lt, h.obj_union_singleton, h.degenerate_of_lt⟩

/-- The distinguished simplex in a degreewise single-simplex extension is nondegenerate. -/
@[stacks 018R "the adjoined simplex is nondegenerate"]
theorem nonDegenerate {n : ℕ} {x : V _⦋n⦌} (h : Degreewise U n x) :
    x ∈ V.nonDegenerate n := by
  rintro ⟨m, hm, f, y, rfl⟩
  apply h.notMem
  apply U.map f.op
  rw [h.eq_top_of_lt m hm]
  exact Set.mem_univ y

/-- The explicit missing nondegenerate simplex determined by the degreewise conditions. -/
@[stacks 018R "missing nondegenerate simplex from degreewise conditions"]
def simplex {n : ℕ} {x : V _⦋n⦌} (h : Degreewise U n x) : U.N :=
  N.mk x h.nonDegenerate h.notMem

/-- The simplex underlying the explicit missing-simplex datum is the specified simplex `x`. -/
@[simp, stacks 018R "underlying simplex of the degreewise missing-simplex datum"]
theorem simplex_eq {n : ℕ} {x : V _⦋n⦌} (h : Degreewise U n x) :
    h.simplex.simplex = x := rfl

/-- The boundary of the distinguished simplex is contained in the old subcomplex. -/
@[stacks 018R "boundary condition from degreewise single-simplex data"]
theorem boundary {n : ℕ} {x : V _⦋n⦌} (h : Degreewise U n x) :
    h.simplex.boundaryRangeLE := by
  change Subcomplex.range (∂Δ[n].ι ≫ yonedaEquiv.symm x) ≤ U
  rw [← Subcomplex.image_eq_range, Subcomplex.image_le_iff,
    Subcomplex.le_iff_contains_nonDegenerate]
  rintro m ⟨y, hy⟩ hyb
  have hm : m < n := dim_lt_of_nonDegenerate (X := ∂Δ[n])
    ⟨⟨y, hyb⟩, (Subcomplex.mem_nonDegenerate_iff ∂Δ[n] ⟨y, hyb⟩).mpr hy⟩ n
  change (yonedaEquiv.symm x).app _ y ∈ U.obj _
  rw [h.eq_top_of_lt m hm]
  exact Set.mem_univ _

/-- Adjoining the distinguished simplex to the old subcomplex gives the whole simplicial set. -/
@[stacks 018R "generation by the degreewise distinguished simplex"]
theorem adjoin_eq_top {n : ℕ} {x : V _⦋n⦌} (h : Degreewise U n x) :
    U ⊔ Subcomplex.ofSimplex h.simplex.simplex = ⊤ := by
  rw [Subcomplex.eq_top_iff_contains_nonDegenerate]
  intro m y hy
  obtain hm | rfl | hm := lt_trichotomy m n
  · exact Or.inl (by rw [h.eq_top_of_lt m hm]; exact Set.mem_univ y)
  · have hy' : y ∈ U.obj _ ∪ {x} := by
      rw [h.obj_union_singleton]
      exact Set.mem_univ y
    rcases hy' with hy' | hy'
    · exact Or.inl hy'
    · rw [Set.mem_singleton_iff.mp hy']
      exact Or.inr (Subcomplex.mem_ofSimplex_obj x)
  · by_cases hyU : y ∈ U.obj _
    · exact Or.inl hyU
    · exact (hy (h.degenerate_of_lt hm y hyU)).elim

end Degreewise

/-- A single-simplex attachment from `U` to `W`, retaining the missing nondegenerate simplex,
its boundary condition, and the resulting join equality as reusable data. -/
@[stacks 018S "single-simplex attachment"]
structure Attachment (U W : V.Subcomplex) where
  /-- The nondegenerate simplex missing from the source subcomplex. -/
  simplex : U.N
  /-- The boundary of the attached simplex already lies in the source subcomplex. -/
  boundary : simplex.boundaryRangeLE
  /-- Adjoining the simplex to the source gives the target subcomplex. -/
  adjoin_eq : U ⊔ Subcomplex.ofSimplex simplex.simplex = W

namespace Attachment

/-- Build an attachment from a specified missing simplex, its boundary condition, and the
equality identifying the target with the resulting join. -/
@[stacks 018S "attachment from a missing simplex"]
def ofSimplex (x : U.N) (boundary : x.boundaryRangeLE)
    (adjoin_eq : U ⊔ Subcomplex.ofSimplex x.simplex = W) : Attachment U W where
  simplex := x
  boundary := boundary
  adjoin_eq := adjoin_eq

/-- The canonical attachment obtained by adjoining a specified missing simplex. -/
@[stacks 018S "canonical attachment adjoining a missing simplex"]
def adjoin (x : U.N) (boundary : x.boundaryRangeLE) :
    Attachment U (U ⊔ Subcomplex.ofSimplex x.simplex) :=
  ofSimplex x boundary rfl

/-- The defining boundary and join conditions of a single-simplex attachment. -/
@[stacks 018S "specification of a single-simplex attachment"]
theorem spec (A : Attachment U W) :
    A.simplex.boundaryRangeLE ∧
      U ⊔ Subcomplex.ofSimplex A.simplex.simplex = W :=
  ⟨A.boundary, A.adjoin_eq⟩

/-- The source subcomplex of an attachment is contained in its target. -/
@[stacks 018S "source inclusion of a single-simplex attachment"]
theorem sourceLE (A : Attachment U W) : U ≤ W :=
  le_sup_left.trans A.adjoin_eq.le

/-- The simplex subcomplex of an attachment is contained in its target. -/
@[stacks 018S "attached simplex inclusion"]
theorem simplexLE (A : Attachment U W) :
    Subcomplex.ofSimplex A.simplex.simplex ≤ W :=
  le_sup_right.trans A.adjoin_eq.le

/-- The canonical boundary map of a single-simplex attachment. -/
@[stacks 018S "boundary map of a single-simplex attachment"]
def boundaryMap (A : Attachment U W) :
    ∂Δ[A.simplex.dim].toSSet ⟶ U.toSSet :=
  A.simplex.boundaryMap A.boundary

/-- The canonical inclusion of the source into the target of an attachment. -/
@[stacks 018S "source map of a single-simplex attachment"]
def sourceMap (A : Attachment U W) : U.toSSet ⟶ W.toSSet :=
  Subcomplex.homOfLE (le_sup_left.trans A.adjoin_eq.le)

/-- The canonical simplex map into the target of an attachment. -/
@[stacks 018S "simplex map of a single-simplex attachment"]
def simplexMap (A : Attachment U W) : Δ[A.simplex.dim] ⟶ W.toSSet :=
  Subcomplex.toOfSimplex A.simplex.simplex ≫
    Subcomplex.homOfLE (le_sup_right.trans A.adjoin_eq.le)

/-- The boundary square associated to an attachment commutes. -/
@[reassoc, stacks 018R, stacks 018S "boundary square of a single-simplex attachment"]
theorem boundaryMap_comp (A : Attachment U W) :
    ∂Δ[A.simplex.dim].ι ≫ A.simplexMap =
      A.boundaryMap ≫ A.sourceMap := by
  apply (cancel_mono W.ι).mp
  simp [simplexMap, boundaryMap, sourceMap, N.boundaryMap.comp]

/-- A single-simplex attachment is the pushout of its boundary inclusion. -/
@[stacks 018R "single-simplex attachment pushout with specified target"]
theorem isPushout (A : Attachment U W) :
    IsPushout ∂Δ[A.simplex.dim].ι A.boundaryMap
      A.simplexMap A.sourceMap := by
  apply N.boundaryMap.isPushout_of_fac A.simplex A.boundary _ _ W.ι
    (by simp [simplexMap]) (by simp [sourceMap])
  rw [← top_le_iff]
  rintro m ⟨y, hy⟩ _
  rw [← A.adjoin_eq] at hy
  rcases hy with hy | hy
  · exact Or.inr ⟨⟨y, hy⟩, rfl⟩
  · obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).mp hy
    exact Or.inl ⟨stdSimplex.objEquiv.symm f, Subtype.ext hf⟩

end Attachment

namespace Degreewise

/-- The explicit canonical attachment to the full subcomplex determined by the degreewise
single-simplex conditions. -/
@[stacks 018R "attachment from degreewise single-simplex conditions"]
def attachment {n : ℕ} {x : V _⦋n⦌} (h : Degreewise U n x) : Attachment U ⊤ where
  simplex := h.simplex
  boundary := h.boundary
  adjoin_eq := h.adjoin_eq_top

/-- Lemma 14.21.7 (018R): the degreewise single-simplex conditions exhibit `V` as the pushout of
the boundary inclusion along the map classifying `x`. -/
@[stacks 018R]
theorem isPushout {n : ℕ} {x : V _⦋n⦌} (h : Degreewise U n x) :
    IsPushout ∂Δ[n].ι (h.simplex.boundaryMap h.boundary)
      (yonedaEquiv.symm x) U.ι := by
  exact N.boundaryMap.isPushout h.simplex h.boundary h.adjoin_eq_top

end Degreewise

end SSet.Subcomplex.singleSimplex
