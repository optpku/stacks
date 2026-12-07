module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.Order.KrullDimension
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.LocallyFinite
public import ReasLib.AlgebraicGeometry.Scheme.LocallyClosedReduction
public import ReasLib.Topology.Stratification.Indexed

/-!
# Affine stratifications

Affine stratifications are locally finite ordered locally closed stratifications whose reduced
strata and canonical immersions into the ambient scheme are affine. Finite affine stratifications
add a finite index order, which determines the affine stratification number of a nonempty
quasi-compact quasi-separated scheme.
-/

@[expose] public section

open Set TopologicalSpace

universe u v w

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- An affine stratification is a locally finite indexed stratification by nonempty subsets
whose canonical reduced stratum schemes and canonical immersions into the ambient scheme are
affine. -/
class IsAffineStratification {I : Type v} [PartialOrder I] (strata : I → Set X) : Prop
    extends IsStratification strata where
  /-- The family of strata is locally finite. -/
  locallyFinite : LocallyFinite strata
  /-- Every indexed stratum is nonempty. -/
  strata_nonempty (i : I) : (strata i).Nonempty
  /-- Every canonical reduced stratum scheme is affine. -/
  stratum_isAffine (i : I) :
    IsAffine (LocallyClosedReduction.scheme
      ⟨strata i, toIsStratification.locallyClosed i⟩)
  /-- Every canonical immersion of a reduced stratum into the ambient scheme is affine. -/
  stratum_ι_isAffineHom (i : I) :
    IsAffineHom (LocallyClosedReduction.ι
      ⟨strata i, toIsStratification.locallyClosed i⟩)

namespace IsAffineStratification

variable {I : Type v} [PartialOrder I] {strata : I → Set X}

/-- Construct an affine stratification from its indexed stratification, local finiteness,
nonemptiness, and the two pointwise affine conditions. -/
theorem ofStrata (hstrata : IsStratification strata) (h_locallyFinite : LocallyFinite strata)
    (h_nonempty : ∀ i, (strata i).Nonempty)
    (h_affine : ∀ i, IsAffine (LocallyClosedReduction.scheme
      ⟨strata i, hstrata.locallyClosed i⟩))
    (h_affineHom : ∀ i, IsAffineHom (LocallyClosedReduction.ι
      ⟨strata i, hstrata.locallyClosed i⟩)) :
    IsAffineStratification strata :=
  ⟨hstrata, h_locallyFinite, h_nonempty, h_affine, h_affineHom⟩

/-- The indexed stratification, local finiteness, nonemptiness, affine-scheme, and
affine-morphism conditions defining an affine stratification. -/
theorem spec [h : IsAffineStratification strata] :
    IsStratification strata ∧
      LocallyFinite strata ∧
      (∀ i, (strata i).Nonempty) ∧
      (∀ i, IsAffine (LocallyClosedReduction.scheme
        ⟨strata i, h.toIsStratification.locallyClosed i⟩)) ∧
      ∀ i, IsAffineHom (LocallyClosedReduction.ι
        ⟨strata i, h.toIsStratification.locallyClosed i⟩) :=
  ⟨h.toIsStratification, h.locallyFinite, h.strata_nonempty,
    h.stratum_isAffine, h.stratum_ι_isAffineHom⟩

/-- Every canonical reduced stratum scheme in an affine stratification is affine. -/
instance stratumIsAffine [h : IsAffineStratification strata] (i : I) :
    IsAffine (LocallyClosedReduction.scheme
      ⟨strata i, h.toIsStratification.locallyClosed i⟩) :=
  h.stratum_isAffine i

/-- Every canonical immersion of a reduced stratum in an affine stratification is affine. -/
instance stratumιIsAffineHom [h : IsAffineStratification strata] (i : I) :
    IsAffineHom (LocallyClosedReduction.ι
      ⟨strata i, h.toIsStratification.locallyClosed i⟩) :=
  h.stratum_ι_isAffineHom i

/-- Reindexing an affine stratification along an order isomorphism preserves the affine
stratification property. -/
instance reindex {J : Type w} [PartialOrder J] (e : J ≃o I)
    [IsAffineStratification strata] :
    IsAffineStratification (strata ∘ e) := sorry

end IsAffineStratification

/-- A finite affine stratification of a scheme is a finite ordered locally closed stratification
with nonempty strata such that every reduced stratum and its canonical immersion are affine. -/
structure FiniteAffineStratification (X : Scheme.{u}) extends FiniteStratification.{u, v} X where
  /-- Every stratum is nonempty. -/
  strata_nonempty (i : index) : (strata i).Nonempty
  /-- Every canonical reduced stratum scheme is affine. -/
  stratum_isAffine (i : index) :
    IsAffine (LocallyClosedReduction.scheme
      ⟨strata i, isStratification.locallyClosed i⟩)
  /-- Every canonical immersion of a reduced stratum into the ambient scheme is affine. -/
  stratum_ι_isAffineHom (i : index) :
    IsAffineHom (LocallyClosedReduction.ι
      ⟨strata i, isStratification.locallyClosed i⟩)

namespace FiniteAffineStratification

variable {X : Scheme.{u}}

/-- Construct a finite affine stratification from a finite ordered family satisfying its
topological and affine conditions. -/
def ofStrata {I : Type v} [Finite I] [PartialOrder I] (strata : I → Set X)
    (hstrata : IsStratification strata) (h_nonempty : ∀ i, (strata i).Nonempty)
    (h_affine : ∀ i, IsAffine (LocallyClosedReduction.scheme
      ⟨strata i, hstrata.locallyClosed i⟩))
    (h_affineHom : ∀ i, IsAffineHom (LocallyClosedReduction.ι
      ⟨strata i, hstrata.locallyClosed i⟩)) :
    FiniteAffineStratification X where
  toFiniteStratification := FiniteStratification.ofStrata strata hstrata
  strata_nonempty := h_nonempty
  stratum_isAffine := h_affine
  stratum_ι_isAffineHom := h_affineHom

/-- The defining topological, nonemptiness, affine-scheme, and affine-morphism conditions of a
finite affine stratification. -/
theorem spec (S : FiniteAffineStratification.{u, v} X) :
    @IsStratification X _ S.index S.instPartialOrder S.strata ∧
      (∀ i, (S.strata i).Nonempty) ∧
      (∀ i, IsAffine (LocallyClosedReduction.scheme
        ⟨S.strata i, @IsStratification.locallyClosed X _ S.index S.instPartialOrder
          S.strata S.isStratification i⟩)) ∧
      ∀ i, IsAffineHom (LocallyClosedReduction.ι
        ⟨S.strata i, @IsStratification.locallyClosed X _ S.index S.instPartialOrder
          S.strata S.isStratification i⟩) :=
  ⟨S.isStratification, S.strata_nonempty, S.stratum_isAffine, S.stratum_ι_isAffineHom⟩

/-- The underlying finite stratification of `ofStrata` is the supplied indexed family. -/
theorem ofStrata_toFiniteStratification {I : Type v} [Finite I] [PartialOrder I]
    (strata : I → Set X) (hstrata : IsStratification strata)
    (h_nonempty : ∀ i, (strata i).Nonempty)
    (h_affine : ∀ i, IsAffine (LocallyClosedReduction.scheme
      ⟨strata i, hstrata.locallyClosed i⟩))
    (h_affineHom : ∀ i, IsAffineHom (LocallyClosedReduction.ι
      ⟨strata i, hstrata.locallyClosed i⟩)) :
    (ofStrata strata hstrata h_nonempty h_affine h_affineHom).toFiniteStratification =
      FiniteStratification.ofStrata strata hstrata := rfl

/-!
The construction below follows the union step in Stacks, Tag 0F2U.  It first
constructs a finite list of subsets, without selecting a stratification from an
existence theorem.  Empty pieces are discarded only in the final index type.
The list is ordered from open to closed, hence its index uses the dual order.
-/

/-- A finite list of affine opens from mathlib's genuine finite subcover. -/
noncomputable def finiteAffineOpens (X : Scheme.{u}) [CompactSpace X] :
    List X.affineOpens := by
  classical
  let C := X.affineCover.finiteSubcover
  exact List.ofFn fun i : Fin (Fintype.card C.I₀) ↦
    let j := (Fintype.equivFin C.I₀).symm i
    ⟨(C.f j).opensRange, by
      haveI : IsAffine (C.X j) := by
        dsimp [C, Scheme.OpenCover.finiteSubcover]
        infer_instance
      exact isAffineOpen_opensRange (C.f j)⟩

/-- The open covered by a finite list of affine opens. -/
def affineOpenUnion : List X.affineOpens → X.Opens
  | [] => ⊥
  | V :: L => V.1 ⊔ affineOpenUnion L

/-- A finite union of affine opens is quasi-compact. -/
theorem affineOpenUnion_isCompact (L : List X.affineOpens) :
    IsCompact (affineOpenUnion L : Set X) := by
  induction L with
  | nil => exact isCompact_empty
  | cons V L h => exact V.2.isCompact.union h

/-- The overlap used in the union step is quasi-compact by quasi-separatedness.
This proved compactness certificate is essential: it feeds the finite subcover. -/
theorem affineOpenUnion_inter_isCompact [QuasiSeparatedSpace X]
    (L : List X.affineOpens) (V : X.affineOpens) :
    CompactSpace (affineOpenUnion L ⊓ V.1).toScheme :=
  isCompact_iff_compactSpace.mp
    ((affineOpenUnion_isCompact L).inter_of_isOpen V.2.isCompact
      (affineOpenUnion L).isOpen V.1.isOpen)

/-- Successive differences of an open cover, in open-to-closed order. -/
def openDifferences : List X.Opens → List (Set X)
  | [] => []
  | V :: L => (V : Set X) :: (openDifferences L).map (fun T ↦ T \ V)

/-- Explicit affine pieces in a finite union of affine opens.

For `U = union L` and affine `V`, stratify the quasi-compact open `U ∩ V`
of the affine scheme `V` by successive differences of a finite affine cover.
Intersect those pieces with the old pieces in `U`, add their parts outside
`V`, and finally add `V \ U`.  This is the construction in Tag 0F2U, with a
linear order extending its partial order. -/
noncomputable def affinePieces [QuasiSeparatedSpace X] :
    List X.affineOpens → List (Set X)
  | [] => []
  | V :: L =>
    let W := affineOpenUnion L ⊓ V.1
    letI : CompactSpace W.toScheme := affineOpenUnion_inter_isCompact L V
    let overlap := (openDifferences ((finiteAffineOpens W.toScheme).map
      Subtype.val)).map (fun T ↦ W.ι '' T)
    (affinePieces L).flatMap (fun T ↦
      overlap.map (fun R ↦ T ∩ R) ++ [T \ V.1]) ++
      [(V.1 : Set X) \ affineOpenUnion L]

/-- The same recursive pieces, each carrying an original affine open containing it.
The open is propagated through intersections and differences, with no existence selection. -/
noncomputable def affinePiecesWithAmbient [QuasiSeparatedSpace X] :
    List X.affineOpens → List (X.affineOpens × Set X)
  | [] => []
  | V :: L =>
    let W := affineOpenUnion L ⊓ V.1
    letI : CompactSpace W.toScheme := affineOpenUnion_inter_isCompact L V
    let overlap := (openDifferences ((finiteAffineOpens W.toScheme).map
      Subtype.val)).map (fun T ↦ W.ι '' T)
    (affinePiecesWithAmbient L).flatMap (fun A ↦
      overlap.map (fun R ↦ (A.1, A.2 ∩ R)) ++ [(A.1, A.2 \ (V.1 : Set X))]) ++
      [(V, (V.1 : Set X) \ (affineOpenUnion L : Set X))]

/-- Recording the ambient opens preserves the original piece list exactly. -/
theorem affinePiecesWithAmbient_carriers [QuasiSeparatedSpace X] (L : List X.affineOpens) :
    (affinePiecesWithAmbient L).map Prod.snd = affinePieces L := by
  induction L with
  | nil => rfl
  | cons V L ih =>
    simp only [affinePiecesWithAmbient, affinePieces, List.map_append, List.map_flatMap,
      List.map_map, List.map_cons, List.map_nil]
    rw [← ih, List.flatMap_map]
    rfl

/-- Every recorded affine open contains the corresponding piece. -/
theorem affinePiecesWithAmbient_subset [QuasiSeparatedSpace X] (L : List X.affineOpens)
    (A : X.affineOpens × Set X) (hA : A ∈ affinePiecesWithAmbient L) :
    A.2 ⊆ A.1.1 := by
  induction L generalizing A with
  | nil => simp [affinePiecesWithAmbient] at hA
  | cons V L ih =>
    rw [affinePiecesWithAmbient] at hA
    rcases List.mem_append.mp hA with hA | hA
    · obtain ⟨B, hB, hA⟩ := List.mem_flatMap.mp hA
      rcases List.mem_append.mp hA with hA | hA
      · obtain ⟨R, _, rfl⟩ := List.mem_map.mp hA
        exact Set.inter_subset_left.trans (ih B hB)
      · have he := List.mem_singleton.mp hA
        subst A
        exact Set.sdiff_subset.trans (ih B hB)
    · have he := List.mem_singleton.mp hA
      subst A
      exact Set.sdiff_subset

/-- Recording ambient opens does not change the number of pieces. -/
theorem affinePiecesWithAmbient_length [QuasiSeparatedSpace X] (L : List X.affineOpens) :
    (affinePiecesWithAmbient L).length = (affinePieces L).length := by
  simpa only [List.length_map] using congrArg List.length (affinePiecesWithAmbient_carriers L)

/-- The nonempty entries of the explicitly constructed list, ordered from closed to open. -/
abbrev AffinePieceIndex [QuasiSeparatedSpace X] (L : List X.affineOpens) :=
  { i : OrderDual (Fin (affinePieces L).length) // ((affinePieces L).get i).Nonempty }

/-- The subset at a nonempty entry of the constructed list. -/
noncomputable def affinePiece [QuasiSeparatedSpace X] (L : List X.affineOpens)
    (i : AffinePieceIndex L) : Set X :=
  (affinePieces L).get i.1

/-- The original affine open attached by recursion to a nonempty piece. -/
noncomputable def affinePieceAmbient [QuasiSeparatedSpace X] (L : List X.affineOpens)
    (i : AffinePieceIndex L) : X.affineOpens :=
  ((affinePiecesWithAmbient L).get ⟨i.1.val, by
    rw [affinePiecesWithAmbient_length]
    exact i.1.isLt⟩).1

/-- The recorded carrier at a piece index is precisely the original piece. -/
theorem affinePieceAmbient_carrier [QuasiSeparatedSpace X] (L : List X.affineOpens)
    (i : AffinePieceIndex L) :
    ((affinePiecesWithAmbient L).get ⟨i.1.val, by
      rw [affinePiecesWithAmbient_length]
      exact i.1.isLt⟩).2 = affinePiece L i := by
  have h : ((affinePiecesWithAmbient L).map Prod.snd)[i.1.val]'(by
      rw [affinePiecesWithAmbient_carriers]
      exact i.1.isLt) = (affinePieces L)[i.1.val] := by
    simp only [affinePiecesWithAmbient_carriers]
  simpa only [List.getElem_map, affinePiece, List.get_eq_getElem] using h

/-- Containment in an explicitly recorded affine open is a proved certificate,
independent of the admitted affineness of the reduced piece. -/
theorem affinePiece_subset_ambient [QuasiSeparatedSpace X] (L : List X.affineOpens)
    (i : AffinePieceIndex L) : affinePiece L i ⊆ (affinePieceAmbient L i).1 := by
  rw [← affinePieceAmbient_carrier L i]
  exact affinePiecesWithAmbient_subset L _ (List.get_mem ..)

/-- The explicit union construction gives a stratification when the opens cover `X`. -/
theorem affinePiece_isStratification [QuasiSeparatedSpace X]
    (L : List X.affineOpens) (hL : affineOpenUnion L = ⊤) :
    IsStratification (affinePiece L) := sorry

/-- Every piece of the union construction has an affine reduced induced scheme. -/
theorem affinePiece_isAffine [QuasiSeparatedSpace X]
    (L : List X.affineOpens) (hL : affineOpenUnion L = ⊤) (i : AffinePieceIndex L) :
    IsAffine (LocallyClosedReduction.scheme
      ⟨affinePiece L i, (affinePiece_isStratification L hL).locallyClosed i⟩) := sorry

/-- The union construction is affine over the ambient scheme, including when `X`
is not separated.  Affineness is checked on `U` and `V` in the union step. -/
theorem affinePiece_ι_isAffineHom [QuasiSeparatedSpace X]
    (L : List X.affineOpens) (hL : affineOpenUnion L = ⊤) (i : AffinePieceIndex L) :
    IsAffineHom (LocallyClosedReduction.ι
      ⟨affinePiece L i, (affinePiece_isStratification L hL).locallyClosed i⟩) := sorry

/-- The finite affine subcover covers the whole scheme. -/
theorem finiteAffineOpens_union (X : Scheme.{u}) [CompactSpace X] :
    affineOpenUnion (finiteAffineOpens X) = ⊤ := by
  classical
  apply top_unique
  intro x hx
  let C := X.affineCover.finiteSubcover
  obtain ⟨j, y, hy⟩ := C.exists_eq x
  have mem_union : ∀ (L : List X.affineOpens) (V : X.affineOpens),
      V ∈ L → (V.1 : Set X) ⊆ affineOpenUnion L := by
    intro L V hV
    induction L with
    | nil => simp at hV
    | cons A L h =>
      rcases List.mem_cons.mp hV with rfl | hV
      · exact Set.subset_union_left
      · exact (h hV).trans Set.subset_union_right
  let V : X.affineOpens := (finiteAffineOpens X).get
    ⟨(Fintype.equivFin C.I₀ j).val, by simp [finiteAffineOpens, C]⟩
  apply mem_union (finiteAffineOpens X) V (List.get_mem ..)
  have hV : V.1 = (C.f j).opensRange := by
    simp only [V, finiteAffineOpens, List.get_ofFn]
    change (C.f ((Fintype.equivFin C.I₀).symm
      ((Fintype.equivFin C.I₀) j))).opensRange = (C.f j).opensRange
    rw [Equiv.symm_apply_apply]
  rw [hV]
  exact ⟨y, hy⟩

/-- A finite affine stratification constructed from a finite affine open cover and
explicit intersections and differences, rather than chosen from admitted existence. -/
noncomputable def ofQuasiCompactQuasiSeparated (X : Scheme.{u})
    [CompactSpace X] [QuasiSeparatedSpace X] : FiniteAffineStratification.{u, 0} X :=
  ofStrata (affinePiece (finiteAffineOpens X))
    (affinePiece_isStratification _ (finiteAffineOpens_union X))
    (fun i ↦ i.2)
    (affinePiece_isAffine _ (finiteAffineOpens_union X))
    (affinePiece_ι_isAffineHom _ (finiteAffineOpens_union X))

/-- The constructed stratification retains the explicit nonempty-piece index. -/
theorem ofQuasiCompactQuasiSeparated_index (X : Scheme.{u})
    [CompactSpace X] [QuasiSeparatedSpace X] :
    (ofQuasiCompactQuasiSeparated X).index = AffinePieceIndex (finiteAffineOpens X) := rfl

/-- The strata of the constructed stratification are the explicit intersections and differences. -/
theorem ofQuasiCompactQuasiSeparated_strata (X : Scheme.{u})
    [CompactSpace X] [QuasiSeparatedSpace X] (i : AffinePieceIndex (finiteAffineOpens X)) :
    (ofQuasiCompactQuasiSeparated X).strata i = affinePiece (finiteAffineOpens X) i := rfl

/-- The Krull dimension of the explicitly stored finite index order. -/
noncomputable def indexDimension (S : FiniteAffineStratification.{u, v} X) : WithBot ℕ∞ :=
  @Order.krullDim S.index S.instPartialOrder.toPreorder

/-- Order isomorphisms from the explicitly stored index order to `Fin (n + 1)`. -/
abbrev FinIndexOrderIso (S : FiniteAffineStratification.{u, v} X) (n : ℕ) :=
  @OrderIso S.index (Fin (n + 1)) S.instPartialOrder.toLE inferInstance

/-- `HasLength X n` means that `X` has a finite affine stratification whose index order has
Krull dimension `n`. -/
def HasLength (X : Scheme.{u}) (n : ℕ) : Prop :=
  ∃ S : FiniteAffineStratification.{u, 0} X,
    indexDimension S = (n : WithBot ℕ∞)

/-- The existential characterization of attainable finite affine stratification length. -/
theorem hasLength_iff (X : Scheme.{u}) (n : ℕ) :
    HasLength X n ↔ ∃ S : FiniteAffineStratification.{u, 0} X,
      indexDimension S = (n : WithBot ℕ∞) := Iff.rfl

/-- `HasFinIndex X n` means that `X` has a finite affine stratification whose stored index order
is order-isomorphic to `Fin (n + 1)`. -/
def HasFinIndex (X : Scheme.{u}) (n : ℕ) : Prop :=
  ∃ S : FiniteAffineStratification.{u, 0} X,
    Nonempty (FinIndexOrderIso S n)

/-- The existential characterization of finite affine stratifications indexed by
`Fin (n + 1)` up to order isomorphism. -/
theorem hasFinIndex_iff (X : Scheme.{u}) (n : ℕ) :
    HasFinIndex X n ↔ ∃ S : FiniteAffineStratification.{u, 0} X,
      Nonempty (FinIndexOrderIso S n) := Iff.rfl

/-- A finite affine stratification with index-order Krull dimension `n` can be reindexed by
`Fin (n + 1)`. -/
theorem hasFinIndex_of_krullDim_eq (S : FiniteAffineStratification.{u, v} X) {n : ℕ}
    (h_length : indexDimension S = (n : WithBot ℕ∞)) : HasFinIndex X n := sorry

/-- A scheme admits a finite affine stratification if and only if it is quasi-compact and
quasi-separated. -/
theorem nonempty_iff_compactSpace_and_quasiSeparatedSpace (X : Scheme.{u}) :
    Nonempty (FiniteAffineStratification.{u, 0} X) ↔
      CompactSpace X ∧ QuasiSeparatedSpace X := sorry

/-- A finite affine stratification of length `n` exists if and only if one exists whose index
order is isomorphic to `Fin (n + 1)`. -/
theorem hasLength_iff_hasFinIndex (X : Scheme.{u}) (n : ℕ) :
    HasLength X n ↔ HasFinIndex X n := sorry

/-- The affine stratification number is the least attainable length of a finite affine
stratification. -/
noncomputable def number (X : Scheme.{u}) [Nonempty X] [CompactSpace X]
    [QuasiSeparatedSpace X] : ℕ :=
  sInf {n | HasLength X n}

/-- The affine stratification number is the least attainable stratification length. -/
theorem number_isLeast (X : Scheme.{u}) [Nonempty X] [CompactSpace X]
    [QuasiSeparatedSpace X] : IsLeast {n | HasLength X n} (number X) := sorry

/-- The affine stratification number is attained by a finite affine stratification. -/
theorem number_hasLength (X : Scheme.{u}) [Nonempty X] [CompactSpace X]
    [QuasiSeparatedSpace X] : HasLength X (number X) := sorry

/-- Every attainable length bounds the affine stratification number from above. -/
theorem number_le {X : Scheme.{u}} [Nonempty X] [CompactSpace X] [QuasiSeparatedSpace X]
    {n : ℕ} (hn : HasLength X n) : number X ≤ n := sorry

/-- The affine stratification number is attained by a stratification whose index order is
isomorphic to `Fin (number X + 1)`. -/
theorem number_hasFinIndex (X : Scheme.{u}) [Nonempty X] [CompactSpace X]
    [QuasiSeparatedSpace X] : HasFinIndex X (number X) := sorry

end FiniteAffineStratification

end AlgebraicGeometry.Scheme
