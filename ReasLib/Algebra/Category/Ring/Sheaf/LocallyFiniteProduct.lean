module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Over
import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally finite products of commutative-ring sheaves

This file packages the site-theoretic infrastructure behind decompositions of a commutative-ring
sheaf as a locally finite product.  Triviality is expressed categorically by terminality: the
category of commutative rings has a terminal trivial ring but no zero object.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

noncomputable section

universe u v w uι uκ

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A commutative-ring-valued sheaf is trivial when it is terminal in the sheaf category. -/
@[stacks 0FPG "trivial factor sheaf", stacks 0FPY "trivial factor sheaf"]
def IsTrivialRing (F : Sheaf J CommRingCat.{w}) : Prop :=
  Nonempty (IsTerminal F)

/-- A commutative-ring-valued sheaf is trivial exactly when every ring of sections is
subsingleton. -/
theorem isTrivialRing_iff_obj_subsingleton (F : Sheaf J CommRingCat.{w}) :
    IsTrivialRing F ↔ ∀ U : C, Subsingleton (F.obj.obj (op U)) := by
  constructor
  · rintro ⟨hF⟩ U
    have hF' : IsTerminal F.obj := hF.isTerminalObj (sheafToPresheaf J CommRingCat)
    exact CommRingCat.subsingleton_of_isTerminal
      (hF'.isTerminalObj ((evaluation Cᵒᵖ CommRingCat).obj (op U)))
  · intro hF
    refine ⟨IsTerminal.isTerminalOfObj (sheafToPresheaf J CommRingCat) F ?_⟩
    apply Functor.isTerminal
    intro U
    letI : Subsingleton (F.obj.obj U) := hF U.unop
    refine IsTerminal.ofUniqueHom (fun X ↦ CommRingCat.ofHom ?_) (fun X f ↦ ?_)
    · exact
        { toFun := fun _ ↦ 0
          map_one' := by
            change (0 : F.obj.obj U) = 1
            exact Subsingleton.elim _ _
          map_mul' := by intros; exact (hF U.unop).allEq _ _
          map_zero' := by simp
          map_add' := by intros; exact (hF U.unop).allEq _ _ }
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact (hF U.unop).allEq _ _

/-- Every ring of sections of a trivial commutative-ring-valued sheaf is subsingleton. -/
theorem IsTrivialRing.obj_subsingleton {F : Sheaf J CommRingCat.{w}}
    (hF : IsTrivialRing F) (U : C) :
    Subsingleton (F.obj.obj (op U)) :=
  (isTrivialRing_iff_obj_subsingleton F).mp hF U

/-- Triviality of commutative-ring-valued sheaves is invariant under isomorphism. -/
theorem isTrivialRing_iff_of_iso {F G : Sheaf J CommRingCat.{w}} (e : F ≅ G) :
    IsTrivialRing F ↔ IsTrivialRing G := by
  constructor
  · rintro ⟨hF⟩
    exact ⟨hF.ofIso e⟩
  · rintro ⟨hG⟩
    exact ⟨hG.ofIso e.symm⟩

/-- Transport triviality of a commutative-ring-valued sheaf across an isomorphism. -/
theorem IsTrivialRing.of_iso {F G : Sheaf J CommRingCat.{w}}
    (hF : IsTrivialRing F) (e : F ≅ G) :
    IsTrivialRing G := (isTrivialRing_iff_of_iso e).mp hF

namespace RingFamily

variable {ι : Type uι}

/-- The support of a family of commutative-ring-valued sheaves after restriction to the slice
site over `U`. -/
def supportOver (F : ι → Sheaf J CommRingCat.{w}) (U : C) : Set ι :=
  {i | ¬ IsTrivialRing ((F i).over U)}

/-- Membership in `supportOver F U` means that the corresponding factor remains nontrivial on
the slice site over `U`. -/
@[simp]
theorem mem_supportOver_iff (F : ι → Sheaf J CommRingCat.{w}) (U : C) (i : ι) :
    i ∈ supportOver F U ↔ ¬ IsTrivialRing ((F i).over U) := Iff.rfl

/-- A family of commutative-ring-valued sheaves is locally finite when every object of the site
has a covering on whose members only finitely many restricted factors are nontrivial. -/
@[stacks 0FPG "locally finite family of factor sheaves",
  stacks 0FPY "locally finite family of factor sheaves"]
def IsLocallyFinite (F : ι → Sheaf J CommRingCat.{w}) : Prop :=
  ∀ U : C, ∃ T : J.Cover U, ∀ a : T.Arrow, (supportOver F a.Y).Finite

/-- The covering formulation is the defining criterion for a locally finite family of
commutative-ring-valued sheaves. -/
theorem isLocallyFinite_iff (F : ι → Sheaf J CommRingCat.{w}) :
    IsLocallyFinite F ↔
      ∀ U : C, ∃ T : J.Cover U, ∀ a : T.Arrow, (supportOver F a.Y).Finite := Iff.rfl

/-- Extract a cover on which the support of a locally finite family is finite. -/
theorem IsLocallyFinite.exists_cover {F : ι → Sheaf J CommRingCat.{w}}
    (hF : IsLocallyFinite F) (U : C) :
    ∃ T : J.Cover U, ∀ a : T.Arrow, (supportOver F a.Y).Finite := hF U

/-- Reindexing a restricted support along an equivalence takes its inverse image. -/
@[simp]
theorem supportOver_reindex {κ : Type uκ} (F : ι → Sheaf J CommRingCat.{w})
    (e : κ ≃ ι) (U : C) :
    supportOver (F ∘ e) U = e ⁻¹' supportOver F U := by
  ext k
  rfl

/-- A locally finite family remains locally finite after reindexing by an equivalence. -/
theorem IsLocallyFinite.reindex {κ : Type uκ} {F : ι → Sheaf J CommRingCat.{w}}
    (hF : IsLocallyFinite F) (e : κ ≃ ι) :
    IsLocallyFinite (F ∘ e) := by
  intro U
  obtain ⟨T, hT⟩ := hF U
  refine ⟨T, fun a ↦ ?_⟩
  rw [supportOver_reindex]
  exact (hT a).preimage (fun x _ y _ hxy ↦ e.injective hxy)

/-- Restricting a locally finite family to a slice site preserves local finiteness. -/
theorem IsLocallyFinite.over {F : ι → Sheaf J CommRingCat.{w}}
    (hF : IsLocallyFinite F) (U : C) :
    IsLocallyFinite (J := J.over U) (fun i ↦ (F i).over U) := by
  intro V
  obtain ⟨T, hT⟩ := hF V.left
  let T' : (J.over U).Cover V :=
    ⟨(Sieve.overEquiv V).symm T, J.overEquiv_symm_mem_over V T T.condition⟩
  refine ⟨T', ?_⟩
  intro a
  have ha : T a.f.left := by
    simpa [T'] using a.hf
  have htriv (i : ι) (Y : Over U) :
      IsTrivialRing (((F i).over U).over Y) ↔ IsTrivialRing ((F i).over Y.left) := by
    rw [isTrivialRing_iff_obj_subsingleton, isTrivialRing_iff_obj_subsingleton]
    constructor
    · intro h Z
      let Z' : Over U := Over.mk (Z.hom ≫ Y.hom)
      let g : Z' ⟶ Y := Over.homMk Z.hom (by
        dsimp [Z']
        rfl)
      let W : Over Y := Over.mk g
      have hW := h W
      change Subsingleton ((F i).obj.obj (op Z.left)) at hW
      exact hW
    · intro h W
      let Z : Over Y.left := Over.mk W.hom.left
      have hZ := h Z
      change Subsingleton ((F i).obj.obj (op W.left.left)) at hZ
      exact hZ
  have hsupp :
      supportOver (fun i ↦ (F i).over U) a.Y = supportOver F a.Y.left := by
    ext i
    rw [mem_supportOver_iff, mem_supportOver_iff]
    exact not_congr (htriv i a.Y)
  rw [hsupp]
  exact hT ⟨a.Y.left, a.f.left, ha⟩

end RingFamily

/-- A specified product decomposition of a commutative-ring-valued sheaf whose family of
factors is locally finite on the site. -/
@[stacks 0FPG "locally finite product decomposition of a ring sheaf",
  stacks 0FPY "locally finite product decomposition of a ring sheaf"]
structure LocallyFiniteProduct
    (O : Sheaf J CommRingCat.{w}) (ι : Type uι) [Small.{w} ι] where
  /-- The indexed family of factor sheaves. -/
  factor : ι → Sheaf J CommRingCat.{w}
  /-- The specified identification of the original sheaf with the categorical product of the
  factor sheaves. -/
  productIso : O ≅ ∏ᶜ factor
  /-- The factor family is locally finite. -/
  localFinite : RingFamily.IsLocallyFinite factor

namespace LocallyFiniteProduct

variable {ι : Type uι} [Small.{w} ι]
variable {O : Sheaf J CommRingCat.{w}}

/-- The projection from a locally finite product decomposition to one of its factor sheaves. -/
def π (D : LocallyFiniteProduct O ι) (i : ι) : O ⟶ D.factor i :=
  D.productIso.hom ≫ Limits.Pi.π D.factor i

/-- The projection of a locally finite product is the product isomorphism followed by the
categorical product projection. -/
@[simp]
theorem π_eq (D : LocallyFiniteProduct O ι) (i : ι) :
    D.π i = D.productIso.hom ≫ Limits.Pi.π D.factor i := rfl

/-- Extract a cover on whose members only finitely many factors of a locally finite product are
nontrivial. -/
theorem exists_cover (D : LocallyFiniteProduct O ι) (U : C) :
    ∃ T : J.Cover U, ∀ a : T.Arrow,
      (RingFamily.supportOver D.factor a.Y).Finite := D.localFinite U

/-- Reindex a locally finite product decomposition by an equivalence of index types. -/
def reindex {κ : Type uκ} [Small.{w} κ]
    (D : LocallyFiniteProduct O ι) (e : κ ≃ ι) :
    LocallyFiniteProduct O κ where
  factor := D.factor ∘ e
  productIso := D.productIso ≪≫ (Limits.Pi.reindex e D.factor).symm
  localFinite := D.localFinite.reindex e

/-- Reindexing a locally finite product carries each projection to the corresponding original
projection. -/
@[simp]
theorem reindex_π {κ : Type uκ} [Small.{w} κ]
    (D : LocallyFiniteProduct O ι) (e : κ ≃ ι) (k : κ) :
    (D.reindex e).π k = D.π (e k) := by
  simpa [π, reindex, Category.assoc] using
    congrArg (fun f ↦ D.productIso.hom ≫ f) (Limits.Pi.reindex_inv_π e D.factor k)

end LocallyFiniteProduct

end CategoryTheory.Sheaf
