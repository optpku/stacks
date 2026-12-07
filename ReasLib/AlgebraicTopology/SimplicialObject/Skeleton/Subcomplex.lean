module

public import ReasLib.AlgebraicTopology.SimplicialObject.Skeleton.Dimension
public import ReasLib.AlgebraicTopology.SimplicialSet.Skeleton
public import ReasLib.AlgebraicTopology.SimplicialSet.Subcomplex.Range

/-!
@stack 018P

# The simplicial skeleton as a generated subcomplex

For simplicial sets, the counit of the skeleton/truncation adjunction is a monomorphism whose
range is the subcomplex generated in degrees at most the truncation bound. This supplies the
canonical isomorphism anticipated by the simplicial-set skeleton API.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

universe u

namespace SSet

namespace skeleton

/-- A simplicial map carries the subcomplex generated in degrees below `n` into the corresponding
generated subcomplex of its target. -/
@[stacks 018P "functoriality of the generated skeleton subcomplex"]
theorem map_range_le (n : ℕ) {U V : SSet.{u}} (f : U ⟶ V) :
    Subcomplex.range ((U.skeleton n).ι ≫ f) ≤ V.skeleton n := by
  rw [← Subcomplex.image_eq_range, Subcomplex.image_le_iff]
  change (⨆ (i : Fin n) (x : U.nonDegenerate i), Subcomplex.ofSimplex x.1) ≤ _
  simp only [iSup_le_iff, Subcomplex.ofSimplex_le_iff]
  intro i x
  exact V.mem_skeleton (f.app _ x.1) i.isLt

/-- The restriction of a simplicial map to the subcomplexes generated in degrees below `n`. -/
@[stacks 018P "map on generated skeleton subcomplexes"]
def map (n : ℕ) {U V : SSet.{u}} (f : U ⟶ V) :
    (U.skeleton n : SSet.{u}) ⟶ (V.skeleton n : SSet.{u}) :=
  Subcomplex.lift ((U.skeleton n).ι ≫ f) (map_range_le n f)

/-- Restricting a simplicial map and then including it into the target recovers its restriction
along the source inclusion. -/
@[reassoc, stacks 018P "generated skeleton map followed by inclusion"]
theorem map_comp_ι (n : ℕ) {U V : SSet.{u}} (f : U ⟶ V) :
    map n f ≫ (V.skeleton n).ι = (U.skeleton n).ι ≫ f := by
  exact Subcomplex.lift_ι _ _

/-- Restriction to generated skeleton subcomplexes preserves identity morphisms. -/
@[stacks 018P "generated skeleton map identity law"]
theorem map_id (n : ℕ) (U : SSet.{u}) :
    map n (𝟙 U) = 𝟙 (U.skeleton n : SSet.{u}) := by
  apply (cancel_mono (U.skeleton n).ι).1
  simp [map_comp_ι]

/-- Restriction to generated skeleton subcomplexes preserves composition. -/
@[stacks 018P "generated skeleton map composition law"]
theorem map_comp (n : ℕ) {U V W : SSet.{u}} (f : U ⟶ V) (g : V ⟶ W) :
    map n (f ≫ g) = map n f ≫ map n g := by
  apply (cancel_mono (W.skeleton n).ι).1
  rw [map_comp_ι n (f ≫ g)]
  have h₁ := congrArg (fun k => k ≫ g) (map_comp_ι n f)
  have h₂ := congrArg (fun k => map n f ≫ k) (map_comp_ι n g)
  simpa only [Category.assoc] using h₁.symm.trans h₂.symm

/-- The endofunctor sending a simplicial set to its subcomplex generated in degrees below `n`. -/
@[stacks 018P "generated skeleton subcomplex endofunctor"]
def functor (n : ℕ) : SSet.{u} ⥤ SSet.{u} where
  obj U := (U.skeleton n : SSet.{u})
  map f := skeleton.map n f
  map_id U := skeleton.map_id n U
  map_comp f g := skeleton.map_comp n f g

/-- The natural inclusion of the generated skeleton subcomplex into the ambient simplicial set. -/
@[stacks 018P "natural inclusion of generated skeleton subcomplexes"]
def ι (n : ℕ) : functor n ⟶ 𝟭 (SSet.{u}) where
  app U := (U.skeleton n).ι
  naturality := fun {_ _} f ↦ skeleton.map_comp_ι n f

namespace ι

/-- The component of the natural generated-skeleton inclusion is the subcomplex inclusion. -/
@[simp, stacks 018P "component of the generated skeleton inclusion"]
theorem app (n : ℕ) (U : SSet.{u}) :
    (ι n).app U = (U.skeleton n).ι := rfl

end ι

end skeleton

/-- In degrees retained by truncation, the skeleton counit is an isomorphism. -/
theorem skAdj.counit.isIso_app_of_le (n : ℕ) (U : SSet.{u}) {i : ℕ} (hi : i ≤ n) :
    IsIso (((skAdj n).counit.app U).app (op ⦋i⦌)) := by
  exact inferInstanceAs (IsIso
    (((truncation n).map ((skAdj n).counit.app U)).app (op ⟨⦋i⦌, hi⟩)))

/-- The pointwise Kan-extension colimit bounds the dimension of a nondegenerate simplex.
This argument uses the colimit itself, independently of the skeleton dimension instances. -/
private theorem sk_nonDegenerate_dim_le (n : ℕ) (U : SSet.{u}) {m : ℕ}
    (x : ((sk n).obj U).nonDegenerate m) : m ≤ n := by
  let L := (SimplexCategory.Truncated.inclusion n).op
  let F := (truncation n).obj U
  letI : L.HasPointwiseLeftKanExtension F := fun Y ↦
    CategoryTheory.Limits.Types.hasColimit _
  let E : Functor.LeftExtension L F :=
    .mk _ (L.leftKanExtensionUnit F)
  have hE : E.IsPointwiseLeftKanExtension :=
    Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit L F
  obtain ⟨j, y, hy⟩ := CategoryTheory.Limits.Types.jointly_surjective_of_isColimit
    (hE (op ⦋m⦌)) x.1
  change ((sk n).obj U).map j.hom ((L.leftKanExtensionUnit F).app j.left y) = x.1 at hy
  haveI := ((sk n).obj U).mono_of_nonDegenerate x j.hom.unop
    ((L.leftKanExtensionUnit F).app j.left y) hy
  exact (SimplexCategory.len_le_of_mono j.hom.unop).trans j.left.unop.property

/-- The skeleton counit preserves nondegenerate simplices. -/
theorem skAdj.counit.preservesNondegenerate (n : ℕ) (U : SSet.{u}) :
    ∀ ⦃i : ℕ⦄ (x : ((sk n).obj U).nonDegenerate i),
      ((skAdj n).counit.app U).app (op ⦋i⦌) x.1 ∈ U.nonDegenerate i := by
  intro i x
  have hi := sk_nonDegenerate_dim_le n U x
  letI := skAdj.counit.isIso_app_of_le n U hi
  change ((skAdj n).counit.app U).app _ x.1 ∉ U.degenerate i
  rintro ⟨j, hj, φ, y, hy⟩
  letI := skAdj.counit.isIso_app_of_le n U ((Nat.le_of_lt hj).trans hi)
  obtain ⟨z, hz⟩ := surjective_of_epi (((skAdj n).counit.app U).app (op ⦋j⦌)) y
  apply x.2
  refine ⟨j, hj, φ, z, ?_⟩
  apply injective_of_mono (((skAdj n).counit.app U).app (op ⦋i⦌))
  rw [NatTrans.naturality_apply, hz]
  exact hy

/-- The counit from the simplicial `n`-skeleton is a monomorphism of simplicial sets. -/
@[stacks 018P "the simplicial-set skeleton counit is a monomorphism"]
instance skAdj.counit.mono (n : ℕ) (U : SSet.{u}) :
    Mono ((skAdj n).counit.app U) := by
  let ε : (sk n).obj U ⟶ U := (skAdj n).counit.app U
  change Mono ε
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨m⟩⟩
  apply (mono_iff_injective _).2
  intro x y hxy
  obtain ⟨i, φ, hφ, a, rfl⟩ := ((sk n).obj U).exists_nonDegenerate x
  obtain ⟨j, ψ, hψ, b, rfl⟩ := ((sk n).obj U).exists_nonDegenerate y
  letI : Epi φ := hφ
  letI : Epi ψ := hψ
  let a' : U.nonDegenerate i :=
    ⟨ε.app _ a.1, skAdj.counit.preservesNondegenerate n U a⟩
  let b' : U.nonDegenerate j :=
    ⟨ε.app _ b.1, skAdj.counit.preservesNondegenerate n U b⟩
  have h : U.map φ.op a'.1 = U.map ψ.op b'.1 :=
    (ConcreteCategory.congr_hom (ε.naturality φ.op) a.1).symm.trans
      (hxy.trans (ConcreteCategory.congr_hom (ε.naturality ψ.op) b.1))
  have hij := U.unique_nonDegenerate_dim _ φ a' rfl ψ b' h
  subst j
  have hab := U.unique_nonDegenerate_simplex _ φ a' rfl ψ b' h
  have hφψ := U.unique_nonDegenerate_map _ φ a' rfl ψ b' h
  letI : IsIso (ε.app (op ⦋i⦌)) :=
    skAdj.counit.isIso_app_of_le n U (sk_nonDegenerate_dim_le n U a)
  have hab' : a = b := Subtype.ext
    (injective_of_mono (ε.app (op ⦋i⦌)) (congrArg Subtype.val hab))
  simp only [hab', hφψ]

/-- The range of the skeleton counit is the subcomplex generated by simplices in degrees at most
`n`. -/
@[stacks 018P "range of the simplicial-set skeleton counit"]
theorem skAdj.counit.range (n : ℕ) (U : SSet.{u}) :
    Subcomplex.range ((skAdj n).counit.app U) = U.skeleton (n + 1) := by
  apply le_antisymm
  · rintro ⟨⟨m⟩⟩ x ⟨y, rfl⟩
    obtain ⟨i, φ, _, z, rfl⟩ := ((sk n).obj U).exists_nonDegenerate y
    rw [NatTrans.naturality_apply]
    exact (U.skeleton (n + 1)).map φ.op
      (U.mem_skeleton _ (Nat.lt_succ_of_le (sk_nonDegenerate_dim_le n U z)))
  · change (⨆ (i : Fin (n + 1)) (x : U.nonDegenerate i), Subcomplex.ofSimplex x.1) ≤ _
    simp only [iSup_le_iff, Subcomplex.ofSimplex_le_iff]
    intro i x
    letI := skAdj.counit.isIso_app_of_le n U (Nat.le_of_lt_succ i.isLt)
    exact surjective_of_epi (((skAdj n).counit.app U).app (op ⦋(i : ℕ)⦌)) x.1

/-- The canonical isomorphism from the simplicial `n`-skeleton to the range of its counit. -/
@[stacks 018P "the skeleton counit identifies its source with its range"]
noncomputable def skAdj.counit.rangeIso (n : ℕ) (U : SSet.{u}) :
    (sk n).obj U ≅ (Subcomplex.range ((skAdj n).counit.app U) : SSet) :=
  Subcomplex.toRange.iso ((skAdj n).counit.app U)

/-- The hom of the canonical range isomorphism followed by the range inclusion is the
skeleton counit. -/
@[reassoc, stacks 018P "canonical range comparison over the ambient simplicial set"]
theorem skAdj.counit.rangeIso.hom_comp_ι (n : ℕ) (U : SSet.{u}) :
    (skAdj.counit.rangeIso n U).hom ≫
      (Subcomplex.range ((skAdj n).counit.app U)).ι =
        (skAdj n).counit.app U := by
  exact Subcomplex.toRange.iso.hom_comp_ι _

/-- The inverse range comparison followed by the skeleton counit is the range inclusion. -/
@[reassoc, stacks 018P "inverse range comparison over the ambient simplicial set"]
theorem skAdj.counit.rangeIso.inv_comp_counit (n : ℕ) (U : SSet.{u}) :
    (skAdj.counit.rangeIso n U).inv ≫ (skAdj n).counit.app U =
      (Subcomplex.range ((skAdj n).counit.app U)).ι := by
  exact Subcomplex.toRange.iso.inv_comp _

/-- The canonical isomorphism from the simplicial `n`-skeleton to the subcomplex of `U`
generated by simplices in degrees at most `n`, given an explicit range identification. -/
@[stacks 018P "skeleton comparison from an explicit range identification"]
noncomputable def skAdj.counit.isoOfRange (n : ℕ) (U : SSet.{u})
    (h : Subcomplex.range ((skAdj n).counit.app U) = U.skeleton (n + 1)) :
    (sk n).obj U ≅ (U.skeleton (n + 1) : SSet) :=
  skAdj.counit.rangeIso n U ≪≫ Subcomplex.eqToIso h

/-- The explicit-range skeleton comparison identifies the subcomplex inclusion with the counit. -/
@[reassoc, stacks 018P "explicit-range skeleton comparison over the ambient simplicial set"]
theorem skAdj.counit.isoOfRange.hom_comp_ι (n : ℕ) (U : SSet.{u})
    (h : Subcomplex.range ((skAdj n).counit.app U) = U.skeleton (n + 1)) :
    (skAdj.counit.isoOfRange n U h).hom ≫ (U.skeleton (n + 1)).ι =
      (skAdj n).counit.app U := by
  change (skAdj.counit.rangeIso n U).hom ≫
    (Subcomplex.range ((skAdj n).counit.app U)).ι = _
  exact skAdj.counit.rangeIso.hom_comp_ι n U

/-- The inverse of the explicit-range comparison followed by the counit is the generated
subcomplex inclusion. -/
@[reassoc, stacks 018P "inverse explicit-range skeleton comparison"]
theorem skAdj.counit.isoOfRange.inv_comp_counit (n : ℕ) (U : SSet.{u})
    (h : Subcomplex.range ((skAdj n).counit.app U) = U.skeleton (n + 1)) :
    (skAdj.counit.isoOfRange n U h).inv ≫ (skAdj n).counit.app U =
      (U.skeleton (n + 1)).ι := by
  calc
    _ = (skAdj.counit.isoOfRange n U h).inv ≫
        ((skAdj.counit.isoOfRange n U h).hom ≫ (U.skeleton (n + 1)).ι) := by
      exact congrArg (fun k ↦ (skAdj.counit.isoOfRange n U h).inv ≫ k)
        (skAdj.counit.isoOfRange.hom_comp_ι n U h).symm
    _ = _ := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The explicit-range skeleton comparisons are natural once range identifications for the two
objects are supplied. -/
@[stacks 018P "naturality of explicit-range skeleton comparisons"]
theorem skAdj.counit.isoOfRange.naturality (n : ℕ) {U V : SSet.{u}} (f : U ⟶ V)
    (hU : Subcomplex.range ((skAdj n).counit.app U) = U.skeleton (n + 1))
    (hV : Subcomplex.range ((skAdj n).counit.app V) = V.skeleton (n + 1)) :
    (sk n).map f ≫ (skAdj.counit.isoOfRange n V hV).hom =
      (skAdj.counit.isoOfRange n U hU).hom ≫ skeleton.map (n + 1) f := by
  apply (cancel_mono (V.skeleton (n + 1)).ι).1
  rw [Category.assoc, skAdj.counit.isoOfRange.hom_comp_ι,
    Category.assoc, skeleton.map_comp_ι, ← Category.assoc,
    skAdj.counit.isoOfRange.hom_comp_ι]
  exact (skAdj n).counit.naturality f

/-- The inverse explicit-range skeleton comparisons satisfy the symmetric naturality formula. -/
@[stacks 018P "inverse naturality of explicit-range skeleton comparisons"]
theorem skAdj.counit.isoOfRange.inv_naturality (n : ℕ) {U V : SSet.{u}} (f : U ⟶ V)
    (hU : Subcomplex.range ((skAdj n).counit.app U) = U.skeleton (n + 1))
    (hV : Subcomplex.range ((skAdj n).counit.app V) = V.skeleton (n + 1)) :
    skeleton.map (n + 1) f ≫ (skAdj.counit.isoOfRange n V hV).inv =
      (skAdj.counit.isoOfRange n U hU).inv ≫ (sk n).map f := by
  apply (cancel_mono ((skAdj n).counit.app V)).1
  rw [Category.assoc, skAdj.counit.isoOfRange.inv_comp_counit,
    Category.assoc, (skAdj n).counit.naturality f, ← Category.assoc,
    skAdj.counit.isoOfRange.inv_comp_counit]
  exact skeleton.map_comp_ι (n + 1) f

namespace skeleton

/-- The canonical objectwise comparison from the simplicial skeleton to the generated subcomplex.
The range equality is supplied by the canonical `skAdj.counit.range` theorem. -/
@[stacks 018P "canonical objectwise skeleton-generated comparison"]
noncomputable def isoApp (n : ℕ) (U : SSet.{u}) :
    (sk n).obj U ≅ (functor (n + 1)).obj U :=
  skAdj.counit.isoOfRange n U (skAdj.counit.range n U)

namespace isoApp

/-- The canonical objectwise skeleton-generated comparison is natural in the simplicial set. -/
@[stacks 018P "naturality of the canonical skeleton-generated comparison"]
theorem naturality (n : ℕ) {U V : SSet.{u}} (f : U ⟶ V) :
    (sk n).map f ≫ (isoApp n V).hom = (isoApp n U).hom ≫ skeleton.map (n + 1) f := by
  exact skAdj.counit.isoOfRange.naturality n f (skAdj.counit.range n U)
    (skAdj.counit.range n V)

/-- The canonical objectwise comparison followed by the generated inclusion is the skeleton
counit. -/
@[reassoc, stacks 018P "canonical skeleton comparison over the ambient object"]
theorem hom_comp_ι (n : ℕ) (U : SSet.{u}) :
    (isoApp n U).hom ≫ (U.skeleton (n + 1)).ι = (skAdj n).counit.app U := by
  exact skAdj.counit.isoOfRange.hom_comp_ι n U (skAdj.counit.range n U)

/-- The inverse canonical comparison followed by the skeleton counit is the generated inclusion. -/
@[reassoc, stacks 018P "inverse canonical skeleton comparison"]
theorem inv_comp_counit (n : ℕ) (U : SSet.{u}) :
    (isoApp n U).inv ≫ (skAdj n).counit.app U = (U.skeleton (n + 1)).ι := by
  exact skAdj.counit.isoOfRange.inv_comp_counit n U (skAdj.counit.range n U)

end isoApp

/-- The canonical natural isomorphism from Mathlib's simplicial skeleton to the generated-
subcomplex endofunctor. -/
@[stacks 018P "simplicial skeleton as the generated-subcomplex endofunctor"]
noncomputable def iso (n : ℕ) : sk n ≅ functor (n + 1) :=
  NatIso.ofComponents (fun U ↦ isoApp n U) (fun f ↦ isoApp.naturality n f)

namespace iso

/-- The forward component of the canonical natural skeleton comparison. -/
@[simp, stacks 018P "forward component of the canonical skeleton comparison"]
theorem hom_app (n : ℕ) (U : SSet.{u}) :
    (iso n).hom.app U = (isoApp n U).hom := rfl

/-- The inverse component of the canonical natural skeleton comparison. -/
@[simp, stacks 018P "inverse component of the canonical skeleton comparison"]
theorem inv_app (n : ℕ) (U : SSet.{u}) :
    (iso n).inv.app U = (isoApp n U).inv := rfl

/-- The canonical natural comparison followed by the generated inclusion is the skeleton counit. -/
@[reassoc, stacks 018P "natural skeleton comparison over the identity functor"]
theorem hom_ι (n : ℕ) :
    (iso n).hom ≫ skeleton.ι (n + 1) = (skAdj n).counit := by
  apply NatTrans.ext
  funext U
  simpa [CategoryTheory.NatTrans.comp_app] using isoApp.hom_comp_ι n U

/-- The inverse canonical natural comparison followed by the skeleton counit is the natural
generated-subcomplex inclusion. -/
@[reassoc, stacks 018P "inverse natural skeleton comparison over the identity functor"]
theorem inv_counit (n : ℕ) :
    (iso n).inv ≫ (skAdj n).counit = skeleton.ι (n + 1) := by
  apply NatTrans.ext
  funext U
  simpa [CategoryTheory.NatTrans.comp_app] using isoApp.inv_comp_counit n U

end iso

end skeleton

end SSet
