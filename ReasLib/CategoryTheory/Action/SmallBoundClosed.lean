module

public import ReasLib.CategoryTheory.Action.Size
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.Countable
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Limits

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Cardinal

namespace Action

/-- A small object property of `G`-sets containing the left-regular object and, up to
isomorphism, every `G`-set of size at most `bound (size S)` for each member `S`. Its full
subcategory has countable limits and colimits whose canonical comparisons with the ambient
category are isomorphisms. -/
structure IsSmallBoundClosed.{u} {G : Type u} [Group G]
    (P : ObjectProperty (Action (Type u) G)) : Prop where
  /-- The objects satisfying `P` form a `u`-small set. -/
  small : ObjectProperty.Small.{u} P
  /-- The left-regular `G`-set lies in `P`. -/
  contains_leftRegular : P (leftRegular G)
  /-- If `P S` and `T.size ≤ bound S.size`, then `T` is isomorphic to a member of `P`. -/
  isoClosure_of_size_le_bound {S T : Action (Type u) G} :
    P S → T.size ≤ bound S.size → P.isoClosure T
  /-- Every countable diagram in the full subcategory has a limit. -/
  hasLimit {J : Type} [SmallCategory J] [CountableCategory J]
    (F : J ⥤ P.FullSubcategory) : HasLimit F
  /-- The canonical comparison of countable limits is an isomorphism when both limits exist. -/
  isIso_limit_post {J : Type} [SmallCategory J] [CountableCategory J]
    (F : J ⥤ P.FullSubcategory) [HasLimit F] [HasLimit (F ⋙ P.ι)] :
    IsIso (limit.post F P.ι)
  /-- Every countable diagram in the full subcategory has a colimit. -/
  hasColimit {J : Type} [SmallCategory J] [CountableCategory J]
    (F : J ⥤ P.FullSubcategory) : HasColimit F
  /-- The canonical comparison of countable colimits is an isomorphism when both exist. -/
  isIso_colimit_post {J : Type} [SmallCategory J] [CountableCategory J]
    (F : J ⥤ P.FullSubcategory) [HasColimit F] [HasColimit (F ⋙ P.ι)] :
    IsIso (colimit.post F P.ι)

/-- An object property is small bound-closed when it is small, contains the left-regular
action, is closed up to isomorphism under the cardinal bound, and has countable limits and
colimits whose canonical ambient comparison morphisms are isomorphisms. -/
def isSmallBoundClosed {G : Type u} [Group G]
    {P : ObjectProperty (Action (Type u) G)}
    (small : ObjectProperty.Small.{u} P)
    (contains_leftRegular : P (leftRegular G))
    (isoClosure_of_size_le_bound : ∀ {S T : Action (Type u) G},
      P S → T.size ≤ bound S.size → P.isoClosure T)
    (hasLimit : ∀ {J : Type} [SmallCategory J] [CountableCategory J],
      (F : J ⥤ P.FullSubcategory) → HasLimit F)
    (isIso_limit_post : ∀ {J : Type} [SmallCategory J] [CountableCategory J]
      (F : J ⥤ P.FullSubcategory) [HasLimit F] [HasLimit (F ⋙ P.ι)],
      IsIso (limit.post F P.ι))
    (hasColimit : ∀ {J : Type} [SmallCategory J] [CountableCategory J],
      (F : J ⥤ P.FullSubcategory) → HasColimit F)
    (isIso_colimit_post : ∀ {J : Type} [SmallCategory J] [CountableCategory J]
      (F : J ⥤ P.FullSubcategory) [HasColimit F] [HasColimit (F ⋙ P.ι)],
      IsIso (colimit.post F P.ι)) :
    IsSmallBoundClosed P :=
  { small
    contains_leftRegular
    isoClosure_of_size_le_bound
    hasLimit
    isIso_limit_post
    hasColimit
    isIso_colimit_post }

universe u

variable {G : Type u} [Group G]

/-- A `G`-set of size at most `bound (size S)` for a member `S` of a small bound-closed
property is isomorphic to a member of that property. -/
theorem exists_iso_of_size_le_bound {P : ObjectProperty (Action (Type u) G)}
    (h : IsSmallBoundClosed P) {S T : Action (Type u) G} (hS : P S)
    (hT : T.size ≤ bound S.size) :
    ∃ S' : Action (Type u) G, P S' ∧ Nonempty (T ≅ S') := by
  obtain ⟨S', hS', e⟩ := h.isoClosure_of_size_le_bound hS hT
  exact ⟨S', hS', e⟩

/-- `G`-sets of size at most `bound (size S)` lie in the isomorphism closure of `P`. -/
theorem sizeLE_bound_le_isoClosure {P : ObjectProperty (Action (Type u) G)}
    (h : IsSmallBoundClosed P) {S : Action (Type u) G} (hS : P S) :
    sizeLE (bound S.size) ≤ P.isoClosure :=
  fun _ hT ↦ h.isoClosure_of_size_le_bound hS hT

/-- Countable limits exist in the full subcategory of a small bound-closed property. -/
theorem hasLimit {P : ObjectProperty (Action (Type u) G)} (h : IsSmallBoundClosed P)
    {J : Type} [SmallCategory J] [CountableCategory J] (F : J ⥤ P.FullSubcategory) :
    HasLimit F :=
  h.hasLimit F

/-- The canonical comparison `limit.post F P.ι` is an isomorphism whenever both countable
limits exist for a small bound-closed property. -/
theorem isIso_limit_post {P : ObjectProperty (Action (Type u) G)} (h : IsSmallBoundClosed P)
    {J : Type} [SmallCategory J] [CountableCategory J] (F : J ⥤ P.FullSubcategory)
    [HasLimit F] [HasLimit (F ⋙ P.ι)] : IsIso (limit.post F P.ι) :=
  h.isIso_limit_post F

/-- Countable colimits exist in the full subcategory of a small bound-closed property. -/
theorem hasColimit {P : ObjectProperty (Action (Type u) G)} (h : IsSmallBoundClosed P)
    {J : Type} [SmallCategory J] [CountableCategory J] (F : J ⥤ P.FullSubcategory) :
    HasColimit F :=
  h.hasColimit F

/-- The canonical comparison `colimit.post F P.ι` is an isomorphism whenever both countable
colimits exist for a small bound-closed property. -/
theorem isIso_colimit_post {P : ObjectProperty (Action (Type u) G)} (h : IsSmallBoundClosed P)
    {J : Type} [SmallCategory J] [CountableCategory J] (F : J ⥤ P.FullSubcategory)
    [HasColimit F] [HasColimit (F ⋙ P.ι)] : IsIso (colimit.post F P.ι) :=
  h.isIso_colimit_post F

/-- Bounded actions admit a small family of representatives on subsets of `κ.out`. -/
private theorem smallBoundClosed_exists_small_representatives (κ : Cardinal.{u}) :
    ∃ Q : ObjectProperty (Action (Type u) G), ObjectProperty.Small.{u} Q ∧
      Q ≤ sizeLE κ ∧ sizeLE κ ≤ Q.isoClosure := by
  classical
  let A := Σ X : Set κ.out, G →* End (X : Type u)
  let R : A → Action (Type u) G := fun a ↦ ⟨a.1, a.2⟩
  let Q := ObjectProperty.ofObj R ⊓ sizeLE κ
  refine ⟨Q, inferInstance, inf_le_right, ?_⟩
  intro T hT
  have hc : #T.V ≤ #κ.out := by
    simpa using (mk_le_size T).trans hT
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 hc
  let e : T.V ≃ Set.range f := Equiv.ofInjective f f.injective
  let ρ : G →* End (Set.range f : Type u) :=
    { toFun := fun g ↦ ↾fun x ↦ e (T.ρ g (e.symm x))
      map_one' := by
        apply ConcreteCategory.ext_apply
        intro x
        change e (T.ρ 1 (e.symm x)) = x
        rw [map_one]
        exact e.apply_symm_apply x
      map_mul' := fun g h ↦ by
        apply ConcreteCategory.ext_apply
        intro x
        change e (T.ρ (g * h) (e.symm x)) =
          e (T.ρ g (e.symm (e (T.ρ h (e.symm x)))))
        rw [e.symm_apply_apply, map_mul]
        rfl }
  let a : A := ⟨Set.range f, ρ⟩
  let i : T ≅ R a := Action.mkIso e.toIso (fun g ↦ by
    apply ConcreteCategory.ext_apply
    intro x
    change e (T.ρ g x) = e (T.ρ g (e.symm (e x)))
    rw [e.symm_apply_apply])
  refine ⟨R a, ⟨⟨a⟩, ?_⟩, ⟨i⟩⟩
  change (R a).size ≤ κ
  rw [← size_eq_of_iso i]
  exact hT

/-- A countable limit stays below a bound fixed by countable exponentiation. -/
private theorem smallBoundClosed_size_limit {κ : Cardinal.{u}}
    (hκ : ℵ₀ ⊔ #G ≤ κ) (hpow : κ ^ ℵ₀ = κ)
    {J : Type} [SmallCategory J] [CountableCategory J]
    (F : J ⥤ Action (Type u) G) (hF : ∀ j, (F.obj j).size ≤ κ) :
    (limit F).size ≤ κ := by
  let K := F ⋙ forget (Type u) G
  have he : (limit F).V ≃ K.sections :=
    (preservesLimitIso (forget (Type u) G) F).toEquiv.trans (Types.limitEquivSections K)
  apply sup_le hκ
  calc
    #(limit F).V = #K.sections := Cardinal.mk_congr he
    _ ≤ #(∀ j, K.obj j) := Cardinal.mk_subtype_le _
    _ = Cardinal.prod (fun j ↦ #(K.obj j)) := Cardinal.mk_pi _
    _ ≤ Cardinal.prod (fun _ : J ↦ κ) :=
      Cardinal.prod_le_prod _ _ (fun j ↦ (mk_le_size (F.obj j)).trans (hF j))
    _ = κ ^ Cardinal.lift.{u} #J := by simp [Cardinal.prod_const]
    _ ≤ κ ^ ℵ₀ := Cardinal.power_le_power_left
      (ne_of_gt ((Cardinal.aleph0_pos).trans_le (le_sup_left.trans hκ)))
      (by simpa using Cardinal.lift_le.2 (Cardinal.mk_le_aleph0 (α := J)))
    _ = κ := hpow

/-- A countable colimit stays below every infinite bound on the diagram. -/
private theorem smallBoundClosed_size_colimit {κ : Cardinal.{u}}
    (hκ : ℵ₀ ⊔ #G ≤ κ)
    {J : Type} [SmallCategory J] [CountableCategory J]
    (F : J ⥤ Action (Type u) G) (hF : ∀ j, (F.obj j).size ≤ κ) :
    (colimit F).size ≤ κ := by
  let K := F ⋙ forget (Type u) G
  have he : (colimit F).V ≃ K.ColimitType :=
    (preservesColimitIso (forget (Type u) G) F).toEquiv.trans
      (Types.colimitEquivColimitType K)
  apply sup_le hκ
  calc
    #(colimit F).V = #K.ColimitType := Cardinal.mk_congr he
    _ ≤ #(Σ j, K.obj j) := Cardinal.mk_quot_le
    _ = Cardinal.sum (fun j ↦ #(K.obj j)) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : J ↦ κ) :=
      Cardinal.sum_le_sum _ _ (fun j ↦ (mk_le_size (F.obj j)).trans (hF j))
    _ = Cardinal.lift.{u} #J * κ := by simp [Cardinal.sum_const]
    _ ≤ ℵ₀ * κ := mul_le_mul_left (by
      simpa using Cardinal.lift_le.2 (Cardinal.mk_le_aleph0 (α := J))) κ
    _ = κ := Cardinal.aleph0_mul_eq (le_sup_left.trans hκ)

/-- Every family of `G`-sets is contained in a small bound-closed object property. -/
theorem exists_isSmallBoundClosed {G : Type u} [Group G] {ι : Type u}
    (S0 : ι → Action (Type u) G) :
    ∃ P : ObjectProperty (Action (Type u) G),
      IsSmallBoundClosed P ∧ ObjectProperty.ofObj S0 ≤ P := by
  classical
  let μ : Cardinal.{u} := ℵ₀ ⊔ #G ⊔ ⨆ i, (S0 i).size
  let κ := μ ^ ℵ₀
  have hμ : μ ≤ κ := Cardinal.self_le_power μ Cardinal.one_le_aleph0
  have hκ : ℵ₀ ⊔ #G ≤ κ := le_sup_left.trans hμ
  have hpow : κ ^ ℵ₀ = κ := by
    dsimp [κ]
    rw [← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
  have hS : ∀ i, (S0 i).size ≤ κ := fun i ↦
    (le_trans (le_ciSup Cardinal.bddAbove_of_small i) le_sup_right).trans hμ
  obtain ⟨Q, hQsmall, hQ, hrep⟩ := smallBoundClosed_exists_small_representatives (G := G) κ
  letI := hQsmall
  let P : ObjectProperty (Action (Type u) G) :=
    (Q ⊔ ObjectProperty.ofObj S0) ⊔ ObjectProperty.ofObj (fun _ : Unit ↦ leftRegular G)
  have hReg : (leftRegular G).size ≤ κ := by
    change ℵ₀ ⊔ #G ⊔ #G ≤ κ
    simpa only [sup_assoc, sup_idem] using hκ
  have hP : P ≤ sizeLE κ :=
    sup_le (sup_le hQ ((ObjectProperty.ofObj_le_iff S0 (sizeLE κ)).2 hS))
      ((ObjectProperty.ofObj_le_iff (fun _ : Unit ↦ leftRegular G) (sizeLE κ)).2
        (fun _ ↦ hReg))
  have hrepP : sizeLE κ ≤ P.isoClosure :=
    hrep.trans (ObjectProperty.monotone_isoClosure (le_sup_left.trans le_sup_left))
  have hlim {J : Type} [SmallCategory J] [CountableCategory J]
      (F : J ⥤ P.FullSubcategory) : HasLimit F ∧ PreservesLimit F P.ι := by
    obtain ⟨T, hT, ⟨e⟩⟩ := hrepP _ (smallBoundClosed_size_limit hκ hpow (F ⋙ P.ι)
      (fun j ↦ hP _ (F.obj j).property))
    letI : CreatesLimit F P.ι := createsLimitOfFullyFaithfulOfIso ⟨T, hT⟩ e.symm
    exact ⟨hasLimit_of_created F P.ι, inferInstance⟩
  have hcolim {J : Type} [SmallCategory J] [CountableCategory J]
      (F : J ⥤ P.FullSubcategory) : HasColimit F ∧ PreservesColimit F P.ι := by
    obtain ⟨T, hT, ⟨e⟩⟩ := hrepP _ (smallBoundClosed_size_colimit hκ (F ⋙ P.ι)
      (fun j ↦ hP _ (F.obj j).property))
    letI : CreatesColimit F P.ι := createsColimitOfFullyFaithfulOfIso ⟨T, hT⟩ e.symm
    exact ⟨hasColimit_of_created F P.ι, inferInstance⟩
  refine ⟨P, ?_, le_sup_of_le_left le_sup_right⟩
  refine
    { small := inferInstance
      contains_leftRegular := Or.inr ⟨()⟩
      isoClosure_of_size_le_bound := ?_
      hasLimit := ?_
      isIso_limit_post := ?_
      hasColimit := ?_
      isIso_colimit_post := ?_ }
  · intro S T hS hT
    apply hrepP T
    exact hT.trans ((Cardinal.power_le_power_right (hP S hS)).trans_eq hpow)
  · intro J _ _ F
    exact (hlim F).1
  · intro J _ _ F _ _
    letI := (hlim F).2
    infer_instance
  · intro J _ _ F
    exact (hcolim F).1
  · intro J _ _ F _ _
    letI := (hcolim F).2
    infer_instance

/-- A monomorphism into a member of a small bound-closed property has domain isomorphic
to a member of that property. -/
theorem isoClosure_of_mono {P : ObjectProperty (Action (Type u) G)} (hP : IsSmallBoundClosed P)
    {O U : Action (Type u) G} (hU : P U) (f : O ⟶ U) [Mono f] : P.isoClosure O := by
  apply hP.isoClosure_of_size_le_bound hU
  apply le_trans (show O.size ≤ U.size from ?_)
    (Cardinal.self_le_power U.size Cardinal.one_le_aleph0)
  unfold size
  exact sup_le_sup_left
    (Cardinal.mk_le_of_injective (CategoryTheory.injective_of_mono
      ((forget (Type u) G).map f))) _

/-- A stable subset of a member of a small bound-closed property is isomorphic to a
member of that property. -/
theorem isoClosure_of_stableSubset {P : ObjectProperty (Action (Type u) G)}
    (hP : IsSmallBoundClosed P) {U : Action (Type u) G} (hU : P U) (O : Set U.V)
    (hO : ∀ g : G, Set.MapsTo (fun x : U.V ↦ U.ρ g x) O O) :
    P.isoClosure (ofStableSubset U O hO) := by
  exact hP.isoClosure_of_size_le_bound hU
    ((size_ofStableSubset_le U O hO).trans
      (Cardinal.self_le_power U.size Cardinal.one_le_aleph0))

end Action
