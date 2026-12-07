module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DirectedAffine.Limit
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DirectedAffine.Comparison

/-!
# Fibre products along projections of directed affine limits

The tail diagrams `i' ↦ X_{i'} ×_{X_i} T` and the identification of
`X ×_{X_i} T` with their inverse limit.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open CategoryTheory.Limits (HasLimit Cone IsLimit)

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DirectedAffine

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable {S : Scheme.{u}} (D : OrderDual I ⥤ AlgebraicSpace S)
variable [∀ {i i' : I} (h : i ≤ i'), Affine (D.map (homOfLE h))]
variable (i : I) {T : AlgebraicSpace S} (g : T ⟶ D.obj (OrderDual.toDual i))

/-- Compatibility of a later-to-earlier transition with the two maps to the
base stage in the tail fibre-product diagram. -/
theorem pullbackTail_map_fst_w {j k : OrderDual (Tail i)} (f : j ⟶ k) :
    D.map (homOfLE j.2) ≫ 𝟙 (D.obj (OrderDual.toDual i)) =
      D.map (homOfLE (leOfHom f)) ≫ D.map (homOfLE k.2) := by
  exact (Category.comp_id _).trans
    (D.map_comp (homOfLE (leOfHom f) : OrderDual.toDual j.1 ⟶ OrderDual.toDual k.1)
      (homOfLE k.2))

/-- The identity on `T` is compatible with the two copies of `g` in the
defining squares of `pullbackTail`. -/
theorem pullbackTail_map_snd_w {j k : OrderDual (Tail i)} (f : j ⟶ k) :
    g ≫ 𝟙 (D.obj (OrderDual.toDual i)) = 𝟙 T ≫ g := by
  rw [Category.comp_id, Category.id_comp]

/-- The induced map `X_{j} ×_{X_i} T ⟶ X_{k} ×_{X_i} T` of a later-to-earlier
transition in the tail. -/
def pullbackTailMap {j k : OrderDual (Tail i)} (f : j ⟶ k) :
    Limits.pullback (D.map (homOfLE j.2)) g ⟶ Limits.pullback (D.map (homOfLE k.2)) g :=
  let e1 := pullbackTail_map_fst_w D i f
  let e2 := pullbackTail_map_snd_w D i g f
  CategoryTheory.Limits.pullback.map
    (D.map (homOfLE j.2)) g (D.map (homOfLE k.2)) g
    (D.map (homOfLE (leOfHom f))) (𝟙 T) (𝟙 (D.obj (OrderDual.toDual i))) e1 e2

/-- Identity morphisms of the tail fibre-product diagram are identity
morphisms of algebraic spaces. -/
theorem pullbackTailMap_id (j : OrderDual (Tail i)) :
    pullbackTailMap D i g (𝟙 j) = 𝟙 (Limits.pullback (D.map (homOfLE j.2)) g) := by
  apply Limits.pullback.hom_ext <;>
    simp [pullbackTailMap]

/-- Composition of morphisms of the tail fibre-product diagram is composition
of the induced maps of fibre products. -/
theorem pullbackTailMap_comp {j k l : OrderDual (Tail i)} (f : j ⟶ k) (h : k ⟶ l) :
    pullbackTailMap D i g (f ≫ h) = pullbackTailMap D i g f ≫ pullbackTailMap D i g h := by
  apply Limits.pullback.hom_ext
  · simp only [pullbackTailMap, Category.assoc, Limits.pullback.lift_fst,
      Limits.pullback.lift_fst_assoc]
    rw [← D.map_comp]
    rfl
  · simp [pullbackTailMap, Category.assoc]

/-- The directed diagram of fibre products `X_{i'} ×_{X_i} T` for `i' ≥ i`. -/
def pullbackTail : OrderDual (Tail i) ⥤ AlgebraicSpace S where
  obj j := Limits.pullback (D.map (homOfLE j.2)) g
  map f := pullbackTailMap D i g f
  map_id := pullbackTailMap_id D i g
  map_comp := pullbackTailMap_comp D i g

/-- The object of `pullbackTail` at a tail index is the fibre product of the
corresponding transition with `g`. -/
theorem pullbackTail_obj (j : Tail i) :
    (pullbackTail D i g).obj (OrderDual.toDual j) = Limits.pullback (D.map (homOfLE j.2)) g := rfl

/-- Transition maps of `pullbackTail` are the induced maps of fibre products. -/
theorem pullbackTail_map {j k : OrderDual (Tail i)} (f : j ⟶ k) :
    (pullbackTail D i g).map f = pullbackTailMap D i g f := rfl

/-- First projections of the tail diagram are natural. -/
@[reassoc (attr := simp)] theorem pullbackTailMap_fst
    {j k : OrderDual (Tail i)} (f : j ⟶ k) :
    pullbackTailMap D i g f ≫ Limits.pullback.fst (D.map (homOfLE k.2)) g =
      Limits.pullback.fst (D.map (homOfLE j.2)) g ≫ D.map (homOfLE (leOfHom f)) :=
  Limits.pullback.lift_fst _ _ _

/-- The projection to the fixed base-change object is preserved by transitions. -/
@[reassoc (attr := simp)] theorem pullbackTailMap_snd
    {j k : OrderDual (Tail i)} (f : j ⟶ k) :
    pullbackTailMap D i g f ≫ Limits.pullback.snd (D.map (homOfLE k.2)) g =
      Limits.pullback.snd (D.map (homOfLE j.2)) g := by
  simp [pullbackTailMap]

/-- A transition of the base-change diagram is the actual pullback of the
corresponding transition of the original diagram. -/
theorem pullbackTailMap_isPullback {j k : OrderDual (Tail i)} (f : j ⟶ k) :
    IsPullback (pullbackTailMap D i g f)
      (Limits.pullback.fst (D.map (homOfLE j.2)) g)
      (Limits.pullback.fst (D.map (homOfLE k.2)) g)
      (D.map (homOfLE (leOfHom f))) := by
  have ho : IsPullback
      (pullbackTailMap D i g f ≫ Limits.pullback.snd (D.map (homOfLE k.2)) g)
      (Limits.pullback.fst (D.map (homOfLE j.2)) g) g
      (D.map (homOfLE (leOfHom f)) ≫ D.map (homOfLE k.2)) := by
    rw [pullbackTailMap_snd, ← D.map_comp]
    exact (IsPullback.of_hasPullback (D.map (homOfLE j.2)) g).flip
  exact ho.of_right (pullbackTailMap_fst D i g f)
    (IsPullback.of_hasPullback (D.map (homOfLE k.2)) g).flip

/-- Affinity of a transition survives this base change, using the defining
affine-pullback field rather than an admitted stability theorem. -/
theorem affine_pullbackTailMap_of_affine {j k : OrderDual (Tail i)} (f : j ⟶ k)
    (hf : Affine (D.map (homOfLE (leOfHom f)))) : Affine (pullbackTailMap D i g f) where
  pullback_isAffine {Z} _ {Q} {a} {pZ} {pQ} h :=
    hf.pullback_isAffine (h.flip.paste_horiz (pullbackTailMap_isPullback D i g f).flip).flip

/-- Transition maps of the tail fibre-product diagram are affine. -/
instance affine_pullbackTail_map {j j' : Tail i} (h : j ≤ j') :
    Affine ((pullbackTail D i g).map (homOfLE h)) := by
  exact affine_pullbackTailMap_of_affine D i g (homOfLE h) inferInstance

/-- Compatibility of a limit projection with the transition to the base stage. -/
theorem pullbackCone_π_fst_w (j : OrderDual (Tail i)) :
    Limits.limit.π D (OrderDual.toDual i) ≫ 𝟙 (D.obj (OrderDual.toDual i)) =
      Limits.limit.π D (OrderDual.toDual j.1) ≫ D.map (homOfLE j.2) := by
  rw [Category.comp_id]
  exact (Limits.limit.w D (homOfLE j.2)).symm

/-- The identity on `T` is compatible with the two copies of `g` in the
defining squares of `pullbackCone`. -/
theorem pullbackCone_π_snd_w (j : OrderDual (Tail i)) :
    g ≫ 𝟙 (D.obj (OrderDual.toDual i)) = 𝟙 T ≫ g := by
  rw [Category.comp_id, Category.id_comp]

/-- The cone projection `X ×_{X_i} T ⟶ X_{i'} ×_{X_i} T`. -/
def pullbackCone_π_app (j : OrderDual (Tail i)) :
    Limits.pullback (Limits.limit.π D (OrderDual.toDual i)) g ⟶
      Limits.pullback (D.map (homOfLE j.2)) g :=
  let e1 := pullbackCone_π_fst_w D i j
  let e2 := pullbackCone_π_snd_w D i g j
  CategoryTheory.Limits.pullback.map
    (Limits.limit.π D (OrderDual.toDual i)) g (D.map (homOfLE j.2)) g
    (Limits.limit.π D (OrderDual.toDual j.1)) (𝟙 T) (𝟙 (D.obj (OrderDual.toDual i))) e1 e2

/-- Naturality of `pullbackCone_π_app`. -/
theorem pullbackCone_π_naturality ⦃j k : OrderDual (Tail i)⦄ (f : j ⟶ k) :
    ((Functor.const (OrderDual (Tail i))).obj
          (Limits.pullback (Limits.limit.π D (OrderDual.toDual i)) g)).map f ≫
        pullbackCone_π_app D i g k =
      pullbackCone_π_app D i g j ≫ pullbackTailMap D i g f := by
  change pullbackCone_π_app D i g k = pullbackCone_π_app D i g j ≫ pullbackTailMap D i g f
  apply Limits.pullback.hom_ext
  · simp only [pullbackCone_π_app, pullbackTailMap, Category.assoc,
      Limits.pullback.lift_fst, Limits.pullback.lift_fst_assoc]
    exact congrArg (fun h : Limits.limit D ⟶ D.obj (OrderDual.toDual k.1) =>
      Limits.pullback.fst (Limits.limit.π D (OrderDual.toDual i)) g ≫ h)
        (Limits.limit.w D (homOfLE (leOfHom f) : OrderDual.toDual j.1 ⟶ OrderDual.toDual k.1)).symm
  · simp [pullbackCone_π_app, pullbackTailMap, Category.assoc]

/-- The fibre product `X ×_{X_i} T` as a cone over the tail diagram
`i' ↦ X_{i'} ×_{X_i} T`. -/
def pullbackCone : Cone (pullbackTail D i g) where
  pt := Limits.pullback (Limits.limit.π D (OrderDual.toDual i)) g
  π :=
    { app := pullbackCone_π_app D i g
      naturality := pullbackCone_π_naturality D i g }

/-- A cofinal bound of the base stage and an arbitrary index, as a tail object. -/
def coneToD_bound (k : OrderDual I) : Tail i :=
  ⟨directedBound i (OrderDual.ofDual k), directedBound_le_left i (OrderDual.ofDual k)⟩

/-- The component at `k` of the cone from a tail fibre-product cone to `D`. -/
def coneToD_π_app (s : Cone (pullbackTail D i g)) (k : OrderDual I) : s.pt ⟶ D.obj k :=
  s.π.app (OrderDual.toDual (coneToD_bound i k)) ≫
    Limits.pullback.fst (D.map (homOfLE (coneToD_bound i k).2)) g ≫
      D.map (homOfLE (directedBound_le_right i (OrderDual.ofDual k)))

/-- Projections of a tail cone commute with every tail transition. -/
theorem coneToD_tail_w (s : Cone (pullbackTail D i g))
    {j k : OrderDual (Tail i)} (f : j ⟶ k) :
    (s.π.app j ≫ Limits.pullback.fst (D.map (homOfLE j.2)) g) ≫
        D.map (homOfLE (leOfHom f)) =
      s.π.app k ≫ Limits.pullback.fst (D.map (homOfLE k.2)) g := by
  rw [Category.assoc, ← pullbackTailMap_fst D i g f, ← Category.assoc]
  exact congrArg (fun h => h ≫ Limits.pullback.fst (D.map (homOfLE k.2)) g) (s.w f)

/-- Any sufficiently late tail index computes the extended cone component. -/
theorem coneToD_π_app_eq (s : Cone (pullbackTail D i g)) (k : OrderDual I)
    (j : Tail i) (hkj : OrderDual.ofDual k ≤ j.1) :
    coneToD_π_app D i g s k =
      s.π.app (OrderDual.toDual j) ≫ Limits.pullback.fst (D.map (homOfLE j.2)) g ≫
        D.map (homOfLE hkj) := by
  let a := coneToD_bound i k
  let b : Tail i := ⟨directedBound a.1 j.1, le_trans a.2 (directedBound_le_left _ _)⟩
  have h₁ := coneToD_tail_w D i g s
    (homOfLE (directedBound_le_left a.1 j.1) : OrderDual.toDual b ⟶ OrderDual.toDual a)
  have h₂ := coneToD_tail_w D i g s
    (homOfLE (directedBound_le_right a.1 j.1) : OrderDual.toDual b ⟶ OrderDual.toDual j)
  change (s.π.app (OrderDual.toDual a) ≫ Limits.pullback.fst _ _) ≫ _ =
    (s.π.app (OrderDual.toDual j) ≫ Limits.pullback.fst _ _) ≫ _
  rw [← h₁, ← h₂]
  simp only [Category.assoc, ← D.map_comp]
  rfl

/-- The extended cone recovers every tail component. -/
theorem coneToD_π_app_tail (s : Cone (pullbackTail D i g)) (j : Tail i) :
    coneToD_π_app D i g s (OrderDual.toDual j.1) =
      s.π.app (OrderDual.toDual j) ≫ Limits.pullback.fst (D.map (homOfLE j.2)) g := by
  have h := coneToD_π_app_eq D i g s (OrderDual.toDual j.1) j le_rfl
  have hid : (D.map (𝟙 (OrderDual.toDual j.1)) : D.obj (OrderDual.toDual j.1) ⟶
      D.obj (OrderDual.toDual j.1)) = 𝟙 _ := D.map_id _
  refine h.trans ?_
  change (s.π.app (OrderDual.toDual j) ≫ Limits.pullback.fst (D.map (homOfLE j.2)) g) ≫
    D.map (𝟙 (OrderDual.toDual j.1)) = _
  exact (congrArg (fun k : D.obj (OrderDual.toDual j.1) ⟶ D.obj (OrderDual.toDual j.1) =>
    (s.π.app (OrderDual.toDual j) ≫ Limits.pullback.fst (D.map (homOfLE j.2)) g) ≫ k) hid).trans
      (Category.comp_id _)

/-- Naturality of `coneToD_π_app`. -/
theorem coneToD_π_naturality (s : Cone (pullbackTail D i g)) ⦃k k' : OrderDual I⦄ (f : k ⟶ k') :
    ((Functor.const (OrderDual I)).obj s.pt).map f ≫ coneToD_π_app D i g s k' =
      coneToD_π_app D i g s k ≫ D.map f := by
  change coneToD_π_app D i g s k' = coneToD_π_app D i g s k ≫ D.map f
  rw [coneToD_π_app_eq D i g s k' (coneToD_bound i k)
    (le_trans (leOfHom f) (directedBound_le_right _ _))]
  dsimp only [coneToD_π_app]
  simp only [Category.assoc, ← D.map_comp]
  rfl

/-- The cone over `D` obtained by extending a cone over the tail fibre products. -/
def coneToD (s : Cone (pullbackTail D i g)) : Cone D where
  pt := s.pt
  π :=
    { app := coneToD_π_app D i g s
      naturality := coneToD_π_naturality D i g s }

/-- The second factor of the mediating morphism into `X ×_{X_i} T`. -/
def pullbackCone_lift_snd (s : Cone (pullbackTail D i g)) : s.pt ⟶ T :=
  s.π.app (OrderDual.toDual ⟨i, le_rfl⟩) ≫
    Limits.pullback.snd (D.map (homOfLE (le_rfl : i ≤ i))) g

/-- The projection of the actual pullback of an arbitrary cone point to a tail stage. -/
def pullbackConeOfCone_π_app (c : Cone D) (j : OrderDual (Tail i)) :
    Limits.pullback (c.π.app (OrderDual.toDual i)) g ⟶
      (pullbackTail D i g).obj j :=
  Limits.pullback.lift
    (Limits.pullback.fst (c.π.app (OrderDual.toDual i)) g ≫ c.π.app (OrderDual.toDual j.1))
    (Limits.pullback.snd (c.π.app (OrderDual.toDual i)) g) (by
      have h := c.w (homOfLE j.2 : OrderDual.toDual j.1 ⟶ OrderDual.toDual i)
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun k : c.pt ⟶ D.obj (OrderDual.toDual i) =>
          Limits.pullback.fst (c.π.app (OrderDual.toDual i)) g ≫ k) h).trans
            Limits.pullback.condition))

/-- First projection readout for the pullback of a specified cone. -/
@[reassoc (attr := simp)] theorem pullbackConeOfCone_π_fst (c : Cone D)
    (j : OrderDual (Tail i)) :
    pullbackConeOfCone_π_app D i g c j ≫ Limits.pullback.fst (D.map (homOfLE j.2)) g =
      Limits.pullback.fst (c.π.app (OrderDual.toDual i)) g ≫ c.π.app (OrderDual.toDual j.1) :=
  Limits.pullback.lift_fst _ _ _

/-- Second projection readout for the pullback of a specified cone. -/
@[reassoc (attr := simp)] theorem pullbackConeOfCone_π_snd (c : Cone D)
    (j : OrderDual (Tail i)) :
    pullbackConeOfCone_π_app D i g c j ≫ Limits.pullback.snd (D.map (homOfLE j.2)) g =
      Limits.pullback.snd (c.π.app (OrderDual.toDual i)) g :=
  Limits.pullback.lift_snd _ _ _

/-- Pulling a cone back from the base stage gives a cone over the existing tail owner. -/
def pullbackConeOfCone (c : Cone D) : Cone (pullbackTail D i g) where
  pt := Limits.pullback (c.π.app (OrderDual.toDual i)) g
  π :=
    { app := pullbackConeOfCone_π_app D i g c
      naturality := by
        intro j k f
        change pullbackConeOfCone_π_app D i g c k =
          pullbackConeOfCone_π_app D i g c j ≫ pullbackTailMap D i g f
        apply Limits.pullback.hom_ext
        · simp only [Category.assoc, pullbackTailMap_fst,
            pullbackConeOfCone_π_fst, pullbackConeOfCone_π_fst_assoc]
          exact congrArg (fun h : c.pt ⟶ D.obj (OrderDual.toDual k.1) =>
            Limits.pullback.fst (c.π.app (OrderDual.toDual i)) g ≫ h)
              (c.w (homOfLE (leOfHom f) : OrderDual.toDual j.1 ⟶ OrderDual.toDual k.1)).symm
        · simp only [Category.assoc, pullbackTailMap_snd, pullbackConeOfCone_π_snd] }

/-- The constant projection of a tail cone to its fixed base-change object. -/
theorem coneToD_snd_fac (s : Cone (pullbackTail D i g)) (j : OrderDual (Tail i)) :
    s.π.app j ≫ Limits.pullback.snd (D.map (homOfLE j.2)) g = pullbackCone_lift_snd D i g s := by
  have h := congrArg (fun k => k ≫ Limits.pullback.snd
      (D.map (homOfLE (le_rfl : i ≤ i))) g)
    (s.w (homOfLE j.2 : j ⟶ OrderDual.toDual (⟨i, le_rfl⟩ : Tail i)))
  change (s.π.app j ≫ Limits.pullback.snd (D.map (homOfLE j.2)) g : s.pt ⟶ T) =
    s.π.app (OrderDual.toDual (⟨i, le_rfl⟩ : Tail i)) ≫ Limits.pullback.snd _ _
  simpa only [pullbackTail, Category.assoc, pullbackTailMap_snd] using h

/-- The extended cone has the prescribed base-stage pullback condition. -/
theorem coneToD_base_condition (s : Cone (pullbackTail D i g)) :
    (coneToD D i g s).π.app (OrderDual.toDual i) = pullbackCone_lift_snd D i g s ≫ g := by
  change coneToD_π_app D i g s (OrderDual.toDual i) = _
  rw [coneToD_π_app_tail D i g s ⟨i, le_rfl⟩]
  have h : (D.map (𝟙 (OrderDual.toDual i)) : D.obj (OrderDual.toDual i) ⟶
      D.obj (OrderDual.toDual i)) = 𝟙 _ := D.map_id _
  change s.π.app (OrderDual.toDual (⟨i, le_rfl⟩ : Tail i)) ≫
    Limits.pullback.fst (D.map (𝟙 (OrderDual.toDual i))) g = _
  calc
    _ = s.π.app (OrderDual.toDual (⟨i, le_rfl⟩ : Tail i)) ≫
        Limits.pullback.fst (D.map (𝟙 (OrderDual.toDual i))) g ≫
          D.map (𝟙 (OrderDual.toDual i)) := by
      let t := s.π.app (OrderDual.toDual (⟨i, le_rfl⟩ : Tail i)) ≫
        Limits.pullback.fst (D.map (𝟙 (OrderDual.toDual i))) g
      exact ((congrArg (fun k => t ≫ k) h).trans (Category.comp_id _)).symm
    _ = _ := by rw [Limits.pullback.condition, ← Category.assoc]; rfl

/-- The mediating map uses the supplied limit's lift and an actual finite pullback. -/
def pullbackConeOfConeLift (c : Cone D) (hc : IsLimit c) (s : Cone (pullbackTail D i g)) :
    s.pt ⟶ (pullbackConeOfCone D i g c).pt :=
  Limits.pullback.lift (hc.lift (coneToD D i g s)) (pullbackCone_lift_snd D i g s)
    ((hc.fac _ _).trans (coneToD_base_condition D i g s))

/-- The explicit map has all the prescribed tail projections. -/
theorem pullbackConeOfConeLift_fac (c : Cone D) (hc : IsLimit c)
    (s : Cone (pullbackTail D i g)) (j : OrderDual (Tail i)) :
    pullbackConeOfConeLift D i g c hc s ≫ (pullbackConeOfCone D i g c).π.app j = s.π.app j := by
  apply Limits.pullback.hom_ext
  · change pullbackConeOfConeLift D i g c hc s ≫ pullbackConeOfCone_π_app D i g c j ≫ _ = _
    rw [pullbackConeOfCone_π_fst, ← Category.assoc]
    rw [show pullbackConeOfConeLift D i g c hc s ≫
        Limits.pullback.fst (c.π.app (OrderDual.toDual i)) g = hc.lift (coneToD D i g s) from
          Limits.pullback.lift_fst _ _ _, hc.fac]
    exact coneToD_π_app_tail D i g s (OrderDual.ofDual j)
  · change pullbackConeOfConeLift D i g c hc s ≫ pullbackConeOfCone_π_app D i g c j ≫ _ = _
    rw [pullbackConeOfCone_π_snd]
    simp only [pullbackConeOfConeLift, Limits.pullback.lift_snd]
    exact (coneToD_snd_fac D i g s j).symm

/-- Uniqueness follows from the original limit and the two pullback projections. -/
theorem pullbackConeOfConeLift_uniq (c : Cone D) (hc : IsLimit c)
    (s : Cone (pullbackTail D i g)) (m : s.pt ⟶ (pullbackConeOfCone D i g c).pt)
    (hm : ∀ j, m ≫ (pullbackConeOfCone D i g c).π.app j = s.π.app j) :
    m = pullbackConeOfConeLift D i g c hc s := by
  apply Limits.pullback.hom_ext
  · simp only [pullbackConeOfConeLift, Limits.pullback.lift_fst]
    apply hc.hom_ext
    intro k
    rw [hc.fac]
    let j := coneToD_bound i k
    have hj := congrArg (fun t => t ≫ Limits.pullback.fst (D.map (homOfLE j.2)) g)
      (hm (OrderDual.toDual j))
    change (m ≫ pullbackConeOfCone_π_app D i g c (OrderDual.toDual j)) ≫ _ = _ at hj
    rw [Category.assoc, pullbackConeOfCone_π_fst, ← Category.assoc] at hj
    change (m ≫ Limits.pullback.fst (c.π.app (OrderDual.toDual i)) g) ≫ c.π.app k =
      coneToD_π_app D i g s k
    have hj' : (m ≫ Limits.pullback.fst (c.π.app (OrderDual.toDual i)) g) ≫
        c.π.app (OrderDual.toDual j.1) =
        s.π.app (OrderDual.toDual j) ≫ Limits.pullback.fst (D.map (homOfLE j.2)) g := hj
    rw [← c.w (homOfLE (directedBound_le_right i (OrderDual.ofDual k)) :
      OrderDual.toDual j.1 ⟶ k), ← Category.assoc, hj']
    rfl
  · simp only [pullbackConeOfConeLift, Limits.pullback.lift_snd]
    have hb := congrArg (fun t => t ≫ Limits.pullback.snd (D.map (homOfLE (le_rfl : i ≤ i))) g)
      (hm (OrderDual.toDual (⟨i, le_rfl⟩ : Tail i)))
    change (m ≫ pullbackConeOfCone_π_app D i g c _) ≫ _ = _ at hb
    rw [Category.assoc, pullbackConeOfCone_π_snd] at hb
    exact hb

/-- Base change commutes with a directed limit on the cofinal tail, for any supplied
limit cone and any base-stage morphism. No representability or affinity certificate
is selected in this construction. In particular this applies to quasi-compact opens. -/
def isLimit_pullbackConeOfCone (c : Cone D) (hc : IsLimit c) :
    IsLimit (pullbackConeOfCone D i g c) where
  lift := pullbackConeOfConeLift D i g c hc
  fac := pullbackConeOfConeLift_fac D i g c hc
  uniq := pullbackConeOfConeLift_uniq D i g c hc


/-- The mediating square for `pullbackCone_lift` commutes. -/
theorem pullbackCone_lift_w (s : Cone (pullbackTail D i g)) :
    Limits.limit.lift D (coneToD D i g s) ≫ Limits.limit.π D (OrderDual.toDual i) =
      pullbackCone_lift_snd D i g s ≫ g := by
  rw [Limits.limit.lift_π]
  change coneToD_π_app D i g s (OrderDual.toDual i) = _
  rw [coneToD_π_app_tail D i g s ⟨i, le_rfl⟩]
  change s.π.app (OrderDual.toDual (⟨i, le_rfl⟩ : Tail i)) ≫
    Limits.pullback.fst _ _ = (s.π.app _ ≫ Limits.pullback.snd _ _) ≫ g
  have hid : (D.map (𝟙 (OrderDual.toDual i)) : D.obj (OrderDual.toDual i) ⟶
      D.obj (OrderDual.toDual i)) = 𝟙 _ := D.map_id _
  let t := s.π.app (OrderDual.toDual (⟨i, le_rfl⟩ : Tail i)) ≫ Limits.pullback.fst (D.map (𝟙 (OrderDual.toDual i))) g
  have ht : t ≫ D.map (𝟙 (OrderDual.toDual i)) = t :=
    (congrArg (fun k => t ≫ k) hid).trans (Category.comp_id _)
  exact ht.symm.trans (by rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]; rfl)

/-- The mediating morphism into `X ×_{X_i} T` induced by a cone over the tail
fibre products. -/
def pullbackCone_lift (s : Cone (pullbackTail D i g)) : s.pt ⟶ (pullbackCone D i g).pt :=
  Limits.pullback.lift (Limits.limit.lift D (coneToD D i g s)) (pullbackCone_lift_snd D i g s)
    (pullbackCone_lift_w D i g s)

/-- The mediating morphism recovers the given tail cone projection. -/
theorem pullbackCone_lift_fac (s : Cone (pullbackTail D i g)) (j : OrderDual (Tail i)) :
    pullbackCone_lift D i g s ≫ (pullbackCone D i g).π.app j = s.π.app j := by
  change pullbackConeOfConeLift D i g (Limits.limit.cone D) (Limits.limit.isLimit D) s ≫
    (pullbackConeOfCone D i g (Limits.limit.cone D)).π.app j = _
  exact pullbackConeOfConeLift_fac D i g (Limits.limit.cone D) (Limits.limit.isLimit D) s j

/-- The mediating morphism is the unique cone morphism to `pullbackCone`. -/
theorem pullbackCone_lift_uniq (s : Cone (pullbackTail D i g)) (m : s.pt ⟶ (pullbackCone D i g).pt)
    (w : ∀ j, m ≫ (pullbackCone D i g).π.app j = s.π.app j) :
    m = pullbackCone_lift D i g s := by
  exact pullbackConeOfConeLift_uniq D i g (Limits.limit.cone D) (Limits.limit.isLimit D) s m w

/-- The fibre product `X ×_{X_i} T` is an inverse limit of the tail diagram
`i' ↦ X_{i'} ×_{X_i} T`. -/
def isLimit_pullbackCone : IsLimit (pullbackCone D i g) where
  lift := pullbackCone_lift D i g
  fac := pullbackCone_lift_fac D i g
  uniq := pullbackCone_lift_uniq D i g

/-- The comparison morphism from the fibre product `X ×_{X_i} T` to the explicitly
constructed inverse limit of the tail fibre products. -/
def pullback_π_hom :
    Limits.pullback (Limits.limit.π D (OrderDual.toDual i)) g ⟶
      AlgebraicGeometry.AlgebraicSpace.DirectedAffine.limit (pullbackTail D i g) :=
  limitCone_lift (pullbackTail D i g) (pullbackCone D i g)

/-- The comparison morphism from the explicitly constructed inverse limit of the
tail fibre products to the fibre product `X ×_{X_i} T`. -/
def pullback_π_inv :
    AlgebraicGeometry.AlgebraicSpace.DirectedAffine.limit (pullbackTail D i g) ⟶
      Limits.pullback (Limits.limit.π D (OrderDual.toDual i)) g :=
  pullbackCone_lift D i g (limitCone (pullbackTail D i g))

/-- The two comparison morphisms are inverse. -/
theorem pullback_π_hom_inv_id : pullback_π_hom D i g ≫ pullback_π_inv D i g = 𝟙 _ := by
  have hh (j : OrderDual (Tail i)) : pullback_π_hom D i g ≫
      (limitCone (pullbackTail D i g)).π.app j = (pullbackCone D i g).π.app j :=
    Limits.limit.lift_π (forgetToPresheaf.mapCone (pullbackCone D i g)) j
  apply (isLimit_pullbackCone D i g).hom_ext
  intro j
  rw [Category.assoc, show pullback_π_inv D i g ≫ (pullbackCone D i g).π.app j =
      (limitCone (pullbackTail D i g)).π.app j from pullbackCone_lift_fac D i g _ j,
    hh, Category.id_comp]

/-- The two comparison morphisms are inverse. -/
theorem pullback_π_inv_hom_id : pullback_π_inv D i g ≫ pullback_π_hom D i g = 𝟙 _ := by
  have hh (j : OrderDual (Tail i)) : pullback_π_hom D i g ≫
      (limitCone (pullbackTail D i g)).π.app j = (pullbackCone D i g).π.app j :=
    Limits.limit.lift_π (forgetToPresheaf.mapCone (pullbackCone D i g)) j
  have hl : IsLimit (limitCone (pullbackTail D i g)) :=
    Limits.isLimitOfReflects forgetToPresheaf (Limits.limit.isLimit (pullbackTail D i g ⋙ forgetToPresheaf))
  apply hl.hom_ext
  intro j
  rw [Category.assoc, hh, show pullback_π_inv D i g ≫ (pullbackCone D i g).π.app j =
      (limitCone (pullbackTail D i g)).π.app j from pullbackCone_lift_fac D i g _ j,
    Category.id_comp]

/-- The fibre product `X ×_{X_i} T` is isomorphic to the explicitly constructed
inverse limit of the tail fibre products. -/
def pullback_π_iso :
    Limits.pullback (Limits.limit.π D (OrderDual.toDual i)) g ≅
      AlgebraicGeometry.AlgebraicSpace.DirectedAffine.limit (pullbackTail D i g) where
  hom := pullback_π_hom D i g
  inv := pullback_π_inv D i g
  hom_inv_id := pullback_π_hom_inv_id D i g
  inv_hom_id := pullback_π_inv_hom_id D i g




/-- The inverse-image open and the categorical pullback are identified by their
actual two projections. This includes quasi-compact base-stage opens. -/
def openRestrictionIso (W : OpenSubspace (D.obj (OrderDual.toDual i))) (c : Cone D) :
    (W.inverseImage (c.π.app (OrderDual.toDual i))).X ≅
      Limits.pullback (c.π.app (OrderDual.toDual i)) W.ι := by
  letI : IsOpenImmersion W.ι := W.isOpenImmersion
  exact (openInverseImage_isPullback (c.π.app (OrderDual.toDual i)) W.ι).isoPullback

/-- Restricting any space limit cone to a base-stage open gives the canonical
cone on the existing tail pullbacks. No open-subspace representative is chosen. -/
def openRestrictionCone (W : OpenSubspace (D.obj (OrderDual.toDual i))) (c : Cone D) :
    Cone (pullbackTail D i W.ι) :=
  (pullbackConeOfCone D i W.ι c).extend (openRestrictionIso D i W c).hom

/-- The restricted cone is limiting. The assertion holds for every base-stage
open, hence also for the quasi-compact opens used in the point-limit reduction. -/
def isLimit_openRestrictionCone (W : OpenSubspace (D.obj (OrderDual.toDual i)))
    (c : Cone D) (hc : IsLimit c) : IsLimit (openRestrictionCone D i W c) :=
  (isLimit_pullbackConeOfCone D i W.ι c hc).ofIsoLimit
    (Limits.Cone.extendIso (pullbackConeOfCone D i W.ι c) (openRestrictionIso D i W c).symm)

/-- The restriction cone's projection to an original stage is the given open
inclusion followed by the original cone projection. -/
theorem openRestrictionCone_π_fst (W : OpenSubspace (D.obj (OrderDual.toDual i)))
    (c : Cone D) (j : OrderDual (Tail i)) :
    (openRestrictionCone D i W c).π.app j ≫ Limits.pullback.fst (D.map (homOfLE j.2)) W.ι =
      (W.inverseImage (c.π.app (OrderDual.toDual i))).ι ≫ c.π.app (OrderDual.toDual j.1) := by
  letI : IsOpenImmersion W.ι := W.isOpenImmersion
  change ((openRestrictionIso D i W c).hom ≫ pullbackConeOfCone_π_app D i W.ι c j) ≫ _ = _
  rw [Category.assoc, pullbackConeOfCone_π_fst, ← Category.assoc]
  exact congrArg (fun k => k ≫ c.π.app (OrderDual.toDual j.1))
    (openInverseImage_isPullback (c.π.app (OrderDual.toDual i)) W.ι).isoPullback_hom_fst


/-- The canonical base-stage projection of the localized system is invertible:
it is the pullback of the original identity transition. -/
theorem isIso_pullbackTailBaseSnd : IsIso
    (Limits.pullback.snd (D.map (homOfLE (le_rfl : i ≤ i))) g) := by
  change IsIso (Limits.pullback.snd (D.map (𝟙 (OrderDual.toDual i))) g)
  exact (IsPullback.of_hasPullback (D.map (𝟙 (OrderDual.toDual i))) g).isIso_snd_of_isIso

/-- The base stage of the tail base change is canonically the given base-change
object. Its inverse is that of the specified pullback projection. -/
def pullbackTailBaseIso :
    (pullbackTail D i g).obj (OrderDual.toDual (⟨i, le_rfl⟩ : Tail i)) ≅ T := by
  letI := isIso_pullbackTailBaseSnd D i g
  exact asIso (Limits.pullback.snd (D.map (homOfLE (le_rfl : i ≤ i))) g)

/-- An existing presentation of the base-change object gives a presentation of
the base stage, retaining exactly its scheme, relation, and specified atlas. -/
def pullbackTailBasePresentation (P : Presentation T) :
    Presentation ((pullbackTail D i g).obj (OrderDual.toDual (⟨i, le_rfl⟩ : Tail i))) := by
  let e := forgetToPresheaf.mapIso (pullbackTailBaseIso D i g)
  refine
    { U := P.U
      R := P.R
      atlas := P.atlas ≫ e.inv
      isEtaleEquivalence := P.isEtaleEquivalence
      atlas_etale := ?_
      atlas_locallySurjective := ?_
      isKernelPair := ?_ }
  · exact MorphismProperty.RespectsIso.postcomp
      ((MorphismProperty.over (@Etale)).presheaf) e.inv P.atlas P.atlas_etale
  · letI := P.atlas_locallySurjective
    exact Presheaf.isLocallySurjective_comp (Scheme.etaleTopology.over S) P.atlas e.inv
  · exact P.isKernelPair.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e.symm
      (by simp) (by simp) (by simp) (by simp)

/-- Transport to the localized base stage retains the actual atlas scheme. -/
@[simp] theorem pullbackTailBasePresentation_U (P : Presentation T) :
    (pullbackTailBasePresentation D i g P).U = P.U := rfl

/-- An affine atlas stays affine under the canonical base-stage identification. -/
instance pullbackTailBasePresentation_isAffine (P : Presentation T)
    [AlgebraicGeometry.IsAffine P.U.left] :
    AlgebraicGeometry.IsAffine (pullbackTailBasePresentation D i g P).U.left := by
  change AlgebraicGeometry.IsAffine P.U.left
  infer_instance

/-- Every morphism in the localized system is affine, with its actual original
transition as the only affinity input. -/
instance affine_pullbackTail_morphism {j k : OrderDual (Tail i)} (f : j ⟶ k) :
    Affine ((pullbackTail D i g).map f) :=
  affine_pullbackTailMap_of_affine D i g f inferInstance

/-- The local atlas cone is the existing geometric atlas construction applied
to the actual open-localized system and the transported base presentation. -/
def openRestrictionAtlasCone (W : OpenSubspace (D.obj (OrderDual.toDual i)))
    (P : Presentation W.X) [AlgebraicGeometry.IsAffine P.U.left] :
    Cone (Atlas.AffineBase.atlasDiagram (pullbackTail D i W.ι) (⟨i, le_rfl⟩ : Tail i)
      (pullbackTailBasePresentation D i W.ι P)) :=
  Atlas.AffineBase.atlasCone (pullbackTail D i W.ι) (⟨i, le_rfl⟩ : Tail i)
    (pullbackTailBasePresentation D i W.ι P)

/-- The local atlas comparison has the expected bijection of scheme points. -/
theorem openRestrictionAtlasPoints_bijective
    (W : OpenSubspace (D.obj (OrderDual.toDual i))) (P : Presentation W.X)
    [AlgebraicGeometry.IsAffine P.U.left] :
    Function.Bijective (PointPresentation.schemeConePoints _ (openRestrictionAtlasCone D i W P)) :=
  Atlas.AffineBase.atlasConePoints_bijective (pullbackTail D i W.ι) (⟨i, le_rfl⟩ : Tail i)
    (pullbackTailBasePresentation D i W.ι P)

/-- The local relation comparison is surjective on scheme points. -/
theorem openRestrictionRelationPoints_surjective
    (W : OpenSubspace (D.obj (OrderDual.toDual i))) (P : Presentation W.X)
    [AlgebraicGeometry.IsAffine P.U.left] :
    Function.Surjective (PointPresentation.schemeConePoints
      (Atlas.AffineBase.baseRelationDiagram (pullbackTail D i W.ι) (⟨i, le_rfl⟩ : Tail i)
        (pullbackTailBasePresentation D i W.ι P))
      (Atlas.AffineBase.baseRelationCone (pullbackTail D i W.ι) (⟨i, le_rfl⟩ : Tail i)
        (pullbackTailBasePresentation D i W.ι P))) :=
  Atlas.AffineBase.baseRelationConePoints_surjective (pullbackTail D i W.ι) (⟨i, le_rfl⟩ : Tail i)
    (pullbackTailBasePresentation D i W.ι P)

/-- The canonical local atlas map targets the actual inverse-image open in any
given algebraic-space limit cone. -/
def openRestrictionAtlasToLimit (W : OpenSubspace (D.obj (OrderDual.toDual i)))
    (P : Presentation W.X) [AlgebraicGeometry.IsAffine P.U.left] (c : Cone D) (hc : IsLimit c) :
    ofOver (openRestrictionAtlasCone D i W P).pt ⟶ (openRestrictionCone D i W c).pt :=
  Atlas.AffineBase.atlasToLimit (pullbackTail D i W.ι) (⟨i, le_rfl⟩ : Tail i)
    (pullbackTailBasePresentation D i W.ι P) (openRestrictionCone D i W c)
      (isLimit_openRestrictionCone D i W c hc)

/-- The local atlas maps to the prescribed inverse-image open with the actual
stage projections, by the same commuting square as the global atlas. -/
theorem openRestrictionAtlasToLimit_π
    (W : OpenSubspace (D.obj (OrderDual.toDual i))) (P : Presentation W.X)
    [AlgebraicGeometry.IsAffine P.U.left] (c : Cone D) (hc : IsLimit c)
    (j : OrderDual (Tail i)) :
    openRestrictionAtlasToLimit D i W P c hc ≫ (openRestrictionCone D i W c).π.app j =
      Atlas.AffineBase.atlasConeToDComponent (pullbackTail D i W.ι) (⟨i, le_rfl⟩ : Tail i)
        (pullbackTailBasePresentation D i W.ι P) (openRestrictionAtlasCone D i W P) j :=
  Atlas.AffineBase.atlasToLimit_π (pullbackTail D i W.ι) (⟨i, le_rfl⟩ : Tail i)
    (pullbackTailBasePresentation D i W.ι P) (openRestrictionCone D i W c)
      (isLimit_openRestrictionCone D i W c hc) j


/-- A base-open atlas gives an actual presentation of its inverse image in any
supplied limit. Its atlas scheme is the local scheme limit constructed above. -/
def openRestrictionPresentation (W : OpenSubspace (D.obj (OrderDual.toDual i)))
    (P : Presentation W.X) [AlgebraicGeometry.IsAffine P.U.left] (c : Cone D) (hc : IsLimit c) :
    Presentation (openRestrictionCone D i W c).pt :=
  Atlas.AffineBase.limitPresentation (pullbackTail D i W.ι) (⟨i, le_rfl⟩ : Tail i)
    (pullbackTailBasePresentation D i W.ι P) (openRestrictionCone D i W c)
      (isLimit_openRestrictionCone D i W c hc)

@[simp] theorem openRestrictionPresentation_U
    (W : OpenSubspace (D.obj (OrderDual.toDual i))) (P : Presentation W.X)
    [AlgebraicGeometry.IsAffine P.U.left] (c : Cone D) (hc : IsLimit c) :
    (openRestrictionPresentation D i W P c hc).U = (openRestrictionAtlasCone D i W P).pt := rfl

end AlgebraicGeometry.AlgebraicSpace.DirectedAffine
