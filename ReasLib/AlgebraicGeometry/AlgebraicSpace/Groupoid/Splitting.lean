module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Stabilizer

/-!
# Finite open subgroupoids and splittings of groupoids in algebraic spaces

An open subspace `P ⊂ R` of the arrow space of a groupoid in algebraic spaces,
together with restricted identity, inverse, and composition maps through `P` and
finiteness of `s|_P` and `t|_P`, is a finite open subgroupoid on the same object
space. Pointwise fibre, stabilizer, and identity-arrow conditions distinguish
strong splittings, splittings, and quasi-splittings over a point `u ∈ |U|`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- The open subspace `P ⊂ R` viewed as an object of `Over B` with the same
structure map as the arrow space. -/
def openOver {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    (P : OpenSubspace G.R.left) : Over B :=
  Over.mk (P.ι ≫ G.R.hom)

/-- The structure morphism of `openOver G P` is `P.ι ≫ G.R.hom`. -/
theorem openOver_hom {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    (P : OpenSubspace G.R.left) : (openOver G P).hom = P.ι ≫ G.R.hom :=
  rfl

/-- The open immersion `P ⊂ R` as a morphism of objects over `B`. -/
def openInclusion {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    (P : OpenSubspace G.R.left) : openOver G P ⟶ G.R :=
  Over.homMk P.ι rfl

/-- The underlying morphism of algebraic spaces of `openInclusion G P` is `P.ι`. -/
theorem openInclusion_left {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (P : OpenSubspace G.R.left) :
    (openInclusion G P).left = P.ι :=
  rfl

/-- The restriction `s|_P` of the source map to an open subspace of arrows. -/
def restrictSource {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    (P : OpenSubspace G.R.left) : openOver G P ⟶ G.U :=
  openInclusion G P ≫ G.s

/-- The underlying morphism of `restrictSource G P` is `P.ι ≫ G.s.left`. -/
theorem restrictSource_left {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (P : OpenSubspace G.R.left) :
    (restrictSource G P).left = P.ι ≫ G.s.left :=
  rfl

/-- The restriction `t|_P` of the target map to an open subspace of arrows. -/
def restrictTarget {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    (P : OpenSubspace G.R.left) : openOver G P ⟶ G.U :=
  openInclusion G P ≫ G.t

/-- The underlying morphism of `restrictTarget G P` is `P.ι ≫ G.t.left`. -/
theorem restrictTarget_left {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (P : OpenSubspace G.R.left) :
    (restrictTarget G P).left = P.ι ≫ G.t.left :=
  rfl

/-- Comparison of composable pairs `P ×_{s,U,t} P → R ×_{s,U,t} R` induced by
`P ⊂ R`. -/
def restrictComposable {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (P : OpenSubspace G.R.left) :
    pullback (restrictSource G P) (restrictTarget G P) ⟶ pullback G.s G.t :=
  pullback.map (restrictSource G P) (restrictTarget G P) G.s G.t
    (openInclusion G P) (openInclusion G P) (𝟙 G.U)
    (Category.comp_id _) (Category.comp_id _)

/-- The first projection of `restrictComposable G P` is `openInclusion G P` after
the first projection. -/
theorem restrictComposable_fst {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (P : OpenSubspace G.R.left) :
    restrictComposable G P ≫ pullback.fst G.s G.t =
      pullback.fst (restrictSource G P) (restrictTarget G P) ≫ openInclusion G P := by
  exact pullback.lift_fst _ _ _

/-- The set `{r ∈ |R| : s(r) = u ∧ t(r) = u}` of arrows based at a point of `|U|`. -/
def sourceTargetFiber {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (u : Points G.U.left) : Set (Points G.R.left) :=
  {r | Points.map G.s.left r = u ∧ Points.map G.t.left r = u}

/-- Membership in the equalizer fibre of source and target at `u`. -/
theorem sourceTargetFiber_iff {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (u : Points G.U.left) (r : Points G.R.left) :
    r ∈ sourceTargetFiber G u ↔
      Points.map G.s.left r = u ∧ Points.map G.t.left r = u :=
  Iff.rfl

/-- The image in `|R|` of the fibre of the stabilizer `G → U` over `u`. -/
def stabilizerFiberPoints {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (u : Points G.U.left) : Set (Points G.R.left) :=
  Set.image (Points.map G.toPreRelation.stabilizerToArrows.left)
    (setOf fun g : Points G.stabilizer.X.left.left ↦
      Points.map G.stabilizer.X.hom.left g = u)

/-- A point of `|R|` lies in the stabilizer fibre over `u` exactly when it is the
image of a stabilizer point mapping to `u`. -/
theorem mem_stabilizerFiberPoints {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (u : Points G.U.left) (r : Points G.R.left) :
    r ∈ stabilizerFiberPoints G u ↔
      ∃ g : Points G.stabilizer.X.left.left,
        Points.map G.stabilizer.X.hom.left g = u ∧
          Points.map G.toPreRelation.stabilizerToArrows.left g = r :=
  Iff.rfl

/-- An open subspace of arrows which is a wide subgroupoid with finite source and
target, on the same object space. -/
structure FiniteOpenSubgroupoid {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) where
  /-- The open subspace `P ⊂ R` of arrows. -/
  P : OpenSubspace G.R.left
  /-- The restricted identity-arrow map through `P`. -/
  e' : G.U ⟶ openOver G P
  /-- The restricted inverse-arrow map on `P`. -/
  i' : openOver G P ⟶ openOver G P
  /-- The restricted composition map on `P ×_{s,U,t} P`. -/
  c' : pullback (restrictSource G P) (restrictTarget G P) ⟶ openOver G P
  /-- The restricted identity factors the original identity through `P ⊂ R`. -/
  identity_factor : e' ≫ openInclusion G P = G.e
  /-- The restricted inverse factors the original inverse through `P ⊂ R`. -/
  inverse_factor : i' ≫ openInclusion G P = openInclusion G P ≫ G.i
  /-- The restricted composition factors the original composition through `P ⊂ R`. -/
  composition_factor : c' ≫ openInclusion G P = restrictComposable G P ≫ G.c
  /-- The restricted source `s|_P` is finite. -/
  finite_s : AlgebraicSpace.IsFinite (P.ι ≫ G.s.left)
  /-- The restricted target `t|_P` is finite. -/
  finite_t : AlgebraicSpace.IsFinite (P.ι ≫ G.t.left)

namespace FiniteOpenSubgroupoid

/-- Build a finite open subgroupoid from an open subspace of arrows, restricted
structure maps, factorization identities, and finiteness of source and target. -/
def of {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (P : OpenSubspace G.R.left) (e' : G.U ⟶ openOver G P)
    (i' : openOver G P ⟶ openOver G P)
    (c' : pullback (restrictSource G P) (restrictTarget G P) ⟶ openOver G P)
    (identity_factor : e' ≫ openInclusion G P = G.e)
    (inverse_factor : i' ≫ openInclusion G P = openInclusion G P ≫ G.i)
    (composition_factor : c' ≫ openInclusion G P = restrictComposable G P ≫ G.c)
    (finite_s : AlgebraicSpace.IsFinite (P.ι ≫ G.s.left))
    (finite_t : AlgebraicSpace.IsFinite (P.ι ≫ G.t.left)) :
    FiniteOpenSubgroupoid G where
  P := P
  e' := e'
  i' := i'
  c' := c'
  identity_factor := identity_factor
  inverse_factor := inverse_factor
  composition_factor := composition_factor
  finite_s := finite_s
  finite_t := finite_t

/-- The open subspace of arrows of `FiniteOpenSubgroupoid.of` is the given `P`. -/
theorem of_P {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (P : OpenSubspace G.R.left) (e' : G.U ⟶ openOver G P)
    (i' : openOver G P ⟶ openOver G P)
    (c' : pullback (restrictSource G P) (restrictTarget G P) ⟶ openOver G P)
    (identity_factor : e' ≫ openInclusion G P = G.e)
    (inverse_factor : i' ≫ openInclusion G P = openInclusion G P ≫ G.i)
    (composition_factor : c' ≫ openInclusion G P = restrictComposable G P ≫ G.c)
    (finite_s : AlgebraicSpace.IsFinite (P.ι ≫ G.s.left))
    (finite_t : AlgebraicSpace.IsFinite (P.ι ≫ G.t.left)) :
    (of P e' i' c' identity_factor inverse_factor composition_factor finite_s
        finite_t).P = P :=
  rfl

/-- The open arrow inclusion is a monomorphism, so laws can be checked in `G`. -/
private theorem inclusion_mono {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : FiniteOpenSubgroupoid G) :
    Mono (openInclusion G H.P) := by
  exact (Over.forget B).mono_of_mono_map H.P.spec.2

/-- Composition of restricted arrows agrees with their ambient composition. -/
@[reassoc]
private theorem lift_comp_inclusion {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : FiniteOpenSubgroupoid G)
    {T : Over B} (a b : T ⟶ openOver G H.P)
    (h : a ≫ restrictSource G H.P = b ≫ restrictTarget G H.P) :
    pullback.lift a b h ≫ H.c' ≫ openInclusion G H.P =
      pullback.lift (a ≫ openInclusion G H.P) (b ≫ openInclusion G H.P)
        (by simpa only [restrictSource, restrictTarget, Category.assoc] using h) ≫ G.c := by
  rw [H.composition_factor, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;>
    simp only [Category.assoc, restrictComposable, pullback.map,
      pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc]

/-- The groupoid in algebraic spaces `(U, P, s|_P, t|_P, c|_{P ×_{s,U,t} P})`. -/
def toGroupoid {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (H : FiniteOpenSubgroupoid G) : GroupoidAlgebraicSpace B where
  U := G.U
  R := openOver G H.P
  s := restrictSource G H.P
  t := restrictTarget G H.P
  c := H.c'
  e := H.e'
  i := H.i'
  comp_source := by
    change H.c' ≫ (openInclusion G H.P ≫ G.s) =
      pullback.snd (restrictSource G H.P) (restrictTarget G H.P) ≫
        (openInclusion G H.P ≫ G.s)
    rw [← Category.assoc, H.composition_factor, Category.assoc, G.comp_source,
      ← Category.assoc]
    rw [show restrictComposable G H.P ≫ pullback.snd G.s G.t =
      pullback.snd (restrictSource G H.P) (restrictTarget G H.P) ≫
        openInclusion G H.P from pullback.lift_snd _ _ _]
    exact Category.assoc _ _ _
  comp_target := by
    change H.c' ≫ (openInclusion G H.P ≫ G.t) =
      pullback.fst (restrictSource G H.P) (restrictTarget G H.P) ≫
        (openInclusion G H.P ≫ G.t)
    rw [← Category.assoc, H.composition_factor, Category.assoc, G.comp_target,
      ← Category.assoc]
    rw [restrictComposable_fst]
    exact Category.assoc _ _ _
  identity_source := by
    dsimp only [restrictSource]
    rw [← Category.assoc, H.identity_factor, G.identity_source]
  identity_target := by
    dsimp only [restrictTarget]
    rw [← Category.assoc, H.identity_factor, G.identity_target]
  inverse_source := by
    dsimp only [restrictSource, restrictTarget]
    rw [← Category.assoc, H.inverse_factor, Category.assoc, G.inverse_source]
  inverse_target := by
    dsimp only [restrictSource, restrictTarget]
    rw [← Category.assoc, H.inverse_factor, Category.assoc, G.inverse_target]
  associativity := by
    intro T a b d h_ab h_bd h_ab_d h_a_bd
    letI := inclusion_mono H
    apply (cancel_mono (openInclusion G H.P)).1
    simp only [Category.assoc, lift_comp_inclusion]
    exact G.associativity (a ≫ openInclusion G H.P) (b ≫ openInclusion G H.P)
      (d ≫ openInclusion G H.P)
      (by simpa only [restrictSource, restrictTarget, Category.assoc] using h_ab)
      (by simpa only [restrictSource, restrictTarget, Category.assoc] using h_bd)
      (by simpa only [Category.assoc, G.comp_source, pullback.lift_snd_assoc] using
        (show (b ≫ openInclusion G H.P) ≫ G.s = (d ≫ openInclusion G H.P) ≫ G.t by
          simpa only [restrictSource, restrictTarget, Category.assoc] using h_bd))
      (by simpa only [Category.assoc, G.comp_target, pullback.lift_fst_assoc] using
        (show (a ≫ openInclusion G H.P) ≫ G.s = (b ≫ openInclusion G H.P) ≫ G.t by
          simpa only [restrictSource, restrictTarget, Category.assoc] using h_ab))
  right_identity := by
    intro T a h
    letI := inclusion_mono H
    apply (cancel_mono (openInclusion G H.P)).1
    rw [Category.assoc, lift_comp_inclusion]
    simpa only [Category.assoc, H.identity_factor,
      H.inverse_factor, reassoc_of% H.identity_factor, reassoc_of% H.inverse_factor,
      restrictSource, restrictTarget] using
      G.right_identity (a ≫ openInclusion G H.P)
        (by simp only [Category.assoc, G.identity_target, Category.comp_id])
  left_identity := by
    intro T a h
    letI := inclusion_mono H
    apply (cancel_mono (openInclusion G H.P)).1
    rw [Category.assoc, lift_comp_inclusion]
    simpa only [Category.assoc, H.identity_factor,
      H.inverse_factor, reassoc_of% H.identity_factor, reassoc_of% H.inverse_factor,
      restrictSource, restrictTarget] using
      G.left_identity (a ≫ openInclusion G H.P)
        (by simp only [Category.assoc, G.identity_source, Category.comp_id])
  inverse_comp := by
    intro T a h
    letI := inclusion_mono H
    apply (cancel_mono (openInclusion G H.P)).1
    rw [Category.assoc, lift_comp_inclusion]
    simpa only [Category.assoc, H.identity_factor,
      H.inverse_factor, reassoc_of% H.identity_factor, reassoc_of% H.inverse_factor,
      restrictSource, restrictTarget] using
      G.inverse_comp (a ≫ openInclusion G H.P)
        (by simp only [Category.assoc, G.inverse_target])
  comp_inverse := by
    intro T a h
    letI := inclusion_mono H
    apply (cancel_mono (openInclusion G H.P)).1
    rw [Category.assoc, lift_comp_inclusion]
    simpa only [Category.assoc, H.identity_factor,
      H.inverse_factor, reassoc_of% H.identity_factor, reassoc_of% H.inverse_factor,
      restrictSource, restrictTarget] using
      G.comp_inverse (a ≫ openInclusion G H.P)
        (by simp only [Category.assoc, G.inverse_source])

/-- The object space of the restricted groupoid is the original object space. -/
theorem toGroupoid_U {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (H : FiniteOpenSubgroupoid G) : H.toGroupoid.U = G.U :=
  rfl

/-- The arrow space of the restricted groupoid is `openOver G H.P`. -/
theorem toGroupoid_R {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (H : FiniteOpenSubgroupoid G) : H.toGroupoid.R = openOver G H.P :=
  rfl

/-- The wide inclusion of a finite open subgroupoid into the ambient groupoid. -/
def hom {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (H : FiniteOpenSubgroupoid G) : Hom H.toGroupoid G where
  obj := 𝟙 G.U
  arrow := openInclusion G H.P
  map_s := by
    exact Category.comp_id _
  map_t := by
    exact Category.comp_id _
  map_c := by
    exact H.composition_factor

/-- The object component of the wide inclusion is the identity on `U`. -/
theorem hom_obj {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (H : FiniteOpenSubgroupoid G) : H.hom.obj = 𝟙 G.U :=
  rfl

/-- The arrow component of the wide inclusion is the open immersion `P ⊂ R`. -/
theorem hom_arrow {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (H : FiniteOpenSubgroupoid G) : H.hom.arrow = openInclusion G H.P :=
  rfl

/-- A finite open subgroupoid is an open immersion of arrows with finite restricted
source and target, together with identity, inverse, and composition factorizations. -/
theorem spec {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (H : FiniteOpenSubgroupoid G) :
    AlgebraicSpace.IsOpenImmersion H.P.ι ∧
      AlgebraicSpace.IsFinite (H.P.ι ≫ G.s.left) ∧
      AlgebraicSpace.IsFinite (H.P.ι ≫ G.t.left) ∧
      H.e' ≫ openInclusion G H.P = G.e ∧
      H.i' ≫ openInclusion G H.P = openInclusion G H.P ≫ G.i ∧
      H.c' ≫ openInclusion G H.P = restrictComposable G H.P ≫ G.c := by
  exact ⟨H.P.isOpenImmersion, H.finite_s, H.finite_t, H.identity_factor,
    H.inverse_factor, H.composition_factor⟩

/-- The restricted source of a finite open subgroupoid is finite. -/
theorem isFinite_s {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (H : FiniteOpenSubgroupoid G) : AlgebraicSpace.IsFinite (H.P.ι ≫ G.s.left) :=
  H.finite_s

/-- The restricted target of a finite open subgroupoid is finite. -/
theorem isFinite_t {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (H : FiniteOpenSubgroupoid G) : AlgebraicSpace.IsFinite (H.P.ι ≫ G.t.left) :=
  H.finite_t

end FiniteOpenSubgroupoid

/-- A strong splitting of `R` over `u` is a finite open subgroupoid containing
every arrow based at `u`. -/
structure StrongSplitting {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (u : Points G.U.left)
    extends FiniteOpenSubgroupoid G where
  /-- The equalizer fibre `{r ∈ |R| : s(r) = u ∧ t(r) = u}` is contained in `|P|`. -/
  fiber_subset : sourceTargetFiber G u ⊆ Set.range (Points.map P.ι)

namespace StrongSplitting

/-- Build a strong splitting from a finite open subgroupoid containing the
source-target fibre over `u`. -/
def of {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {u : Points G.U.left} (H : FiniteOpenSubgroupoid G)
    (h : sourceTargetFiber G u ⊆ Set.range (Points.map H.P.ι)) : StrongSplitting G u where
  toFiniteOpenSubgroupoid := H
  fiber_subset := h

/-- The underlying finite open subgroupoid of `StrongSplitting.of` is the given
datum. -/
theorem of_toFiniteOpenSubgroupoid {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {u : Points G.U.left} (H : FiniteOpenSubgroupoid G)
    (h : sourceTargetFiber G u ⊆ Set.range (Points.map H.P.ι)) :
    (of H h).toFiniteOpenSubgroupoid = H :=
  rfl

/-- A strong splitting contains the source-target fibre over `u`. -/
theorem sourceTargetFiber_subset {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {u : Points G.U.left} (H : StrongSplitting G u) :
    sourceTargetFiber G u ⊆ Set.range (Points.map H.P.ι) :=
  H.fiber_subset

end StrongSplitting

/-- A splitting of `R` over `u` is a finite open subgroupoid containing the
stabilizer fibre over `u`. -/
structure Splitting {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (u : Points G.U.left)
    extends FiniteOpenSubgroupoid G where
  /-- The stabilizer fibre `{g ∈ |G| : g maps to u}` is contained in `|P|`. -/
  stabilizer_subset : stabilizerFiberPoints G u ⊆ Set.range (Points.map P.ι)

namespace Splitting

/-- Build a splitting from a finite open subgroupoid containing the stabilizer
fibre over `u`. -/
def of {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {u : Points G.U.left} (H : FiniteOpenSubgroupoid G)
    (h : stabilizerFiberPoints G u ⊆ Set.range (Points.map H.P.ι)) : Splitting G u where
  toFiniteOpenSubgroupoid := H
  stabilizer_subset := h

/-- The underlying finite open subgroupoid of `Splitting.of` is the given datum. -/
theorem of_toFiniteOpenSubgroupoid {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {u : Points G.U.left} (H : FiniteOpenSubgroupoid G)
    (h : stabilizerFiberPoints G u ⊆ Set.range (Points.map H.P.ι)) :
    (of H h).toFiniteOpenSubgroupoid = H :=
  rfl

/-- A splitting contains the stabilizer fibre over `u`. -/
theorem stabilizerFiberPoints_subset {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {u : Points G.U.left} (H : Splitting G u) :
    stabilizerFiberPoints G u ⊆ Set.range (Points.map H.P.ι) :=
  H.stabilizer_subset

end Splitting

/-- A quasi-splitting of `R` over `u` is a finite open subgroupoid containing the
identity arrow at `u`. -/
structure QuasiSplitting {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (u : Points G.U.left)
    extends FiniteOpenSubgroupoid G where
  /-- The identity arrow `e(u)` lies in `|P|`. -/
  identity_mem : Points.map G.e.left u ∈ Set.range (Points.map P.ι)

namespace QuasiSplitting

/-- Build a quasi-splitting from a finite open subgroupoid containing the identity
arrow at `u`. -/
def of {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {u : Points G.U.left} (H : FiniteOpenSubgroupoid G)
    (h : Points.map G.e.left u ∈ Set.range (Points.map H.P.ι)) : QuasiSplitting G u where
  toFiniteOpenSubgroupoid := H
  identity_mem := h

/-- The underlying finite open subgroupoid of `QuasiSplitting.of` is the given
datum. -/
theorem of_toFiniteOpenSubgroupoid {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {u : Points G.U.left} (H : FiniteOpenSubgroupoid G)
    (h : Points.map G.e.left u ∈ Set.range (Points.map H.P.ι)) :
    (of H h).toFiniteOpenSubgroupoid = H :=
  rfl

/-- A quasi-splitting contains the identity arrow `e(u)`. -/
theorem identityArrow_mem {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {u : Points G.U.left} (H : QuasiSplitting G u) :
    Points.map G.e.left u ∈ Set.range (Points.map H.P.ι) :=
  H.identity_mem

end QuasiSplitting

/-- The arrow space `R` is strongly split over `u` when a strong splitting exists. -/
def IsStronglySplitOver {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (u : Points G.U.left) : Prop :=
  Nonempty (StrongSplitting G u)

/-- Strong splitting over `u` is equivalent to the existence of a finite open
subgroupoid containing the source-target fibre at `u`. -/
theorem isStronglySplitOver_iff {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (u : Points G.U.left) :
    IsStronglySplitOver G u ↔
      ∃ H : FiniteOpenSubgroupoid G, sourceTargetFiber G u ⊆ Set.range (Points.map H.P.ι) := by
  constructor
  · rintro ⟨H⟩
    exact ⟨H.toFiniteOpenSubgroupoid, H.fiber_subset⟩
  · rintro ⟨H, h⟩
    exact ⟨StrongSplitting.of H h⟩

/-- The arrow space `R` is split over `u` when a splitting exists. -/
def IsSplitOver {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    (u : Points G.U.left) : Prop :=
  Nonempty (Splitting G u)

/-- Splitting over `u` is equivalent to the existence of a finite open subgroupoid
containing the stabilizer fibre at `u`. -/
theorem isSplitOver_iff {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (u : Points G.U.left) :
    IsSplitOver G u ↔
      ∃ H : FiniteOpenSubgroupoid G, stabilizerFiberPoints G u ⊆ Set.range (Points.map H.P.ι) := by
  constructor
  · rintro ⟨H⟩
    exact ⟨H.toFiniteOpenSubgroupoid, H.stabilizer_subset⟩
  · rintro ⟨H, h⟩
    exact ⟨Splitting.of H h⟩

/-- The arrow space `R` is quasi-split over `u` when a quasi-splitting exists. -/
def IsQuasiSplitOver {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (u : Points G.U.left) : Prop :=
  Nonempty (QuasiSplitting G u)

/-- Quasi-splitting over `u` is equivalent to the existence of a finite open
subgroupoid containing the identity arrow at `u`. -/
theorem isQuasiSplitOver_iff {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (u : Points G.U.left) :
    IsQuasiSplitOver G u ↔
      ∃ H : FiniteOpenSubgroupoid G, Points.map G.e.left u ∈ Set.range (Points.map H.P.ι) := by
  constructor
  · rintro ⟨H⟩
    exact ⟨H.toFiniteOpenSubgroupoid, H.identity_mem⟩
  · rintro ⟨H, h⟩
    exact ⟨QuasiSplitting.of H h⟩

end AlgebraicGeometry.GroupoidAlgebraicSpace
