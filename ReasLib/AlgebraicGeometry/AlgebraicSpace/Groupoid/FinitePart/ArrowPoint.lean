module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.WithSection
/-!
# Pointwise finite-family and arrow operations
The finite-family and arrow coordinates are data; source and factorization laws
are proof fields. Restriction, translation, unit, inverse and composition are
constructed before imposing the geometric hypotheses needed for representation.
-/
@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits Opposite
open TopologicalSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace AlgebraicGeometry.GroupoidAlgebraicSpace
variable {S : Scheme.{u}} {B : AlgebraicSpace S}
/-- The identity-arrow map of `G` is a section of the source map on underlying
algebraic spaces. -/
theorem unit_source_left (G : GroupoidAlgebraicSpace B) :
    G.e.left ≫ G.s.left = 𝟙 G.U.left := by
  exact congrArg (fun f ↦ f.left) G.identity_source
/-- A `T`-point of the universal finite subspace: a with-section pair for `G.s`
together with an arrow `z` through that open. -/
structure ArrowPoint (G : GroupoidAlgebraicSpace B) (T : Over S)
    extends
      toWithSection :
        FinitePart.WithSection.Point G.s.left G.e.left (unit_source_left G) T where
  /-- The chosen arrow `z : T ⟶ R`. -/
  z : ofOver T ⟶ G.R.left
  /-- The source of `z` is the object map `a`. -/
  z_source : z ≫ G.s.left = a
  /-- The section `(1_T, z)` factors through `Z`. -/
  factors_z :
    ∃ ℓ : ofOver T ⟶ (OpenSubspace.fromOpens Z).X,
      ℓ ≫ (OpenSubspace.fromOpens Z).ι ≫ pullback.fst a G.s.left = 𝟙 (ofOver T) ∧
        ℓ ≫ (OpenSubspace.fromOpens Z).ι ≫ pullback.snd a G.s.left = z
/-- Source compatibility and membership of an arrow in a given finite family.
Keeping this predicate separate avoids transporting chosen pullback instances. -/
def ArrowPoint.IsValid (G : GroupoidAlgebraicSpace B) {T : Over S}
    (p : FinitePart.WithSection.Point G.s.left G.e.left (unit_source_left G) T)
    (z : ofOver T ⟶ G.R.left) : Prop :=
  z ≫ G.s.left = p.a ∧
    ∃ ℓ : ofOver T ⟶ (OpenSubspace.fromOpens p.Z).X,
      ℓ ≫ (OpenSubspace.fromOpens p.Z).ι ≫ pullback.fst p.a G.s.left = 𝟙 (ofOver T) ∧
        ℓ ≫ (OpenSubspace.fromOpens p.Z).ι ≫ pullback.snd p.a G.s.left = z
/-- The pullback condition for the graph of an arrow point. -/
private theorem arrowSection_condition (G : GroupoidAlgebraicSpace B) {T : Over S}
    (p : ArrowPoint G T) :
    𝟙 (ofOver T) ≫ p.a = p.z ≫ G.s.left := by
  simpa only [Category.id_comp] using p.z_source.symm
/-- The graph morphism `(1_T, z) : T ⟶ T ×_U R`. -/
@[no_expose]
def arrowSection (G : GroupoidAlgebraicSpace B) {T : Over S} (p : ArrowPoint G T) :
    ofOver T ⟶ pullback p.a G.s.left :=
  pullback.lift (𝟙 (ofOver T)) p.z (arrowSection_condition G p)
/-- Build an arrow point from a with-section pair and an arrow through its open. -/
def ArrowPoint.of (G : GroupoidAlgebraicSpace B) {T : Over S}
    (p : FinitePart.WithSection.Point G.s.left G.e.left (unit_source_left G) T)
    (z : ofOver T ⟶ G.R.left) (z_source : z ≫ G.s.left = p.a)
    (factors_z :
      ∃ ℓ : ofOver T ⟶ (OpenSubspace.fromOpens p.Z).X,
        ℓ ≫ (OpenSubspace.fromOpens p.Z).ι ≫ pullback.fst p.a G.s.left =
            𝟙 (ofOver T) ∧
          ℓ ≫ (OpenSubspace.fromOpens p.Z).ι ≫ pullback.snd p.a G.s.left = z) :
    ArrowPoint G T where
  toWithSection := p
  z := z
  z_source := z_source
  factors_z := factors_z
/-- An arrow point consists of a with-section pair and an arrow through its open. -/
theorem ArrowPoint.spec (G : GroupoidAlgebraicSpace B) {T : Over S}
    (p : ArrowPoint G T) :
    p.z ≫ G.s.left = p.a ∧
      Set.range (Points.map (arrowSection G p)) ⊆ p.Z := by
  refine ⟨p.z_source, ?_⟩
  obtain ⟨ℓ, hfst, hsnd⟩ := p.factors_z
  have hℓ : ℓ ≫ (OpenSubspace.fromOpens p.Z).ι = arrowSection G p := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, arrowSection, pullback.lift_fst] using hfst
    · simpa only [Category.assoc, arrowSection, pullback.lift_snd] using hsnd
  rintro _ ⟨x, rfl⟩
  rw [← hℓ, Points.map_comp]
  change Points.map (OpenSubspace.fromOpens p.Z).ι (Points.map ℓ x) ∈
    (p.Z : Set (Points (pullback p.a G.s.left)))
  rw [← OpenSubspace.fromOpens_pointsSet p.Z]
  exact ⟨_, rfl⟩
/-- The structure morphism `T ⟶ B` associated to an arrow point. -/
def pointToB (G : GroupoidAlgebraicSpace B) {T : Over S} (p : ArrowPoint G T) :
    ofOver T ⟶ B :=
  p.a ≫ G.U.hom
/-- The object of `Over B` associated to an arrow point. -/
def pointOver (G : GroupoidAlgebraicSpace B) {T : Over S} (p : ArrowPoint G T) :
    Over B :=
  Over.mk (pointToB G p)
/-- The arrow `z` is a morphism over `B`. -/
theorem zOver_w (G : GroupoidAlgebraicSpace B) {T : Over S} (p : ArrowPoint G T) :
    p.z ≫ G.R.hom = (pointOver G p).hom := by
  change p.z ≫ G.R.hom = p.a ≫ G.U.hom
  rw [← Over.w G.s, ← Category.assoc, p.z_source]
/-- The arrow of an arrow point as a morphism in `Over B`. -/
def zOver (G : GroupoidAlgebraicSpace B) {T : Over S} (p : ArrowPoint G T) :
    pointOver G p ⟶ G.R :=
  Over.homMk p.z (zOver_w G p)
/-- The arrow of an arrow point as a morphism from `Over.mk σ`. -/
def zOverAs (G : GroupoidAlgebraicSpace B) {T : Over S} (p : ArrowPoint G T)
    (σ : ofOver T ⟶ B) (hσ : p.z ≫ G.R.hom = σ) : Over.mk σ ⟶ G.R :=
  Over.homMk p.z hσ
/-- The fibre product `T ×_U R` as an object over `B`. -/
private def fiberOver (G : GroupoidAlgebraicSpace B) {T : Over S} (p : ArrowPoint G T) :
    Over B :=
  Over.mk (pullback.fst p.a G.s.left ≫ p.a ≫ G.U.hom)
/-- The later-arrow projection from the fibre is a morphism over `B`. -/
private theorem laterOver_w (G : GroupoidAlgebraicSpace B) {T : Over S} (p : ArrowPoint G T) :
    pullback.snd p.a G.s.left ≫ G.R.hom = (fiberOver G p).hom := by
  change pullback.snd p.a G.s.left ≫ G.R.hom =
    pullback.fst p.a G.s.left ≫ p.a ≫ G.U.hom
  rw [← Over.w G.s, ← Category.assoc, ← pullback.condition, Category.assoc]
/-- The later arrow of a fibre point, as a morphism in `Over B`. -/
private def laterOver (G : GroupoidAlgebraicSpace B) {T : Over S} (p : ArrowPoint G T) :
    fiberOver G p ⟶ G.R :=
  Over.homMk (pullback.snd p.a G.s.left) (laterOver_w G p)
/-- The earlier arrow `i ∘ z` from the fibre is a morphism over `B`. -/
private theorem earlierOver_w (G : GroupoidAlgebraicSpace B) {T : Over S} (p : ArrowPoint G T) :
    (pullback.fst p.a G.s.left ≫ p.z ≫ G.i.left) ≫ G.R.hom =
      (fiberOver G p).hom := by
  change (pullback.fst p.a G.s.left ≫ p.z ≫ G.i.left) ≫ G.R.hom =
    pullback.fst p.a G.s.left ≫ p.a ≫ G.U.hom
  simp only [Category.assoc, Over.w G.i]
  rw [show p.z ≫ G.R.hom = p.a ≫ G.U.hom from zOver_w G p]
/-- The earlier arrow `i ∘ z` of a fibre point, as a morphism in `Over B`. -/
private def earlierOver (G : GroupoidAlgebraicSpace B) {T : Over S} (p : ArrowPoint G T) :
    fiberOver G p ⟶ G.R :=
  Over.homMk (pullback.fst p.a G.s.left ≫ p.z ≫ G.i.left) (earlierOver_w G p)
/-- The later and earlier fibre arrows are composable. -/
private theorem conjugate_compose_w (G : GroupoidAlgebraicSpace B) {T : Over S}
    (p : ArrowPoint G T) :
    laterOver G p ≫ G.s = earlierOver G p ≫ G.t := by
  apply Over.OverMorphism.ext
  change pullback.snd p.a G.s.left ≫ G.s.left =
    (pullback.fst p.a G.s.left ≫ p.z ≫ G.i.left) ≫ G.t.left
  have hi : G.i.left ≫ G.t.left = G.s.left :=
    congrArg (fun f ↦ f.left) G.inverse_target
  rw [Category.assoc, Category.assoc, hi, p.z_source, pullback.condition]
/-- Right multiplication by `i ∘ z` on the fibre of `s` over `a`. -/
private def conjugateArrow (G : GroupoidAlgebraicSpace B) {T : Over S} (p : ArrowPoint G T) :
    fiberOver G p ⟶ G.R :=
  G.compose (laterOver G p) (earlierOver G p) (conjugate_compose_w G p)
/-- The conjugated arrow has source `t ∘ z`. -/
private theorem conjugateMap_condition (G : GroupoidAlgebraicSpace B) {T : Over S}
    (p : ArrowPoint G T) :
    pullback.fst p.a G.s.left ≫ p.z ≫ G.t.left =
      (conjugateArrow G p).left ≫ G.s.left := by
  change _ = (conjugateArrow G p ≫ G.s).left
  rw [show conjugateArrow G p ≫ G.s = earlierOver G p ≫ G.s from
    G.compose_source _ _ _]
  change _ = (pullback.fst p.a G.s.left ≫ p.z ≫ G.i.left) ≫ G.s.left
  have hi : G.i.left ≫ G.s.left = G.t.left :=
    congrArg (fun f ↦ f.left) G.inverse_source
  simp only [Category.assoc, hi]
/-- The conjugation isomorphism on fibres `c(-, i ∘ z)`. -/
private def conjugateMap (G : GroupoidAlgebraicSpace B) {T : Over S} (p : ArrowPoint G T) :
    pullback p.a G.s.left ⟶ pullback (p.z ≫ G.t.left) G.s.left :=
  pullback.lift (pullback.fst p.a G.s.left) (conjugateArrow G p).left
    (conjugateMap_condition G p)
private theorem conjugateOpen_isOpen (G : GroupoidAlgebraicSpace B) {T : Over S}
    (p : ArrowPoint G T) : IsOpen (Set.image (Points.map (conjugateMap G p)) p.Z) := sorry
/-- The open obtained by conjugating `Z` along `c(-, i ∘ z)`. -/
@[no_expose]
def conjugateOpen (G : GroupoidAlgebraicSpace B) {T : Over S} (p : ArrowPoint G T) :
    Opens (Points (pullback (p.z ≫ G.t.left) G.s.left)) where
  carrier := Set.image (Points.map (conjugateMap G p)) p.Z
  is_open' := conjugateOpen_isOpen G p
private theorem targetPoint_isFinite (G : GroupoidAlgebraicSpace B) {T : Over S}
    (p : ArrowPoint G T) :
    AlgebraicSpace.IsFinite ((OpenSubspace.fromOpens (conjugateOpen G p)).ι ≫
      pullback.fst (p.z ≫ G.t.left) G.s.left) := sorry
private theorem targetPoint_contains_unit (G : GroupoidAlgebraicSpace B) {T : Over S}
    (p : ArrowPoint G T) :
    Set.range (Points.map (FinitePart.unitSection (p.z ≫ G.t.left)
      G.s.left G.e.left (unit_source_left G))) ⊆ conjugateOpen G p := sorry
/-- The target with-section pair `(t ∘ z, c(Z, i ∘ z))`. -/
@[no_expose]
def targetPoint (G : GroupoidAlgebraicSpace B) {T : Over S} (p : ArrowPoint G T) :
    FinitePart.WithSection.Point G.s.left G.e.left (unit_source_left G) T where
  a := p.z ≫ G.t.left
  Z := conjugateOpen G p
  isFinite := targetPoint_isFinite G p
  contains_unit := targetPoint_contains_unit G p
private theorem inversePoint_factors_z (G : GroupoidAlgebraicSpace B) {T : Over S}
    (p : ArrowPoint G T) :
    ∃ ℓ : ofOver T ⟶ (OpenSubspace.fromOpens (targetPoint G p).Z).X,
      ℓ ≫ (OpenSubspace.fromOpens (targetPoint G p).Z).ι ≫ pullback.fst (targetPoint G p).a G.s.left = 𝟙 (ofOver T) ∧
        ℓ ≫ (OpenSubspace.fromOpens (targetPoint G p).Z).ι ≫ pullback.snd (targetPoint G p).a G.s.left = p.z ≫ G.i.left := sorry
/-- The inverse arrow point `(t ∘ z, c(Z, i ∘ z), i ∘ z)`. -/
@[no_expose]
def inversePoint (G : GroupoidAlgebraicSpace B) {T : Over S} (p : ArrowPoint G T) :
    ArrowPoint G T where
  toWithSection := targetPoint G p
  z := p.z ≫ G.i.left
  z_source := by
    change (p.z ≫ G.i.left) ≫ G.s.left = p.z ≫ G.t.left
    rw [Category.assoc, show G.i.left ≫ G.s.left = G.t.left from
      congrArg (fun f ↦ f.left) G.inverse_source]
  factors_z := inversePoint_factors_z G p
private theorem unitPoint_factors_z (G : GroupoidAlgebraicSpace B) {T : Over S}
    (p : FinitePart.WithSection.Point G.s.left G.e.left (unit_source_left G) T) :
    ∃ ℓ : ofOver T ⟶ (OpenSubspace.fromOpens p.Z).X,
      ℓ ≫ (OpenSubspace.fromOpens p.Z).ι ≫ pullback.fst p.a G.s.left = 𝟙 (ofOver T) ∧
        ℓ ≫ (OpenSubspace.fromOpens p.Z).ι ≫ pullback.snd p.a G.s.left = p.a ≫ G.e.left := by
  let ℓ := OpenSubspace.Construction.lift
    (FinitePart.unitSection p.a G.s.left G.e.left (unit_source_left G)) p.contains_unit
  have hℓ : ℓ ≫ (OpenSubspace.fromOpens p.Z).ι =
      FinitePart.unitSection p.a G.s.left G.e.left (unit_source_left G) :=
    OpenSubspace.Construction.lift_ι _ _
  refine ⟨ℓ, ?_, ?_⟩
  · rw [← Category.assoc, hℓ, FinitePart.unitSection_fst]
  · rw [← Category.assoc, hℓ, FinitePart.unitSection_snd]
/-- The identity arrow point `(a, Z, e ∘ a)`. -/
@[no_expose]
def unitPoint (G : GroupoidAlgebraicSpace B) {T : Over S}
    (p : FinitePart.WithSection.Point G.s.left G.e.left (unit_source_left G) T) :
    ArrowPoint G T where
  toWithSection := p
  z := p.a ≫ G.e.left
  z_source := by rw [Category.assoc, unit_source_left, Category.comp_id]
  factors_z := unitPoint_factors_z G p
/-- Compatible arrow points determine the same structure morphism to `B`. -/
theorem composePoint_over (G : GroupoidAlgebraicSpace B) {T : Over S}
    (later earlier : ArrowPoint G T)
    (h_over : later.a ≫ G.U.hom = earlier.a ≫ G.U.hom) :
    later.z ≫ G.R.hom = pointToB G earlier := by
  exact (zOver_w G later).trans h_over
/-- The later and earlier arrows of a composable pair of arrow points are composable. -/
theorem composePoint_w (G : GroupoidAlgebraicSpace B) {T : Over S}
    (later earlier : ArrowPoint G T)
    (h_over : later.a ≫ G.U.hom = earlier.a ≫ G.U.hom)
    (h_comp : later.z ≫ G.s.left = earlier.z ≫ G.t.left) :
    zOverAs G later (pointToB G earlier) (composePoint_over G later earlier h_over) ≫
        G.s =
      zOver G earlier ≫ G.t := by
  apply Over.OverMorphism.ext
  exact h_comp
private theorem composePoint_factors_z (G : GroupoidAlgebraicSpace B) {T : Over S}
    (later earlier : ArrowPoint G T)
    (h_over : later.a ≫ G.U.hom = earlier.a ≫ G.U.hom)
    (h_comp : later.z ≫ G.s.left = earlier.z ≫ G.t.left)
    (h_family : later.toWithSection = targetPoint G earlier) :
    ∃ ℓ : ofOver T ⟶ (OpenSubspace.fromOpens earlier.Z).X,
      ℓ ≫ (OpenSubspace.fromOpens earlier.Z).ι ≫ pullback.fst earlier.a G.s.left = 𝟙 (ofOver T) ∧
        ℓ ≫ (OpenSubspace.fromOpens earlier.Z).ι ≫ pullback.snd earlier.a G.s.left = (G.compose
        (zOverAs G later (pointToB G earlier)
          (composePoint_over G later earlier h_over))
        (zOver G earlier) (composePoint_w G later earlier h_over h_comp)).left := sorry
/-- The composite arrow point `(u₂, Z₂, z₁ ∘ z₂)` of a composable pair. -/
def composePoint (G : GroupoidAlgebraicSpace B) {T : Over S}
    (later earlier : ArrowPoint G T)
    (h_over : later.a ≫ G.U.hom = earlier.a ≫ G.U.hom)
    (h_comp : later.z ≫ G.s.left = earlier.z ≫ G.t.left)
    (h_family : later.toWithSection = targetPoint G earlier) : ArrowPoint G T where
  toWithSection := earlier.toWithSection
  z :=
    (G.compose
        (zOverAs G later (pointToB G earlier)
          (composePoint_over G later earlier h_over))
        (zOver G earlier) (composePoint_w G later earlier h_over h_comp)).left
  z_source := by
    have hc := congrArg (fun f ↦ f.left)
      (G.compose_source
        (zOverAs G later (pointToB G earlier) (composePoint_over G later earlier h_over))
        (zOver G earlier) (composePoint_w G later earlier h_over h_comp))
    exact hc.trans earlier.z_source
  factors_z := by exact composePoint_factors_z G later earlier h_over h_comp h_family
private theorem ArrowPoint.restrict_factors_z (G : GroupoidAlgebraicSpace B)
    {T T' : Over S} (p : ArrowPoint G T) (h : T' ⟶ T) :
    ∃ ℓ : ofOver T' ⟶ (OpenSubspace.fromOpens (p.toWithSection.restrict h).Z).X,
      ℓ ≫ (OpenSubspace.fromOpens (p.toWithSection.restrict h).Z).ι ≫
          pullback.fst (ofOverMap h ≫ p.a) G.s.left = 𝟙 (ofOver T') ∧
        ℓ ≫ (OpenSubspace.fromOpens (p.toWithSection.restrict h).Z).ι ≫
          pullback.snd (ofOverMap h ≫ p.a) G.s.left = ofOverMap h ≫ p.z := by
  let γ : ofOver T' ⟶ pullback (ofOverMap h ≫ p.a) G.s.left :=
    pullback.lift (𝟙 _) (ofOverMap h ≫ p.z) (by
      simp only [Category.id_comp, Category.assoc, p.z_source])
  have hγ : γ ≫ FinitePart.baseChange h G.s.left p.a =
      ofOverMap h ≫ arrowSection G p := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, FinitePart.baseChange_fst,
        FinitePart.baseChange_snd, γ, arrowSection, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc, Category.id_comp, Category.comp_id]
  let Z' : Opens (Points (pullback (ofOverMap h ≫ p.a) G.s.left)) :=
    Opens.comap (FinitePart.fiberPointsMap h G.s.left p.a) p.Z
  have hmem : Set.range (Points.map γ) ⊆ Z' := by
    rintro _ ⟨x, rfl⟩
    change Points.map (FinitePart.baseChange h G.s.left p.a) (Points.map γ x) ∈ p.Z
    rw [← Points.map_comp, hγ, Points.map_comp]
    exact (ArrowPoint.spec G p).2 ⟨_, rfl⟩
  let ℓ : ofOver T' ⟶ (OpenSubspace.fromOpens Z').X :=
    OpenSubspace.Construction.lift γ hmem
  have hℓ : ℓ ≫ (OpenSubspace.fromOpens Z').ι = γ :=
    OpenSubspace.Construction.lift_ι _ _
  change ∃ ℓ : ofOver T' ⟶ (OpenSubspace.fromOpens Z').X,
    ℓ ≫ (OpenSubspace.fromOpens Z').ι ≫ pullback.fst (ofOverMap h ≫ p.a) G.s.left = 𝟙 _ ∧
      ℓ ≫ (OpenSubspace.fromOpens Z').ι ≫ pullback.snd (ofOverMap h ≫ p.a) G.s.left = ofOverMap h ≫ p.z
  refine ⟨ℓ, ?_, ?_⟩
  · rw [← Category.assoc, hℓ]
    exact pullback.lift_fst _ _ _
  · rw [← Category.assoc, hℓ]
    exact pullback.lift_snd _ _ _
/-- Base change of an arrow point along `h : T' ⟶ T`. -/
@[no_expose]
def ArrowPoint.restrict (G : GroupoidAlgebraicSpace B) {T T' : Over S}
    (p : ArrowPoint G T) (h : T' ⟶ T) : ArrowPoint G T' where
  toWithSection := p.toWithSection.restrict h
  z := ofOverMap h ≫ p.z
  z_source := by
    change (ofOverMap h ≫ p.z) ≫ G.s.left = ofOverMap h ≫ p.a
    rw [Category.assoc, p.z_source]
  factors_z := ArrowPoint.restrict_factors_z G p h
/-- Equality of the finite family and the arrow determines an arrow point. -/
theorem ArrowPoint.ext_data (G : GroupoidAlgebraicSpace B) {T : Over S}
    {p q : ArrowPoint G T} (hp : p.toWithSection.toPoint = q.toWithSection.toPoint)
    (hz : p.z = q.z) : p = q := by
  rcases p with ⟨⟨p, hunitp⟩, z, hs, hf⟩
  rcases q with ⟨⟨q, hunitq⟩, w, ht, hg⟩
  cases hp
  cases hz
  rfl
theorem ArrowPoint.restrict_id (G : GroupoidAlgebraicSpace B) {T : Over S}
    (p : ArrowPoint G T) : p.restrict G (𝟙 T) = p := by
  apply ArrowPoint.ext_data
  · exact FinitePart.Point.restrict_id p.toWithSection.toPoint
  · change ofOverMap (𝟙 T) ≫ p.z = p.z
    change (yoneda.map (𝟙 T) : yoneda.obj T ⟶ yoneda.obj T) ≫
      (p.z : yoneda.obj T ⟶ G.R.left.functorOfPoints) = p.z
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
theorem ArrowPoint.restrict_comp (G : GroupoidAlgebraicSpace B)
    {T T' T'' : Over S} (p : ArrowPoint G T) (h : T' ⟶ T) (k : T'' ⟶ T') :
    (p.restrict G h).restrict G k = p.restrict G (k ≫ h) := by
  apply ArrowPoint.ext_data
  · exact FinitePart.Point.restrict_comp p.toWithSection.toPoint h k
  · change ofOverMap k ≫ (ofOverMap h ≫ p.z) = ofOverMap (k ≫ h) ≫ p.z
    change (yoneda.map k : yoneda.obj T'' ⟶ yoneda.obj T') ≫
      ((yoneda.map h : yoneda.obj T' ⟶ yoneda.obj T) ≫
        (p.z : yoneda.obj T ⟶ G.R.left.functorOfPoints)) =
      (yoneda.map (k ≫ h) : yoneda.obj T'' ⟶ yoneda.obj T) ≫ p.z
    erw [CategoryTheory.Functor.map_comp, Category.assoc]
/-- Translation changes the base point to the target of the chosen arrow. -/
@[simp] theorem targetPoint_a (G : GroupoidAlgebraicSpace B) {T : Over S} (p : ArrowPoint G T) :
    (targetPoint G p).a = p.z ≫ G.t.left := by
  exact congrArg (fun z : ofOver T ⟶ G.R.left ↦ z ≫ G.t.left) (rfl : p.z = p.z)
/-- The unit operation retains the original identity arrow. -/
@[simp] theorem unitPoint_z (G : GroupoidAlgebraicSpace B) {T : Over S}
    (p : FinitePart.WithSection.Point G.s.left G.e.left (unit_source_left G) T) :
    (unitPoint G p).z = p.a ≫ G.e.left := by
  exact congrArg (fun a : ofOver T ⟶ G.U.left ↦ a ≫ G.e.left) (rfl : p.a = p.a)
/-- The inverse operation retains the original inverse arrow. -/
@[simp] theorem inversePoint_z (G : GroupoidAlgebraicSpace B) {T : Over S} (p : ArrowPoint G T) :
    (inversePoint G p).z = p.z ≫ G.i.left := by
  exact congrArg (fun z : ofOver T ⟶ G.R.left ↦ z ≫ G.i.left) (rfl : p.z = p.z)
/-- The unit operation preserves its finite family. -/
@[simp] theorem unitPoint_toWithSection (G : GroupoidAlgebraicSpace B) {T : Over S}
    (p : FinitePart.WithSection.Point G.s.left G.e.left (unit_source_left G) T) :
    (unitPoint G p).toWithSection = p := by
  exact congrArg id (rfl : p = p)
/-- The inverse operation has the translated finite family as its source. -/
@[simp] theorem inversePoint_toWithSection (G : GroupoidAlgebraicSpace B) {T : Over S}
    (p : ArrowPoint G T) : (inversePoint G p).toWithSection = targetPoint G p := by
  exact congrArg id (rfl : targetPoint G p = targetPoint G p)
end AlgebraicGeometry.GroupoidAlgebraicSpace
