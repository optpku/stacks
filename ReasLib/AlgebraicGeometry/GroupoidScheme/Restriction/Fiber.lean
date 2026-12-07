module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction.Presentation
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction.Saturation
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Stabilizer.Morphism
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange

/-!
# Fibres of restricted groupoid schemes

This module constructs the slicing source morphism associated to a restriction of a groupoid
scheme, compares its fixed fibres with those of the restricted source, and records the behaviour
of the distinguished identity points in source and stabilizer fibres.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The restricted source map is the pullback of the slicing source map along `g`. -/
theorem restrictionSourceSquare {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) :
    IsPullback (pullbackToTargetSquare G g).left (G.pullback g).s.left
      (G.saturationMap g).left g.left := by
  have h := (IsPullback.of_hasPullback (Limits.pullback.fst G.s g)
    (Limits.pullback.snd g G.t)).paste_horiz (IsPullback.of_hasPullback G.s g).flip
  have h' : IsPullback (pullbackToTargetSquare G g) (G.toPreRelation.pullback g).s
      (G.saturationMap g) g := by
    refine h.flip.of_iso' (pullbackArrowIso G g) (Iso.refl _) (Iso.refl _)
      (Iso.refl _) ?_ ?_ ?_ ?_
    · simpa only [pullbackArrowIso, pullbackToIterated, Iso.refl_hom, Category.comp_id] using
        (Limits.pullback.lift_snd (pullbackToSourceSquare G g)
          (pullbackToTargetSquare G g) (pullbackToIterated_condition G g))
    · simpa only [Iso.refl_hom, Category.assoc, Category.comp_id] using
        pullbackArrowIso_hom_upper_snd G g
    · simp [saturationMap]
    · simp
  exact (Over.forget S).map_isPullback h'

/-- The canonical map from the restricted source fibre to the corresponding fibre of the
slicing source map. -/
def sliceFiberMap {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) (u' : U'.left) :
    (G.pullback g).s.left.fiber u' ⟶ (G.saturationMap g).left.fiber (g.left u') :=
  Scheme.Hom.baseChangeFiberMap (G.saturationMap g).left g.left
    (pullbackToTargetSquare G g).left (G.pullback g).s.left
    (restrictionSourceSquare G g) u'

/-- The slicing fibre map is compatible with the maps to the restricted and original
arrow schemes. -/
theorem sliceFiberMap_fiberι {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (u' : U'.left) :
    sliceFiberMap G g u' ≫ (G.saturationMap g).left.fiberι (g.left u') =
      (G.pullback g).s.left.fiberι u' ≫ (pullbackToTargetSquare G g).left := by
  exact Limits.pullback.lift_fst _ _ _

/-- The source fibre of a restricted groupoid is the residue-field base change of the
corresponding slicing-source fibre. -/
theorem sliceFiberMap_isPullback {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (u' : U'.left) :
    IsPullback (sliceFiberMap G g u')
      ((G.pullback g).s.left.fiberToSpecResidueField u')
      ((G.saturationMap g).left.fiberToSpecResidueField (g.left u'))
      (Spec.map (g.left.residueFieldMap u')) := by
  exact isPullback_fiberToSpecResidueField_of_isPullback (restrictionSourceSquare G g) u'

/-- The identity arrow over `u` has source `u`. -/
theorem sourceUnit_mem {S : Scheme.{u}} (G : GroupoidScheme S) (u : G.U.left) :
    G.s.left (G.e.left u) = u := by
  change (G.e ≫ G.s).left u = u
  rw [G.identity_source]
  rfl

/-- The identity arrow as a point of the scheme-theoretic source fibre. -/
def sourceFiberUnit {S : Scheme.{u}} (G : GroupoidScheme S) (u : G.U.left) :
    Scheme.Hom.fiber G.s.left u :=
  (Scheme.Hom.fiberHomeo G.s.left u).symm ⟨G.e.left u, sourceUnit_mem G u⟩

/-- The source-fibre identity point projects to the groupoid identity arrow. -/
theorem sourceFiberUnit_fiberι {S : Scheme.{u}} (G : GroupoidScheme S)
    (u : G.U.left) :
    Scheme.Hom.fiberι G.s.left u (sourceFiberUnit G u) = G.e.left u := by
  exact Scheme.Hom.fiberι_fiberHomeo_symm _ _ _

/-- The stabilizer unit over `u` maps back to `u`. -/
theorem stabilizerOne_mem {S : Scheme.{u}} (G : GroupoidScheme S) (u : G.U.left) :
    (PreRelation.stabilizer G.toPreRelation).hom.left
      ((stabilizerOne G).left.left u) = u := by
  have h : stabilizerOneLift G ≫ G.toPreRelation.stabilizer.hom = 𝟙 G.U :=
    Limits.pullback.lift_snd _ _ _
  exact congrArg (fun f : G.U ⟶ G.U ↦ f.left u) h

/-- The stabilizer unit as a point of the scheme-theoretic stabilizer fibre. -/
def stabilizerFiberUnit {S : Scheme.{u}} (G : GroupoidScheme S) (u : G.U.left) :
    Scheme.Hom.fiber (PreRelation.stabilizer G.toPreRelation).hom.left u :=
  (Scheme.Hom.fiberHomeo (PreRelation.stabilizer G.toPreRelation).hom.left u).symm
    ⟨(stabilizerOne G).left.left u, stabilizerOne_mem G u⟩

/-- The stabilizer-fibre identity point projects to the unit of the stabilizer. -/
theorem stabilizerFiberUnit_fiberι {S : Scheme.{u}} (G : GroupoidScheme S)
    (u : G.U.left) :
    Scheme.Hom.fiberι (PreRelation.stabilizer G.toPreRelation).hom.left u
        (stabilizerFiberUnit G u) =
      (stabilizerOne G).left.left u := by
  exact Scheme.Hom.fiberι_fiberHomeo_symm _ _ _

/-- The stabilizer-fibre identity point maps to the identity arrow in the arrow scheme. -/
theorem stabilizerFiberUnit_toArrows {S : Scheme.{u}} (G : GroupoidScheme S)
    (u : G.U.left) :
    (PreRelation.stabilizerToArrows G.toPreRelation).left
        (Scheme.Hom.fiberι (PreRelation.stabilizer G.toPreRelation).hom.left u
          (stabilizerFiberUnit G u)) =
      G.e.left u := by
  rw [stabilizerFiberUnit_fiberι]
  have h : stabilizerOneLift G ≫ G.toPreRelation.stabilizerToArrows = G.e :=
    Limits.pullback.lift_fst _ _ _
  exact congrArg (fun f : G.U ⟶ G.R ↦ f.left u) h

/-- The restriction map sends the restricted identity arrow to the original identity arrow. -/
theorem restrictionArrow_unit {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (u' : U'.left) :
    (pullbackHom G g).arrow.left ((G.pullback g).e.left u') =
      G.e.left (g.left u') := by
  have h : pullbackIdentity G g ≫ pullbackArrow G g = g ≫ G.e :=
    Limits.pullback.lift_fst _ _ _
  exact congrArg (fun f : U' ⟶ G.R ↦ f.left u') h

/-- The square of source maps underlying the restriction morphism commutes. -/
theorem pullbackHom_source_condition {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) :
    (pullbackHom G g).arrow.left ≫ G.s.left =
      (G.pullback g).s.left ≫ g.left := by
  change (pullbackArrow G g ≫ G.s).left =
    ((G.toPreRelation.pullback g).s ≫ g).left
  apply congrArg (fun f : (G.toPreRelation.pullback g).left ⟶ G.U ↦ f.left)
  change Limits.pullback.fst (prod.lift G.t G.s) (prod.map g g) ≫ G.s =
    (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.snd) ≫ g
  simpa only [Category.assoc, prod.map_snd, prod.lift_snd] using
    congrArg (fun f ↦ f ≫ prod.snd)
      (Limits.pullback.condition (f := prod.lift G.t G.s) (g := prod.map g g))

/-- The canonical map from a restricted source fibre to the original source fibre. -/
def sourceFiberMap {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) (u' : U'.left) :
    Scheme.Hom.fiber (G.pullback g).s.left u' ⟶
      Scheme.Hom.fiber G.s.left (g.left u') :=
  Scheme.Hom.fiberMap (G.pullback g).s.left (pullbackHom G g).arrow.left
    g.left G.s.left (CommSq.mk (pullbackHom_source_condition G g)) u'

/-- The restricted source-fibre map is compatible with the maps to the arrow schemes. -/
theorem sourceFiberMap_fiberι {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (u' : U'.left) :
    sourceFiberMap G g u' ≫ Scheme.Hom.fiberι G.s.left (g.left u') =
      Scheme.Hom.fiberι (G.pullback g).s.left u' ≫
        (pullbackHom G g).arrow.left := by
  exact Limits.pullback.lift_fst _ _ _

/-- The restricted source-fibre identity point maps to the original source-fibre identity
point. -/
theorem sourceFiberMap_unit {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (u' : U'.left) :
    sourceFiberMap G g u' (sourceFiberUnit (G.pullback g) u') =
      sourceFiberUnit G (g.left u') := by
  apply (G.s.left.fiberι (g.left u')).isEmbedding.injective
  rw [sourceFiberUnit_fiberι]
  change (sourceFiberMap G g u' ≫ G.s.left.fiberι (g.left u'))
    (sourceFiberUnit (G.pullback g) u') = _
  rw [sourceFiberMap_fiberι]
  change (pullbackHom G g).arrow.left
    ((G.pullback g).s.left.fiberι u' (sourceFiberUnit (G.pullback g) u')) = _
  rw [sourceFiberUnit_fiberι, restrictionArrow_unit]

/-- The canonical map from the stabilizer of a restriction to the original stabilizer. -/
def restrictionStabilizerMap {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) :
    (PreRelation.stabilizer (G.pullback g).toPreRelation).left ⟶
      (PreRelation.stabilizer G.toPreRelation).left :=
  (pullbackHom G g).stabilizerMap

/-- The restriction stabilizer map is compatible with the maps to the arrow schemes. -/
theorem restrictionStabilizerMap_toArrows {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) :
    restrictionStabilizerMap G g ≫ G.toPreRelation.stabilizerToArrows =
      (G.pullback g).toPreRelation.stabilizerToArrows ≫ (pullbackHom G g).arrow := by
  exact Limits.pullback.lift_fst _ _ _

/-- The restriction stabilizer map lies over `g`. -/
theorem restrictionStabilizerMap_base {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) :
    (restrictionStabilizerMap G g).left ≫
        (PreRelation.stabilizer G.toPreRelation).hom.left =
      (PreRelation.stabilizer (G.pullback g).toPreRelation).hom.left ≫
        g.left := by
  have h : restrictionStabilizerMap G g ≫ G.toPreRelation.stabilizer.hom =
      (G.pullback g).toPreRelation.stabilizer.hom ≫ g :=
    Limits.pullback.lift_snd _ _ _
  exact congrArg (fun f : (G.pullback g).toPreRelation.stabilizer.left ⟶ G.U ↦ f.left) h

/-- The canonical map from a restricted stabilizer fibre to the original stabilizer fibre. -/
def stabilizerFiberMap {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) (u' : U'.left) :
    Scheme.Hom.fiber
        (PreRelation.stabilizer (G.pullback g).toPreRelation).hom.left u' ⟶
      Scheme.Hom.fiber (PreRelation.stabilizer G.toPreRelation).hom.left
        (g.left u') :=
  Scheme.Hom.fiberMap (PreRelation.stabilizer (G.pullback g).toPreRelation).hom.left
    (restrictionStabilizerMap G g).left g.left
    (PreRelation.stabilizer G.toPreRelation).hom.left
      (CommSq.mk (restrictionStabilizerMap_base G g)) u'

/-- The restricted stabilizer-fibre map is compatible with the maps to the stabilizer
carriers. -/
theorem stabilizerFiberMap_fiberι {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (u' : U'.left) :
    stabilizerFiberMap G g u' ≫
        Scheme.Hom.fiberι (PreRelation.stabilizer G.toPreRelation).hom.left
          (g.left u') =
      Scheme.Hom.fiberι
          (PreRelation.stabilizer (G.pullback g).toPreRelation).hom.left u' ≫
        (restrictionStabilizerMap G g).left := by
  exact Limits.pullback.lift_fst _ _ _

/-- The restricted stabilizer-fibre identity point maps to the original stabilizer-fibre
identity point. -/
theorem stabilizerFiberMap_unit {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) (u' : U'.left) :
    stabilizerFiberMap G g u' (stabilizerFiberUnit (G.pullback g) u') =
      stabilizerFiberUnit G (g.left u') := by
  set_option backward.isDefEq.respectTransparency false in
    let g' : (G.pullback g).U ⟶ G.U := g
    have hOne (H : GroupoidScheme S) :
        stabilizerOneLift H ≫ H.toPreRelation.stabilizerToArrows = H.e :=
      Limits.pullback.lift_fst _ _ _
    have hBase (H : GroupoidScheme S) :
        stabilizerOneLift H ≫ H.toPreRelation.stabilizer.hom = 𝟙 H.U :=
      Limits.pullback.lift_snd _ _ _
    have he : (G.pullback g).e ≫ (pullbackHom G g).arrow = g' ≫ G.e :=
      Limits.pullback.lift_fst _ _ _
    have hunit : stabilizerOneLift (G.pullback g) ≫ restrictionStabilizerMap G g =
        g' ≫ stabilizerOneLift G := by
      apply Limits.pullback.hom_ext
      · change (stabilizerOneLift (G.pullback g) ≫ restrictionStabilizerMap G g) ≫
            G.toPreRelation.stabilizerToArrows =
          (g' ≫ stabilizerOneLift G) ≫ G.toPreRelation.stabilizerToArrows
        calc
          _ = stabilizerOneLift (G.pullback g) ≫
              (restrictionStabilizerMap G g ≫ G.toPreRelation.stabilizerToArrows) :=
            Category.assoc _ _ _
          _ = stabilizerOneLift (G.pullback g) ≫
              ((G.pullback g).toPreRelation.stabilizerToArrows ≫ (pullbackHom G g).arrow) :=
            congrArg (fun f ↦ stabilizerOneLift (G.pullback g) ≫ f)
              (restrictionStabilizerMap_toArrows G g)
          _ = (stabilizerOneLift (G.pullback g) ≫
              (G.pullback g).toPreRelation.stabilizerToArrows) ≫ (pullbackHom G g).arrow :=
            (Category.assoc _ _ _).symm
          _ = (G.pullback g).e ≫ (pullbackHom G g).arrow :=
            congrArg (fun f ↦ f ≫ (pullbackHom G g).arrow) (hOne (G.pullback g))
          _ = g' ≫ G.e := he
          _ = g' ≫ (stabilizerOneLift G ≫ G.toPreRelation.stabilizerToArrows) :=
            congrArg (fun f ↦ g' ≫ f) (hOne G).symm
          _ = _ := (Category.assoc _ _ _).symm
      · change (stabilizerOneLift (G.pullback g) ≫ restrictionStabilizerMap G g) ≫
            G.toPreRelation.stabilizer.hom =
          (g' ≫ stabilizerOneLift G) ≫ G.toPreRelation.stabilizer.hom
        have hb : restrictionStabilizerMap G g ≫ G.toPreRelation.stabilizer.hom =
            (G.pullback g).toPreRelation.stabilizer.hom ≫ g' :=
          Limits.pullback.lift_snd _ _ _
        calc
          _ = stabilizerOneLift (G.pullback g) ≫
              (restrictionStabilizerMap G g ≫ G.toPreRelation.stabilizer.hom) :=
            Category.assoc _ _ _
          _ = stabilizerOneLift (G.pullback g) ≫
              ((G.pullback g).toPreRelation.stabilizer.hom ≫ g') :=
            congrArg (fun f ↦ stabilizerOneLift (G.pullback g) ≫ f) hb
          _ = (stabilizerOneLift (G.pullback g) ≫
              (G.pullback g).toPreRelation.stabilizer.hom) ≫ g' :=
            (Category.assoc _ _ _).symm
          _ = 𝟙 _ ≫ g' := congrArg (fun f ↦ f ≫ g') (hBase (G.pullback g))
          _ = g' := Category.id_comp g'
          _ = g' ≫ 𝟙 _ := (Category.comp_id g').symm
          _ = g' ≫ (stabilizerOneLift G ≫ G.toPreRelation.stabilizer.hom) :=
            congrArg (fun f ↦ g' ≫ f) (hBase G).symm
          _ = _ := (Category.assoc _ _ _).symm
    apply ((PreRelation.stabilizer G.toPreRelation).hom.left.fiberι
      (g.left u')).isEmbedding.injective
    rw [stabilizerFiberUnit_fiberι]
    change (stabilizerFiberMap G g u' ≫
        (PreRelation.stabilizer G.toPreRelation).hom.left.fiberι (g.left u'))
      (stabilizerFiberUnit (G.pullback g) u') = _
    rw [stabilizerFiberMap_fiberι]
    change (restrictionStabilizerMap G g).left
      ((PreRelation.stabilizer (G.pullback g).toPreRelation).hom.left.fiberι u'
        (stabilizerFiberUnit (G.pullback g) u')) = _
    rw [stabilizerFiberUnit_fiberι]
    exact congrArg (fun f : U' ⟶ G.toPreRelation.stabilizer.left ↦ f.left u') hunit

end AlgebraicGeometry.GroupoidScheme
