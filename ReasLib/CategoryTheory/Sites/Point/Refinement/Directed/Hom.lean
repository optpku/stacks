module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Directed.Hom.Fixed

/-!
# Bundled morphisms of directed refinements

This file owns identity and composition of bundled directed refinements,
together with their source-system reconstruction, fixed-endpoint bridge,
fiber maps, and computation rules. Fixed-endpoint operations live in
`Directed.Hom.Fixed`.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v w r r' r'' r''' q

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

namespace DirectedRefinement

variable {C : Type u} [Category.{v} C]
variable {ι : Type w} [Preorder ι] {S : ιᵒᵖ ⥤ C}

/-- The identity directed refinement of a directed inverse system. -/
noncomputable def id (T : DirectedInverseSystem.{u, v, r, q} C) :
    DirectedRefinement.{u, v, r, r, q} T.diagram where
  sourceNonempty := T.nonempty
  sourceDirected := T.directed
  sourceEssentiallySmall := T.fiberEssentiallySmall
  target := T
  embedding := OrderEmbedding.id T.index
  restrictionIso := (Functor.leftUnitor T.diagram).symm

/-- The identity directed refinement retains its system as target. -/
@[simp]
theorem id.target (T : DirectedInverseSystem.{u, v, r, q} C) :
    (id T).target = T := rfl

/-- The identity directed refinement uses the identity order embedding. -/
@[simp]
theorem id.embedding (T : DirectedInverseSystem.{u, v, r, q} C) :
    (id T).embedding = OrderEmbedding.id T.index := rfl

/-- Compose two directed refinements without exposing their smallness implementation details. -/
noncomputable def comp
    (R : DirectedRefinement.{u, v, w, r, q} S)
    (Q : DirectedRefinement.{u, v, r, r', q} R.target.diagram) :
    DirectedRefinement.{u, v, w, r', q} S where
  sourceNonempty := R.sourceNonempty
  sourceDirected := R.sourceDirected
  sourceEssentiallySmall := R.sourceEssentiallySmall
  target := Q.target
  embedding := R.embedding.comp Q.embedding
  restrictionIso := Reindexing.OrderEmbedding.compIso R.embedding Q.embedding
    R.restrictionIso Q.restrictionIso

/-- A composite directed refinement has the target of its second factor. -/
@[simp]
theorem comp.target
    (R : DirectedRefinement.{u, v, w, r, q} S)
    (Q : DirectedRefinement.{u, v, r, r', q} R.target.diagram) :
    (R.comp Q).target = Q.target := rfl

/-- The embedding of a composite directed refinement is the composite of its
embeddings. -/
@[simp]
theorem comp.embedding
    (R : DirectedRefinement.{u, v, w, r, q} S)
    (Q : DirectedRefinement.{u, v, r, r', q} R.target.diagram) :
    (R.comp Q).embedding = R.embedding.comp Q.embedding := rfl

/-- The restriction isomorphism of a composite directed refinement is the
canonical composite reindexing isomorphism. -/
@[simp]
theorem comp.restrictionIso
    (R : DirectedRefinement.{u, v, w, r, q} S)
    (Q : DirectedRefinement.{u, v, r, r', q} R.target.diagram) :
    (R.comp Q).restrictionIso =
      Reindexing.OrderEmbedding.compIso R.embedding Q.embedding
        R.restrictionIso Q.restrictionIso := rfl

/-- The source directed inverse system reconstructed from a directed refinement. This is the
canonical owner of the source nonemptiness, directedness, and smallness data. -/
noncomputable def sourceSystem
    (R : DirectedRefinement.{u, v, w, r, q} S) :
    DirectedInverseSystem.{u, v, w, q} C where
  index := Preord.of ι
  nonempty := R.sourceNonempty
  directed := R.sourceDirected
  diagram := S
  fiberEssentiallySmall := R.sourceEssentiallySmall

/-- The reconstructed source system has the original source index. -/
@[simp]
theorem sourceSystem.index
    (R : DirectedRefinement.{u, v, w, r, q} S) :
    R.sourceSystem.index = Preord.of ι := rfl

/-- The reconstructed source system retains the original source diagram. -/
@[simp]
theorem sourceSystem.diagram
    (R : DirectedRefinement.{u, v, w, r, q} S) :
    R.sourceSystem.diagram = S := rfl

/-- Left composition by the identity directed refinement leaves a refinement
unchanged. -/
@[simp]
theorem id_comp (R : DirectedRefinement.{u, v, w, r, q} S) :
    (id R.sourceSystem).comp R = R := by
  let f : DirectedInverseSystem.RefinementHom R.sourceSystem R.target :=
    { embedding := R.embedding, restrictionIso := R.restrictionIso }
  calc
    (id R.sourceSystem).comp R =
        (DirectedInverseSystem.RefinementHom.comp
          (DirectedInverseSystem.RefinementHom.id R.sourceSystem) f).toDirected := by
      rfl
    _ = f.toDirected := congrArg DirectedInverseSystem.RefinementHom.toDirected
      (DirectedInverseSystem.RefinementHom.id_comp f)
    _ = R := by
      cases R
      rfl

/-- Right composition by the identity directed refinement leaves a refinement
unchanged. -/
@[simp]
theorem comp_id (R : DirectedRefinement.{u, v, w, r, q} S) :
    R.comp (id R.target) = R := by
  let f : DirectedInverseSystem.RefinementHom R.sourceSystem R.target :=
    { embedding := R.embedding, restrictionIso := R.restrictionIso }
  have h₁ : R.comp (id R.target) =
      (DirectedInverseSystem.RefinementHom.comp
        f (DirectedInverseSystem.RefinementHom.id R.target)).toDirected := by rfl
  have h₂ : (DirectedInverseSystem.RefinementHom.comp
      f (DirectedInverseSystem.RefinementHom.id R.target)).toDirected = f.toDirected :=
    congrArg DirectedInverseSystem.RefinementHom.toDirected
      (DirectedInverseSystem.RefinementHom.comp_id f)
  have h₃ : f.toDirected = R := by cases R; rfl
  exact h₁.trans (h₂.trans h₃)

/-- Composition of directed refinements is associative. -/
theorem comp_assoc
    (R : DirectedRefinement.{u, v, w, r, q} S)
    (Q : DirectedRefinement.{u, v, r, r', q} R.target.diagram)
    (P : DirectedRefinement.{u, v, r', r'', q} Q.target.diagram) :
    (R.comp Q).comp P = R.comp (Q.comp P) := by
  let f : DirectedInverseSystem.RefinementHom R.sourceSystem R.target :=
    { embedding := R.embedding, restrictionIso := R.restrictionIso }
  let g : DirectedInverseSystem.RefinementHom R.target Q.target :=
    { embedding := Q.embedding, restrictionIso := Q.restrictionIso }
  let h : DirectedInverseSystem.RefinementHom Q.target P.target :=
    { embedding := P.embedding, restrictionIso := P.restrictionIso }
  have h₁ : (R.comp Q).comp P =
      (DirectedInverseSystem.RefinementHom.comp
        (DirectedInverseSystem.RefinementHom.comp f g) h).toDirected := by rfl
  have h₂ : (DirectedInverseSystem.RefinementHom.comp
      (DirectedInverseSystem.RefinementHom.comp f g) h).toDirected =
      (DirectedInverseSystem.RefinementHom.comp f
        (DirectedInverseSystem.RefinementHom.comp g h)).toDirected :=
    congrArg DirectedInverseSystem.RefinementHom.toDirected
      (DirectedInverseSystem.RefinementHom.comp_assoc f g h)
  have h₃ : (DirectedInverseSystem.RefinementHom.comp f
      (DirectedInverseSystem.RefinementHom.comp g h)).toDirected =
      R.comp (Q.comp P) := by rfl
  exact h₁.trans (h₂.trans h₃)

/-- The fixed-endpoint refinement morphism represented by a directed refinement. This bridges the
source-data packaging to `DirectedInverseSystem.RefinementHom`. -/
noncomputable def toRefinementHom
    (R : DirectedRefinement.{u, v, w, r, q} S) :
    DirectedInverseSystem.RefinementHom R.sourceSystem R.target where
  embedding := R.embedding
  restrictionIso := R.restrictionIso

/-- Passing to the fixed-endpoint interface preserves the refinement
embedding. -/
@[simp]
theorem toRefinementHom.embedding
    (R : DirectedRefinement.{u, v, w, r, q} S) :
    R.toRefinementHom.embedding = R.embedding := rfl

/-- Passing to the fixed-endpoint interface preserves the restriction
isomorphism. -/
@[simp]
theorem toRefinementHom.restrictionIso
    (R : DirectedRefinement.{u, v, w, r, q} S) :
    R.toRefinementHom.restrictionIso = R.restrictionIso := rfl

/-- Reconstructing the source system of the fixed-endpoint bridge recovers the
original source system. -/
@[simp]
theorem DirectedInverseSystem.RefinementHom.toDirected.sourceSystem
    {X : DirectedInverseSystem.{u, v, w, q} C}
    {Y : DirectedInverseSystem.{u, v, r, q} C}
    (f : DirectedInverseSystem.RefinementHom X Y) :
    f.toDirected.sourceSystem = X := by
  cases X
  rfl

/-- Passing a directed refinement through the fixed-endpoint interface and
back recovers the original refinement. -/
@[simp]
theorem toRefinementHom.toDirected
    (R : DirectedRefinement.{u, v, w, r, q} S) :
    R.toRefinementHom.toDirected = R := by
  cases R
  rfl

/-- The object fiber of the source system, using the smallness data stored in a directed
refinement. -/
noncomputable def sourceFiber [LocallySmall.{q} C]
    (R : DirectedRefinement.{u, v, w, r, q} S) :
    C ⥤ Type q :=
  R.sourceSystem.fiber

/-- The object-fiber map induced by a directed refinement. -/
noncomputable def fiberMap [LocallySmall.{q} C]
    (R : DirectedRefinement.{u, v, w, r, q} S) :
    R.sourceFiber ⟶ R.target.fiber :=
  R.toRefinementHom.fiberMap

/-- The fixed-endpoint bridge induces the same object-fiber map as the bundled
directed refinement. -/
@[simp]
theorem toRefinementHom.fiberMap [LocallySmall.{q} C]
    (R : DirectedRefinement.{u, v, w, r, q} S) :
    R.toRefinementHom.fiberMap = R.fiberMap := rfl

/-- The fiber map of the identity refinement is the identity. -/
@[simp]
theorem id.fiberMap [LocallySmall.{q} C]
    (T : DirectedInverseSystem.{u, v, r, q} C) :
    (id T).fiberMap = 𝟙 T.fiber := by
  change (DirectedInverseSystem.RefinementHom.id T).fiberMap = 𝟙 T.fiber
  exact DirectedInverseSystem.RefinementHom.id.fiberMap T

/-- The fiber map of a composite directed refinement is the composite of its fiber maps. -/
@[simp]
theorem comp.fiberMap [LocallySmall.{q} C]
    (R : DirectedRefinement.{u, v, w, r, q} S)
    (Q : DirectedRefinement.{u, v, r, r', q} R.target.diagram) :
    (R.comp Q).fiberMap = R.fiberMap ≫ Q.fiberMap := by
  change (R.toRefinementHom.comp Q.toRefinementHom).fiberMap =
    R.toRefinementHom.fiberMap ≫ Q.toRefinementHom.fiberMap
  exact DirectedInverseSystem.RefinementHom.comp.fiberMap
    R.toRefinementHom Q.toRefinementHom

/-- A canonical source-fiber generator for a directed refinement. -/
noncomputable def sourceMk [LocallySmall.{q} C]
    (R : DirectedRefinement.{u, v, w, r, q} S)
    {U : ιᵒᵖ} {W : C} (f : S.obj U ⟶ W) :
    R.sourceFiber.obj W :=
  R.sourceSystem.fiberMk f

/-- The refinement map transports canonical source-fiber generators to target-fiber generators. -/
@[simp]
theorem fiberMap.sourceMk [LocallySmall.{q} C]
    (R : DirectedRefinement.{u, v, w, r, q} S)
    {U : ιᵒᵖ} {W : C} (f : S.obj U ⟶ W) :
    R.fiberMap.app W (R.sourceMk f) =
      R.target.fiberMk (R.restrictionIso.inv.app U ≫ f) := by
  change R.toRefinementHom.fiberMap.app W
      (R.sourceSystem.fiberMk f) =
      R.target.fiberMk
        (R.toRefinementHom.restrictionIso.inv.app U ≫ f)
  exact DirectedInverseSystem.RefinementHom.fiberMap.fiberMk R.toRefinementHom f

/- Data audit: `sourceSystem` and `toRefinementHom` expose their index,
diagram, embedding, and restriction-isomorphism data explicitly. Any `sorryAx`
is confined to extensionality, unit, associativity, and fiber-map computation
proofs. -/

end DirectedRefinement

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
