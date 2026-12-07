module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiAffine.Operations
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Affine
public import ReasLib.CategoryTheory.Limits.ChosenPullback.Canonical
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Descent.MorphismProperty.AffineCriterion
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Effectivity.Local

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace AlgebraicGeometry.QuasiAffineHom

namespace AffineEnvelopeDescent

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true
attribute [local reducible] Scheme.overPseudofunctor
  LocallyDiscrete.mkPseudofunctor pseudofunctorOfIsLocallyDiscrete
  Cat.of Bundled.of Functor.toCatHom Quiver.Hom.toLoc
set_option allowUnsafeReducibility false

variable {S X : Scheme.{u}} (p : X ⟶ S)
    (D : Scheme.DescentData (fun _ : PUnit.{v + 1} ↦ X) (fun _ ↦ p))
    [IsAffine X]

/-- Compatibility of the envelope unit with its specified base-change map. -/
private theorem envelope_baseChange_unit
    {Y B T : Scheme.{u}} [IsAffine B] [IsAffine T]
    (f : Y ⟶ B) (g : T ⟶ B) [Flat g] (hf : QuasiAffineHom f) :
    (Over.pullback g).map (toAffineEnvelope f) =
      toAffineEnvelope (pullback.snd f g) ≫ (affineEnvelopeBaseChangeIso f g hf).hom := by
  apply Over.OverMorphism.ext
  change ((Over.pullback g).map (toAffineEnvelope f)).left =
    (pullback f g).toSpecΓ ≫ affineEnvelopeBaseChangeMap f g
  rw [toSpecΓ_affineEnvelopeBaseChangeMap]
  rfl

/-- The pulled-back unit detects maps to affine schemes. -/
private theorem pullback_envelope_hom_ext
    {Y B T Z : Scheme.{u}} [IsAffine B] [IsAffine T] [IsAffine Z]
    (f : Y ⟶ B) (g : T ⟶ B) [Flat g] (hf : QuasiAffineHom f)
    {a b : ((Over.pullback g).obj (affineEnvelope f)).left ⟶ Z}
    (h : ((Over.pullback g).map (toAffineEnvelope f)).left ≫ a =
      ((Over.pullback g).map (toAffineEnvelope f)).left ≫ b) : a = b := by
  rw [envelope_baseChange_unit f g hf] at h
  apply (cancel_epi (affineEnvelopeBaseChangeIso f g hf).hom.left).mp
  apply ext_of_isAffine
  have hh := congrArg Scheme.Hom.appTop h
  change (a.appTop ≫ (affineEnvelopeBaseChangeIso f g hf).hom.left.appTop) ≫
      (pullback f g).toSpecΓ.appTop =
    (b.appTop ≫ (affineEnvelopeBaseChangeIso f g hf).hom.left.appTop) ≫
      (pullback f g).toSpecΓ.appTop at hh
  rw [Scheme.toSpecΓ_appTop] at hh
  exact (cancel_mono (Scheme.ΓSpecIso Γ(pullback f g, ⊤)).hom).mp hh

/-- Extend the original overlap isomorphism on a flat affine test scheme to
the canonical affine envelopes. This is only used on such tests. -/
def affineOverlap {T : Scheme.{u}} [IsAffine T] (q : T ⟶ S)
    (a b : T ⟶ X) [Flat a] [Flat b] (ha : a ≫ p = q) (hb : b ≫ p = q)
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    (Over.pullback a).obj (affineEnvelope (D.obj PUnit.unit).hom) ≅
      (Over.pullback b).obj (affineEnvelope (D.obj PUnit.unit).hom) :=
  (affineEnvelopeBaseChangeIso (D.obj PUnit.unit).hom a hD).symm ≪≫
    (affineEnvelopeFunctor T).mapIso
      (D.iso q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb) ≪≫
    affineEnvelopeBaseChangeIso (D.obj PUnit.unit).hom b hD

/-- The envelope overlap is the extension of the supplied overlap, rather
than an independently chosen isomorphism. -/
theorem affineOverlap_embedding {T : Scheme.{u}} [IsAffine T] (q : T ⟶ S)
    (a b : T ⟶ X) [Flat a] [Flat b] (ha : a ≫ p = q) (hb : b ≫ p = q)
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    (Over.pullback a).map (toAffineEnvelope (D.obj PUnit.unit).hom) ≫
        (affineOverlap p D q a b ha hb hD).hom =
      D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb ≫
        (Over.pullback b).map (toAffineEnvelope (D.obj PUnit.unit).hom) := by
  rw [envelope_baseChange_unit _ a hD, envelope_baseChange_unit _ b hD]
  simp only [affineOverlap, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  change (toAffineEnvelope (pullback.snd (D.obj PUnit.unit).hom a) ≫
      affineEnvelopeMap (D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb)) ≫
        (affineEnvelopeBaseChangeIso (D.obj PUnit.unit).hom b hD).hom = _
  exact congrArg (fun k ↦ k ≫ (affineEnvelopeBaseChangeIso (D.obj PUnit.unit).hom b hD).hom)
    (toAffineEnvelope_naturality
      (D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb)).symm

/-- Identity comparisons extend to identity comparisons of envelopes. -/
theorem affineOverlap_self {T : Scheme.{u}} [IsAffine T] (q : T ⟶ S)
    (a : T ⟶ X) [Flat a] (ha : a ≫ p = q)
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    (affineOverlap p D q a a ha ha hD).hom = 𝟙 _ := by
  change (affineEnvelopeBaseChangeIso (D.obj PUnit.unit).hom a hD).inv ≫
    (affineEnvelopeFunctor T).map
      (D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a a ha ha) ≫
        (affineEnvelopeBaseChangeIso (D.obj PUnit.unit).hom a hD).hom = 𝟙 _
  have h := congrArg (fun k ↦ (affineEnvelopeFunctor T).map k)
    (D.hom_self q (i := PUnit.unit) a ha)
  rw [h, CategoryTheory.Functor.map_id]
  let e := affineEnvelopeBaseChangeIso (D.obj PUnit.unit).hom a hD
  change e.inv ≫ 𝟙 _ ≫ e.hom = 𝟙 _
  exact (congrArg (fun k ↦ e.inv ≫ k) (Category.id_comp e.hom)).trans e.inv_hom_id

/-- The cocycle holds when all three comparisons are computed on the same
flat affine test scheme. Pullback coherence is a separate requirement. -/
theorem affineOverlap_comp {T : Scheme.{u}} [IsAffine T] (q : T ⟶ S)
    (a b c : T ⟶ X) [Flat a] [Flat b] [Flat c]
    (ha : a ≫ p = q) (hb : b ≫ p = q) (hc : c ≫ p = q)
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    (affineOverlap p D q a b ha hb hD).hom ≫
        (affineOverlap p D q b c hb hc hD).hom =
      (affineOverlap p D q a c ha hc hD).hom := by
  simp only [affineOverlap, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  change (affineEnvelopeBaseChangeIso (D.obj PUnit.unit).hom a hD).inv ≫
    (affineEnvelopeFunctor T).map (D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb) ≫
    (affineEnvelopeFunctor T).map (D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) b c hb hc) ≫
    (affineEnvelopeBaseChangeIso (D.obj PUnit.unit).hom c hD).hom =
      (affineEnvelopeBaseChangeIso (D.obj PUnit.unit).hom a hD).inv ≫
        (affineEnvelopeFunctor T).map
          (D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a c ha hc) ≫
        (affineEnvelopeBaseChangeIso (D.obj PUnit.unit).hom c hD).hom
  have h := congrArg (fun k ↦ (affineEnvelopeFunctor T).map k)
    (D.hom_comp q (i₁ := PUnit.unit) (i₂ := PUnit.unit) (i₃ := PUnit.unit) a b c ha hb hc)
  simpa only [Functor.map_comp, Category.assoc] using
    congrArg (fun k ↦ (affineEnvelopeBaseChangeIso (D.obj PUnit.unit).hom a hD).inv ≫ k ≫
      (affineEnvelopeBaseChangeIso (D.obj PUnit.unit).hom c hD).hom) h

open Pseudofunctor.LocallyDiscreteOpToCat

omit [IsAffine X] in
/-- Restriction of a commuting square of overlap maps commutes with the
component embeddings, including the pseudofunctor composition comparisons. -/
theorem pullHom_embedding
    {F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u}}
    {T T' : Scheme.{u}} (a b : T ⟶ X)
    (g : T' ⟶ T) (a' b' : T' ⟶ X) (hga : g ≫ a = a') (hgb : g ≫ b = b')
    {V W : F.obj (.mk (.op X))} (e : V ⟶ W)
    (α : (F.map a.op.toLoc).toFunctor.obj V ⟶ (F.map b.op.toLoc).toFunctor.obj V)
    (β : (F.map a.op.toLoc).toFunctor.obj W ⟶ (F.map b.op.toLoc).toFunctor.obj W)
    (h : (F.map a.op.toLoc).toFunctor.map e ≫ β =
      α ≫ (F.map b.op.toLoc).toFunctor.map e) :
    (F.map a'.op.toLoc).toFunctor.map e ≫ pullHom β g a' b' hga hgb =
      pullHom α g a' b' hga hgb ≫ (F.map b'.op.toLoc).toFunctor.map e := by
  dsimp only [pullHom]
  rw [F.mapComp'_hom_naturality_assoc]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, h, Functor.map_comp_assoc, F.mapComp'_inv_naturality]

/-- On flat affine tests the envelope comparison commutes with restriction.
The morphism between tests need not be flat. -/
theorem affineOverlap_pullHom {T T' : Scheme.{u}} [IsAffine T] [IsAffine T']
    (q : T ⟶ S) (q' : T' ⟶ S) (a b : T ⟶ X) (a' b' : T' ⟶ X)
    [Flat a] [Flat b] [Flat a'] [Flat b']
    (ha : a ≫ p = q) (hb : b ≫ p = q) (ha' : a' ≫ p = q') (hb' : b' ≫ p = q')
    (g : T' ⟶ T) (hq : g ≫ q = q') (hga : g ≫ a = a') (hgb : g ≫ b = b')
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    pullHom (F := Scheme.overPseudofunctor)
        (affineOverlap p D q a b ha hb hD).hom g a' b' hga hgb =
      (affineOverlap p D q' a' b' ha' hb' hD).hom := by
  haveI : IsAffine (((Scheme.overPseudofunctor.map b'.op.toLoc).toFunctor.obj
      (affineEnvelope (D.obj PUnit.unit).hom)).left) := by
    change IsAffine (pullback (affineEnvelope (D.obj PUnit.unit).hom).hom b')
    exact isAffine_of_isAffineHom (pullback.snd _ _)
  apply Over.OverMorphism.ext
  apply pullback_envelope_hom_ext (D.obj PUnit.unit).hom a' hD
  have h := pullHom_embedding (F := Scheme.overPseudofunctor) a b g a' b' hga hgb
    (toAffineEnvelope (D.obj PUnit.unit).hom)
    (D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb)
    (affineOverlap p D q a b ha hb hD).hom
    (affineOverlap_embedding p D q a b ha hb hD)
  rw [D.pullHom_hom g q q' hq a b ha hb a' b' hga hgb] at h
  exact congrArg (fun f ↦ f.left)
    (h.trans (affineOverlap_embedding p D q' a' b' ha' hb' hD).symm)

/-- The actual double fibre product of the original singleton cover. -/
abbrev overlapSquare (_i _j : PUnit.{v + 1}) : ChosenPullback p p :=
  ChosenPullback.ofHasPullback p p

/-- The actual triple fibre product, formed by pulling back the middle
projections. The outer projection is the universal pullback lift. -/
def tripleSquare (i j k : PUnit.{v + 1}) :
    ChosenPullback₃ (overlapSquare p i j) (overlapSquare p j k) (overlapSquare p i k) :=
  ChosenPullback₃.ofMiddle _ _ _ (ChosenPullback.ofHasPullback _ _)
    { f := pullback.lift
        (pullback.fst (pullback.snd p p) (pullback.fst p p) ≫ pullback.fst p p)
        (pullback.snd (pullback.snd p p) (pullback.fst p p) ≫ pullback.snd p p)
        (by simp only [Category.assoc, pullback.condition, pullback.condition_assoc])
      f_p₁ := by
        change pullback.lift _ _ _ ≫ pullback.fst p p = _
        exact pullback.lift_fst ..
      f_p₂ := by
        change pullback.lift _ _ _ ≫ pullback.snd p p = _
        exact pullback.lift_snd ..
      f_p := by
        change pullback.lift _ _ _ ≫ (pullback.fst p p ≫ p) = _
        rw [pullback.lift_fst_assoc]
        rfl }

variable [IsAffine S] [Flat p]

/-- Envelope comparison on the canonical double overlap. -/
def overlapIso (hD : QuasiAffineHom (D.obj PUnit.unit).hom) (i j : PUnit.{v + 1}) :
    (Over.pullback (overlapSquare p i j).p₁).obj
        (affineEnvelope (D.obj i).hom) ≅
      (Over.pullback (overlapSquare p i j).p₂).obj
        (affineEnvelope (D.obj j).hom) := by
  cases i
  cases j
  exact affineOverlap p D (pullback.fst p p ≫ p) (pullback.fst p p) (pullback.snd p p)
    rfl pullback.condition.symm hD

/-- The overlap hom, with its pseudofunctor fibres exposed for restriction. -/
def overlapHom (hD : QuasiAffineHom (D.obj PUnit.unit).hom) (i j : PUnit.{v + 1}) :
    (Scheme.overPseudofunctor.map (overlapSquare p i j).p₁.op.toLoc).toFunctor.obj
        (affineEnvelope (D.obj i).hom) ⟶
      (Scheme.overPseudofunctor.map (overlapSquare p i j).p₂.op.toLoc).toFunctor.obj
        (affineEnvelope (D.obj j).hom) :=
  (overlapIso p D hD i j).hom

/-- The chosen-overlap comparison, restricted to a flat affine test, agrees
with the direct extension on that test. -/
theorem overlapHom_on_flat (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    {T : Scheme.{u}} [IsAffine T] (q : T ⟶ S) (a b : T ⟶ X) [Flat a] [Flat b]
    (ha : a ≫ p = q) (hb : b ≫ p = q) :
    Pseudofunctor.DescentData'.pullHom' (F := Scheme.overPseudofunctor)
        (sq := overlapSquare p) (overlapHom p D hD)
        q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb =
      (affineOverlap p D q a b ha hb hD).hom := by
  let g := (overlapSquare p PUnit.unit PUnit.unit).isPullback.lift a b (ha.trans hb.symm)
  have hga : g ≫ pullback.fst p p = a := IsPullback.lift_fst ..
  have hgb : g ≫ pullback.snd p p = b := IsPullback.lift_snd ..
  rw [Pseudofunctor.DescentData'.pullHom'_eq_pullHom _ _ _ _ g ha hb hga hgb]
  exact affineOverlap_pullHom p D _ q _ _ a b rfl pullback.condition.symm ha hb
    g (by rw [← Category.assoc, hga, ha]) hga hgb hD

/-- The cocycle is checked on the actual triple fibre product. -/
theorem overlap_cocycle (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (i j k : PUnit.{v + 1}) :
    Pseudofunctor.DescentData'.pullHom' (F := Scheme.overPseudofunctor)
        (sq := overlapSquare p) (overlapHom p D hD)
        (tripleSquare p i j k).p (i₁ := i) (i₂ := j)
        (tripleSquare p i j k).p₁ (tripleSquare p i j k).p₂ ≫
      Pseudofunctor.DescentData'.pullHom' (F := Scheme.overPseudofunctor)
        (sq := overlapSquare p) (overlapHom p D hD)
        (tripleSquare p i j k).p (i₁ := j) (i₂ := k)
        (tripleSquare p i j k).p₂ (tripleSquare p i j k).p₃ =
      Pseudofunctor.DescentData'.pullHom' (F := Scheme.overPseudofunctor)
        (sq := overlapSquare p) (overlapHom p D hD)
        (tripleSquare p i j k).p (i₁ := i) (i₂ := k)
        (tripleSquare p i j k).p₁ (tripleSquare p i j k).p₃ := by
  cases i
  cases j
  cases k
  haveI : IsAffine (tripleSquare p PUnit.unit PUnit.unit PUnit.unit).pullback := by
    change IsAffine (pullback (pullback.snd p p) (pullback.fst p p))
    infer_instance
  haveI : Flat (tripleSquare p PUnit.unit PUnit.unit PUnit.unit).p₁ := by
    change Flat (pullback.fst (pullback.snd p p) (pullback.fst p p) ≫ pullback.fst p p)
    infer_instance
  haveI : Flat (tripleSquare p PUnit.unit PUnit.unit PUnit.unit).p₂ := by
    change Flat (pullback.fst (pullback.snd p p) (pullback.fst p p) ≫ pullback.snd p p)
    infer_instance
  haveI : Flat (tripleSquare p PUnit.unit PUnit.unit PUnit.unit).p₃ := by
    change Flat (pullback.snd (pullback.snd p p) (pullback.fst p p) ≫ pullback.snd p p)
    infer_instance
  rw [overlapHom_on_flat, overlapHom_on_flat, overlapHom_on_flat]
  exact affineOverlap_comp p D _ _ _ _ _ _ _ hD

/-- The complete chosen presentation of the affine-envelope descent datum. -/
def affineChosen (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    Scheme.DescentData.Chosen (fun _ : PUnit.{v + 1} ↦ X) (fun _ ↦ p)
      (overlapSquare p) (tripleSquare p) :=
  Scheme.DescentData.Chosen.ofIso _ _ _ _
    (fun i ↦ affineEnvelope (D.obj i).hom) (overlapIso p D hD) (overlap_cocycle p D hD)

/-- The affine datum on all test schemes is obtained by universal pullback
from the canonical overlap. No affine or flat hypothesis is imposed on tests. -/
def affineDatum (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    Scheme.DescentData (fun _ : PUnit.{v + 1} ↦ X) (fun _ ↦ p) :=
  (affineChosen p D hD).descentData

/-- The component of the completed affine datum is the specified envelope. -/
@[simp] theorem affineDatum_obj (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (i : PUnit.{v + 1}) :
    (affineDatum p D hD).obj i = affineEnvelope (D.obj i).hom := rfl

/-- The original datum embeds into the chosen envelope presentation. -/
def chosenEmbedding (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    Pseudofunctor.DescentData'.ofDescentData (overlapSquare p) (tripleSquare p) D ⟶
      affineChosen p D hD where
  hom i := toAffineEnvelope (D.obj i).hom
  comm i j := by
    cases i
    cases j
    exact affineOverlap_embedding p D _ _ _ rfl pullback.condition.symm hD

/-- The specified embedding of the original datum into the full affine datum.
The counit retains the original components and their maps. -/
def toAffineDatum (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    D ⟶ affineDatum p D hD :=
  (Scheme.DescentData.Chosen.equivalence _ _ (overlapSquare p) (tripleSquare p)).counitIso.inv.app D ≫
    (Scheme.DescentData.Chosen.equivalence _ _ (overlapSquare p) (tripleSquare p)).functor.map
      (chosenEmbedding p D hD)

/-- The embedding has precisely the canonical envelope unit as each component. -/
@[simp] theorem toAffineDatum_hom (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (i : PUnit.{v + 1}) :
    (toAffineDatum p D hD).hom i = toAffineEnvelope (D.obj i).hom := by
  simp [toAffineDatum, Pseudofunctor.DescentData'.descentDataEquivalence, chosenEmbedding]

/-- Restriction compatibility of the full datum holds on arbitrary schemes
and arbitrary maps between them. -/
theorem affineDatum_pullHom (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    {T T' : Scheme.{u}} (g : T' ⟶ T) (q : T ⟶ S) (q' : T' ⟶ S) (hq : g ≫ q = q')
    (a b : T ⟶ X) (ha : a ≫ p = q) (hb : b ≫ p = q)
    (a' b' : T' ⟶ X) (hga : g ≫ a = a') (hgb : g ≫ b = b') :
    pullHom ((affineDatum p D hD).hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb) g a' b' hga hgb =
      (affineDatum p D hD).hom q' (i₁ := PUnit.unit) (i₂ := PUnit.unit) a' b' (by rw [← hga, Category.assoc, ha, hq])
        (by rw [← hgb, Category.assoc, hb, hq]) :=
  (affineDatum p D hD).pullHom_hom g q q' hq (i₁ := PUnit.unit) (i₂ := PUnit.unit)
    a b ha hb a' b' hga hgb

variable [Surjective p]

/-- The ambient descended object is the spectrum of the invariant subalgebra
of the envelope's global sections, with its literal structure map. -/
def affineCandidate (hD : QuasiAffineHom (D.obj PUnit.unit).hom) : Over S := by
  let E := affineDatum p D hD
  letI : IsAffineHom (Scheme.DescentData.Affine.component p E).hom :=
    affineEnvelope_isAffineHom (D.obj PUnit.unit).hom
  letI := Scheme.DescentData.Affine.baseAlgebra p
  letI := Scheme.DescentData.Affine.componentAlgebra p E
  letI := Scheme.DescentData.Affine.totalAlgebra p E
  letI := Scheme.DescentData.Affine.scalarTower p E
  exact Over.mk (Scheme.DescentData.Affine.descendedMap p E)

/-- The affine comparison is the explicit invariant-algebra reconstruction,
including its prescribed component and overlap maps. -/
def affineDescentIso (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    affineDatum p D hD ≅ Scheme.DescentData.ofObj (fun _ : PUnit.{v + 1} ↦ X)
      (fun _ ↦ p) (affineCandidate p D hD) := by
  let E := affineDatum p D hD
  letI : IsAffineHom (Scheme.DescentData.Affine.component p E).hom :=
    affineEnvelope_isAffineHom (D.obj PUnit.unit).hom
  letI := Scheme.DescentData.Affine.baseAlgebra p
  letI := Scheme.DescentData.Affine.componentAlgebra p E
  letI := Scheme.DescentData.Affine.totalAlgebra p E
  letI := Scheme.DescentData.Affine.scalarTower p E
  exact Scheme.DescentData.Affine.descentIso p E

/-- The original datum maps into the canonical pullback of the explicit
ambient descended affine scheme. -/
def toAffinePullback (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    D ⟶ Scheme.DescentData.ofObj (fun _ : PUnit.{v + 1} ↦ X) (fun _ ↦ p)
      (affineCandidate p D hD) :=
  toAffineDatum p D hD ≫ (affineDescentIso p D hD).hom

/-- The resulting map of the original component into the ambient candidate
is the embedding followed by reconstruction and the pullback projection. -/
def toAffineCandidate (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    (D.obj PUnit.unit).left ⟶ (affineCandidate p D hD).left :=
  ((toAffinePullback p D hD).hom PUnit.unit).left ≫
    pullback.fst (affineCandidate p D hD).hom p

omit [Surjective p] in
/-- The underlying candidate is exactly the existing invariant spectrum. -/
theorem affineCandidate_left (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    let E := affineDatum p D hD
    letI : IsAffineHom (Scheme.DescentData.Affine.component p E).hom :=
      affineEnvelope_isAffineHom (D.obj PUnit.unit).hom
    letI := Scheme.DescentData.Affine.baseAlgebra p
    letI := Scheme.DescentData.Affine.componentAlgebra p E
    letI := Scheme.DescentData.Affine.totalAlgebra p E
    letI := Scheme.DescentData.Affine.scalarTower p E
    (affineCandidate p D hD).left =
      Spec (CommRingCat.of (Scheme.DescentData.Affine.invariantAlgebra p E)) := rfl

/-- The comparison uses the existing specified affine reconstruction map. -/
theorem affineDescentIso_component (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    let E := affineDatum p D hD
    letI : IsAffineHom (Scheme.DescentData.Affine.component p E).hom :=
      affineEnvelope_isAffineHom (D.obj PUnit.unit).hom
    letI := Scheme.DescentData.Affine.baseAlgebra p
    letI := Scheme.DescentData.Affine.componentAlgebra p E
    letI := Scheme.DescentData.Affine.totalAlgebra p E
    letI := Scheme.DescentData.Affine.scalarTower p E
    ((affineDescentIso p D hD).hom.hom PUnit.unit).left =
      (Scheme.DescentData.Affine.comparisonIso p E).hom := rfl

/-- The original-to-pullback map is computed componentwise by the envelope
unit followed by the specified reconstruction. -/
@[simp] theorem toAffinePullback_hom (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (i : PUnit.{v + 1}) :
    (toAffinePullback p D hD).hom i =
      toAffineEnvelope (D.obj i).hom ≫ (affineDescentIso p D hD).hom.hom i := by
  simp [toAffinePullback]

/-- The resulting candidate map lies over the original map to the base. -/
@[reassoc] theorem toAffineCandidate_over (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    toAffineCandidate p D hD ≫ (affineCandidate p D hD).hom =
      (D.obj PUnit.unit).hom ≫ p := by
  dsimp only [toAffineCandidate]
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (fun k ↦ k ≫ p) (Over.w ((toAffinePullback p D hD).hom PUnit.unit))


/-- The original component is an open subscheme of the reconstructed pullback. -/
theorem isOpenImmersion_toAffinePullback
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    IsOpenImmersion ((toAffinePullback p D hD).hom PUnit.unit).left := by
  haveI : IsOpenImmersion (toAffineEnvelope (D.obj PUnit.unit).hom).left :=
    isOpenImmersion_toAffineEnvelope _ hD
  haveI : IsIso ((affineDescentIso p D hD).hom.hom PUnit.unit).left := by
    refine ⟨⟨((affineDescentIso p D hD).inv.hom PUnit.unit).left, ?_, ?_⟩⟩
    · have h := congrArg (fun k ↦ (k.hom PUnit.unit).left)
        (affineDescentIso p D hD).hom_inv_id
      change ((affineDescentIso p D hD).hom.hom PUnit.unit).left ≫
        ((affineDescentIso p D hD).inv.hom PUnit.unit).left = 𝟙 _ at h
      exact h
    · have h := congrArg (fun k ↦ (k.hom PUnit.unit).left)
        (affineDescentIso p D hD).inv_hom_id
      change ((affineDescentIso p D hD).inv.hom PUnit.unit).left ≫
        ((affineDescentIso p D hD).hom.hom PUnit.unit).left = 𝟙 _ at h
      exact h
  rw [toAffinePullback_hom]
  change IsOpenImmersion ((toAffineEnvelope (D.obj PUnit.unit).hom).left ≫
    ((affineDescentIso p D hD).hom.hom PUnit.unit).left)
  infer_instance

/-- The descended subset is the literal image of the original component. -/
def candidateImage (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    Set (affineCandidate p D hD).left := Set.range (toAffineCandidate p D hD)

omit [IsAffine X] [IsAffine S] [Flat p] [Surjective p] in
/-- The pullback composition comparison preserves the ambient projection. -/
theorem canonicalComparison_fst {T : Scheme.{u}} (A : Over S)
    (q : T ⟶ S) (a : T ⟶ X) (ha : a ≫ p = q) :
    ((Scheme.overPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
      (by simp only [← Quiver.Hom.comp_toLoc, ← op_comp, ha])).hom.toNatTrans.app A).left ≫
      pullback.fst (pullback.snd A.hom p) a ≫ pullback.fst A.hom p =
      pullback.fst A.hom q := by
  subst q
  simp only [op_comp, Quiver.Hom.comp_toLoc, Pseudofunctor.mapComp'_eq_mapComp]
  change ((Over.pullbackComp a p).hom.app A).left ≫
    pullback.fst (pullback.snd A.hom p) a ≫ pullback.fst A.hom p = _
  simp [Over.pullbackComp]

omit [IsAffine X] [IsAffine S] [Flat p] [Surjective p] in
/-- The inverse composition comparison preserves the same projection. -/
theorem canonicalComparison_inv_fst {T : Scheme.{u}} (A : Over S)
    (q : T ⟶ S) (a : T ⟶ X) (ha : a ≫ p = q) :
    ((Scheme.overPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
      (by simp only [← Quiver.Hom.comp_toLoc, ← op_comp, ha])).inv.toNatTrans.app A).left ≫
      pullback.fst A.hom q =
      pullback.fst (pullback.snd A.hom p) a ≫ pullback.fst A.hom p := by
  let e : (Over.pullback q).obj A ≅
      (Over.pullback a).obj ((Over.pullback p).obj A) :=
    (Cat.Hom.toNatIso (Scheme.overPseudofunctor.mapComp'
    p.op.toLoc a.op.toLoc q.op.toLoc
    (by simp only [← Quiver.Hom.comp_toLoc, ← op_comp, ha]))).app A
  change e.inv.left ≫ _ = _
  have h := canonicalComparison_fst p A q a ha
  change e.hom.left ≫ pullback.fst (pullback.snd A.hom p) a ≫
    pullback.fst A.hom p = pullback.fst A.hom q at h
  rw [← h]
  have he := congrArg (fun k ↦ k.left) e.inv_hom_id
  change e.inv.left ≫ e.hom.left = 𝟙 _ at he
  simp only [← Category.assoc, he, Category.id_comp]

omit [IsAffine X] [IsAffine S] [Flat p] [Surjective p] in
/-- The canonical overlap of a pulled-back object preserves its ambient coordinate. -/
theorem canonicalOverlap_fst {T : Scheme.{u}} (A : Over S)
    (q : T ⟶ S) (a b : T ⟶ X) (ha : a ≫ p = q) (hb : b ≫ p = q) :
    ((Scheme.DescentData.ofObj (fun _ : PUnit.{v + 1} ↦ X) (fun _ ↦ p) A).hom
      q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb).left ≫
      pullback.fst (pullback.snd A.hom p) b ≫ pullback.fst A.hom p =
      pullback.fst (pullback.snd A.hom p) a ≫ pullback.fst A.hom p := by
  have h := congrArg (fun k ↦
    ((Scheme.overPseudofunctor.mapComp' p.op.toLoc a.op.toLoc q.op.toLoc
      (by simp only [← Quiver.Hom.comp_toLoc, ← op_comp, ha])).inv.toNatTrans.app A).left ≫ k)
    (canonicalComparison_fst p A q b hb)
  simpa only [Scheme.DescentData.ofObj, Pseudofunctor.toDescentData_obj,
    Pseudofunctor.DescentData.ofObj_hom, Over.comp_left, Category.assoc] using
    h.trans (canonicalComparison_inv_fst p A q a ha)

/-- Descent compatibility lifts any scheme-valued point whose ambient image
is in the component, retaining the whole point of the scheme fibre product. -/
theorem toAffinePullback_lift (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    {T : Scheme.{u}} (v : T ⟶ (D.obj PUnit.unit).left)
    (z : T ⟶ pullback (affineCandidate p D hD).hom p)
    (hv : v ≫ toAffineCandidate p D hD =
      z ≫ pullback.fst (affineCandidate p D hD).hom p) :
    ∃ w : T ⟶ (D.obj PUnit.unit).left,
      w ≫ ((toAffinePullback p D hD).hom PUnit.unit).left = z := by
  let A := affineCandidate p D hD
  let g := (D.obj PUnit.unit).hom
  let f := ((toAffinePullback p D hD).hom PUnit.unit).left
  let a := v ≫ g
  let b := z ≫ pullback.snd A.hom p
  let q := a ≫ p
  have hb : b ≫ p = q := by
    dsimp [b, q, a]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← hv,
      Category.assoc, toAffineCandidate_over]
    simp [g, Category.assoc]
  let φ := D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b rfl hb
  let k : T ⟶ pullback g a := pullback.lift v (𝟙 T) (by simp [a])
  let w := k ≫ φ.left ≫ pullback.fst g b
  refine ⟨w, ?_⟩
  apply pullback.hom_ext
  · have hc := congrArg (fun e ↦ e.left)
      ((toAffinePullback p D hD).comm q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b rfl hb)
    have hc' := congrArg (fun e ↦ k ≫ e ≫
      pullback.fst (pullback.snd A.hom p) b ≫ pullback.fst A.hom p) hc
    change k ≫ (((Over.pullback a).map ((toAffinePullback p D hD).hom PUnit.unit)).left ≫
      ((Scheme.DescentData.ofObj (fun _ : PUnit.{v + 1} ↦ X) (fun _ ↦ p) A).hom
        q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b rfl hb).left) ≫
        pullback.fst (pullback.snd A.hom p) b ≫ pullback.fst A.hom p =
      k ≫ (φ.left ≫
        ((Over.pullback b).map ((toAffinePullback p D hD).hom PUnit.unit)).left) ≫
        pullback.fst (pullback.snd A.hom p) b ≫ pullback.fst A.hom p at hc'
    have hfa : ((Over.pullback a).map ((toAffinePullback p D hD).hom PUnit.unit)).left ≫
        pullback.fst (pullback.snd A.hom p) a = pullback.fst g a ≫ f := by
      exact pullback.lift_fst ..
    have hfb : ((Over.pullback b).map ((toAffinePullback p D hD).hom PUnit.unit)).left ≫
        pullback.fst (pullback.snd A.hom p) b = pullback.fst g b ≫ f := by
      exact pullback.lift_fst ..
    simp only [Category.assoc] at hc'
    rw [canonicalOverlap_fst p A q a b rfl hb] at hc'
    rw [← Category.assoc
        ((Over.pullback a).map ((toAffinePullback p D hD).hom PUnit.unit)).left
        (pullback.fst (pullback.snd A.hom p) a) (pullback.fst A.hom p),
      ← Category.assoc
        ((Over.pullback b).map ((toAffinePullback p D hD).hom PUnit.unit)).left
        (pullback.fst (pullback.snd A.hom p) b) (pullback.fst A.hom p), hfa, hfb] at hc'
    have hk : k ≫ pullback.fst g a = v := pullback.lift_fst ..
    have hc'' : w ≫ f ≫ pullback.fst A.hom p = v ≫ toAffineCandidate p D hD := by
      simpa only [w, f, toAffineCandidate, A, ← Category.assoc, hk] using hc'.symm
    exact hc''.trans hv
  · change (k ≫ φ.left ≫ pullback.fst g b) ≫ f ≫ pullback.snd A.hom p = _
    have hf : f ≫ pullback.snd A.hom p = g :=
      Over.w ((toAffinePullback p D hD).hom PUnit.unit)
    simp only [Category.assoc, hf, pullback.condition]
    have hφ : φ.left ≫ pullback.snd g b = pullback.snd g a := Over.w φ
    rw [← Category.assoc φ.left (pullback.snd g b) b, hφ]
    simp [k, b, A]

/-- The open component is saturated under the fpqc projection. The point
used in the reverse inclusion is supplied by the scheme fibre product theorem. -/
theorem candidateImage_preimage (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    (pullback.fst (affineCandidate p D hD).hom p) ⁻¹' candidateImage p D hD =
      Set.range ((toAffinePullback p D hD).hom PUnit.unit).left := by
  ext z
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨t, ht₁, ht₂⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := toAffineCandidate p D hD)
      (g := pullback.fst (affineCandidate p D hD).hom p) v z hv
    obtain ⟨w, hw⟩ := toAffinePullback_lift p D hD
      (pullback.fst (toAffineCandidate p D hD)
        (pullback.fst (affineCandidate p D hD).hom p))
      (pullback.snd (toAffineCandidate p D hD)
        (pullback.fst (affineCandidate p D hD).hom p)) pullback.condition
    exact ⟨w t, (Scheme.Hom.comp_apply _ _ _).symm.trans
      ((congrArg (fun e ↦ e t) hw).trans ht₂)⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, rfl⟩

/-- The fpqc projection of the reconstructed ambient scheme is a quotient map. -/
theorem affineProjection_isQuotientMap
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    Topology.IsQuotientMap (pullback.fst (affineCandidate p D hD).hom p) := by
  exact Flat.isQuotientMap_of_surjective _

/-- The saturated image is open by the fpqc quotient topology. -/
theorem range_toAffineCandidate_isOpen
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom) :
    IsOpen (Set.range (toAffineCandidate p D hD)) := by
  apply (affineProjection_isQuotientMap p D hD).isOpen_preimage.mp
  rw [show Set.range (toAffineCandidate p D hD) = candidateImage p D hD from rfl,
    candidateImage_preimage]
  letI := isOpenImmersion_toAffinePullback p D hD
  exact IsOpenImmersion.isOpen_range _

/-- Restrict the explicit ambient candidate to a specified open. The open is
an input here: descending the stable image is a separate geometric step. -/
def openCandidate (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (U : (affineCandidate p D hD).left.Opens) : Over S :=
  Over.mk (U.ι ≫ (affineCandidate p D hD).hom)

/-- The original component factors uniquely through any open containing its
specified image in the ambient affine candidate. -/
def componentToOpen (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (U : (affineCandidate p D hD).left.Opens)
    (hU : Set.range (toAffineCandidate p D hD) ⊆ (U : Set _)) :
    (D.obj PUnit.unit).left ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι (toAffineCandidate p D hD)
    (by simpa only [Scheme.Opens.range_ι] using hU)

@[reassoc (attr := simp)] theorem componentToOpen_ι
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (U : (affineCandidate p D hD).left.Opens)
    (hU : Set.range (toAffineCandidate p D hD) ⊆ (U : Set _)) :
    componentToOpen p D hD U hU ≫ U.ι = toAffineCandidate p D hD :=
  IsOpenImmersion.lift_fac ..

/-- The specified comparison with the pullback of the open candidate. Its
first projection is the factorization through the open, and its second
projection is the original component structure map. No inverse is selected. -/
def componentComparison (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (U : (affineCandidate p D hD).left.Opens)
    (hU : Set.range (toAffineCandidate p D hD) ⊆ (U : Set _)) :
    (D.obj PUnit.unit).left ⟶ pullback (openCandidate p D hD U).hom p :=
  pullback.lift (componentToOpen p D hD U hU) (D.obj PUnit.unit).hom
    (by
      change componentToOpen p D hD U hU ≫
        (U.ι ≫ (affineCandidate p D hD).hom) = _
      rw [← Category.assoc, componentToOpen_ι, toAffineCandidate_over])

@[reassoc (attr := simp)] theorem componentComparison_fst
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (U : (affineCandidate p D hD).left.Opens)
    (hU : Set.range (toAffineCandidate p D hD) ⊆ (U : Set _)) :
    componentComparison p D hD U hU ≫ pullback.fst (openCandidate p D hD U).hom p =
      componentToOpen p D hD U hU :=
  pullback.lift_fst ..

@[reassoc (attr := simp)] theorem componentComparison_snd
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (U : (affineCandidate p D hD).left.Opens)
    (hU : Set.range (toAffineCandidate p D hD) ⊆ (U : Set _)) :
    componentComparison p D hD U hU ≫ pullback.snd (openCandidate p D hD U).hom p =
      (D.obj PUnit.unit).hom :=
  pullback.lift_snd ..

/-- Mapping the comparison back to the ambient pullback recovers the
original component of the morphism of descent data, literally. -/
theorem componentComparison_toAffinePullback
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (U : (affineCandidate p D hD).left.Opens)
    (hU : Set.range (toAffineCandidate p D hD) ⊆ (U : Set _)) :
    componentComparison p D hD U hU ≫
      pullback.map (openCandidate p D hD U).hom p (affineCandidate p D hD).hom p
        U.ι (𝟙 X) (𝟙 S) (by simp [openCandidate]) (by simp) =
      ((toAffinePullback p D hD).hom PUnit.unit).left := by
  apply pullback.hom_ext
  · simp only [pullback.map, Category.assoc, pullback.lift_fst, componentComparison_fst_assoc,
      componentToOpen_ι]
    rfl
  · simp only [pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id,
      componentComparison_snd]
    exact (Over.w ((toAffinePullback p D hD).hom PUnit.unit)).symm

/-- Once the stable-image equality has been established, the specified
comparison is invertible. This uses the universal property of the two open
subschemes, rather than a chosen isomorphism between their sources. -/
theorem comparison_isIso_of_saturated
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (U : (affineCandidate p D hD).left.Opens)
    (hU : Set.range (toAffineCandidate p D hD) ⊆ (U : Set _))
    (hsat : Set.range (((toAffinePullback p D hD).hom PUnit.unit).left) =
      (pullback.fst (affineCandidate p D hD).hom p) ⁻¹' (U : Set _)) :
    IsIso (componentComparison p D hD U hU) := by
  let k := ((toAffinePullback p D hD).hom PUnit.unit).left
  haveI : IsOpenImmersion (toAffineEnvelope (D.obj PUnit.unit).hom).left :=
    isOpenImmersion_toAffineEnvelope _ hD
  let e := affineDescentIso p D hD
  let ecomponent : (affineDatum p D hD).obj PUnit.unit ≅
      (Scheme.DescentData.ofObj (fun _ : PUnit.{v + 1} ↦ X) (fun _ ↦ p)
        (affineCandidate p D hD)).obj PUnit.unit :=
    { hom := e.hom.hom PUnit.unit
      inv := e.inv.hom PUnit.unit
      hom_inv_id := by
        have h := congrArg (fun f ↦ f.hom PUnit.unit) e.hom_inv_id
        simpa only [Pseudofunctor.DescentData.comp_hom, Pseudofunctor.DescentData.id_hom] using h
      inv_hom_id := by
        have h := congrArg (fun f ↦ f.hom PUnit.unit) e.inv_hom_id
        simpa only [Pseudofunctor.DescentData.comp_hom, Pseudofunctor.DescentData.id_hom] using h }
  haveI : IsIso (e.hom.hom PUnit.unit).left := by
    letI := ecomponent.isIso_hom
    change IsIso ((Over.forget X).map ecomponent.hom)
    infer_instance
  haveI : IsOpenImmersion k := by
    dsimp only [k]
    rw [toAffinePullback_hom]
    change IsOpenImmersion ((toAffineEnvelope (D.obj PUnit.unit).hom).left ≫
      ((affineDescentIso p D hD).hom.hom PUnit.unit).left)
    infer_instance
  have hsq : IsPullback (componentToOpen p D hD U hU) k U.ι
      (pullback.fst (affineCandidate p D hD).hom p) := by
    apply IsOpenImmersion.isPullback
    · exact (componentToOpen_ι p D hD U hU).symm
    · apply TopologicalSpace.Opens.ext
      change (pullback.fst (affineCandidate p D hD).hom p) ⁻¹'
        Set.range U.ι = Set.range k
      rw [Scheme.Opens.range_ι]
      exact hsat.symm
  have htotal : IsPullback (componentToOpen p D hD U hU)
      (D.obj PUnit.unit).hom (openCandidate p D hD U).hom p := by
    have h := hsq.paste_vert (IsPullback.of_hasPullback (affineCandidate p D hD).hom p)
    have hk : k ≫ pullback.snd (affineCandidate p D hD).hom p =
        (D.obj PUnit.unit).hom := Over.w ((toAffinePullback p D hD).hom PUnit.unit)
    change IsPullback (componentToOpen p D hD U hU)
      (D.obj PUnit.unit).hom (U.ι ≫ (affineCandidate p D hD).hom) p
    simpa only [hk] using h
  have he : componentComparison p D hD U hU = htotal.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [componentComparison_fst, htotal.isoPullback_hom_fst]
    · rw [componentComparison_snd, htotal.isoPullback_hom_snd]
  rw [he]
  infer_instance

/-- The canonical inclusion of the open candidate in its affine ambient scheme. -/
def openInclusion (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (U : (affineCandidate p D hD).left.Opens) :
    openCandidate p D hD U ⟶ affineCandidate p D hD :=
  Over.homMk U.ι rfl

/-- The specified comparison as a morphism in the fibre over the cover. -/
def componentComparisonOver (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (U : (affineCandidate p D hD).left.Opens)
    (hU : Set.range (toAffineCandidate p D hD) ⊆ (U : Set _)) (i : PUnit.{v + 1}) :
    D.obj i ⟶ (Scheme.DescentData.ofObj (fun _ : PUnit.{v + 1} ↦ X)
      (fun _ ↦ p) (openCandidate p D hD U)).obj i := by
  cases i
  exact Over.homMk (componentComparison p D hD U hU) (componentComparison_snd p D hD U hU)

/-- The component factorization is the original map into affine descent data. -/
theorem componentComparisonOver_inclusion
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (U : (affineCandidate p D hD).left.Opens)
    (hU : Set.range (toAffineCandidate p D hD) ⊆ (U : Set _)) (i : PUnit.{v + 1}) :
    componentComparisonOver p D hD U hU i ≫
        ((Scheme.overPseudofunctor.toDescentData (fun _ : PUnit.{v + 1} ↦ p)).map
          (openInclusion p D hD U)).hom i =
      (toAffinePullback p D hD).hom i := by
  cases i
  apply Over.OverMorphism.ext
  exact componentComparison_toAffinePullback p D hD U hU

/-- The specified comparisons commute with the original descent datum on
all test schemes. Cancellation is along the canonical open inclusion. -/
theorem componentComparison_compatible
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (U : (affineCandidate p D hD).left.Opens)
    (hU : Set.range (toAffineCandidate p D hD) ⊆ (U : Set _))
    {T : Scheme.{u}} (q : T ⟶ S) (a b : T ⟶ X)
    (ha : a ≫ p = q) (hb : b ≫ p = q) :
    (Over.pullback a).map (componentComparisonOver p D hD U hU PUnit.unit) ≫
        (Scheme.DescentData.ofObj (fun _ : PUnit.{v + 1} ↦ X)
          (fun _ ↦ p) (openCandidate p D hD U)).hom q a b ha hb =
      D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb ≫
        (Over.pullback b).map (componentComparisonOver p D hD U hU PUnit.unit) := by
  let n := (Scheme.overPseudofunctor.toDescentData (fun _ : PUnit.{v + 1} ↦ p)).map
    (openInclusion p D hD U)
  haveI : Mono (openInclusion p D hD U) := by
    apply (Over.forget S).mono_of_mono_map
    change Mono U.ι
    infer_instance
  haveI : Mono ((Over.pullback b).map (n.hom PUnit.unit)) := by
    change Mono ((Over.pullback b).map ((Over.pullback p).map (openInclusion p D hD U)))
    infer_instance
  apply (cancel_mono ((Over.pullback b).map (n.hom PUnit.unit))).mp
  simp only [Category.assoc]
  have hn : (Scheme.DescentData.ofObj (fun _ : PUnit.{v + 1} ↦ X)
        (fun _ ↦ p) (openCandidate p D hD U)).hom q a b ha hb ≫
        (Over.pullback b).map (n.hom PUnit.unit) =
      (Over.pullback a).map (n.hom PUnit.unit) ≫
        (Scheme.DescentData.ofObj (fun _ : PUnit.{v + 1} ↦ X)
          (fun _ ↦ p) (affineCandidate p D hD)).hom q a b ha hb :=
    (n.comm q a b ha hb).symm
  rw [hn, ← Category.assoc, ← Functor.map_comp,
    componentComparisonOver_inclusion]
  rw [← Functor.map_comp, componentComparisonOver_inclusion]
  exact (toAffinePullback p D hD).comm q a b ha hb

/-- Reconstruction of the input datum from an open satisfying the stable
image equality. Only after proving invertibility of the specified comparison
do we take its inverse. -/
def descentIsoOfSaturatedOpen
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (U : (affineCandidate p D hD).left.Opens)
    (hU : Set.range (toAffineCandidate p D hD) ⊆ (U : Set _))
    (hsat : Set.range (((toAffinePullback p D hD).hom PUnit.unit).left) =
      (pullback.fst (affineCandidate p D hD).hom p) ⁻¹' (U : Set _)) :
    D ≅ Scheme.DescentData.ofObj (fun _ : PUnit.{v + 1} ↦ X) (fun _ ↦ p)
      (openCandidate p D hD U) := by
  let e : ∀ i : PUnit.{v + 1}, D.obj i ≅
      (Scheme.DescentData.ofObj (fun _ : PUnit.{v + 1} ↦ X) (fun _ ↦ p)
        (openCandidate p D hD U)).obj i := fun i ↦ by
    cases i
    letI := comparison_isIso_of_saturated p D hD U hU hsat
    exact Over.isoMk (asIso (componentComparison p D hD U hU))
      (componentComparison_snd p D hD U hU)
  refine Pseudofunctor.DescentData.isoMk e ?_
  intro T q i j a b ha hb
  cases i
  cases j
  exact componentComparison_compatible p D hD U hU q a b ha hb

/-- The reconstruction retains the specified component comparison. -/
@[simp] theorem descentIsoOfSaturatedOpen_hom
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (U : (affineCandidate p D hD).left.Opens)
    (hU : Set.range (toAffineCandidate p D hD) ⊆ (U : Set _))
    (hsat : Set.range (((toAffinePullback p D hD).hom PUnit.unit).left) =
      (pullback.fst (affineCandidate p D hD).hom p) ⁻¹' (U : Set _)) (i : PUnit.{v + 1}) :
    (descentIsoOfSaturatedOpen p D hD U hU hsat).hom.hom i =
      componentComparisonOver p D hD U hU i := by
  cases i
  rfl

/-- The explicit reconstruction supplies effectivity for the original datum,
provided its stable image is the pullback of the specified open. -/
theorem isEffective_of_saturatedOpen
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom)
    (U : (affineCandidate p D hD).left.Opens)
    (hU : Set.range (toAffineCandidate p D hD) ⊆ (U : Set _))
    (hsat : Set.range (((toAffinePullback p D hD).hom PUnit.unit).left) =
      (pullback.fst (affineCandidate p D hD).hom p) ⁻¹' (U : Set _)) :
    D.IsEffective :=
  ⟨openCandidate p D hD U, ⟨(descentIsoOfSaturatedOpen p D hD U hU hsat).symm⟩⟩

end AffineEnvelopeDescent


namespace SingleCover

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true
attribute [local reducible] Scheme.overPseudofunctor
  LocallyDiscrete.mkPseudofunctor pseudofunctorOfIsLocallyDiscrete
  Cat.of Bundled.of Functor.toCatHom Quiver.Hom.toLoc
set_option allowUnsafeReducibility false

open AffineEnvelopeDescent

variable {S X : Scheme.{u}} (p : X ⟶ S)
    (D : Scheme.DescentData (fun _ : PUnit.{v + 1} ↦ X) (fun _ ↦ p))
    [IsAffine X] [IsAffine S] [Flat p] [Surjective p]
    (hD : QuasiAffineHom (D.obj PUnit.unit).hom)

/-- The descended open subset of the explicit affine ambient candidate. -/
def descendedOpen : (affineCandidate p D hD).left.Opens :=
  ⟨candidateImage p D hD, range_toAffineCandidate_isOpen p D hD⟩

/-- The actual open subscheme cut out by the descended stable image. -/
def descendedScheme : Scheme.{u} := (descendedOpen p D hD).toScheme

/-- Its structure map is the open inclusion followed by the ambient structure map. -/
def descendedMap : descendedScheme p D hD ⟶ S :=
  (descendedOpen p D hD).ι ≫ (affineCandidate p D hD).hom

/-- The original component factors through the descended open subscheme. -/
def componentMap : (D.obj PUnit.unit).left ⟶ descendedScheme p D hD :=
  IsOpenImmersion.lift (descendedOpen p D hD).ι (toAffineCandidate p D hD)
    (by intro y hy; exact ⟨⟨y, hy⟩, rfl⟩)

/-- The inclusion has exactly the image prescribed by the original component. -/
@[simp] theorem range_descendedOpen_ι :
    Set.range (descendedOpen p D hD).ι = Set.range (toAffineCandidate p D hD) :=
  Scheme.Opens.range_ι _

/-- The component factorization recovers the original ambient map. -/
@[reassoc (attr := simp)] theorem componentMap_ι :
    componentMap p D hD ≫ (descendedOpen p D hD).ι = toAffineCandidate p D hD :=
  IsOpenImmersion.lift_fac _ _ _

/-- The factorization retains the original structure map over the base. -/
@[reassoc (attr := simp)] theorem componentMap_descendedMap :
    componentMap p D hD ≫ descendedMap p D hD = (D.obj PUnit.unit).hom ≫ p := by
  rw [descendedMap, ← Category.assoc, componentMap_ι, toAffineCandidate_over]

/-- Every point of the descended open is in the image of the component factorization. -/
theorem range_componentMap : Set.range (componentMap p D hD) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨v, hv⟩ := x.property
  refine ⟨v, ?_⟩
  apply (descendedOpen p D hD).ι.isOpenEmbedding.injective
  exact (congrArg (fun e ↦ e v) (componentMap_ι p D hD)).trans hv

/-- The canonical comparison recovers the supplied datum on the actual descended open. -/
def descentIso : D ≅ Scheme.DescentData.ofObj (fun _ : PUnit.{v + 1} ↦ X)
    (fun _ ↦ p) (Over.mk (descendedMap p D hD)) :=
  descentIsoOfSaturatedOpen p D hD (descendedOpen p D hD) (by intro y hy; exact hy)
    (candidateImage_preimage p D hD).symm

/-- The explicit descended open is an effective descent witness. -/
theorem isEffective (hD : QuasiAffineHom (D.obj PUnit.unit).hom) : D.IsEffective :=
  ⟨Over.mk (descendedMap p D hD), ⟨(descentIso p D hD).symm⟩⟩

end SingleCover

/-- Every scheme descent datum over an fpqc covering whose component structure morphisms
are quasi-affine is effective. -/
theorem satisfiesDescentFpqc :
    CategoryTheory.MorphismProperty.SatisfiesDescent
      (@AlgebraicGeometry.QuasiAffineHom :
        CategoryTheory.MorphismProperty AlgebraicGeometry.Scheme.{u}) .fpqc := by
  apply MorphismProperty.SatisfiesDescent.of_affine.{u, 0} _ .fpqc
    (by simp [DescentTopology.fpqc, DescentTopology.zariski])
  intro X S _ _ p hp D hD
  have hp' : Function.Surjective p.base ∧ Flat p :=
    (Scheme.singleton_mem_precoverage_iff _ p).mp hp.2
  letI : Surjective p := ⟨hp'.1⟩
  letI : Flat p := hp'.2
  exact SingleCover.isEffective p D hD

end AlgebraicGeometry.QuasiAffineHom

namespace AlgebraicGeometry.Scheme.DescentData.OpenRestriction

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true
attribute [local reducible] Scheme.overPseudofunctor
  LocallyDiscrete.mkPseudofunctor pseudofunctorOfIsLocallyDiscrete
  Cat.of Bundled.of Functor.toCatHom Quiver.Hom.toLoc
set_option allowUnsafeReducibility false

open Pseudofunctor.LocallyDiscreteOpToCat

variable {S X : Scheme.{u}} (p : X ⟶ S)
    (D : Scheme.DescentData (fun _ : PUnit.{v + 1} ↦ X) (fun _ ↦ p))
    (W : (D.obj PUnit.unit).left.Opens)

/-- The open component has its original structure morphism restricted to `W`. -/
def component : Over X := Over.mk (W.ι ≫ (D.obj PUnit.unit).hom)

/-- The specified inclusion of the open component. -/
def inclusion : component p D W ⟶ D.obj PUnit.unit := Over.homMk W.ι rfl

instance : IsOpenImmersion (inclusion p D W).left :=
  inferInstanceAs (IsOpenImmersion W.ι)

instance : Mono (inclusion p D W) := by
  apply (Over.forget X).mono_of_mono_map
  change Mono W.ι
  infer_instance

/-- The range of the inclusion on any base change is exactly the inverse image of `W`. -/
theorem range_pullback_inclusion {T : Scheme.{u}} (a : T ⟶ X) :
    Set.range ((Over.pullback a).map (inclusion p D W)).left =
      pullback.fst (D.obj PUnit.unit).hom a ⁻¹' (W : Set _) := by
  rw [IsEffective.OpenChart.range_map]
  change pullback.fst (D.obj PUnit.unit).hom a ⁻¹' Set.range W.ι = _
  rw [Scheme.Opens.range_ι]

/-- Invariance is required on all test schemes, in the language of the original datum. -/
def IsInvariant : Prop :=
  ∀ {T : Scheme.{u}} (q : T ⟶ S) (a b : T ⟶ X)
    (ha : a ≫ p = q) (hb : b ≫ p = q),
    (D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb).left ⁻¹'
        (pullback.fst (D.obj PUnit.unit).hom b ⁻¹' (W : Set _)) =
      pullback.fst (D.obj PUnit.unit).hom a ⁻¹' (W : Set _)

/-- Restrict the actual overlap arrow by the universal property of the open immersion.
No overlap isomorphism or inverse is selected from an existence statement. -/
def overlap (hW : IsInvariant p D W) {T : Scheme.{u}} (q : T ⟶ S) (a b : T ⟶ X)
    (ha : a ≫ p = q) (hb : b ≫ p = q) :
    (Over.pullback a).obj (component p D W) ⟶
      (Over.pullback b).obj (component p D W) := by
  let ka := (Over.pullback a).map (inclusion p D W)
  let kb := (Over.pullback b).map (inclusion p D W)
  let α := D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb
  haveI : IsOpenImmersion kb.left := IsEffective.OpenChart.isOpenImmersion_map _
  have hr : Set.range (ka.left ≫ α.left) ⊆ Set.range kb.left := by
    rw [range_pullback_inclusion]
    rintro _ ⟨z, rfl⟩
    change ka.left z ∈ α.left ⁻¹'
      (pullback.fst (D.obj PUnit.unit).hom b ⁻¹' (W : Set _))
    rw [hW q a b ha hb]
    rw [← range_pullback_inclusion p D W a]
    exact ⟨z, rfl⟩
  refine Over.homMk (IsOpenImmersion.lift kb.left (ka.left ≫ α.left) hr) ?_
  change IsOpenImmersion.lift kb.left (ka.left ≫ α.left) hr ≫
    pullback.snd (component p D W).hom b = _
  have hkb : kb.left ≫ pullback.snd (D.obj PUnit.unit).hom b =
      pullback.snd (component p D W).hom b := Over.w kb
  have hka : ka.left ≫ pullback.snd (D.obj PUnit.unit).hom a =
      pullback.snd (component p D W).hom a := Over.w ka
  have hα : α.left ≫ pullback.snd (D.obj PUnit.unit).hom b =
      pullback.snd (D.obj PUnit.unit).hom a := Over.w α
  rw [← hkb, ← Category.assoc, IsOpenImmersion.lift_fac,
    Category.assoc, hα, hka]
  rfl

variable (hW : IsInvariant p D W)

/-- The restricted overlap is literally the original overlap on the open component. -/
@[reassoc] theorem overlap_inclusion {T : Scheme.{u}} (q : T ⟶ S) (a b : T ⟶ X)
    (ha : a ≫ p = q) (hb : b ≫ p = q) :
    overlap p D W hW q a b ha hb ≫ (Over.pullback b).map (inclusion p D W) =
      (Over.pullback a).map (inclusion p D W) ≫
        D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb := by
  haveI : IsOpenImmersion ((Over.pullback b).map (inclusion p D W)).left :=
    IsEffective.OpenChart.isOpenImmersion_map _
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac ..

/-- The unit identity is inherited from the original datum by cancelling the inclusion. -/
theorem overlap_self {T : Scheme.{u}} (q : T ⟶ S) (a : T ⟶ X) (ha : a ≫ p = q) :
    overlap p D W hW q a a ha ha = 𝟙 _ := by
  apply (cancel_mono ((Over.pullback a).map (inclusion p D W))).mp
  rw [overlap_inclusion, D.hom_self q a ha]
  apply Over.OverMorphism.ext
  change ((Over.pullback a).map (inclusion p D W)).left ≫
      𝟙 (pullback (D.obj PUnit.unit).hom a) =
    𝟙 (pullback (component p D W).hom a) ≫
      ((Over.pullback a).map (inclusion p D W)).left
  rw [Category.id_comp]
  exact Category.comp_id (obj := Scheme.{u}) _

/-- The cocycle identity is inherited by the same cancellation. -/
theorem overlap_comp {T : Scheme.{u}} (q : T ⟶ S) (a b c : T ⟶ X)
    (ha : a ≫ p = q) (hb : b ≫ p = q) (hc : c ≫ p = q) :
    overlap p D W hW q a b ha hb ≫ overlap p D W hW q b c hb hc =
      overlap p D W hW q a c ha hc := by
  apply (cancel_mono ((Over.pullback c).map (inclusion p D W))).mp
  simp only [Category.assoc, overlap_inclusion]
  rw [← Category.assoc, overlap_inclusion, Category.assoc, D.hom_comp]

/-- Restriction commutes with every change of test scheme. -/
theorem overlap_pullHom {T T' : Scheme.{u}} (q : T ⟶ S) (q' : T' ⟶ S)
    (a b : T ⟶ X) (a' b' : T' ⟶ X)
    (ha : a ≫ p = q) (hb : b ≫ p = q)
    (ha' : a' ≫ p = q') (hb' : b' ≫ p = q')
    (t : T' ⟶ T) (hq : t ≫ q = q') (hta : t ≫ a = a') (htb : t ≫ b = b') :
    pullHom (F := Scheme.overPseudofunctor)
        (overlap p D W hW q a b ha hb) t a' b' hta htb =
      overlap p D W hW q' a' b' ha' hb' := by
  apply (cancel_mono ((Over.pullback b').map (inclusion p D W))).mp
  have h := QuasiAffineHom.AffineEnvelopeDescent.pullHom_embedding
    (F := Scheme.overPseudofunctor) a b t a' b' hta htb (inclusion p D W)
    (overlap p D W hW q a b ha hb)
    (D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb)
    (overlap_inclusion p D W hW q a b ha hb).symm
  rw [D.pullHom_hom t q q' hq a b ha hb a' b' hta htb] at h
  exact h.symm.trans (overlap_inclusion p D W hW q' a' b' ha' hb').symm

/-- The actual restriction of a singleton scheme descent datum to an invariant open. -/
def datum : Scheme.DescentData (fun _ : PUnit.{v + 1} ↦ X) (fun _ ↦ p) where
  obj _ := component p D W
  hom _ q _ _ a b ha hb := overlap p D W hW q a b ha hb
  hom_self _ q _ a ha := overlap_self p D W hW q a ha
  hom_comp _ q _ _ _ a b c ha hb hc := overlap_comp p D W hW q a b c ha hb hc
  pullHom_hom _ _ t q q' hq _ _ a b ha hb a' b' hta htb :=
    overlap_pullHom p D W hW q q' a b a' b' ha hb
      (by rw [← hta, Category.assoc, ha, hq])
      (by rw [← htb, Category.assoc, hb, hq]) t hq hta htb

/-- The open restriction embeds in the original descent datum. -/
def toOriginal : datum p D W hW ⟶ D where
  hom i := by cases i; exact inclusion p D W
  comm _ q i j a b ha hb := by
    cases i
    cases j
    exact (overlap_inclusion p D W hW q a b ha hb).symm

@[simp] theorem toOriginal_hom :
    ((toOriginal p D W hW).hom PUnit.unit).left = W.ι := rfl

end AlgebraicGeometry.Scheme.DescentData.OpenRestriction
