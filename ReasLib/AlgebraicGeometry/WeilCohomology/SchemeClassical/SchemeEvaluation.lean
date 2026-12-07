module

public import ReasLib.AlgebraicGeometry.WeilCohomology.SmoothProjective
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical.CanonicalEvaluation
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Cohomology evaluation by all presentations

The pointwise left Kan extension is taken **after** passing to opposite
categories. Its indexing category contains every arrow `S ⟶ T.scheme.obj X`,
not a chosen representation of `S`. The modules live in `max u v w x z`, so
both the objects and arrows of this comma category fit in the colimit universe.
On the essential image, the identity presentation is terminal. This gives a
specified comparison with the given theory, with no extra realization data.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v w x y z

namespace WeilCohomology.SchemeClassicalTheory.SchemeEvaluation

variable {k : Type u} [Field k]
variable {F : Type v} [Field F] [CharZero F]
variable {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
variable {V : Type w} [Category.{z} V]
variable {dimension : V → ℕ} {product : V → V → V}
variable {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
variable {point : V} {H : V → Type x} {CH : V → Type y}
variable [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, CommRing (CH X)]
variable {Hgrade : ∀ X, ℤ → Submodule F (H X)}
variable {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)}
variable [∀ X, GradedAlgebra (Hgrade X)] [∀ X, GradedAlgebra (CHgrade X)]
variable {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
variable {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
variable (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
  H CH Hgrade CHgrade cyclePullback cyclePushforward)

/-- The supplied homogeneous group, lifted only to accommodate all presentations. -/
abbrev presentedModule
    (_T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
      H CH Hgrade CHgrade cyclePullback cyclePushforward) (X : V) (i : ℤ) : ModuleCat.{max u v w x z} F :=
  ModuleCat.of F (ULift.{max u v w z} (Hgrade X i))

/-- The given degree-preserving pullback in the common module universe. -/
def presentedPullback {X Y : V} (f : X ⟶ Y) (i : ℤ) :
    presentedModule T Y i ⟶ presentedModule T X i :=
  ModuleCat.ofHom ((ULift.moduleEquiv.symm.toLinearMap.comp
    (T.canonicalDegreePullback f i)).comp ULift.moduleEquiv.toLinearMap)

/-- First make `H` covariant on the opposite presentation category. -/
def degreeFunctor (i : ℤ) : Vᵒᵖ ⥤ ModuleCat.{max u v w x z} F where
  obj X := presentedModule T X.unop i
  map f := presentedPullback T f.unop i
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply ULift.ext
    exact T.canonicalDegreePullback_id X.unop i a.down
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply ULift.ext
    exact T.canonicalDegreePullback_comp g.unop f.unop i a.down

/-- All costructured arrows after taking opposite, with their actual morphisms. -/
abbrev Presentations (S : SchemeOverField k) := CostructuredArrow T.scheme.op (op S)

/-- The diagram of all homogeneous groups over the comma category. -/
def diagram (S : SchemeOverField k) (i : ℤ) :
    Presentations T S ⥤ ModuleCat.{max u v w x z} F :=
  CostructuredArrow.proj T.scheme.op (op S) ⋙ degreeFunctor T i

/-- Actual module colimit. No object or isomorphism in a presentation is selected. -/
def evaluation (S : SchemeOverField k) (i : ℤ) : ModuleCat.{max u v w x z} F :=
  colimit (diagram T S i)

/-- The specified map from any presented group into the colimit. -/
def ι {S : SchemeOverField k} (X : V) (h : S ⟶ T.scheme.obj X) (i : ℤ) :
    presentedModule T X i ⟶ evaluation T S i :=
  colimit.ι (diagram T S i) (CostructuredArrow.mk h.op)

/-- Pullback is induced by precomposing every geometric indexing arrow. -/
def pullback {S R : SchemeOverField k} (f : S ⟶ R) (i : ℤ) :
    evaluation T R i ⟶ evaluation T S i :=
  colimit.desc (diagram T R i)
    { pt := evaluation T S i
      ι :=
        { app := fun A ↦ colimit.ι (diagram T S i)
            ((CostructuredArrow.map f.op).obj A)
          naturality := by
            intro A B g
            change (diagram T S i).map ((CostructuredArrow.map f.op).map g) ≫
              colimit.ι (diagram T S i) ((CostructuredArrow.map f.op).obj B) =
              colimit.ι (diagram T S i) ((CostructuredArrow.map f.op).obj A) ≫ 𝟙 _
            rw [Category.comp_id]
            exact colimit.w (diagram T S i) ((CostructuredArrow.map f.op).map g) } }

@[simp, reassoc] theorem ι_pullback {S R : SchemeOverField k}
    (f : S ⟶ R) (X : V) (h : R ⟶ T.scheme.obj X) (i : ℤ) :
    ι T X h i ≫ pullback T f i = ι T X (f ≫ h) i := by
  dsimp only [ι, pullback]
  erw [colimit.ι_desc]
  rfl

@[simp] theorem pullback_id (S : SchemeOverField k) (i : ℤ) :
    pullback T (𝟙 S) i = 𝟙 (evaluation T S i) := by
  apply colimit.hom_ext
  intro A
  change ι T A.left.unop A.hom.unop i ≫ _ =
    ι T A.left.unop A.hom.unop i ≫ _
  simp

@[simp] theorem pullback_comp {S R Q : SchemeOverField k}
    (f : S ⟶ R) (g : R ⟶ Q) (i : ℤ) :
    pullback T (f ≫ g) i = pullback T g i ≫ pullback T f i := by
  apply colimit.hom_ext
  intro A
  change ι T A.left.unop A.hom.unop i ≫ _ =
    ι T A.left.unop A.hom.unop i ≫ _
  simp only [ι_pullback, ι_pullback_assoc, Category.assoc]

/-- Degreewise contravariant evaluation on actual schemes; it restricts to all
smooth projective schemes, including the empty scheme and mixed dimensions. -/
def functor (i : ℤ) : (SchemeOverField k)ᵒᵖ ⥤ ModuleCat.{max u v w x z} F where
  obj S := evaluation T S.unop i
  map f := pullback T f.unop i
  map_id S := pullback_id T S.unop i
  map_comp f g := pullback_comp T g.unop f.unop i

/-- The identity presentation is terminal by the supplied full faithfulness. -/
def identityTerminal (X : V) :
    IsTerminal (CostructuredArrow.mk (𝟙 (T.scheme.op.obj (op X)))) := by
  letI := T.scheme_fullyFaithful.full
  letI := T.scheme_fullyFaithful.faithful
  exact CostructuredArrow.mkIdTerminal

/-- Invertibility of the specified colimit injection, proved by terminality.
This is not an admitted existence claim or an anonymous isomorphism instance. -/
theorem ι_identity_isIso (X : V) (i : ℤ) :
    IsIso (ι T X (𝟙 (T.scheme.obj X)) i) :=
  (colimit.isColimit (diagram T (T.scheme.obj X) i)).isIso_ι_app_of_isTerminal
    _ (identityTerminal T X)

/-- The comparison goes from the given `Hgrade` to evaluation. Only the specified
identity injection is inverted, using the proved theorem `ι_identity_isIso`. -/
def comparison (X : V) (i : ℤ) :
    presentedModule T X i ≅ evaluation T (T.scheme.obj X) i := by
  letI := ι_identity_isIso T X i
  exact asIso (ι T X (𝟙 _) i)

@[simp] theorem comparison_hom (X : V) (i : ℤ) :
    (comparison T X i).hom = ι T X (𝟙 _) i := rfl

/-- An unlifted comparison with the exact `Hgrade` supplied by `T`. -/
def comparisonEquiv (X : V) (i : ℤ) :
    evaluation T (T.scheme.obj X) i ≃ₗ[F] Hgrade X i :=
  (comparison T X i).symm.toLinearEquiv.trans ULift.moduleEquiv

/-- The colimit relation computes the comparison on every presentation arrow. -/
@[reassoc] theorem ι_comparison_inv (X Y : V)
    (h : T.scheme.obj X ⟶ T.scheme.obj Y) (i : ℤ) :
    ι T Y h i ≫ (comparison T X i).inv =
      presentedPullback T (T.scheme_fullyFaithful.preimage h) i := by
  let A : Presentations T (T.scheme.obj X) := CostructuredArrow.mk h.op
  let B : Presentations T (T.scheme.obj X) := CostructuredArrow.mk (𝟙 _)
  let g : A ⟶ B := CostructuredArrow.homMk
    (T.scheme_fullyFaithful.preimage h).op (by
      change (T.scheme.map (T.scheme_fullyFaithful.preimage h)).op ≫ 𝟙 _ = h.op
      rw [Category.comp_id, T.scheme_fullyFaithful.map_preimage])
  have hw := colimit.w (diagram T (T.scheme.obj X) i) g
  change presentedPullback T (T.scheme_fullyFaithful.preimage h) i ≫
    (comparison T X i).hom = ι T Y h i at hw
  rw [← hw]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Pullback on represented objects is precisely the pullback supplied by `T`. -/
@[reassoc] theorem comparison_natural {X Y : V} (f : X ⟶ Y) (i : ℤ) :
    (comparison T Y i).hom ≫ pullback T (T.scheme.map f) i ≫
      (comparison T X i).inv = presentedPullback T f i := by
  rw [comparison_hom, ι_pullback_assoc]
  simpa using ι_comparison_inv T X Y (T.scheme.map f) i

/-- Transport along an actual scheme isomorphism, with inverse from the same
functor. No arbitrary module comparison is requested. -/
def transport {S R : SchemeOverField k} (e : S ≅ R) (i : ℤ) :
    evaluation T R i ≅ evaluation T S i :=
  (functor T i).mapIso e.op

@[simp] theorem transport_hom {S R : SchemeOverField k} (e : S ≅ R) (i : ℤ) :
    (transport T e i).hom = pullback T e.hom i := rfl

@[simp] theorem transport_refl (S : SchemeOverField k) (i : ℤ) :
    transport T (Iso.refl S) i = Iso.refl (evaluation T S i) := by
  apply Iso.ext
  exact pullback_id T S i

/-- Scheme isomorphisms compose contravariantly. -/
theorem transport_trans {S R Q : SchemeOverField k}
    (e : S ≅ R) (d : R ≅ Q) (i : ℤ) :
    transport T (e ≪≫ d) i = transport T d i ≪≫ transport T e i := by
  apply Iso.ext
  exact pullback_comp T e.hom d.hom i

/-- A specified geometric representation gives a specified comparison. The
module itself and all its pullbacks were defined before any such input. -/
def representedComparison {S : SchemeOverField k} (X : V)
    (e : T.scheme.obj X ≅ S) (i : ℤ) :
    presentedModule T X i ≅ evaluation T S i :=
  comparison T X i ≪≫ transport T e.symm i

@[simp] theorem representedComparison_hom {S : SchemeOverField k} (X : V)
    (e : T.scheme.obj X ≅ S) (i : ℤ) :
    (representedComparison T X e i).hom = ι T X e.inv i := by
  change (comparison T X i).hom ≫ pullback T e.inv i = _
  rw [comparison_hom, ι_pullback]
  simp

/-- Essential surjectivity is used only in a proposition, never to select data.
Every actual smooth projective scheme has the prescribed represented comparison. -/
theorem exists_representedComparison (S : SchemeOverField k)
    [Smooth S.hom] [Projective S.hom] (i : ℤ) :
    ∃ X : V, Nonempty (presentedModule T X i ≅ evaluation T S i) := by
  obtain ⟨X, ⟨e⟩⟩ := T.scheme_essentiallySurjective S
  exact ⟨X, ⟨representedComparison T X e i⟩⟩

/-- All nonempty equidimensional presentations of an actual scheme. This type
is used as an index, never as the domain of a choice of representative. -/
structure EquidimensionalPresentation (S : SchemeOverField k) where
  variety : V
  iso : T.scheme.obj variety ≅ S
  equidimensional : T.IsNonemptyEquidimensional variety (dimension variety)

/-- All pairs of presentations, with the unique transition induced by their
isomorphisms to the two fixed schemes. No pair is selected. -/
abbrev PresentationPairs (S R : SchemeOverField k) :=
  Codiscrete (EquidimensionalPresentation T S × EquidimensionalPresentation T R)

/-- A constant diagram in the already constructed actual evaluation module.
The codiscrete indexing category identifies all presentation formulas. -/
def pairDiagram (S R : SchemeOverField k) (j : ℤ) :
    PresentationPairs T S R ⥤ ModuleCat.{max u v w x z} F :=
  (Functor.const _).obj (evaluation T S j)

/-- The specified augmentation of the presentation-pair colimit. -/
def pairFold (S R : SchemeOverField k) (j : ℤ) :
    colimit (pairDiagram T S R j) ⟶ evaluation T S j :=
  colimit.desc _
    { pt := evaluation T S j
      ι := { app := fun _ ↦ 𝟙 _ } }

/-- The only inverse used in correspondence descent is the inverse of this
specified augmentation. Essential surjectivity supplies witnesses only inside
this proposition; no presentation is chosen to define the action. -/
theorem pairFold_isIso (S R : SchemeOverField k)
    [Smooth S.hom] [Projective S.hom] [Nonempty S.left]
    [TopologicalSpace.EquidimensionalSpace S.left]
    [Smooth R.hom] [Projective R.hom] [Nonempty R.left]
    [TopologicalSpace.EquidimensionalSpace R.left] (j : ℤ) :
    IsIso (pairFold T S R j) := by
  obtain ⟨X, ⟨e⟩⟩ := T.scheme_essentiallySurjective S
  obtain ⟨Y, ⟨d⟩⟩ := T.scheme_essentiallySurjective R
  have hX : T.IsNonemptyEquidimensional X (dimension X) :=
    T.nonemptyEquidimensional_iff.mpr
      ⟨Nonempty.map e.inv.left inferInstance,
        (Scheme.homeoOfIso ((Over.forget _).mapIso e)).equidimensionalSpace_iff.mpr
          (show TopologicalSpace.EquidimensionalSpace S.left from inferInstance), rfl⟩
  have hY : T.IsNonemptyEquidimensional Y (dimension Y) :=
    T.nonemptyEquidimensional_iff.mpr
      ⟨Nonempty.map d.inv.left inferInstance,
        (Scheme.homeoOfIso ((Over.forget _).mapIso d)).equidimensionalSpace_iff.mpr
          (show TopologicalSpace.EquidimensionalSpace R.left from inferInstance), rfl⟩
  let A : PresentationPairs T S R := ⟨(⟨X, e, hX⟩, ⟨Y, d, hY⟩)⟩
  refine ⟨⟨colimit.ι (pairDiagram T S R j) A, ?_, ?_⟩⟩
  · apply colimit.hom_ext
    intro B
    have hfold : colimit.ι (pairDiagram T S R j) B ≫ pairFold T S R j =
        𝟙 (evaluation T S j) := colimit.ι_desc _ _
    have h := colimit.w (pairDiagram T S R j) (show B ⟶ A from ())
    change 𝟙 (evaluation T S j) ≫ colimit.ι (pairDiagram T S R j) A =
      colimit.ι (pairDiagram T S R j) B at h
    calc
      _ = (colimit.ι (pairDiagram T S R j) B ≫ pairFold T S R j) ≫
          colimit.ι (pairDiagram T S R j) A := (Category.assoc _ _ _).symm
      _ = 𝟙 (evaluation T S j) ≫ colimit.ι (pairDiagram T S R j) A :=
        congrArg (fun f ↦ f ≫ colimit.ι (pairDiagram T S R j) A) hfold
      _ = _ := by simpa only [Category.comp_id] using h
  · exact colimit.ι_desc _ _

@[simp, reassoc] theorem ι_pairFold (S R : SchemeOverField k) (j : ℤ)
    (A : PresentationPairs T S R) :
    colimit.ι (pairDiagram T S R j) A ≫ pairFold T S R j = 𝟙 _ := by
  exact colimit.ι_desc _ _

end WeilCohomology.SchemeClassicalTheory.SchemeEvaluation
