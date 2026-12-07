module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Diagram
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.FaceFamily.Presheaf
public import ReasLib.AlgebraicTopology.SimplexCategory.HomCode

/-!
@stack 0186

# Explicit face families and matching cones

The next matching diagram has two useful presentations.  Its cones are canonical for category
theory, while `FaceFamily` records only the codimension-one coordinates and their pairwise
compatibility.  This file gives the natural equivalence between those presentations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial SimplexCategory.Truncated

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject.Truncated.matching

variable {C : Type u} [Category.{v} C]

namespace index

/-- The truncated simplex underlying an object of the next matching index. -/
@[stacks 0186 "simplex underlying a matching index"]
abbrev simplex {n : ℕ} (A : matching.index n) : SimplexCategory.Truncated n :=
  A.right.unop

/-- The simplex map to `[n + 1]` underlying an object of the next matching index. -/
@[stacks 0186 "map underlying a matching index"]
abbrev arrow {n : ℕ} (A : matching.index n) :
    (SimplexCategory.Truncated.inclusion n).obj (simplex A) ⟶ ⦋n + 1⦌ :=
  A.hom.unop

/-- The first vertex omitted by the map underlying a matching-index object. The definition is
total; `chosenMissing.spec` records that the fallback cannot occur for this index shape. -/
@[stacks 0186 "missing face of a matching index"]
def chosenMissing {n : ℕ} (A : matching.index n) : Fin (n + 2) :=
  (SimplexCategory.Hom.targetGap? (arrow A)).getD 0

/-- The chosen vertex is not in the image of the map underlying a matching-index object. -/
@[stacks 0186 "missing-face specification"]
theorem chosenMissing.spec {n : ℕ} (A : matching.index n) :
    ∀ x, (arrow A).toOrderHom x ≠ chosenMissing A := by
  have hn : ¬Function.Surjective (arrow A).toOrderHom := by
    intro hs
    have hc := Fintype.card_le_of_surjective _ hs
    have hp := (simplex A).property
    simp only [Fintype.card_fin] at hc
    change n + 2 ≤ (simplex A).obj.len + 1 at hc
    omega
  change ∀ x, (arrow A).toOrderHom x ≠
    (SimplexCategory.Hom.targetGap? (arrow A)).getD 0
  cases h : SimplexCategory.Hom.targetGap? (arrow A) with
  | none =>
      exfalso
      apply hn
      intro i
      by_contra hi
      have hm : ∀ x, (arrow A).toOrderHom x ≠ i := by
        intro x hx
        exact hi ⟨x, hx⟩
      unfold SimplexCategory.Hom.targetGap? at h
      exact (List.find?_eq_none.mp h i (List.mem_finRange i)) (by simpa using hm)
  | some i =>
      unfold SimplexCategory.Hom.targetGap? at h
      have hi := List.find?_some h
      exact of_decide_eq_true hi

/-- The canonical factorization of a matching-index map through its chosen missing face. -/
@[stacks 0186 "matching-index face factorization"]
def factor {n : ℕ} (A : matching.index n) :
    simplex A ⟶ (⦋n⦌ₙ : SimplexCategory.Truncated n) :=
  SimplexCategory.Truncated.Hom.tr
    (SimplexCategory.factor_δ (arrow A) (chosenMissing A))
    (simplex A).property le_rfl

/-- The canonical factor followed by its missing coface is the original matching-index map. -/
@[stacks 0186 "matching-index face factorization specification"]
theorem factor.spec {n : ℕ} (A : matching.index n) :
    (factor A).hom ≫ SimplexCategory.δ (chosenMissing A) = arrow A := by
  exact SimplexCategory.factor_δ_spec (index.arrow A) (index.chosenMissing A)
    (index.chosenMissing.spec A)

end index

namespace FaceFamily

variable {n : ℕ} {U : SimplicialObject.Truncated C n}

namespace Compatible

/-- The codimension-one components of a matching cone satisfy the explicit face-family
compatibility relations. -/
@[stacks 0186 "matching cone face compatibility"]
theorem ofCone {T : C} (s : (matching.diagram U).cones.obj (op T)) :
    FaceFamily.Compatible U (fun i ↦ s.app (matching.face i)) := by
  cases n with
  | zero => trivial
  | succ m =>
      intro i j hij
      let D : matching.index (m + 1) :=
        StructuredArrow.mk (Y := op (⦋m, Nat.le_succ m⦌ₘ₊₁ :
          SimplexCategory.Truncated (m + 1)))
          ((SimplexCategory.δ j ≫ SimplexCategory.δ i.castSucc).op)
      let f : matching.face i.castSucc ⟶ D :=
        StructuredArrow.homMk
          (SimplexCategory.Truncated.Hom.tr (SimplexCategory.δ j)
            (Nat.le_succ m) le_rfl).op (by rfl)
      let g : matching.face j.succ ⟶ D :=
        StructuredArrow.homMk
          (SimplexCategory.Truncated.Hom.tr (SimplexCategory.δ i)
            (Nat.le_succ m) le_rfl).op (by
          apply Quiver.Hom.unop_inj
          exact SimplexCategory.δ_comp_δ hij)
      exact (s.naturality f).symm.trans (s.naturality g)

end Compatible

/-- Restriction of a full matching cone to its codimension-one face coordinates. -/
@[stacks 0186 "matching cone to explicit face family"]
def ofCone {T : C} (s : (matching.diagram U).cones.obj (op T)) : FaceFamily U T where
  app i := s.app (matching.face i)
  compatible := Compatible.ofCone s

/-- Restricting a matching cone to faces evaluates at the corresponding coface object. -/
@[simp, stacks 0186 "matching cone face coordinate"]
theorem ofCone.app {T : C} (s : (matching.diagram U).cones.obj (op T))
    (i : Fin (n + 2)) :
    (ofCone s).app i = s.app (matching.face i) := by
  rfl

/-- Compatible coordinates give the same map for any two presentations through a face. -/
theorem comp_eq_of_factorizations {T : C} (F : FaceFamily U T)
    {X : SimplexCategory.Truncated n} (i j : Fin (n + 2))
    (ψ φ : X ⟶ (⦋n⦌ₙ : SimplexCategory.Truncated n))
    (h : ψ.hom ≫ SimplexCategory.δ i = φ.hom ≫ SimplexCategory.δ j) :
    F.app i ≫ U.map ψ.op = F.app j ≫ U.map φ.op := by
  cases n with
  | zero =>
      have hmap : ψ.hom = φ.hom := Subsingleton.elim _ _
      haveI : Epi ψ.hom := by
        rw [SimplexCategory.epi_iff_surjective]
        intro x
        refine ⟨0, ?_⟩
        change (_ : Fin 1) = x
        exact Subsingleton.elim _ _
      have hij : i = j := SimplexCategory.δ_injective
        ((cancel_epi ψ.hom).1 (by simpa only [← hmap] using h))
      have hψφ : ψ = φ := ObjectProperty.hom_ext _ hmap
      subst j
      subst φ
      rfl
  | succ m =>
      have ordered (a b : Fin (m + 2)) (hab : a ≤ b)
          (ψ φ : X ⟶ (⦋m + 1⦌ₘ₊₁ : SimplexCategory.Truncated (m + 1)))
          (h : ψ.hom ≫ SimplexCategory.δ a.castSucc =
            φ.hom ≫ SimplexCategory.δ b.succ) :
          F.app a.castSucc ≫ U.map ψ.op = F.app b.succ ≫ U.map φ.op := by
        have hmiss : ∀ x, ψ.hom.toOrderHom x ≠ b := by
          intro x hx
          have he := congrArg (fun f ↦ f.toOrderHom x) h
          change a.castSucc.succAbove (ψ.hom.toOrderHom x) =
            b.succ.succAbove (φ.hom.toOrderHom x) at he
          rw [hx, Fin.succAbove_of_le_castSucc _ _
            (Fin.castSucc_le_castSucc_iff.mpr hab)] at he
          exact Fin.ne_succAbove _ _ he
        let ξ : X ⟶ (⦋m, Nat.le_succ m⦌ₘ₊₁ :
            SimplexCategory.Truncated (m + 1)) :=
          SimplexCategory.Truncated.Hom.tr (SimplexCategory.factor_δ ψ.hom b)
            X.property (Nat.le_succ m)
        have hξ : ξ.hom ≫ SimplexCategory.δ b = ψ.hom :=
          SimplexCategory.factor_δ_spec ψ.hom b hmiss
        have hφ : ξ.hom ≫ SimplexCategory.δ a = φ.hom := by
          apply (cancel_mono (SimplexCategory.δ b.succ)).1
          rw [Category.assoc, SimplexCategory.δ_comp_δ hab,
            ← Category.assoc, hξ, h]
        have hψ' : ψ = ξ ≫ SimplexCategory.Truncated.Hom.tr
            (SimplexCategory.δ b) (Nat.le_succ m) le_rfl :=
          ObjectProperty.hom_ext _ hξ.symm
        have hφ' : φ = ξ ≫ SimplexCategory.Truncated.Hom.tr
            (SimplexCategory.δ a) (Nat.le_succ m) le_rfl :=
          ObjectProperty.hom_ext _ hφ.symm
        rw [hψ', hφ']
        simpa only [SimplicialObject.Truncated.δ, op_comp, U.map_comp, ← Category.assoc] using
          congrArg (fun f ↦ f ≫ U.map ξ.op) (F.compatible a b hab)
      have of_lt (i j : Fin (m + 3)) (hij : i < j)
          (ψ φ : X ⟶ (⦋m + 1⦌ₘ₊₁ : SimplexCategory.Truncated (m + 1)))
          (h : ψ.hom ≫ SimplexCategory.δ i = φ.hom ≫ SimplexCategory.δ j) :
          F.app i ≫ U.map ψ.op = F.app j ≫ U.map φ.op := by
        let a : Fin (m + 2) := i.castLT (by omega)
        let b : Fin (m + 2) := j.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij))
        have ha : a.castSucc = i := rfl
        have hb : b.succ = j := Fin.succ_pred _ _
        have hab : a ≤ b := by
          change a.val ≤ b.val
          dsimp [a, b]
          omega
        simpa only [ha, hb] using ordered a b hab ψ φ (by simpa only [ha, hb] using h)
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact of_lt i j hij ψ φ h
      · have hψφ : ψ = φ := ObjectProperty.hom_ext _ ((cancel_mono _).1 h)
        subst φ
        rfl
      · exact (of_lt j i hji φ ψ h.symm).symm

/-- The component at a matching index of the cone reconstructed from a compatible face family. -/
@[stacks 0186 "explicit face-family cone component data"]
def toConeApp {T : C} (F : FaceFamily U T) (A : matching.index n) :
    T ⟶ (matching.diagram U).obj A :=
  F.app (index.chosenMissing A) ≫ U.map (index.factor A).op

/-- The reconstructed component family is natural in the matching index. -/
@[stacks 0186 "explicit face-family cone-component naturality"]
theorem toConeApp.naturality {T : C} (F : FaceFamily U T)
    {A B : matching.index n} (f : A ⟶ B) :
    ((Functor.const (matching.index n)).obj T).map f ≫ toConeApp F B =
      toConeApp F A ≫ (matching.diagram U).map f := by
  change 𝟙 T ≫ (F.app (index.chosenMissing B) ≫ U.map (index.factor B).op) =
    (F.app (index.chosenMissing A) ≫ U.map (index.factor A).op) ≫ U.map f.right
  rw [Category.id_comp, Category.assoc, ← U.map_comp]
  apply comp_eq_of_factorizations
  change (index.factor B).hom ≫ SimplexCategory.δ (index.chosenMissing B) =
    (f.right.unop.hom ≫ (index.factor A).hom) ≫
      SimplexCategory.δ (index.chosenMissing A)
  rw [Category.assoc, index.factor.spec, index.factor.spec]
  exact (congrArg Quiver.Hom.unop (StructuredArrow.w f)).symm

/-- Extension of a compatible face family to the full matching cone.  At an arbitrary index it
uses the chosen missing face and the canonical factor through that face. -/
@[stacks 0186 "explicit face family to matching cone"]
def toCone {T : C} (F : FaceFamily U T) : (matching.diagram U).cones.obj (op T) where
  app := toConeApp F
  naturality := fun {A B} f ↦ toConeApp.naturality F (A := A) (B := B) f

/-- The extended cone is independent of the chosen missing-face presentation: any factorization
of the index map through `δ_i` computes the same component. -/
@[stacks 0186 "explicit face-family cone component"]
theorem toCone.app_of_factorization {T : C} (F : FaceFamily U T) {A : matching.index n}
    (i : Fin (n + 2))
    (ψ : index.simplex A ⟶ (⦋n⦌ₙ : SimplexCategory.Truncated n))
    (hψ : ψ.hom ≫ SimplexCategory.δ i = index.arrow A) :
    F.toCone.app A = F.app i ≫ U.map ψ.op := by
  exact comp_eq_of_factorizations F (index.chosenMissing A) i (index.factor A) ψ
    ((index.factor.spec A).trans hψ.symm)

/-- Extending a face family and evaluating at a coface recovers that face coordinate. -/
@[simp, stacks 0186 "explicit face-family cone face component"]
theorem toCone.face {T : C} (F : FaceFamily U T) (i : Fin (n + 2)) :
    F.toCone.app (matching.face i) = F.app i := by
  have h := toCone.app_of_factorization F (A := matching.face i) i (𝟙 _)
    (Category.id_comp _)
  change F.toCone.app (matching.face i) =
    F.app i ≫ U.map (𝟙 (op (⦋n⦌ₙ : SimplexCategory.Truncated n))) at h
  simpa only [U.map_id, Category.comp_id] using h

/-- Restricting a full matching cone after extending it from its face coordinates is the
identity. -/
@[simp, stacks 0186 "matching cone reconstruction from faces"]
theorem coneEquiv.left_inv {T : C} (s : (matching.diagram U).cones.obj (op T)) :
    (ofCone s).toCone = s := by
  apply NatTrans.ext
  funext A
  let f : matching.face (index.chosenMissing A) ⟶ A :=
    StructuredArrow.homMk (index.factor A).op (by
      apply Quiver.Hom.unop_inj
      exact index.factor.spec A)
  exact (s.naturality f).symm.trans (Category.id_comp _)

/-- Extending and then restricting a compatible face family is the identity. -/
@[simp, stacks 0186 "explicit face-family reconstruction"]
theorem coneEquiv.right_inv {T : C} (F : FaceFamily U T) :
    ofCone F.toCone = F := by
  have h : (ofCone F.toCone).app = F.app := funext (fun i ↦ toCone.face F i)
  generalize ofCone F.toCone = G at h ⊢
  cases F
  cases G
  cases h
  rfl

/-- Full matching cones are naturally equivalent to explicit compatible face families. -/
@[stacks 0186 "matching cones equivalent to explicit face families"]
def coneEquiv (U : SimplicialObject.Truncated C n) (T : C) :
    (matching.diagram U).cones.obj (op T) ≃ FaceFamily U T where
  toFun := ofCone
  invFun := toCone
  left_inv := coneEquiv.left_inv
  right_inv := coneEquiv.right_inv

namespace coneEquiv

/-- The forward matching cone equivalence restricts to codimension-one faces. -/
@[simp, stacks 0186 "matching cone equivalence forward formula"]
theorem apply {U : SimplicialObject.Truncated C n} {T : C}
    (s : (matching.diagram U).cones.obj (op T)) :
    coneEquiv U T s = ofCone s := by
  rfl

/-- The inverse matching cone equivalence extends a compatible family to a full cone. -/
@[simp, stacks 0186 "matching cone equivalence inverse formula"]
theorem symm_apply {U : SimplicialObject.Truncated C n} {T : C} (F : FaceFamily U T) :
    (coneEquiv U T).symm F = F.toCone := by
  rfl

/-- The matching-cone equivalences are natural under precomposition of their cone points. -/
@[stacks 0186 "matching cone equivalence naturality"]
theorem naturality {U : SimplicialObject.Truncated C n}
    {T T' : Cᵒᵖ} (f : T ⟶ T') :
    (matching.diagram U).cones.map f ≫ (coneEquiv U T'.unop).toIso.hom =
      (coneEquiv U T.unop).toIso.hom ≫ (FaceFamily.presheaf U).map f := by
  apply ConcreteCategory.hom_ext
  intro s
  have h : (ofCone ((matching.diagram U).cones.map f s)).app =
      ((FaceFamily.presheaf U).map f (ofCone s)).app := rfl
  cases ofCone ((matching.diagram U).cones.map f s)
  cases (FaceFamily.presheaf U).map f (ofCone s)
  cases h
  rfl

end coneEquiv

/-- The cone presheaf of the matching diagram is naturally isomorphic to the explicit
face-family presheaf. -/
@[stacks 0186 "matching cone and face-family presheaf comparison"]
def coneIso (U : SimplicialObject.Truncated C n) :
    (matching.diagram U).cones ≅ FaceFamily.presheaf U :=
  NatIso.ofComponents (fun T ↦ (coneEquiv U T.unop).toIso) coneEquiv.naturality

namespace coneIso

/-- The forward map of the cone/face-family presheaf isomorphism restricts a cone to its
codimension-one face coordinates. -/
@[simp, stacks 0186 "matching cone comparison forward formula"]
theorem hom_app {U : SimplicialObject.Truncated C n} {T : C}
    (s : (matching.diagram U).cones.obj (op T)) :
    (FaceFamily.coneIso U).hom.app (op T) s = FaceFamily.ofCone s := by
  rfl

/-- The inverse map of the cone/face-family presheaf isomorphism extends a compatible face
family to the full matching cone. -/
@[simp, stacks 0186 "matching cone comparison inverse formula"]
theorem inv_app {U : SimplicialObject.Truncated C n} {T : C} (F : FaceFamily U T) :
    (FaceFamily.coneIso U).inv.app (op T) F = F.toCone := by
  rfl

end coneIso

/-- A representation of explicit compatible face families also represents the canonical cone
presheaf of the matching diagram. -/
@[stacks 0186 "matching cone representation from face families"]
def coneRepresentableBy {U : SimplicialObject.Truncated C n} {T : C}
    (R : (FaceFamily.presheaf U).RepresentableBy T) :
    (matching.diagram U).cones.RepresentableBy T :=
  R.ofIso (coneIso U).symm

namespace coneRepresentableBy

/-- The cone represented by a morphism is obtained by extending its represented face family. -/
@[simp, stacks 0186 "represented matching cone formula"]
theorem homEquiv_apply {U : SimplicialObject.Truncated C n} {T X : C}
    (R : (FaceFamily.presheaf U).RepresentableBy T) (f : X ⟶ T) :
    (FaceFamily.coneRepresentableBy R).homEquiv f = (R.homEquiv f).toCone := by
  rfl

/-- The inverse represented-cone Hom equivalence restricts a cone to its compatible face family.
-/
@[simp, stacks 0186 "inverse represented matching cone formula"]
theorem homEquiv_symm_apply {U : SimplicialObject.Truncated C n} {T X : C}
    (R : (FaceFamily.presheaf U).RepresentableBy T)
    (s : (matching.diagram U).cones.obj (op X)) :
    (FaceFamily.coneRepresentableBy R).homEquiv.symm s =
      R.homEquiv.symm (FaceFamily.ofCone s) := by
  rfl

end coneRepresentableBy

/-- The matching cone with point `T` determined by a representation of explicit face families. -/
@[stacks 0186 "limit cone from represented face families"]
def limitCone {U : SimplicialObject.Truncated C n} {T : C}
    (R : (FaceFamily.presheaf U).RepresentableBy T) :
    Cone (matching.diagram U) :=
  IsLimit.OfNatIso.limitCone (coneRepresentableBy R)

namespace limitCone

/-- The component of the represented limit cone is obtained by extending the universal face
family to the full matching diagram. -/
@[stacks 0186 "represented matching limit component"]
theorem projection_app {U : SimplicialObject.Truncated C n} {T : C}
    (R : (FaceFamily.presheaf U).RepresentableBy T)
    (A : matching.index n) :
    (FaceFamily.limitCone R).π.app A =
      (R.homEquiv (𝟙 T)).toCone.app A := by
  rfl

/-- On a codimension-one face, the represented limit cone is the corresponding coordinate of
the universal face family. -/
@[simp, stacks 0186 "represented matching limit face component"]
theorem projection_face {U : SimplicialObject.Truncated C n} {T : C}
    (R : (FaceFamily.presheaf U).RepresentableBy T)
    (i : Fin (n + 2)) :
    (FaceFamily.limitCone R).π.app (matching.face i) =
      (R.homEquiv (𝟙 T)).app i := by
  rw [projection_app, toCone.face]

/-- The cone determined by a representation of the explicit compatible face-family presheaf is
a limit cone. -/
@[stacks 0186]
def isLimit {U : SimplicialObject.Truncated C n} {T : C}
    (R : (FaceFamily.presheaf U).RepresentableBy T) :
    IsLimit (FaceFamily.limitCone R) :=
  IsLimit.ofRepresentableBy (coneRepresentableBy R)

end limitCone

end FaceFamily

end CategoryTheory.SimplicialObject.Truncated.matching
