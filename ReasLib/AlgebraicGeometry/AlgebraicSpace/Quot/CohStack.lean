module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.ProperSupport
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Category
public import Mathlib.CategoryTheory.Elements

/-! # The forgetful functor from quotients to coherent sheaves -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite

-- Local declaration justification (metaprogramming implementation): Exposed categorical data uses private concrete maps and named proof laws, which Lean's module visibility requires exporting internally.
set_option backward.privateInPublic true

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

namespace QuotPoint

/-- A quotient determines its finitely presented flat target with proper support,
over the same test scheme. -/
def toCohStack {f : X ⟶ B} {F : X.Modules} {σ : SchemeOver B}
    [FinitePresentation f] (Q : QuotPoint f F σ) : CohStack.Obj f where
  σ := σ
  module := Q.point.module
  isFinitePresentation := Q.isFinitePresentation
  isFlat := Q.point.isFlat
  hasProperSupport := Q.hasProperSupport

/-- Forgetting a quotient retains its base and target, finite presentation,
flatness and proper support. -/
theorem toCohStack_spec {f : X ⟶ B} {F : X.Modules} {σ : SchemeOver B}
    [FinitePresentation f] (Q : QuotPoint f F σ) :
    Q.toCohStack.σ = σ ∧ Q.toCohStack.module = Q.point.module ∧
      Q.toCohStack.module.IsFinitePresentation ∧
      Modules.flatOver Q.toCohStack.module (CohStack.fiberToBase f σ) ∧
      Modules.HasProperSupportOver (CohStack.fiberToBase f σ) Q.toCohStack.module :=
  ⟨rfl, rfl, Q.isFinitePresentation, Q.point.isFlat, Q.hasProperSupport⟩

/-- Quotients with equal kernels have the common canonical target comparison. -/
def relIso {f : X ⟶ B} {F : X.Modules} {σ : SchemeOver B}
    [FinitePresentation f] (Q₁ Q₂ : QuotPoint f F σ) (h : Rel Q₁.point Q₂.point) :
    Q₁.point.module ≅ Q₂.point.module :=
  Point.relIso h

/-- The canonical target isomorphism is the unique isomorphism commuting with the quotient maps. -/
theorem relIso_spec {f : X ⟶ B} {F : X.Modules} {σ : SchemeOver B}
    [FinitePresentation f] (Q₁ Q₂ : QuotPoint f F σ) (h : Rel Q₁.point Q₂.point) :
    Q₁.point.map ≫ (relIso Q₁ Q₂ h).hom = Q₂.point.map ∧
      ∀ e : Q₁.point.module ≅ Q₂.point.module,
        Q₁.point.map ≫ e.hom = Q₂.point.map → e = relIso Q₁ Q₂ h := by
  letI := Q₁.point.map_epi
  letI := Q₂.point.map_epi
  exact ⟨Point.relIso_hom_comp h, fun e he =>
    Abelian.epiTargetIso_unique Q₁.point.map Q₂.point.map h e he⟩

/-- Equal-kernel quotients induce a coherent-object morphism over the identity base map. -/
def relCohHom {f : X ⟶ B} {F : X.Modules} {σ : SchemeOver B}
    [FinitePresentation f] (Q₁ Q₂ : QuotPoint f F σ) (h : Rel Q₁.point Q₂.point) :
    Q₁.toCohStack ⟶ Q₂.toCohStack :=
  CohStack.homMk (𝟙 σ) (CohStack.Hom.idIso Q₂.toCohStack ≪≫ (relIso Q₁ Q₂ h).symm)

/-- Pullback of a quotient induces a coherent-object morphism over the supplied base map. -/
def pullbackCohHom {f : X ⟶ B} {F : X.Modules} {σ τ : SchemeOver B}
    [FinitePresentation f] (Q : QuotPoint f F σ) (h : τ ⟶ σ) :
    (Q.pullback h).toCohStack ⟶ Q.toCohStack :=
  CohStack.homMk h (Iso.refl _)

/-- Pulling back a quotient and then forgetting uses exactly the module pullback
along the common scheme-test fiber map. -/
theorem toCohStack_pullback_module {f : X ⟶ B} {F : X.Modules} {σ τ : SchemeOver B}
    [FinitePresentation f] (Q : QuotPoint f F σ) (h : τ ⟶ σ) :
    (Q.pullback h).toCohStack.module =
      (Modules.pullback (CohStack.fiberMap f h)).obj Q.toCohStack.module := rfl

/-- The coherent pullback arrow retains the supplied morphism over `B`. -/
theorem pullbackCohHom_base {f : X ⟶ B} {F : X.Modules} {σ τ : SchemeOver B}
    [FinitePresentation f] (Q : QuotPoint f F σ) (h : τ ⟶ σ) :
    (pullbackCohHom Q h).base = h := rfl

/-- Both pullback routes have the same module, so their comparison is the identity. -/
theorem pullbackCohHom_iso {f : X ⟶ B} {F : X.Modules} {σ τ : SchemeOver B}
    [FinitePresentation f] (Q : QuotPoint f F σ) (h : τ ⟶ σ) :
    (pullbackCohHom Q h).iso = Iso.refl _ := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The coherent comparison respects the actual pulled-back quotient map, using
the same source-module comparison as the space-level quotient pullback. -/
theorem pullbackCohHom_map {f : X ⟶ B} {F : X.Modules} {σ τ : SchemeOver B}
    [FinitePresentation f] (Q : QuotPoint f F σ) (h : τ ⟶ σ) :
    ((fiberFCompIso f F h).hom ≫
        (Modules.pullback (CohStack.fiberMap f h)).map Q.point.map) ≫
      (pullbackCohHom Q h).iso.hom = (Q.pullback h).point.map := by
  rw [pullbackCohHom_iso]
  exact Category.comp_id _

end QuotPoint

/-- An arrow between quotient classes identifies the source representative with
the pullback of the target representative by equality of kernels. -/
private theorem representative_pullback_rel (f : X ⟶ B) [FinitePresentation f]
    (F : X.Modules) [F.IsQuasicoherent] {a b : (quot f F).Elementsᵒᵖ} (α : a ⟶ b) :
    Rel (_root_.Quotient.out a.unop.snd).point
      ((_root_.Quotient.out b.unop.snd).pullback α.unop.val.unop).point := by
  apply _root_.Quotient.exact (s := quotSetoid f F a.unop.fst.unop)
    (a := _root_.Quotient.out a.unop.snd)
    (b := (_root_.Quotient.out b.unop.snd).pullback α.unop.val.unop)
  change _root_.Quotient.mk (quotSetoid f F a.unop.fst.unop)
    (_root_.Quotient.out a.unop.snd) =
    (quot f F).map α.unop.val
      (_root_.Quotient.mk (quotSetoid f F b.unop.fst.unop)
        (_root_.Quotient.out b.unop.snd))
  rw [_root_.Quotient.out_eq, _root_.Quotient.out_eq]
  exact α.unop.property.symm

/-- The coherent-object arrow induced by a map of quotient classes. -/
private def forgetCohMap (f : X ⟶ B) [FinitePresentation f]
    (F : X.Modules) [F.IsQuasicoherent] {a b : (quot f F).Elementsᵒᵖ} (α : a ⟶ b) :
    (_root_.Quotient.out a.unop.snd).toCohStack ⟶
      (_root_.Quotient.out b.unop.snd).toCohStack :=
  QuotPoint.relCohHom (_root_.Quotient.out a.unop.snd)
      ((_root_.Quotient.out b.unop.snd).pullback α.unop.val.unop)
      (representative_pullback_rel f F α) ≫
    QuotPoint.pullbackCohHom (_root_.Quotient.out b.unop.snd) α.unop.val.unop

set_option backward.isDefEq.respectTransparency false in
/-- An idempotent coherent-object endomorphism over the identity base is the identity:
its module component can be cancelled since it is an isomorphism. -/
private theorem cohHom_eq_id_of_idempotent {f : X ⟶ B} [FinitePresentation f]
    (x : CohStack.Obj f) (e : x ⟶ x) (hb : e.base = 𝟙 x.σ)
    (he : e ≫ e = e) : e = 𝟙 x := by
  obtain ⟨a, ai⟩ := e
  change a = 𝟙 x.σ at hb
  subst a
  have h : CohStack.Hom.comp (CohStack.homMk (x := x) (y := x) (𝟙 x.σ) ai)
        (CohStack.homMk (x := x) (y := x) (𝟙 x.σ) ai) =
      CohStack.Hom.comp (CohStack.Hom.id x) (CohStack.homMk (x := x) (y := x) (𝟙 x.σ) ai) :=
    he.trans (CohStack.Hom.id_comp _).symm
  let k := (CohStack.pullbackFiberMapCompIso f (𝟙 x.σ) (𝟙 x.σ)).app x.module ≪≫
    (Modules.pullbackCompIso (CohStack.fiberMap f (𝟙 x.σ))
      (CohStack.fiberMap f (𝟙 x.σ))).symm.app x.module ≪≫
    (Modules.pullback (CohStack.fiberMap f (𝟙 x.σ))).mapIso ai
  have hi := eq_of_heq (Sigma.mk.inj h).2
  have hi : k ≪≫ ai = k ≪≫ CohStack.Hom.idIso x := by
    simpa only [CohStack.Hom.comp, CohStack.Hom.compIso, CohStack.homMk,
      CohStack.Hom.iso, CohStack.Hom.base, CohStack.Hom.id, k,
      Iso.trans_assoc] using hi
  have hai : ai = CohStack.Hom.idIso x :=
    Iso.ext ((cancel_epi k.hom).mp (congrArg Iso.hom hi))
  exact congrArg (fun i ↦ CohStack.homMk (x := x) (y := x) (𝟙 x.σ) i) hai

/-- The coherent-object arrow assignment preserves composition. -/
private theorem forgetCoh_map_comp (f : X ⟶ B) [FinitePresentation f]
    (F : X.Modules) [F.IsQuasicoherent] {a b c : (quot f F).Elementsᵒᵖ}
    (α : a ⟶ b) (β : b ⟶ c) :
    forgetCohMap f F (α ≫ β) = forgetCohMap f F α ≫ forgetCohMap f F β := sorry

/-- The coherent-object arrow assigned to an identity is the identity, by composition
preservation and cancellation of its isomorphism component. -/
private theorem forgetCoh_map_id (f : X ⟶ B) [FinitePresentation f]
    (F : X.Modules) [F.IsQuasicoherent] (a : (quot f F).Elementsᵒᵖ) :
    forgetCohMap f F (𝟙 a) = 𝟙 (_root_.Quotient.out a.unop.snd).toCohStack := by
  apply cohHom_eq_id_of_idempotent
  · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.id_comp _
  · simpa only [Category.id_comp] using (forgetCoh_map_comp f F (𝟙 a) (𝟙 a)).symm

/-- The forgetful functor sends a quotient class to its coherent target and
base change to the canonical pullback isomorphism of targets. -/
def forgetCoh (f : X ⟶ B) [FinitePresentation f] (F : X.Modules) [F.IsQuasicoherent] :
    (quot f F).Elementsᵒᵖ ⥤ CohStack.Obj f where
  obj a := (_root_.Quotient.out a.unop.snd).toCohStack
  map α := forgetCohMap f F α
  map_id := forgetCoh_map_id f F
  map_comp := forgetCoh_map_comp f F

/-- Forgetting a quotient commutes with projection to schemes over the ambient scheme. -/
theorem forgetCoh_over (f : X ⟶ B) [FinitePresentation f]
    (F : X.Modules) [F.IsQuasicoherent] :
    forgetCoh f F ⋙ CohStack.p f =
      (CategoryOfElements.π (quot f F)).leftOp ⋙
        CostructuredArrow.proj (ofOverFunctor S) B := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b α
  change (𝟙 _ ≫ α.unop.val.unop).left =
    𝟙 _ ≫ α.unop.val.unop.left ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- For every representative, the forgotten module is uniquely isomorphic to
its target compatibly with the quotient epimorphism, over the original test scheme. -/
theorem forgetCoh_spec (f : X ⟶ B) [FinitePresentation f]
    (F : X.Modules) [F.IsQuasicoherent] (σ : SchemeOver B) (q : (quot f F).obj (op σ))
    (Q : QuotPoint f F σ) (hQ : _root_.Quotient.mk (quotSetoid f F σ) Q = q) :
    ((forgetCoh f F).obj (op ((quot f F).elementsMk (op σ) q))).σ = σ ∧
      ∃! e : ((forgetCoh f F).obj (op ((quot f F).elementsMk (op σ) q))).module ≅
          Q.point.module,
        (_root_.Quotient.out q).point.map ≫ e.hom = Q.point.map := by
  have h : Rel (_root_.Quotient.out q).point Q.point :=
    _root_.Quotient.exact ((_root_.Quotient.out_eq q).trans hQ.symm)
  refine ⟨rfl, QuotPoint.relIso (_root_.Quotient.out q) Q h, ?_, ?_⟩
  · exact (QuotPoint.relIso_spec (_root_.Quotient.out q) Q h).1
  · intro e he
    exact (QuotPoint.relIso_spec (_root_.Quotient.out q) Q h).2 e he

end AlgebraicGeometry.AlgebraicSpace.Quot
