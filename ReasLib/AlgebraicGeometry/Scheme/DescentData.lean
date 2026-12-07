module

public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import ReasLib.AlgebraicGeometry.Scheme.Over.Pseudofunctor

/-!
# Descent data for schemes over schemes

The canonical owner is `Pseudofunctor.DescentData` for the pseudofunctor of scheme slices.
The `Chosen` view records explicit pairwise and triple pullbacks.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Scheme

variable {I : Type v} {S : Scheme.{u}}

/-- The category of descent data for a family `f i : X i ⟶ S` of scheme morphisms. -/
abbrev DescentData (X : I → Scheme.{u}) (f : ∀ i, X i ⟶ S) :=
  overPseudofunctor.DescentData f

namespace DescentData

variable (X : I → Scheme.{u}) (f : ∀ i, X i ⟶ S)

/-- Pulling back a scheme over `S` along every `f i` gives canonical descent data. -/
noncomputable def ofObj (V : Over S) : DescentData X f :=
  (overPseudofunctor.toDescentData f).obj V

/-- The component of `ofObj V` at `i` is the pullback of `V` along `f i`. -/
theorem ofObj_obj (V : Over S) (i : I) :
    (ofObj X f V).obj i = (Over.pullback (f i)).obj V := rfl

/-- Two morphisms of scheme descent data are equal when all component maps agree. -/
theorem hom_ext {D E : DescentData X f} {a b : D ⟶ E}
    (h : ∀ i, a.hom i = b.hom i) : a = b :=
  Pseudofunctor.DescentData.hom_ext h

/-- The chosen pairwise- and triple-pullback presentation of scheme descent data. -/
abbrev Chosen
    (sq : ∀ i j, ChosenPullback (f i) (f j))
    (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)) :=
  overPseudofunctor.DescentData' sq sq₃

namespace Chosen

variable (sq : ∀ i j, ChosenPullback (f i) (f j))
variable (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

/-- The identity comparison law follows from invertible pairwise comparisons satisfying the
triple-overlap cocycle. -/
theorem ofIso_self
    (V : ∀ i, Over (X i))
    (φ : ∀ i j,
      (overPseudofunctor.map (sq i j).p₁.op.toLoc).toFunctor.obj (V i) ≅
        (overPseudofunctor.map (sq i j).p₂.op.toLoc).toFunctor.obj (V j))
    (hφ : ∀ i j k,
      Pseudofunctor.DescentData'.pullHom' (fun a b ↦ (φ a b).hom)
          (sq₃ i j k).p (sq₃ i j k).p₁ (sq₃ i j k).p₂ ≫
        Pseudofunctor.DescentData'.pullHom' (fun a b ↦ (φ a b).hom)
          (sq₃ i j k).p (sq₃ i j k).p₂ (sq₃ i j k).p₃ =
        Pseudofunctor.DescentData'.pullHom' (fun a b ↦ (φ a b).hom)
          (sq₃ i j k).p (sq₃ i j k).p₁ (sq₃ i j k).p₃)
    (i : I) :
    Pseudofunctor.DescentData'.pullHom' (fun a b ↦ (φ a b).hom)
      (f i) (𝟙 (X i)) (𝟙 (X i)) = 𝟙 _ := by
  let α := fun a b ↦ (φ a b).hom
  have he := Pseudofunctor.DescentData'.comp_pullHom'' α hφ
    (f i) (𝟙 (X i)) (𝟙 (X i)) (𝟙 (X i)) (by simp) (by simp) (by simp)
  let e := Pseudofunctor.DescentData'.pullHom' α (f i) (𝟙 (X i)) (𝟙 (X i))
  haveI : IsIso e := by
    let p := (sq i i).isPullback.lift (𝟙 (X i)) (𝟙 (X i)) (by simp)
    have hp₁ : p ≫ (sq i i).p₁ = 𝟙 (X i) := (sq i i).isPullback.lift_fst ..
    have hp₂ : p ≫ (sq i i).p₂ = 𝟙 (X i) := (sq i i).isPullback.lift_snd ..
    let e₁ := (Cat.Hom.toNatIso (overPseudofunctor.mapComp'
      (sq i i).p₁.op.toLoc p.op.toLoc (𝟙 (X i)).op.toLoc
      (by simp only [← Quiver.Hom.comp_toLoc, ← op_comp, hp₁]))).app (V i)
    let e₂ := (Cat.Hom.toNatIso (overPseudofunctor.mapComp'
      (sq i i).p₂.op.toLoc p.op.toLoc (𝟙 (X i)).op.toLoc
      (by simp only [← Quiver.Hom.comp_toLoc, ← op_comp, hp₂]))).app (V i)
    exact (e₁ ≪≫ (overPseudofunctor.map p.op.toLoc).toFunctor.mapIso (φ i i) ≪≫
      e₂.symm).isIso_hom
  apply (cancel_epi e).mp
  simpa only [Category.comp_id] using he

/-- Construct a chosen presentation from component schemes, pairwise isomorphisms, and their
triple-overlap cocycle. -/
def ofIso
    (V : ∀ i, Over (X i))
    (φ : ∀ i j,
      (overPseudofunctor.map (sq i j).p₁.op.toLoc).toFunctor.obj (V i) ≅
        (overPseudofunctor.map (sq i j).p₂.op.toLoc).toFunctor.obj (V j))
    (hφ : ∀ i j k,
      Pseudofunctor.DescentData'.pullHom' (fun a b ↦ (φ a b).hom)
          (sq₃ i j k).p (sq₃ i j k).p₁ (sq₃ i j k).p₂ ≫
        Pseudofunctor.DescentData'.pullHom' (fun a b ↦ (φ a b).hom)
          (sq₃ i j k).p (sq₃ i j k).p₂ (sq₃ i j k).p₃ =
        Pseudofunctor.DescentData'.pullHom' (fun a b ↦ (φ a b).hom)
          (sq₃ i j k).p (sq₃ i j k).p₁ (sq₃ i j k).p₃) :
    Chosen X f sq sq₃ where
  obj := V
  hom i j := (φ i j).hom
  pullHom'_hom_self i := ofIso_self X f sq sq₃ V φ hφ i
  pullHom'_hom_comp := hφ

/-- The component object of a chosen presentation built by `ofIso` is the supplied scheme over
`X i`. -/
theorem ofIso_obj
    (V : ∀ i, Over (X i))
    (φ : ∀ i j,
      (overPseudofunctor.map (sq i j).p₁.op.toLoc).toFunctor.obj (V i) ≅
        (overPseudofunctor.map (sq i j).p₂.op.toLoc).toFunctor.obj (V j))
    (hφ : ∀ i j k,
      Pseudofunctor.DescentData'.pullHom' (fun a b ↦ (φ a b).hom)
          (sq₃ i j k).p (sq₃ i j k).p₁ (sq₃ i j k).p₂ ≫
        Pseudofunctor.DescentData'.pullHom' (fun a b ↦ (φ a b).hom)
          (sq₃ i j k).p (sq₃ i j k).p₂ (sq₃ i j k).p₃ =
        Pseudofunctor.DescentData'.pullHom' (fun a b ↦ (φ a b).hom)
          (sq₃ i j k).p (sq₃ i j k).p₁ (sq₃ i j k).p₃)
    (i : I) : (ofIso X f sq sq₃ V φ hφ).obj i = V i := rfl

/-- The pairwise comparison map of a chosen presentation built by `ofIso` is the forward map of
the supplied isomorphism. -/
theorem ofIso_hom
    (V : ∀ i, Over (X i))
    (φ : ∀ i j,
      (overPseudofunctor.map (sq i j).p₁.op.toLoc).toFunctor.obj (V i) ≅
        (overPseudofunctor.map (sq i j).p₂.op.toLoc).toFunctor.obj (V j))
    (hφ : ∀ i j k,
      Pseudofunctor.DescentData'.pullHom' (fun a b ↦ (φ a b).hom)
          (sq₃ i j k).p (sq₃ i j k).p₁ (sq₃ i j k).p₂ ≫
        Pseudofunctor.DescentData'.pullHom' (fun a b ↦ (φ a b).hom)
          (sq₃ i j k).p (sq₃ i j k).p₂ (sq₃ i j k).p₃ =
        Pseudofunctor.DescentData'.pullHom' (fun a b ↦ (φ a b).hom)
          (sq₃ i j k).p (sq₃ i j k).p₁ (sq₃ i j k).p₃)
    (i j : I) : (ofIso X f sq sq₃ V φ hφ).hom i j = (φ i j).hom := rfl

/-- The pairwise comparison morphism of chosen scheme descent data, as an isomorphism over the
chosen overlap. -/
noncomputable def iso (D : Chosen X f sq sq₃) (i j : I) :
    (overPseudofunctor.map (sq i j).p₁.op.toLoc).toFunctor.obj (D.obj i) ≅
      (overPseudofunctor.map (sq i j).p₂.op.toLoc).toFunctor.obj (D.obj j) :=
  { hom := D.hom i j
    inv := Pseudofunctor.DescentData'.pullHom' D.hom
      (sq i j).p (sq i j).p₂ (sq i j).p₁
    hom_inv_id := by
      simpa only [Pseudofunctor.DescentData'.pullHom'_p₁_p₂] using
        (D.comp_pullHom' (sq i j).p (sq i j).p₁ (sq i j).p₂ (sq i j).p₁).trans
          (D.pullHom'_self (sq i j).p (sq i j).p₁)
    inv_hom_id := by
      simpa only [Pseudofunctor.DescentData'.pullHom'_p₁_p₂] using
        (D.comp_pullHom' (sq i j).p (sq i j).p₂ (sq i j).p₁ (sq i j).p₂).trans
          (D.pullHom'_self (sq i j).p (sq i j).p₂) }

/-- The forward map of `iso D i j` is the pairwise comparison map of `D`. -/
theorem iso_hom (D : Chosen X f sq sq₃) (i j : I) :
    (iso X f sq sq₃ D i j).hom = D.hom i j := rfl

/-- The inverse comparison is the reversed overlap map transported to the same pullback. -/
theorem iso_inv (D : Chosen X f sq sq₃) (i j : I) :
    (iso X f sq sq₃ D i j).inv =
      Pseudofunctor.DescentData'.pullHom' D.hom
        (sq i j).p (sq i j).p₂ (sq i j).p₁ := rfl

/-- The pairwise comparison isomorphisms satisfy the cocycle condition after pullback to every
chosen triple overlap. -/
theorem cocycle (D : Chosen X f sq sq₃) (i j k : I) :
    Pseudofunctor.DescentData'.pullHom'
        (fun a b ↦ (iso X f sq sq₃ D a b).hom)
        (sq₃ i j k).p (sq₃ i j k).p₁ (sq₃ i j k).p₂ ≫
      Pseudofunctor.DescentData'.pullHom'
        (fun a b ↦ (iso X f sq sq₃ D a b).hom)
        (sq₃ i j k).p (sq₃ i j k).p₂ (sq₃ i j k).p₃ =
      Pseudofunctor.DescentData'.pullHom'
        (fun a b ↦ (iso X f sq sq₃ D a b).hom)
        (sq₃ i j k).p (sq₃ i j k).p₁ (sq₃ i j k).p₃ :=
  D.pullHom'_hom_comp i j k

/-- A morphism of chosen scheme descent data commutes with every pairwise comparison
isomorphism. -/
theorem hom_comm {D E : Chosen X f sq sq₃} (ψ : D ⟶ E) (i j : I) :
    (overPseudofunctor.map (sq i j).p₁.op.toLoc).toFunctor.map (ψ.hom i) ≫
        (iso X f sq sq₃ E i j).hom =
      (iso X f sq sq₃ D i j).hom ≫
        (overPseudofunctor.map (sq i j).p₂.op.toLoc).toFunctor.map (ψ.hom j) :=
  ψ.comm i j

/-- The canonical equivalence from the chosen-overlap presentation to the
representation-independent category of scheme descent data. -/
noncomputable abbrev equivalence : Chosen X f sq sq₃ ≌ DescentData X f :=
  Pseudofunctor.DescentData'.descentDataEquivalence overPseudofunctor sq sq₃

/-- The chosen-to-canonical equivalence retains every component scheme over `X i`. -/
theorem equivalence_functor_obj_obj (D : Chosen X f sq sq₃) (i : I) :
    ((equivalence X f sq sq₃).functor.obj D).obj i = D.obj i := rfl

/-- The chosen-to-canonical equivalence retains every component of a descent morphism. -/
theorem equivalence_functor_map_hom {D E : Chosen X f sq sq₃}
    (ψ : D ⟶ E) (i : I) :
    ((equivalence X f sq sq₃).functor.map ψ).hom i = ψ.hom i := rfl

end Chosen

end DescentData

end AlgebraicGeometry.Scheme
