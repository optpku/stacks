module

public import ReasLib.CategoryTheory.Pretriangulated.DeltaFunctor.Morphism
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Transporting Delta Functors

This leaf transports a delta-functor structure across a natural isomorphism
of its underlying functor.  It keeps model-specific constructions out of
downstream APIs: a convenient functor model may carry the original structure,
while consumers use any canonically isomorphic functor.
-/

open CategoryTheory.Pretriangulated

universe vA uA vD uD

namespace CategoryTheory.DeltaFunctor

variable {A : Type uA} {D : Type uD} [Category.{vA} A] [Abelian A]
  [Category.{vD} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Transport a delta-functor structure across an isomorphism of its underlying functor. -/
@[stacks 0150 "delta functor transport"]
def transport (F : DeltaFunctor A D) {G : A ⥤ D} (e : F.toFunctor ≅ G) :
    DeltaFunctor A D where
  toFunctor := G
  additive := @Functor.additive_of_iso _ _ _ _ _ _ F.toFunctor F.additive G e
  δ := fun {S} hS ↦ e.inv.app S.X₃ ≫ F.δ hS ≫ (e.hom.app S.X₁)⟦(1 : ℤ)⟧'
  map_distinguished := by
    intro S hS
    apply (distinguished_iff_of_iso (Triangle.isoMk
      (F.triangle hS)
      (Triangle.mk (G.map S.f) (G.map S.g)
        (e.inv.app S.X₃ ≫ F.δ hS ≫ (e.hom.app S.X₁)⟦(1 : ℤ)⟧'))
      (e.app S.X₁) (e.app S.X₂) (e.app S.X₃)
      (e.hom.naturality S.f) (e.hom.naturality S.g)
      (by
        change F.δ hS ≫ (e.hom.app S.X₁)⟦(1 : ℤ)⟧' =
          e.hom.app S.X₃ ≫ (e.inv.app S.X₃ ≫ F.δ hS ≫
            (e.hom.app S.X₁)⟦(1 : ℤ)⟧')
        rw [e.hom_inv_id_app_assoc]))).mp
    exact F.triangle_distinguished hS
  δ_naturality := by
    intro S T hS hT φ
    constructor
    change G.map φ.τ₃ ≫ (e.inv.app T.X₃ ≫ F.δ hT ≫
        (e.hom.app T.X₁)⟦(1 : ℤ)⟧') =
      (e.inv.app S.X₃ ≫ F.δ hS ≫ (e.hom.app S.X₁)⟦(1 : ℤ)⟧') ≫
        (G.map φ.τ₁)⟦(1 : ℤ)⟧'
    rw [e.inv.naturality_assoc, (F.δ_naturality hS hT φ).w_assoc]
    simp only [Category.assoc, ← Functor.map_comp, e.hom.naturality]

/-- The underlying functor of a transported delta functor is the target functor. -/
@[simp, stacks 0150 "delta functor transport computation"]
theorem transport_toFunctor (F : DeltaFunctor A D) {G : A ⥤ D}
    (e : F.toFunctor ≅ G) :
    (F.transport e).toFunctor = G := rfl

/-- Transport does not change the object function beyond the supplied natural isomorphism. -/
@[simp, stacks 0150 "delta functor transport computation"]
theorem transport_obj (F : DeltaFunctor A D) {G : A ⥤ D}
    (e : F.toFunctor ≅ G) (X : A) :
    (F.transport e).obj X = G.obj X := rfl

/-- Transport does not change the morphism function beyond the supplied natural isomorphism. -/
@[simp, stacks 0150 "delta functor transport computation"]
theorem transport_map (F : DeltaFunctor A D) {G : A ⥤ D}
    (e : F.toFunctor ≅ G) {X Y : A} (f : X ⟶ Y) :
    (F.transport e).map f = G.map f := rfl

/-- The connecting morphism of a transported delta functor is obtained by conjugating the
original connecting morphism by the supplied natural isomorphism. -/
@[simp, stacks 0150 "delta functor transport computation"]
theorem transport_δ (F : DeltaFunctor A D) {G : A ⥤ D}
    (e : F.toFunctor ≅ G) {S : ShortComplex A} (hS : S.ShortExact) :
    (F.transport e).δ hS =
      e.inv.app S.X₃ ≫ F.δ hS ≫ (e.hom.app S.X₁)⟦(1 : ℤ)⟧' := rfl

/-- Transport is canonically isomorphic to the original delta functor by the
natural isomorphism used to transport its structure. -/
@[stacks 0150 "delta functor transport isomorphism"]
def transportIso (F : DeltaFunctor A D) {G : A ⥤ D}
    (e : F.toFunctor ≅ G) : F ≅ F.transport e where
  hom :=
    { app := e.hom
      comm := by
        intro S hS
        constructor
        change e.hom.app S.X₃ ≫
            (e.inv.app S.X₃ ≫ F.δ hS ≫ (e.hom.app S.X₁)⟦(1 : ℤ)⟧') =
          F.δ hS ≫ (e.hom.app S.X₁)⟦(1 : ℤ)⟧'
        rw [e.hom_inv_id_app_assoc] }
  inv :=
    { app := e.inv
      comm := by
        intro S hS
        constructor
        change e.inv.app S.X₃ ≫ F.δ hS =
          (e.inv.app S.X₃ ≫ F.δ hS ≫ (e.hom.app S.X₁)⟦(1 : ℤ)⟧') ≫
            (e.inv.app S.X₁)⟦(1 : ℤ)⟧'
        simp [Category.assoc, ← Functor.map_comp] }
  hom_inv_id := by
    apply Hom.ext
    exact e.hom_inv_id
  inv_hom_id := by
    apply Hom.ext
    exact e.inv_hom_id

/-- The forward underlying transformation of `transportIso` is the supplied
natural isomorphism. -/
@[simp]
theorem transportIso_hom_app (F : DeltaFunctor A D) {G : A ⥤ D}
    (e : F.toFunctor ≅ G) :
    (F.transportIso e).hom.app = e.hom := rfl

/-- The inverse underlying transformation of `transportIso` is the supplied
inverse natural transformation. -/
@[simp]
theorem transportIso_inv_app (F : DeltaFunctor A D) {G : A ⥤ D}
    (e : F.toFunctor ≅ G) :
    (F.transportIso e).inv.app = e.inv := rfl

/-- Forgetting the transport isomorphism recovers the natural isomorphism
used to transport the delta-functor structure. -/
@[simp]
theorem forget_mapIso_transportIso (F : DeltaFunctor A D) {G : A ⥤ D}
    (e : F.toFunctor ≅ G) :
    (forget : DeltaFunctor A D ⥤ A ⥤ D).mapIso (F.transportIso e) = e := by
  apply Iso.ext
  rfl

end CategoryTheory.DeltaFunctor
