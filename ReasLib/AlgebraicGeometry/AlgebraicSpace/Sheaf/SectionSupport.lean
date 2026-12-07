module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Topology.Sets.Closeds
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.Support
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationInclusion

/-!
# Supports of sections of abelian sheaves

Open subschemes of small étale objects define restriction arrows. The support of a section
is the closed complement of the supremum of the Zariski opens on which it vanishes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The scheme over `S` obtained by viewing a Zariski open of an object of `X_étale` as an
open subscheme. -/
def openImmersionOver (U : smallEtaleSite X) (W : U.left.left.Opens) : Over S :=
  Over.mk (W.ι ≫ U.left.hom)

/-- The structure morphism of `openImmersionOver U W` is the open immersion followed by the
structure morphism of `U`. -/
theorem openImmersionOver_hom (U : smallEtaleSite X) (W : U.left.left.Opens) :
    (openImmersionOver U W).hom = W.ι ≫ U.left.hom := by
  rfl

/-- The open immersion of a Zariski open of `U`, as a morphism of schemes over `S`. -/
def openImmersionMap (U : smallEtaleSite X) (W : U.left.left.Opens) :
    openImmersionOver U W ⟶ U.left :=
  Over.homMk W.ι

/-- The underlying scheme morphism of `openImmersionMap U W` is the open immersion `W.ι`. -/
theorem openImmersionMap_left (U : smallEtaleSite X) (W : U.left.left.Opens) :
    (openImmersionMap U W).left = W.ι := by
  rfl

/-- The open immersion of a Zariski open of `U`, as a morphism of algebraic spaces over `S`. -/
def openImmersionι (U : smallEtaleSite X) (W : U.left.left.Opens) :
    ofOver (openImmersionOver U W) ⟶ ofOver U.left :=
  ofOverMap (openImmersionMap U W)

/-- `openImmersionι U W` is `ofOverMap` of the over-morphism induced by the open immersion. -/
theorem openImmersionι_eq (U : smallEtaleSite X) (W : U.left.left.Opens) :
    openImmersionι U W = ofOverMap (openImmersionMap U W) := by
  rfl

/-- The structure morphism of a Zariski open of `U`, as an étale morphism of algebraic spaces
into `X`. -/
instance etale_openImmersion_comp (U : smallEtaleSite X) (W : U.left.left.Opens) :
    Etale (openImmersionι U W ≫ U.hom) := by
  exact @smallEtaleSite.etale_precomp S X (openImmersionOver U W) U.left
    (openImmersionMap U W) (by
      change AlgebraicGeometry.Etale W.ι
      infer_instance) U.hom U.prop

/-- The object of `X_étale` associated to a Zariski open of the underlying scheme of `U`. -/
def openImmersionSite (U : smallEtaleSite X) (W : U.left.left.Opens) : smallEtaleSite X :=
  MorphismProperty.CostructuredArrow.mk ⊤ (openImmersionι U W ≫ U.hom)
    (etale_openImmersion_comp U W)

/-- The underlying scheme over `S` of `openImmersionSite U W` is `openImmersionOver U W`. -/
theorem openImmersionSite_left (U : smallEtaleSite X) (W : U.left.left.Opens) :
    (openImmersionSite U W).left = openImmersionOver U W := by
  rfl

/-- The structure morphism of `openImmersionSite U W` is the composite of the open immersion
with `U.hom`. -/
theorem openImmersionSite_hom (U : smallEtaleSite X) (W : U.left.left.Opens) :
    (openImmersionSite U W).hom = openImmersionι U W ≫ U.hom := by
  rfl

/-- The open immersion into an étale object commutes with the structure maps to the
algebraic space. -/
theorem openImmersionHom_w (U : smallEtaleSite X) (W : U.left.left.Opens) :
    ofOverMap (openImmersionMap U W) ≫ U.hom = (openImmersionSite U W).hom := by
  rfl

/-- The restriction arrow `W ⟶ U` in `X_étale` associated to a Zariski open of `U`. -/
def openImmersionHom (U : smallEtaleSite X) (W : U.left.left.Opens) :
    openImmersionSite U W ⟶ U :=
  MorphismProperty.CostructuredArrow.homMk (openImmersionMap U W) trivial (openImmersionHom_w U W)

/-- The underlying morphism of schemes over `S` of `openImmersionHom U W` is
`openImmersionMap U W`. -/
theorem openImmersionHom_left (U : smallEtaleSite X) (W : U.left.left.Opens) :
    (openImmersionHom U W).left = openImmersionMap U W := by
  rfl

/-- Restriction of a local section of an abelian sheaf along a Zariski open of its domain
vanishes. -/
def vanishesOn (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{v})
    (U : smallEtaleSite X) (σ : F.obj.obj (op U)) (W : U.left.left.Opens) : Prop :=
  F.obj.map ((openImmersionHom U W).op) σ = 0

/-- Vanishing on a Zariski open is vanishing of the restriction along `openImmersionHom`. -/
theorem vanishesOn_def (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{v})
    (U : smallEtaleSite X) (σ : F.obj.obj (op U)) (W : U.left.left.Opens) :
    vanishesOn F U σ W ↔ F.obj.map ((openImmersionHom U W).op) σ = 0 := by
  rfl

/-- The canonical largest Zariski open of `U` on which an étale section vanishes, as the
supremum of all vanishing opens. -/
def largestVanishingOpen (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{v})
    (U : smallEtaleSite X) (σ : F.obj.obj (op U)) : U.left.left.Opens :=
  sSup (setOf (vanishesOn F U σ))

/-- The section vanishes on the canonical largest vanishing open. -/
theorem largestVanishingOpen_spec (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{v})
    (U : smallEtaleSite X) (σ : F.obj.obj (op U)) :
    vanishesOn F U σ (largestVanishingOpen F U σ) := by
  let W := largestVanishingOpen F U σ
  let a := F.obj.map (openImmersionHom U W).op σ
  let R : Sieve (openImmersionSite U W) := {
    arrows := fun _ f => F.obj.map f.op a = 0
    downward_closed := by
      intro Y Z f hf g
      rw [op_comp, F.obj.map_comp]
      change F.obj.map g.op (F.obj.map f.op a) = 0
      rw [hf, map_zero] }
  have hR : R ∈ smallEtaleTopology X (openImmersionSite U W) := by
    apply smallEtaleTopology.mem_of_pointwise
    intro x
    obtain ⟨V, hV, hx⟩ := Opens.mem_sSup.mp x.property
    have hVW : V ≤ W := le_sSup hV
    let g : openImmersionOver U V ⟶ openImmersionOver U W :=
      Over.homMk (U.left.left.homOfLE hVW) (by
        change U.left.left.homOfLE hVW ≫ (W.ι ≫ U.left.hom) = Scheme.Opens.ι V ≫ U.left.hom
        rw [← Category.assoc, Scheme.homOfLE_ι])
    have hg : g ≫ openImmersionMap U W = openImmersionMap U V := by
      apply Over.OverMorphism.ext
      exact Scheme.homOfLE_ι _ hVW
    let f : openImmersionSite U V ⟶ openImmersionSite U W :=
      MorphismProperty.CostructuredArrow.homMk g trivial (by
        change (ofOverFunctor S).map g ≫
          ((ofOverFunctor S).map (openImmersionMap U W) ≫ U.hom) =
          (ofOverFunctor S).map (openImmersionMap U V) ≫ U.hom
        rw [← Category.assoc, ← Functor.map_comp, hg])
    have hf : f ≫ openImmersionHom U W = openImmersionHom U V := by
      apply MorphismProperty.CostructuredArrow.Hom.ext
      exact hg
    refine ⟨openImmersionSite U V, f, ?_, ?_, ⟨x.val, hx⟩, ?_⟩
    · change AlgebraicGeometry.Etale (U.left.left.homOfLE hVW)
      infer_instance
    · change F.obj.map f.op (F.obj.map (openImmersionHom U W).op σ) = 0
      rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← op_comp, hf]
      exact hV
    · apply Subtype.ext
      exact Scheme.homOfLE_apply hVW ⟨x.val, hx⟩
  let e : AddCommGrpCat.of (ULift.{v} ℤ) ⟶ F.obj.obj (op (openImmersionSite U W)) :=
    AddCommGrpCat.ofHom {
      toFun := fun n => n.down • a
      map_zero' := by simp
      map_add' := by intro n m; simp [add_zsmul] }
  have he : e = 0 := by
    apply F.property.hom_ext ⟨R, hR⟩
    rintro ⟨Y, f, hf⟩
    ext n
    change (F.obj.map f.op).hom (n.down • a) = (F.obj.map f.op).hom 0
    rw [map_zsmul, hf, smul_zero, map_zero]
  have h := ConcreteCategory.congr_hom he (⟨1⟩ : ULift.{v} ℤ)
  change a = 0
  simpa [e] using h

/-- Every Zariski open on which the section vanishes is contained in the canonical largest
vanishing open. -/
theorem le_largestVanishingOpen (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{v})
    (U : smallEtaleSite X) (σ : F.obj.obj (op U)) (V : U.left.left.Opens) :
    vanishesOn F U σ V → V ≤ largestVanishingOpen F U σ := by
  intro hV
  exact le_sSup hV

/-- The support of an étale section, as the bundled closed complement of its largest vanishing
open. -/
def abelianSheafSectionSupport (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{v})
    (U : smallEtaleSite X) (σ : F.obj.obj (op U)) : Closeds U.left.left :=
  Opens.compl (largestVanishingOpen F U σ)

/-- The closed support of a section is the complement of its canonical largest vanishing open. -/
theorem abelianSheafSectionSupport_def
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{v})
    (U : smallEtaleSite X) (σ : F.obj.obj (op U)) :
    abelianSheafSectionSupport F U σ = Opens.compl (largestVanishingOpen F U σ) := by
  rfl

/-- A point of the underlying scheme of `U` lies in the section support exactly when it does
not lie in the largest vanishing open. -/
theorem mem_abelianSheafSectionSupport_iff
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{v})
    (U : smallEtaleSite X) (σ : F.obj.obj (op U)) (u : U.left.left) :
    u ∈ abelianSheafSectionSupport F U σ ↔ u ∉ largestVanishingOpen F U σ := by
  rfl

end AlgebraicGeometry.AlgebraicSpace

end
