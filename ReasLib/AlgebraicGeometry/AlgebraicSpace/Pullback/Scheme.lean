module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.TensorProduct.Maps
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points

/-!
# Scheme fibre products over algebraic spaces

Represented fibre products of schemes over an algebraic space carry projections, a comparison
with the absolute product, and the induced tensor map on global sections.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The representing scheme of the fibre product of two morphisms from schemes over `S` into an
algebraic space `X`. -/
def schemePullback {S : Scheme.{u}} {X : AlgebraicSpace S} {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) : Over S :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverAtlas
    (𝟙 X.functorOfPoints) (𝟙 X.functorOfPoints) X.representableDiagonal f g

/-- `schemePullback f g` is the atlas fibre product of the Yoneda sections `f` and `g`. -/
theorem schemePullback_eq {S : Scheme.{u}} {X : AlgebraicSpace S} {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) :
    schemePullback f g =
      AlgebraicGeometry.AlgebraicSpace.pullbackOverAtlas
        (𝟙 X.functorOfPoints) (𝟙 X.functorOfPoints) X.representableDiagonal f g :=
  rfl

namespace schemePullback

/-- A base-change-stable scheme property passes to its Yoneda morphism over
the base; the property on the slice is proved using the forgetful functor. -/
theorem presheaf_ofOverMap {S : Scheme.{u}} (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {U V : Over S} (f : U ⟶ V) (hf : P f.left) :
    (MorphismProperty.over P).presheaf (ofOverMap f) := by
  letI : (MorphismProperty.over P (X := S)).IsStableUnderBaseChange :=
    ⟨fun sq hg ↦ MorphismProperty.of_isPullback (P := P)
      (sq.map (Over.forget S)) hg⟩
  exact MorphismProperty.relative_map hf

/-- The first projection `U ×_X V ⟶ U` of the representing fibre product. -/
def fst {S : Scheme.{u}} {X : AlgebraicSpace S} {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) : schemePullback f g ⟶ U :=
  yoneda.preimage
    (AlgebraicGeometry.AlgebraicSpace.pullbackOverAtlasFst
      (𝟙 X.functorOfPoints) (𝟙 X.functorOfPoints) X.representableDiagonal f g)

/-- The second projection `U ×_X V ⟶ V` of the representing fibre product. -/
def snd {S : Scheme.{u}} {X : AlgebraicSpace S} {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) : schemePullback f g ⟶ V :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverAtlasSnd
    (𝟙 X.functorOfPoints) (𝟙 X.functorOfPoints) X.representableDiagonal f g

/-- The explicit lift into the representing scheme pullback. The data is obtained
from the relatively-representable pullback owner; no inverse or existence
certificate is used to manufacture the morphism. -/
noncomputable def lift {S : Scheme.{u}} {X : AlgebraicSpace S} {U V T : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) (a : T ⟶ U) (b : T ⟶ V)
    (h : ofOverMap a ≫ f = ofOverMap b ≫ g) :
    ofOver T ⟶ ofOver (schemePullback f g) := by
  let hr := Functor.relativelyRepresentable.of_diag X.representableDiagonal
    (f : yoneda.obj U ⟶ X.functorOfPoints)
  change ofOver T ⟶ ofOver (hr.pullback (g : yoneda.obj V ⟶ X.functorOfPoints))
  exact ofOverMap (hr.lift' a b h)

/-- The explicit lift projects to the first scheme chart. -/
theorem lift_fst {S : Scheme.{u}} {X : AlgebraicSpace S} {U V T : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) (a : T ⟶ U) (b : T ⟶ V)
    (h : ofOverMap a ≫ f = ofOverMap b ≫ g) :
    lift f g a b h ≫ ofOverMap (schemePullback.fst f g) = ofOverMap a := by
  let hr := Functor.relativelyRepresentable.of_diag X.representableDiagonal
    (f : yoneda.obj U ⟶ X.functorOfPoints)
  change ofOverMap (hr.lift' a b h) ≫ ofOverMap (schemePullback.fst f g) = ofOverMap a
  simp only [AlgebraicSpace.ofOverMap_eq, ← yoneda.map_comp,
    schemePullback.fst, Yoneda.fullyFaithful.map_preimage]
  exact congrArg yoneda.map (hr.lift'_fst a b h)

/-- The explicit lift projects to the second scheme chart. -/
theorem lift_snd {S : Scheme.{u}} {X : AlgebraicSpace S} {U V T : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) (a : T ⟶ U) (b : T ⟶ V)
    (h : ofOverMap a ≫ f = ofOverMap b ≫ g) :
    lift f g a b h ≫ ofOverMap (schemePullback.snd f g) = ofOverMap b := by
  let hr := Functor.relativelyRepresentable.of_diag X.representableDiagonal
    (f : yoneda.obj U ⟶ X.functorOfPoints)
  change ofOverMap (hr.lift' a b h) ≫ ofOverMap (schemePullback.snd f g) = ofOverMap b
  simp only [AlgebraicSpace.ofOverMap_eq, ← yoneda.map_comp,
    schemePullback.snd]
  exact congrArg yoneda.map (hr.lift'_snd a b h)

/-- The explicit branch map into the representing scheme pullback. -/
noncomputable def branchSpecToFiber {S : Scheme.{u}} {X : AlgebraicSpace S}
    {U V T : Over S} (f : ofOver U ⟶ X) (g : ofOver V ⟶ X)
    (a : T ⟶ U) (b : T ⟶ V)
    (h : ofOverMap a ≫ f = ofOverMap b ≫ g) :
    ofOver T ⟶ ofOver (schemePullback f g) :=
  schemePullback.lift f g a b h

@[reassoc]
theorem branchSpecToFiber_fst {S : Scheme.{u}} {X : AlgebraicSpace S}
    {U V T : Over S} (f : ofOver U ⟶ X) (g : ofOver V ⟶ X)
    (a : T ⟶ U) (b : T ⟶ V)
    (h : ofOverMap a ≫ f = ofOverMap b ≫ g) :
    branchSpecToFiber f g a b h ≫ ofOverMap (schemePullback.fst f g) = ofOverMap a :=
  schemePullback.lift_fst f g a b h

@[reassoc]
theorem branchSpecToFiber_snd {S : Scheme.{u}} {X : AlgebraicSpace S}
    {U V T : Over S} (f : ofOver U ⟶ X) (g : ofOver V ⟶ X)
    (a : T ⟶ U) (b : T ⟶ V)
    (h : ofOverMap a ≫ f = ofOverMap b ≫ g) :
    branchSpecToFiber f g a b h ≫ ofOverMap (schemePullback.snd f g) = ofOverMap b :=
  schemePullback.lift_snd f g a b h

/-- The comparison morphism `U ×_X V ⟶ U × V` into the absolute product of underlying schemes. -/
def toProd {S : Scheme.{u}} {X : AlgebraicSpace S} {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) :
    (schemePullback f g).left ⟶ U.left ⨯ V.left :=
  prod.lift (fst f g).left (snd f g).left

/-- `toProd f g` is the product lift of the underlying scheme morphisms of the two projections. -/
theorem toProd_eq {S : Scheme.{u}} {X : AlgebraicSpace S} {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) :
    toProd f g = prod.lift (fst f g).left (snd f g).left :=
  rfl

/-- The induced map `Γ(U, ⊤) ⊗[ℤ] Γ(V, ⊤) ⟶ Γ(U ×_X V, ⊤)` obtained by lifting the two
projection maps on global sections. -/
def tensorHom {S : Scheme.{u}} {X : AlgebraicSpace S} {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) :
    CommRingCat.of (Γ(U.left, ⊤) ⊗[ℤ] Γ(V.left, ⊤)) ⟶ Γ((schemePullback f g).left, ⊤) :=
  CommRingCat.ofHom
    (Algebra.TensorProduct.lift
        (RingHom.toIntAlgHom (fst f g).left.appTop.hom)
        (RingHom.toIntAlgHom (snd f g).left.appTop.hom)
        fun _ _ ↦ Commute.all _ _).toRingHom

/-- `tensorHom f g` is the tensor-product lift of the two projection maps on global sections. -/
theorem tensorHom_eq {S : Scheme.{u}} {X : AlgebraicSpace S} {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) :
    tensorHom f g =
      CommRingCat.ofHom
        (Algebra.TensorProduct.lift
            (RingHom.toIntAlgHom (fst f g).left.appTop.hom)
            (RingHom.toIntAlgHom (snd f g).left.appTop.hom)
            fun _ _ ↦ Commute.all _ _).toRingHom :=
  rfl

/-- The Yoneda square of the two projections exhibits `schemePullback f g` as the fibre product
of `f` and `g`. -/
theorem isPullback {S : Scheme.{u}} {X : AlgebraicSpace S} {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) :
    IsPullback (yoneda.map (fst f g)) (yoneda.map (snd f g)) f g := by
  unfold fst snd schemePullback
  rw [Functor.map_preimage]
  convert (Functor.relativelyRepresentable.of_diag X.representableDiagonal
    (f : yoneda.obj U ⟶ X.functorOfPoints)).isPullback
      (g : yoneda.obj V ⟶ X.functorOfPoints) using 1 <;> rfl

/-- The comparison with the presheaf pullback is the canonical comparison of
the proved representing pullback square. -/
noncomputable def presheafIso {S : Scheme.{u}} {X : AlgebraicSpace S} {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) :
    yoneda.obj (schemePullback f g) ≅ Limits.pullback
      (f : yoneda.obj U ⟶ X.functorOfPoints) (g : yoneda.obj V ⟶ X.functorOfPoints) :=
  (isPullback f g).isoPullback

@[reassoc (attr := simp)]
theorem presheafIso_hom_fst {S : Scheme.{u}} {X : AlgebraicSpace S} {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) :
    (presheafIso f g).hom ≫ Limits.pullback.fst _ _ = yoneda.map (fst f g) :=
  (isPullback f g).isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem presheafIso_hom_snd {S : Scheme.{u}} {X : AlgebraicSpace S} {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) :
    (presheafIso f g).hom ≫ Limits.pullback.snd _ _ = yoneda.map (snd f g) :=
  (isPullback f g).isoPullback_hom_snd

/-- A relative scheme property can be read on the second representing projection. -/
theorem snd_property {S : Scheme.{u}} {X : AlgebraicSpace S} {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) (P : MorphismProperty Scheme.{u})
    (hf : (MorphismProperty.over P).presheaf f) : P (snd f g).left :=
  hf.property g (yoneda.map (fst f g)) (snd f g) (isPullback f g)

/-- A relative scheme property can be read on the first representing projection. -/
theorem fst_property {S : Scheme.{u}} {X : AlgebraicSpace S} {U V : Over S}
    (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) (P : MorphismProperty Scheme.{u})
    (hg : (MorphismProperty.over P).presheaf g) : P (fst f g).left :=
  hg.property f (yoneda.map (snd f g)) (fst f g) (isPullback f g).flip

/-- On affine tests, the comparison `U ×_X V ⟶ U × V` is a closed immersion if and only if the
fibre product is affine and the tensor map on global sections is surjective. -/
theorem isClosedImmersion_toProd_iff
    {S : Scheme.{u}} {X : AlgebraicSpace S} {U V : Over S}
    [IsAffine U.left] [IsAffine V.left] (f : ofOver U ⟶ X) (g : ofOver V ⟶ X) :
    IsClosedImmersion (schemePullback.toProd f g) ↔
      IsAffine (schemePullback f g).left ∧
        Function.Surjective (schemePullback.tensorHom f g).hom :=
  sorry

end schemePullback

end AlgebraicGeometry.AlgebraicSpace
