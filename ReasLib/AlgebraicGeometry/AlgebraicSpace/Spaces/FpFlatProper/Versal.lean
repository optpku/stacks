module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper.BaseChange
public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProper.Predeformation

/-!
# Versality of `Spaces'_{fp, flat, proper}` at finite type points

The cartesian restriction of an object of `FpFlatProperGroupoids S` along a
morphism of test schemes, the induced morphism `hat` of predeformation
categories at a residue field, and the resulting pointwise versality
predicate. The explicit pullback representative is compared with the general
`AlgebraicGeometry.GroupoidsOver.IsVersalAt` predicate, which supports the
Hom universe `u + 1` of `FpFlatProperGroupoids S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Functor
open CategoryTheory.Limits
open AlgebraicGeometry.GroupoidsOver
  (residueFieldType fromResidueField residueSliceObject)
open AlgebraicGeometry.GroupoidsOver.Predeformation
  (specOver specOverMap specOver_toResidue)
open AlgebraicGeometry.AlgebraicSpace.Spaces
open scoped BasedFunctor

noncomputable section

universe u

section Comparison
universe v w

namespace AlgebraicGeometry.GroupoidsOver.Predeformation
variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (j : Spec (CommRingCat.of Λ) ⟶ S) [IsOpenImmersion j]
variable {s : Spec (CommRingCat.of k) ⟶ S} [LocallyOfFiniteType s]
variable (hs : Spec.map (CommRingCat.ofHom (algebraMap Λ k)) ≫ j = s)
variable {X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, v} (Over S)}
variable {Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, w} (Over S)}

set_option backward.isDefEq.respectTransparency false in
/-- Transport a smooth lifting problem along a vertical natural isomorphism,
including the change of the chosen residue object. -/
private theorem isSmooth_mapBased_of_iso
    {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} (e : F ≅ G)
    (x0 : X.p.Fiber (Over.mk s))
    (hF : BasedFunctor.IsSmooth (mapBased j hs F x0)) :
    BasedFunctor.IsSmooth (mapBased j hs G x0) := by
  let η := e.hom.toNatTrans
  have ηover (z : X.total) : Y.p.IsHomLift (𝟙 (X.p.obj z)) (η.app z) :=
    e.hom.isHomLift' z
  refine ⟨?_⟩
  intro B A f hf y x α hα
  let y' : Obj j s hs Y (residueImageBased F x0) :=
    { base := y.base
      target := y.target
      fromResidue := η.app x0.1 ≫ y.fromResidue
      over_fromResidue := by
        letI := ηover x0.1
        letI := y.over_fromResidue
        exact IsHomLift.comp_lift_id_left' Y.p (X.p.obj x0.1)
          (η.app x0.1) _ y.fromResidue }
  let α' : y' ⟶ (mapBased j hs F x0).obj x :=
    { baseHom := α.baseHom
      hom := η.app x.target.1 ≫ α.hom
      over_hom := by
        letI := ηover x.target.1
        letI := α.over_hom
        exact IsHomLift.comp_lift_id_left' Y.p (X.p.obj x.target.1)
          (η.app x.target.1) _ α.hom
      triangle := by
        change η.app x0.1 ≫ y.fromResidue =
          F.map x.fromResidue ≫ (η.app x.target.1 ≫ α.hom)
        have hn := η.naturality x.fromResidue
        change F.map x.fromResidue ≫ η.app x.target.1 =
          η.app x0.1 ≫ G.map x.fromResidue at hn
        rw [← Category.assoc, hn, Category.assoc]
        exact congrArg (fun z ↦ η.app x0.1 ≫ z) α.triangle }
  have hα' : (predeformation j hs Y (residueImageBased F x0)).p.IsHomLift f α' := by
    letI := hα
    exact IsHomLift.of_fac' _ _ _
      (IsHomLift.domain_eq (predeformation j hs Y (residueImageBased G x0)).p f α)
      (IsHomLift.codomain_eq (predeformation j hs Y (residueImageBased G x0)).p f α)
      (by exact IsHomLift.fac' (predeformation j hs Y (residueImageBased G x0)).p f α)
  obtain ⟨x', β, γ, hβ, hγ, htri⟩ := hF.exists_lift f hf α' hα'
  haveI (z : X.total) : IsIso (η.app z) :=
    inferInstanceAs (IsIso ((BasedNatIso.toNatIso e).app z).hom)
  let γ' : (mapBased j hs G x0).obj x' ⟶ y :=
    { baseHom := γ.baseHom
      hom := γ.hom ≫ η.app x'.target.1
      over_hom := by
        letI := ηover x'.target.1
        letI := γ.over_hom
        exact IsHomLift.comp_lift_id_right' Y.p _ γ.hom
          (X.p.obj x'.target.1) (η.app x'.target.1)
      triangle := by
        change G.map x'.fromResidue = y.fromResidue ≫ (γ.hom ≫ η.app x'.target.1)
        apply (cancel_epi (η.app x0.1)).1
        rw [← η.naturality]
        change F.map x'.fromResidue ≫ η.app x'.target.1 = _
        have ht := γ.triangle
        change F.map x'.fromResidue = (η.app x0.1 ≫ y.fromResidue) ≫ γ.hom at ht
        rw [ht]
        simp only [Category.assoc] }
  refine ⟨x', β, γ', hβ, ?_, ?_⟩
  · letI := hγ
    exact IsHomLift.of_fac' _ _ _
      (IsHomLift.domain_eq (predeformation j hs Y (residueImageBased F x0)).p (𝟙 B) γ)
      (IsHomLift.codomain_eq (predeformation j hs Y (residueImageBased F x0)).p (𝟙 B) γ)
      (by exact IsHomLift.fac' (predeformation j hs Y (residueImageBased F x0)).p (𝟙 B) γ)
  · apply Hom.extData
    · have hb := congrArg (fun z : (mapBased j hs F x0).obj x' ⟶
          (mapBased j hs F x0).obj x => Hom.baseHom z) htri
      change γ.baseHom ≫ α.baseHom = β.baseHom at hb
      exact hb
    · change α.hom ≫ (γ.hom ≫ η.app x'.target.1) = G.map β.hom
      apply (cancel_epi (η.app x.target.1)).1
      rw [← η.naturality]
      have ht := congrArg Hom.hom htri
      change (η.app x.target.1 ≫ α.hom) ≫ γ.hom = F.map β.hom at ht
      rw [← ht]
      simp only [Category.assoc]
      rfl

end AlgebraicGeometry.GroupoidsOver.Predeformation

end Comparison

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProperGroupoids

/-- The underlying algebraic space of an object of `FpFlatProperGroupoids S`. -/
abbrev space {S : Scheme.{u}} (x : FpFlatProperGroupoids S) : AlgebraicSpace S :=
  x.obj.obj.obj.left

/-- The structure morphism of an object of `FpFlatProperGroupoids S`. -/
def structureHom {S : Scheme.{u}} (x : FpFlatProperGroupoids S) :
    space x ⟶ ofOver ((pFpFlatProperGroupoids S).obj x) :=
  x.obj.obj.obj.hom

/-- The algebraic space of `mk pX` is the source of `pX`. -/
theorem space_mk {S : Scheme.{u}} {U : Over S} {X : AlgebraicSpace S}
    (pX : X ⟶ ofOver U) [FpFlatProper pX] : space (mk pX) = X :=
  rfl

/-- The structure morphism of `mk pX` is `pX`. -/
theorem structureHom_mk {S : Scheme.{u}} {U : Over S} {X : AlgebraicSpace S}
    (pX : X ⟶ ofOver U) [FpFlatProper pX] : structureHom (mk pX) = pX :=
  rfl

/-- Morphisms of fp-flat-proper families are determined by their two components. -/
theorem hom_ext_components {S : Scheme.{u}} {x y : FpFlatProperGroupoids S}
    {f g : x ⟶ y} (hleft : f.hom.hom.hom.left = g.hom.hom.hom.left)
    (hbase : (pFpFlatProperGroupoids S).map f = (pFpFlatProperGroupoids S).map g) :
    f = g := by
  apply ObjectProperty.hom_ext
  apply WideSubcategory.hom_ext
  apply ObjectProperty.hom_ext
  exact CommaMorphism.ext hleft hbase

/-- The cartesian restriction of an object of `FpFlatProperGroupoids S` along a
morphism of test schemes, as the algebraic-space pullback of the structure
morphism. -/
def restrictAlong {S : Scheme.{u}} (x : FpFlatProperGroupoids S) {T : Over S}
    (h : T ⟶ (pFpFlatProperGroupoids S).obj x) : FpFlatProperGroupoids S := by
  let pX := pullback.snd (structureHom x) ((ofOverFunctor S).map h)
  have laws : FiniteType pX ∧ FpFlatProper pX := by
    letI : FpFlatProper (structureHom x) := x.property
    exact ⟨inferInstance, inferInstance⟩
  exact
    { obj := { obj := { obj := Spaces.mk pX, property := laws.1 } }
      property := laws.2 }

/-- The test scheme of `restrictAlong x h` is the source of `h`. -/
theorem restrictAlong_p {S : Scheme.{u}} (x : FpFlatProperGroupoids S)
    {T : Over S} (h : T ⟶ (pFpFlatProperGroupoids S).obj x) :
    (pFpFlatProperGroupoids S).obj (restrictAlong x h) = T :=
  rfl

/-- `restrictAlong x h` is the pullback of `structureHom x` along
`ofOverFunctor.map h`. -/
theorem restrictAlong_spec {S : Scheme.{u}} (x : FpFlatProperGroupoids S)
    {T : Over S} (h : T ⟶ (pFpFlatProperGroupoids S).obj x) :
    (pFpFlatProperGroupoids S).obj (restrictAlong x h) = T ∧
      structureHom (restrictAlong x h) =
        pullback.snd (structureHom x) ((ofOverFunctor S).map h) :=
  ⟨rfl, rfl⟩

/-- The algebraic-space map of cartesian restriction along a composite
test-scheme morphism. -/
def restrictAlong_hom_left {S : Scheme.{u}} (x : FpFlatProperGroupoids S)
    {T T' : Over S} (h : T' ⟶ (pFpFlatProperGroupoids S).obj x) (φ : T ⟶ T') :
    pullback (structureHom x) ((ofOverFunctor S).map (φ ≫ h)) ⟶
      pullback (structureHom x) ((ofOverFunctor S).map h) :=
  pullback.map (structureHom x) ((ofOverFunctor S).map (φ ≫ h))
    (structureHom x) ((ofOverFunctor S).map h) (𝟙 (space x))
    ((ofOverFunctor S).map φ)
    (𝟙 (ofOver ((pFpFlatProperGroupoids S).obj x)))
    ((Category.comp_id (structureHom x)).trans (Category.id_comp (structureHom x)).symm)
    ((Category.comp_id ((ofOverFunctor S).map (φ ≫ h))).trans
      ((ofOverFunctor S).map_comp φ h).symm)

/-- Restriction along a composite preserves the projection to the original space. -/
theorem restrictAlong_hom_left_fst {S : Scheme.{u}}
    (x : FpFlatProperGroupoids S) {T T' : Over S}
    (h : T' ⟶ (pFpFlatProperGroupoids S).obj x) (φ : T ⟶ T') :
    restrictAlong_hom_left x h φ ≫
        pullback.fst (structureHom x) ((ofOverFunctor S).map h) =
      pullback.fst (structureHom x) ((ofOverFunctor S).map (φ ≫ h)) := by
  change pullback.lift _ _ _ ≫ _ = _
  exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)

/-- The left map of restriction along `φ ≫ h` commutes with the pullback
projections over `φ`. -/
theorem restrictAlong_hom_left_snd {S : Scheme.{u}}
    (x : FpFlatProperGroupoids S) {T T' : Over S}
    (h : T' ⟶ (pFpFlatProperGroupoids S).obj x) (φ : T ⟶ T') :
    restrictAlong_hom_left x h φ ≫
        pullback.snd (structureHom x) ((ofOverFunctor S).map h) =
      pullback.snd (structureHom x) ((ofOverFunctor S).map (φ ≫ h)) ≫
        (ofOverFunctor S).map φ := by
  exact pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The cartesian morphism `restrictAlong x (φ ≫ h) ⟶ restrictAlong x h`. -/
def restrictAlong_hom {S : Scheme.{u}} (x : FpFlatProperGroupoids S)
    {T T' : Over S} (h : T' ⟶ (pFpFlatProperGroupoids S).obj x) (φ : T ⟶ T') :
    restrictAlong x (φ ≫ h) ⟶ restrictAlong x h := by
  let commutativity :=
    restrictAlong_hom_left x h φ ≫ structureHom (restrictAlong x h) =
      structureHom (restrictAlong x (φ ≫ h)) ≫ (ofOverFunctor S).map φ
  let square (w : commutativity) :
      (restrictAlong x (φ ≫ h)).obj.obj ⟶ (restrictAlong x h).obj.obj :=
    { hom := { left := restrictAlong_hom_left x h φ, right := φ, w := w } }
  have laws : commutativity ∧
      ∀ w : commutativity,
        Functor.IsStronglyCartesian.property ((finiteType S).ι ⋙ Spaces.p) (square w) := by
    refine ⟨restrictAlong_hom_left_snd x h φ, ?_⟩
    intro w
    have hp : IsPullback (restrictAlong_hom_left x h φ)
        (structureHom (restrictAlong x (φ ≫ h)))
        (structureHom (restrictAlong x h)) ((ofOverFunctor S).map φ) := by
      apply IsPullback.of_right ?_ w
        (IsPullback.of_hasPullback (structureHom x) ((ofOverFunctor S).map h))
      change IsPullback
        (restrictAlong_hom_left x h φ ≫ pullback.fst (structureHom x) ((ofOverFunctor S).map h))
        (pullback.snd (structureHom x) ((ofOverFunctor S).map (φ ≫ h))) (structureHom x)
        ((ofOverFunctor S).map φ ≫ (ofOverFunctor S).map h)
      simpa only [restrictAlong_hom_left, pullback.map, pullback.lift_fst,
        Category.comp_id, ← CategoryTheory.Functor.map_comp] using
        (IsPullback.of_hasPullback (structureHom x) ((ofOverFunctor S).map (φ ≫ h)))
    refine { universal_property' := ?_ }
    intro R g ψ hψ
    have hbase := IsHomLift.eq_of_isHomLift ((finiteType S).ι ⋙ Spaces.p)
      (g ≫ ((finiteType S).ι ⋙ Spaces.p).map (square w)) ψ
    change g ≫ φ = ψ.hom.right at hbase
    have hw : ψ.hom.left ≫ structureHom (restrictAlong x h) =
        (R.obj.hom ≫ (ofOverFunctor S).map g) ≫ (ofOverFunctor S).map φ := by
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp, hbase]
      exact ψ.hom.w
    let χ : R ⟶ (restrictAlong x (φ ≫ h)).obj.obj :=
      { hom :=
          { left := hp.lift ψ.hom.left (R.obj.hom ≫ (ofOverFunctor S).map g) hw
            right := g
            w := hp.lift_snd _ _ _ } }
    refine ⟨χ, ⟨?_, ?_⟩, ?_⟩
    · exact IsHomLift.map ((finiteType S).ι ⋙ Spaces.p) χ
    · apply ObjectProperty.hom_ext
      apply CommaMorphism.ext
      · exact hp.lift_fst _ _ _
      · exact hbase
    · rintro τ ⟨hτlift, hτcomp⟩
      have ht : τ.hom.right = g :=
        (IsHomLift.eq_of_isHomLift ((finiteType S).ι ⋙ Spaces.p) g τ).symm
      apply ObjectProperty.hom_ext
      apply CommaMorphism.ext
      · apply hp.hom_ext
        · change τ.hom.left ≫ restrictAlong_hom_left x h φ =
            hp.lift ψ.hom.left (R.obj.hom ≫ (ofOverFunctor S).map g) hw ≫
              restrictAlong_hom_left x h φ
          rw [hp.lift_fst]
          exact congrArg (fun ζ : R ⟶ (restrictAlong x h).obj.obj ↦ ζ.hom.left) hτcomp
        · change τ.hom.left ≫ structureHom (restrictAlong x (φ ≫ h)) =
            hp.lift ψ.hom.left (R.obj.hom ≫ (ofOverFunctor S).map g) hw ≫
              structureHom (restrictAlong x (φ ≫ h))
          rw [hp.lift_snd]
          have hτw := τ.hom.w
          change τ.hom.left ≫ structureHom (restrictAlong x (φ ≫ h)) =
            R.obj.hom ≫ (ofOverFunctor S).map τ.hom.right at hτw
          rw [ht] at hτw
          exact hτw
      · exact ht
  exact { hom := { hom := square laws.1, property := laws.2 laws.1 } }

/-- The projection of `restrictAlong_hom x h φ` is the test-scheme morphism `φ`. -/
theorem restrictAlong_hom_p {S : Scheme.{u}} (x : FpFlatProperGroupoids S)
    {T T' : Over S} (h : T' ⟶ (pFpFlatProperGroupoids S).obj x) (φ : T ⟶ T') :
    (pFpFlatProperGroupoids S).map (restrictAlong_hom x h φ) = φ :=
  rfl

/-- Transport of cartesian restrictions along an equality of test-scheme
morphisms. -/
def restrictAlong_congr {S : Scheme.{u}} (x : FpFlatProperGroupoids S)
    {T : Over S} {h₁ h₂ : T ⟶ (pFpFlatProperGroupoids S).obj x} (e : h₁ = h₂) :
    restrictAlong x h₁ ⟶ restrictAlong x h₂ :=
  eqToHom (congrArg (restrictAlong x) e)

set_option backward.isDefEq.respectTransparency false in
/-- Equality transport of restrictions preserves the first pullback projection. -/
theorem restrictAlong_congr_left_fst {S : Scheme.{u}} (x : FpFlatProperGroupoids S)
    {T : Over S} {h₁ h₂ : T ⟶ (pFpFlatProperGroupoids S).obj x} (e : h₁ = h₂) :
    (restrictAlong_congr x e).hom.hom.hom.left ≫
        pullback.fst (structureHom x) ((ofOverFunctor S).map h₂) =
      pullback.fst (structureHom x) ((ofOverFunctor S).map h₁) := by
  subst h₂
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
/-- Equality transport of restrictions preserves the second pullback projection. -/
theorem restrictAlong_congr_left_snd {S : Scheme.{u}} (x : FpFlatProperGroupoids S)
    {T : Over S} {h₁ h₂ : T ⟶ (pFpFlatProperGroupoids S).obj x} (e : h₁ = h₂) :
    (restrictAlong_congr x e).hom.hom.hom.left ≫
        pullback.snd (structureHom x) ((ofOverFunctor S).map h₂) =
      pullback.snd (structureHom x) ((ofOverFunctor S).map h₁) := by
  subst h₂
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

variable {S : Scheme.{u}} {U : Scheme.{u}} (hU : U ⟶ S)

/-- The explicit pullback representative of `x` on objects of the slice over `U`. -/
def yonedaObj (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU)
    (t : Over (Over.mk hU)) : FpFlatProperGroupoids S :=
  restrictAlong x (t.hom ≫ eqToHom hx.symm)

/-- The explicit pullback representative on slice morphisms. The equality
transport comes from the defining commutative triangle in the slice. -/
def yonedaMap (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU)
    {t t' : Over (Over.mk hU)} (α : t ⟶ t') :
    yonedaObj hU x hx t ⟶ yonedaObj hU x hx t' :=
  restrictAlong_congr x
      ((congrArg (fun i ↦ i ≫ eqToHom hx.symm) α.w.symm).trans
        (Category.assoc _ _ _)) ≫
    restrictAlong_hom x (t'.hom ≫ eqToHom hx.symm) α.left

/-- Restriction maps project to the stored slice morphism. -/
theorem yonedaMap_p (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU)
    {t t' : Over (Over.mk hU)} (α : t ⟶ t') :
    (pFpFlatProperGroupoids S).map (yonedaMap hU x hx α) = α.left := by
  unfold yonedaMap yonedaObj
  rw [Functor.map_comp, restrictAlong_hom_p]
  unfold restrictAlong_congr
  rw [eqToHom_map]
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
/-- The Yoneda representative preserves the projection to the original space. -/
theorem yonedaMap_left_fst (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU)
    {t t' : Over (Over.mk hU)} (α : t ⟶ t') :
    (yonedaMap hU x hx α).hom.hom.hom.left ≫
        pullback.fst (structureHom x) ((ofOverFunctor S).map (t'.hom ≫ eqToHom hx.symm)) =
      pullback.fst (structureHom x) ((ofOverFunctor S).map (t.hom ≫ eqToHom hx.symm)) := by
  change ((restrictAlong_congr x _).hom.hom.hom.left ≫
    restrictAlong_hom_left x (t'.hom ≫ eqToHom hx.symm) α.left) ≫ _ = _
  rw [Category.assoc, restrictAlong_hom_left_fst]
  exact restrictAlong_congr_left_fst x _

set_option backward.isDefEq.respectTransparency false in
/-- The Yoneda representative preserves the projection to the test scheme. -/
theorem yonedaMap_left_snd (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU)
    {t t' : Over (Over.mk hU)} (α : t ⟶ t') :
    (yonedaMap hU x hx α).hom.hom.hom.left ≫
        pullback.snd (structureHom x) ((ofOverFunctor S).map (t'.hom ≫ eqToHom hx.symm)) =
      pullback.snd (structureHom x) ((ofOverFunctor S).map (t.hom ≫ eqToHom hx.symm)) ≫
        (ofOverFunctor S).map α.left := by
  change ((restrictAlong_congr x _).hom.hom.hom.left ≫
    restrictAlong_hom_left x (t'.hom ≫ eqToHom hx.symm) α.left) ≫ _ = _
  rw [Category.assoc, restrictAlong_hom_left_snd, ← Category.assoc,
    restrictAlong_congr_left_snd]

set_option backward.isDefEq.respectTransparency false in
/-- Identity and composition laws for the explicit pullback representative. -/
theorem yonedaFunctorLaws (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU) :
    (∀ t : Over (Over.mk hU), yonedaMap hU x hx (𝟙 t) = 𝟙 (yonedaObj hU x hx t)) ∧
      (∀ {t t' t'' : Over (Over.mk hU)} (α : t ⟶ t') (β : t' ⟶ t''),
        yonedaMap hU x hx (α ≫ β) = yonedaMap hU x hx α ≫ yonedaMap hU x hx β) := by
  constructor
  · intro t
    apply hom_ext_components
    · change (yonedaMap hU x hx (𝟙 t)).hom.hom.hom.left = 𝟙 _
      apply pullback.hom_ext
      · rw [Category.id_comp]
        exact yonedaMap_left_fst hU x hx (𝟙 t)
      · rw [Category.id_comp]
        simpa only [Over.id_left, CategoryTheory.Functor.map_id,
          Category.comp_id] using yonedaMap_left_snd hU x hx (𝟙 t)
    · rw [yonedaMap_p, CategoryTheory.Functor.map_id]
      rfl
  · intro t t' t'' α β
    apply hom_ext_components
    · change (yonedaMap hU x hx (α ≫ β)).hom.hom.hom.left =
        (yonedaMap hU x hx α).hom.hom.hom.left ≫ (yonedaMap hU x hx β).hom.hom.hom.left
      apply pullback.hom_ext
      · rw [yonedaMap_left_fst, Category.assoc, yonedaMap_left_fst, yonedaMap_left_fst]
      · rw [yonedaMap_left_snd, Category.assoc, yonedaMap_left_snd,
          ← Category.assoc, yonedaMap_left_snd, Category.assoc,
          ← CategoryTheory.Functor.map_comp]
        rfl
    · rw [CategoryTheory.Functor.map_comp]
      simp only [yonedaMap_p, Over.comp_left]

/-- The explicit Yoneda representative, using algebraic-space pullbacks rather
than choosing objects in fibres. -/
def yonedaBasedFunctor (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU) :
    (GroupoidsOver.slice (Over.mk hU)).toBasedCategory ⥤ᵇ
      (toGroupoids S).toBasedCategory where
  obj := yonedaObj hU x hx
  map := yonedaMap hU x hx
  map_id := (yonedaFunctorLaws hU x hx).1
  map_comp := (yonedaFunctorLaws hU x hx).2
  w := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro t t' α
    change (pFpFlatProperGroupoids S).map (yonedaMap hU x hx α) =
      𝟙 t.left ≫ α.left ≫ 𝟙 t'.left
    rw [Category.id_comp, Category.comp_id]
    exact yonedaMap_p hU x hx α

/-- The explicit representative lies strictly over the slice projection. -/
theorem yonedaBasedFunctor_w (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU) :
    (yonedaBasedFunctor hU x hx).toFunctor ⋙ pFpFlatProperGroupoids S =
      (GroupoidsOver.slice (Over.mk hU)).p :=
  (yonedaBasedFunctor hU x hx).w

/-- On objects, the explicit representative is restriction along the stored
slice arrow, transported to the test scheme of `x`. -/
theorem yonedaBasedFunctor_obj (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU)
    (t : Over (Over.mk hU)) :
    (yonedaBasedFunctor hU x hx).obj t =
      restrictAlong x (t.hom ≫ eqToHom hx.symm) := rfl

/-- On morphisms, the explicit representative projects to the slice base map. -/
theorem yonedaBasedFunctor_map_p (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU)
    {t t' : Over (Over.mk hU)} (α : t ⟶ t') :
    (pFpFlatProperGroupoids S).map ((yonedaBasedFunctor hU x hx).map α) = α.left :=
  yonedaMap_p hU x hx α

/-- The morphism `Spec(κ(u0)) ⟶ U` over `S`, as an arrow into the test scheme of
`x`. -/
def residueToObj (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU) (u0 : U) :
    Over.mk (fromResidueField u0 ≫ hU) ⟶ (pFpFlatProperGroupoids S).obj x :=
  (Over.homMk (fromResidueField u0) :
      Over.mk (fromResidueField u0 ≫ hU) ⟶ Over.mk hU) ≫
    eqToHom hx.symm

/-- The residue object of `x` at a point `u0`, obtained by cartesian restriction
along `Spec(κ(u0)) ⟶ U`. -/
def residueObj (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU) (u0 : U) :
    (pFpFlatProperGroupoids S).Fiber (Over.mk (fromResidueField u0 ≫ hU)) :=
  ⟨restrictAlong x (residueToObj hU x hx u0), rfl⟩

/-- `residueObj` is the cartesian restriction of `x` along
`fromResidueField u0`. -/
theorem residueObj_spec (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU) (u0 : U) :
    Fiber.fiberInclusion.obj (residueObj hU x hx u0) =
      restrictAlong x (residueToObj hU x hx u0) :=
  rfl

/-- The arrow `Spec(A) ⟶ U` over `S` carried by a slice predeformation object, as
an arrow into the test scheme of `x`. -/
def specToObj [AlgebraicGeometry.IsLocallyNoetherian S] (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU) (u0 : U)
    {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
    [Algebra Λ (residueFieldType u0)] [Module.Finite Λ (residueFieldType u0)]
    (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [AlgebraicGeometry.IsOpenImmersion openImmersion]
    [AlgebraicGeometry.LocallyOfFiniteType (fromResidueField u0 ≫ hU)]
    (h_factor :
      Spec.map (CommRingCat.ofHom (algebraMap Λ (residueFieldType u0))) ≫
          openImmersion =
        fromResidueField u0 ≫ hU)
    (ξ :
      AlgebraicGeometry.GroupoidsOver.Predeformation.Obj openImmersion
        (fromResidueField u0 ≫ hU) h_factor (GroupoidsOver.slice (Over.mk hU))
        (residueSliceObject hU u0)) :
    (Fiber.fiberInclusion.obj ξ.target).left ⟶ (pFpFlatProperGroupoids S).obj x :=
  (Fiber.fiberInclusion.obj ξ.target).hom ≫ eqToHom hx.symm

/-- The object of `ℱ_{Spaces'_{fp, flat, proper}, κ(u0), x0}` obtained by
restricting `x` along the Artinian test scheme of a slice predeformation
object. -/
def hatObj [AlgebraicGeometry.IsLocallyNoetherian S] (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU) (u0 : U)
    {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
    [Algebra Λ (residueFieldType u0)] [Module.Finite Λ (residueFieldType u0)]
    (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [AlgebraicGeometry.IsOpenImmersion openImmersion]
    [AlgebraicGeometry.LocallyOfFiniteType (fromResidueField u0 ≫ hU)]
    (h_factor :
      Spec.map (CommRingCat.ofHom (algebraMap Λ (residueFieldType u0))) ≫
          openImmersion =
        fromResidueField u0 ≫ hU)
    (ξ :
      AlgebraicGeometry.GroupoidsOver.Predeformation.Obj openImmersion
        (fromResidueField u0 ≫ hU) h_factor (GroupoidsOver.slice (Over.mk hU))
        (residueSliceObject hU u0)) :
    Predeformation.Obj openImmersion (fromResidueField u0 ≫ hU) h_factor
      (residueObj hU x hx u0) := by
  let target := restrictAlong x (specToObj hU x hx u0 openImmersion h_factor ξ)
  let fromResidue : Fiber.fiberInclusion.obj (residueObj hU x hx u0) ⟶ target :=
    restrictAlong_congr x
        ((congrArg (fun i ↦ i ≫ eqToHom hx.symm) ξ.fromResidue.w.symm).trans
          (Category.assoc _ _ _)) ≫
      restrictAlong_hom x (specToObj hU x hx u0 openImmersion h_factor ξ)
        ξ.fromResidue.left
  have laws : (pFpFlatProperGroupoids S).obj target = specOver openImmersion ξ.base ∧
      (pFpFlatProperGroupoids S).IsHomLift
        (specOver_toResidue openImmersion (fromResidueField u0 ≫ hU) h_factor ξ.base)
        fromResidue := by
    refine ⟨ξ.target.property, ?_⟩
    letI := ξ.over_fromResidue
    exact BasedFunctor.preserves_isHomLift (yonedaBasedFunctor hU x hx) _ ξ.fromResidue
  exact Predeformation.Obj.of openImmersion (fromResidueField u0 ≫ hU) h_factor
    (residueObj hU x hx u0) ξ.base ⟨target, laws.1⟩ fromResidue laws.2

/-- The reversed arrow in `FpFlatProperGroupoids S` induced by a morphism of
slice predeformation categories. -/
def hatHom [AlgebraicGeometry.IsLocallyNoetherian S] (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU) (u0 : U)
    {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
    [Algebra Λ (residueFieldType u0)] [Module.Finite Λ (residueFieldType u0)]
    (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [AlgebraicGeometry.IsOpenImmersion openImmersion]
    [AlgebraicGeometry.LocallyOfFiniteType (fromResidueField u0 ≫ hU)]
    (h_factor :
      Spec.map (CommRingCat.ofHom (algebraMap Λ (residueFieldType u0))) ≫
          openImmersion =
        fromResidueField u0 ≫ hU)
    {ξ η :
      AlgebraicGeometry.GroupoidsOver.Predeformation.Obj openImmersion
        (fromResidueField u0 ≫ hU) h_factor (GroupoidsOver.slice (Over.mk hU))
        (residueSliceObject hU u0)}
    (α : ξ ⟶ η) :
    hatObj hU x hx u0 openImmersion h_factor ξ ⟶
      hatObj hU x hx u0 openImmersion h_factor η := by
  let hom :
      Fiber.fiberInclusion.obj (hatObj hU x hx u0 openImmersion h_factor η).target ⟶
        Fiber.fiberInclusion.obj (hatObj hU x hx u0 openImmersion h_factor ξ).target :=
    restrictAlong_congr x
        ((congrArg (fun i ↦ i ≫ eqToHom hx.symm) α.hom.w.symm).trans
          (Category.assoc _ _ _)) ≫
      restrictAlong_hom x (specToObj hU x hx u0 openImmersion h_factor ξ) α.hom.left
  have laws : (pFpFlatProperGroupoids S).IsHomLift
        (specOverMap openImmersion α.baseHom) hom ∧
      (hatObj hU x hx u0 openImmersion h_factor ξ).fromResidue =
        (hatObj hU x hx u0 openImmersion h_factor η).fromResidue ≫ hom := by
    constructor
    · letI := α.over_hom
      exact BasedFunctor.preserves_isHomLift (yonedaBasedFunctor hU x hx) _ α.hom
    · change (yonedaBasedFunctor hU x hx).map ξ.fromResidue =
        (yonedaBasedFunctor hU x hx).map η.fromResidue ≫
          (yonedaBasedFunctor hU x hx).map α.hom
      rw [← CategoryTheory.Functor.map_comp, ← α.triangle]
  exact Predeformation.Hom.of α.baseHom hom laws.1 laws.2

/-- Identity and composition laws for the explicit predeformation maps. -/
theorem hatFunctorLaws [AlgebraicGeometry.IsLocallyNoetherian S] [AlgebraicGeometry.LocallyOfFiniteType hU]
    (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU) (u0 : U)
    [IsFiniteTypePoint u0] {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
    [Algebra Λ (residueFieldType u0)] [Module.Finite Λ (residueFieldType u0)]
    (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [AlgebraicGeometry.IsOpenImmersion openImmersion]
    (h_factor :
      Spec.map (CommRingCat.ofHom (algebraMap Λ (residueFieldType u0))) ≫
          openImmersion =
        fromResidueField u0 ≫ hU) :
    (∀ ξ : AlgebraicGeometry.GroupoidsOver.Predeformation.Obj openImmersion
        (fromResidueField u0 ≫ hU) h_factor (GroupoidsOver.slice (Over.mk hU))
        (residueSliceObject hU u0),
      hatHom hU x hx u0 openImmersion h_factor (𝟙 ξ) =
        𝟙 (hatObj hU x hx u0 openImmersion h_factor ξ)) ∧
      (∀ {ξ η ζ : AlgebraicGeometry.GroupoidsOver.Predeformation.Obj openImmersion
        (fromResidueField u0 ≫ hU) h_factor (GroupoidsOver.slice (Over.mk hU))
        (residueSliceObject hU u0)} (α : ξ ⟶ η) (β : η ⟶ ζ),
        hatHom hU x hx u0 openImmersion h_factor (α ≫ β) =
          hatHom hU x hx u0 openImmersion h_factor α ≫
            hatHom hU x hx u0 openImmersion h_factor β) := by
  let F := AlgebraicGeometry.GroupoidsOver.Predeformation.mapBased openImmersion h_factor
    (yonedaBasedFunctor hU x hx) (residueSliceObject hU u0)
  exact ⟨F.map_id, fun α β ↦ F.map_comp α β⟩

/-- The morphism `hat x` of predeformation categories at the canonical
residue-field point `Spec(κ(u0)) ⟶ U`. Object map: cartesian restriction of `x`
along the `Spec(A) ⟶ U` arrow of a slice infinitesimal deformation. -/
def hat [AlgebraicGeometry.IsLocallyNoetherian S] [AlgebraicGeometry.LocallyOfFiniteType hU]
    (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU) (u0 : U)
    [IsFiniteTypePoint u0] {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
    [Algebra Λ (residueFieldType u0)] [Module.Finite Λ (residueFieldType u0)]
    (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [AlgebraicGeometry.IsOpenImmersion openImmersion]
    (h_factor :
      Spec.map (CommRingCat.ofHom (algebraMap Λ (residueFieldType u0))) ≫
          openImmersion =
        fromResidueField u0 ≫ hU) :
    AlgebraicGeometry.GroupoidsOver.Predeformation.predeformation openImmersion
        h_factor (GroupoidsOver.slice (Over.mk hU)) (residueSliceObject hU u0) ⥤ᵇ
      BasedCategory.ofFunctor
        (predeformationFunctor openImmersion (fromResidueField u0 ≫ hU) h_factor
          (residueObj hU x hx u0)) := by
  let source := AlgebraicGeometry.GroupoidsOver.Predeformation.predeformation openImmersion
    h_factor (GroupoidsOver.slice (Over.mk hU)) (residueSliceObject hU u0)
  let objMap := hatObj hU x hx u0 openImmersion h_factor
  let homMap {ξ η : source.obj} (α : ξ ⟶ η) := hatHom hU x hx u0 openImmersion h_factor α
  have laws : (∀ ξ : source.obj, homMap (𝟙 ξ) = 𝟙 (objMap ξ)) ∧
      (∀ {ξ η ζ : source.obj} (α : ξ ⟶ η) (β : η ⟶ ζ),
        homMap (α ≫ β) = homMap α ≫ homMap β) := by
    exact hatFunctorLaws hU x hx u0 openImmersion h_factor
  exact { obj := objMap, map := homMap, map_id := laws.1, map_comp := laws.2, w := rfl }

/-- Applying `hat` preserves the Artinian base and sends the target to the
cartesian restriction of `x` along the stored `Spec(A) ⟶ U` arrow. -/
theorem hat_obj [AlgebraicGeometry.IsLocallyNoetherian S] [AlgebraicGeometry.LocallyOfFiniteType hU]
    (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU) (u0 : U)
    [IsFiniteTypePoint u0] {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
    [Algebra Λ (residueFieldType u0)] [Module.Finite Λ (residueFieldType u0)]
    (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [AlgebraicGeometry.IsOpenImmersion openImmersion]
    (h_factor :
      Spec.map (CommRingCat.ofHom (algebraMap Λ (residueFieldType u0))) ≫
          openImmersion =
        fromResidueField u0 ≫ hU)
    (ξ :
      AlgebraicGeometry.GroupoidsOver.Predeformation.Obj openImmersion
        (fromResidueField u0 ≫ hU) h_factor (GroupoidsOver.slice (Over.mk hU))
        (residueSliceObject hU u0)) :
    ((hat hU x hx u0 openImmersion h_factor).obj ξ).base = ξ.base ∧
      Fiber.fiberInclusion.obj
          ((hat hU x hx u0 openImmersion h_factor).obj ξ).target =
        restrictAlong x (specToObj hU x hx u0 openImmersion h_factor ξ) :=
  ⟨rfl, rfl⟩

/-- `hat` is the based functor of cartesian restrictions of `x` along Artinian
test schemes over `U` at `κ(u0)`. -/
theorem hat_spec [AlgebraicGeometry.IsLocallyNoetherian S] [AlgebraicGeometry.LocallyOfFiniteType hU]
    (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU) (u0 : U)
    [IsFiniteTypePoint u0] {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
    [Algebra Λ (residueFieldType u0)] [Module.Finite Λ (residueFieldType u0)]
    (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [AlgebraicGeometry.IsOpenImmersion openImmersion]
    (h_factor :
      Spec.map (CommRingCat.ofHom (algebraMap Λ (residueFieldType u0))) ≫
          openImmersion =
        fromResidueField u0 ≫ hU) :
    (hat hU x hx u0 openImmersion h_factor).toFunctor ⋙
        predeformationFunctor openImmersion (fromResidueField u0 ≫ hU) h_factor
          (residueObj hU x hx u0) =
      AlgebraicGeometry.GroupoidsOver.Predeformation.forget openImmersion
        (fromResidueField u0 ≫ hU) h_factor (GroupoidsOver.slice (Over.mk hU))
        (residueSliceObject hU u0) :=
  rfl

/-- An object `x` of `Spaces'_{fp, flat, proper}` over `U` is versal at a finite
type point `u0` of `U` when the morphism `hat x` of predeformation categories at
`Spec(κ(u0)) ⟶ U` is smooth on every affine-open factorization of
`Spec(κ(u0)) ⟶ S`. -/
def IsVersalAt [AlgebraicGeometry.IsLocallyNoetherian S] [AlgebraicGeometry.LocallyOfFiniteType hU]
    (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU) (u0 : U) : Prop :=
  ∀ [IsFiniteTypePoint u0] {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
    [Algebra Λ (residueFieldType u0)] [Module.Finite Λ (residueFieldType u0)]
    (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [AlgebraicGeometry.IsOpenImmersion openImmersion]
    (h_factor :
      Spec.map (CommRingCat.ofHom (algebraMap Λ (residueFieldType u0))) ≫
          openImmersion =
        fromResidueField u0 ≫ hU),
    BasedFunctor.IsSmooth (hat hU x hx u0 openImmersion h_factor)

/-- Versality at `u0` is smoothness of the canonical residue-field `hat` on every
affine-open factorization of `Spec(κ(u0)) ⟶ S`. -/
theorem isVersalAt_iff [AlgebraicGeometry.IsLocallyNoetherian S] [AlgebraicGeometry.LocallyOfFiniteType hU]
    (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU) (u0 : U)
    [IsFiniteTypePoint u0] :
    IsVersalAt hU x hx u0 ↔
      ∀ {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
        [Algebra Λ (residueFieldType u0)] [Module.Finite Λ (residueFieldType u0)]
        (openImmersion : Spec (CommRingCat.of Λ) ⟶ S)
        [AlgebraicGeometry.IsOpenImmersion openImmersion]
        (h_factor :
          Spec.map (CommRingCat.ofHom (algebraMap Λ (residueFieldType u0))) ≫
              openImmersion =
            fromResidueField u0 ≫ hU),
        BasedFunctor.IsSmooth (hat hU x hx u0 openImmersion h_factor) := by
  constructor
  · intro h
    exact h
  · intro h _
    exact h

set_option backward.isDefEq.respectTransparency false in
/-- Compare the explicit representative with the selected-cleavage representative
by evaluating at the identity slice object and using the Yoneda unit. -/
private theorem yonedaBasedFunctor_iso {S U : Scheme.{u}} (hU : U ⟶ S)
    (x : FpFlatProperGroupoids S) (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU) :
    Nonempty (yonedaBasedFunctor hU x hx ≅
      FiberedCategoryOver.Groupoids.YonedaSlice.representativeBasedFunctor ⟨x, hx⟩) := by
  let E := CartesianBasedFunctor.ofTargetInGroupoids (yonedaBasedFunctor hU x hx)
  let t : Over (Over.mk hU) := Over.mk (𝟙 _)
  let h := t.hom ≫ eqToHom hx.symm
  have he : h = eqToHom hx.symm := Category.id_comp _
  letI : IsIso h := by rw [he]; infer_instance
  let q := pullback.fst (structureHom x) ((ofOverFunctor S).map h)
  letI : IsIso q :=
    (IsPullback.of_hasPullback (structureHom x) ((ofOverFunctor S).map h)).isIso_fst_of_isIso
  let i : (yonedaObj hU x hx t).obj.obj.obj ≅ x.obj.obj.obj :=
    Comma.isoMk (asIso q) (eqToIso hx.symm) (by
      change q ≫ structureHom x =
        pullback.snd (structureHom x) ((ofOverFunctor S).map h) ≫
          (ofOverFunctor S).map (eqToHom hx.symm)
      rw [← he]
      exact pullback.condition)
  let i' : (yonedaObj hU x hx t).obj.obj ≅ x.obj.obj :=
    (finiteType S).isoMk i
  let i'' : (yonedaObj hU x hx t).obj ≅ x.obj :=
    { hom := ⟨i'.hom, by infer_instance⟩
      inv := ⟨i'.inv, by infer_instance⟩
      hom_inv_id := by apply WideSubcategory.hom_ext; exact i'.hom_inv_id
      inv_hom_id := by apply WideSubcategory.hom_ext; exact i'.inv_hom_id }
  let ih : yonedaObj hU x hx t ≅ x := (fpFlatProper S).isoMk i''
  let ev := CartesianBasedFunctor.Yoneda.evaluation (pFpFlatProperGroupoids S) (Over.mk hU)
  have hi : (pFpFlatProperGroupoids S).IsHomLift (𝟙 (Over.mk hU)) ih.hom := by
    apply IsHomLift.of_fac' _ _ _ (ev.obj E).property hx
    change eqToHom hx.symm = _
    simp
  letI := hi
  let ei : ev.obj E ≅ ⟨x, hx⟩ :=
    { hom := ⟨ih.hom, hi⟩
      inv := ⟨ih.inv, IsHomLift.lift_id_inv _ _ ih⟩
      hom_inv_id := Subtype.ext ih.hom_inv_id
      inv_hom_id := Subtype.ext ih.inv_hom_id }
  let c := CartesianBasedFunctor.Yoneda.Chosen.functor (pFpFlatProperGroupoids S) (Over.mk hU)
  let qi := CartesianBasedFunctor.Yoneda.Chosen.quasiInverse (pFpFlatProperGroupoids S) (Over.mk hU)
  exact ⟨(CartesianBasedFunctor.forget (Over.forget (Over.mk hU))
    (pFpFlatProperGroupoids S)).mapIso (qi.unitIso.app E ≪≫ c.mapIso ei)⟩

/-- The explicit pullback notion of versality agrees with the general
CFG notion. The two `hat` functors use canonically isomorphic cartesian
restrictions, so smoothness is independent of the chosen representative. -/
theorem isVersalAt_iff_groupoidsOver
    [AlgebraicGeometry.IsLocallyNoetherian S] [AlgebraicGeometry.LocallyOfFiniteType hU]
    (x : FpFlatProperGroupoids S)
    (hx : (pFpFlatProperGroupoids S).obj x = Over.mk hU) (u0 : U) :
    IsVersalAt hU x hx u0 ↔
      GroupoidsOver.IsVersalAt (X := toGroupoids S) hU x hx u0 := by
  obtain ⟨e⟩ := yonedaBasedFunctor_iso hU x hx
  constructor
  · intro h
    constructor
    intro _ Λ _ _ _ _ j _ hs
    exact AlgebraicGeometry.GroupoidsOver.Predeformation.isSmooth_mapBased_of_iso
      j hs e (residueSliceObject hU u0) (h j hs)
  · intro h
    intro _ Λ _ _ _ _ j _ hs
    exact AlgebraicGeometry.GroupoidsOver.Predeformation.isSmooth_mapBased_of_iso
      j hs e.symm (residueSliceObject hU u0) (h.isSmooth j hs)

end AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProperGroupoids
