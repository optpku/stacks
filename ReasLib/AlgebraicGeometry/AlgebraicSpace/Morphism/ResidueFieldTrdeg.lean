module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.ResidueFieldTrdeg
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocalAt
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleAtlasLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology

/-!
# Residue-field transcendence degree of a morphism of algebraic spaces

The transcendence degree of a point `x` of `X` over its image under `f : X ⟶ Y`
is the étale-local residue-field invariant `trdeg` of `x/f(x)`,
computed on any étale scheme square through `x`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

private theorem residueFieldTrdeg_ofOverGermHom {S : Scheme.{u}} {U V : Over S}
    (h : U ⟶ V) (u : U.left) :
    Scheme.Germ.Hom.residueFieldTrdeg (ofOverGermHom h u) =
      Scheme.Hom.residueFieldTranscendenceDegreeAt h.left u := by
  let i := (⊤ : U.left.Opens).ι
  let p : (⊤ : U.left.Opens).toScheme := ⟨u, trivial⟩
  change Scheme.Hom.residueFieldTranscendenceDegreeAt (i ≫ h.left) p = _
  letI : Algebra (V.left.residueField (h.left u)) (U.left.residueField u) :=
    Scheme.Hom.residueFieldAlgebra h.left u
  letI : Algebra (V.left.residueField (h.left u))
      ((⊤ : U.left.Opens).toScheme.residueField p) :=
    Scheme.Hom.residueFieldAlgebra (i ≫ h.left) p
  let e₀ : U.left.residueField u ≃+* (⊤ : U.left.Opens).toScheme.residueField p :=
    (asIso (i.residueFieldMap p)).commRingCatIsoToRingEquiv
  let e : U.left.residueField u ≃ₐ[V.left.residueField (h.left u)]
      (⊤ : U.left.Opens).toScheme.residueField p :=
    AlgEquiv.ofRingEquiv (f := e₀) (by
      intro r
      change (i.residueFieldMap p).hom ((h.left.residueFieldMap u).hom r) =
        ((i ≫ h.left).residueFieldMap p).hom r
      rw [Scheme.residueFieldMap_comp]
      rfl)
  exact congrArg Cardinal.toENat e.trdeg_eq.symm

private theorem scheme_residueFieldTranscendenceDegreeAt_lt_top
    {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.LocallyOfFiniteType f] (x : X) :
    Scheme.Hom.residueFieldTranscendenceDegreeAt f x < ⊤ := by
  let K := Y.residueField (f x)
  let L := X.residueField x
  letI := Scheme.Hom.residueFieldAlgebra f x
  letI : Algebra.EssFiniteType K L :=
    (AlgebraicGeometry.LocallyOfFiniteType.stalkMap f x).residueFieldMap
  let s := Algebra.EssFiniteType.finset K L
  letI : Algebra.IsAlgebraic (Algebra.adjoin K (s : Set L)) L :=
    IsLocalization.isAlgebraic _ (Algebra.EssFiniteType.submonoid K L)
  apply Cardinal.toENat_lt_top.mpr
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (s : Set L)).trans_lt
    (Cardinal.lt_aleph0_of_finite _)

set_option backward.isDefEq.respectTransparency false in
private theorem scheme_residueFieldTrdegAt_comp_eq_of_locallyQuasiFinite
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [AlgebraicGeometry.LocallyQuasiFinite f] (x : X) :
    Scheme.Hom.residueFieldTrdegAt (f ≫ g) x =
      Scheme.Hom.residueFieldTrdegAt g (f x) := by
  letI := Scheme.Hom.residueFieldAlgebra f x
  letI := Scheme.Hom.residueFieldAlgebra g (f x)
  letI : Algebra (Z.residueField (g (f x))) (X.residueField x) :=
    Scheme.Hom.residueFieldAlgebra (f ≫ g) x
  letI : IsScalarTower (Z.residueField (g (f x))) (Y.residueField (f x))
      (X.residueField x) := IsScalarTower.of_algebraMap_eq (by
    intro r
    change ((f ≫ g).residueFieldMap x).hom r =
      (f.residueFieldMap x).hom ((g.residueFieldMap (f x)).hom r)
    rw [Scheme.residueFieldMap_comp]
    rfl)
  letI := (f.quasiFiniteAt x).moduleFinite_residueField
  apply congrArg Cardinal.toNat
  change Algebra.trdeg (Z.residueField (g (f x))) (X.residueField x) =
    Algebra.trdeg (Z.residueField (g (f x))) (Y.residueField (f x))
  have ht := trdeg_add_eq (Z.residueField (g (f x))) (Y.residueField (f x))
    (A := X.residueField x)
  simpa only [trdeg_eq_zero, add_zero] using ht.symm

/-- The transcendence degree of a point `x` of `X` over its image under a morphism
`f : X ⟶ Y` of algebraic spaces, as the supremum of scheme-level residue-field
transcendence degrees along étale scheme squares through `x`. -/
noncomputable def residueFieldTranscendenceDegreeAt {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (x : Points X) : ℕ∞ :=
  ⨆ (U : Over S) (V : Over S) (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y) (h : U ⟶ V)
    (u : U.left) (ha : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf b)
    (commutes : a ≫ f = ofOverMap h ≫ b) (point_eq : Points.mapOfOver a u = x),
    Scheme.Hom.residueFieldTranscendenceDegreeAt h.left u

/-- The residue-field transcendence degree of `f` at `x` equals the scheme-level
residue-field transcendence degree of the top arrow of any étale scheme square
through `x`. -/
theorem residueFieldTranscendenceDegreeAt_eq {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) {U V : Over S} (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y) (h : U ⟶ V)
    (ha : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = ofOverMap h ≫ b) (u : U.left) {x : Points X}
    (hx : Points.mapOfOver a u = x) :
    residueFieldTranscendenceDegreeAt f x = Scheme.Hom.residueFieldTranscendenceDegreeAt h.left u := by
  have hr : forallEtaleSquareAt
      (Scheme.Germ.MorphismProperty.residueFieldTrdegEq
        (Scheme.Hom.residueFieldTranscendenceDegreeAt h.left u)) f x := by
    apply (forallEtaleSquareAt_iff_existsEtaleSquareAt
      (Scheme.Germ.MorphismProperty.residueFieldTrdegEq_isEtaleLocal _) f x).mpr
    exact ⟨U, V, a, b, h, u, ha, hb, w, hx, residueFieldTrdeg_ofOverGermHom h u⟩
  unfold residueFieldTranscendenceDegreeAt
  apply le_antisymm
  · refine iSup_le fun U' ↦ iSup_le fun V' ↦ iSup_le fun a' ↦ iSup_le fun b' ↦
      iSup_le fun h' ↦ iSup_le fun u' ↦ iSup_le fun ha' ↦ iSup_le fun hb' ↦
      iSup_le fun w' ↦ iSup_le fun hx' ↦ ?_
    have he := hr U' V' a' b' h' u' ha' hb' w' hx'
    change Scheme.Germ.Hom.residueFieldTrdeg (ofOverGermHom h' u') = _ at he
    rw [residueFieldTrdeg_ofOverGermHom] at he
    exact he.le
  · exact le_iSup_of_le U <| le_iSup_of_le V <| le_iSup_of_le a <|
      le_iSup_of_le b <| le_iSup_of_le h <| le_iSup_of_le u <|
      le_iSup_of_le ha <| le_iSup_of_le hb <| le_iSup_of_le w <|
      le_iSup_of_le hx le_rfl

/-- On a morphism of schemes over `S`, viewed as a morphism of algebraic spaces,
the residue-field transcendence degree recovers the scheme-level invariant. -/
theorem residueFieldTranscendenceDegreeAt_ofOverMap {S : Scheme.{u}} {U V : Over S}
    (h : U ⟶ V) (u : U.left) :
    residueFieldTranscendenceDegreeAt (ofOverMap h) (ofOver.pointsEquiv U u) =
      Scheme.Hom.residueFieldTranscendenceDegreeAt h.left u := by
  apply residueFieldTranscendenceDegreeAt_eq (ofOverMap h) (𝟙 _) (𝟙 _) h
    (ofOver_id_presheaf_etale U) (ofOver_id_presheaf_etale V)
    (by simp) u
  exact Points.map_id _

/-- Residue-field transcendence degree is finite for a locally finite type morphism. -/
theorem residueFieldTranscendenceDegreeAt_lt_top {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f] (x : Points X) :
    residueFieldTranscendenceDegreeAt f x < ⊤ := by
  have hQ : Scheme.Germ.MorphismProperty.IsEtaleLocal
      (⊤ : MorphismProperty Scheme.Germ.{u}) := by
    intro U' V' U V a h' h b _ _ _
    rfl
  obtain ⟨U, V, a, b, h, u, ha, hb, w, hx, _⟩ :=
    (forallEtaleSquareAt_iff_existsEtaleSquareAt hQ f x).mp
      (by intro U V a b h u ha hb w hx; trivial)
  letI : AlgebraicGeometry.LocallyOfFiniteType h.left :=
    LocallyOfFiniteType.of_etale a b h ha hb w
  rw [residueFieldTranscendenceDegreeAt_eq f a b h ha hb w u hx]
  exact scheme_residueFieldTranscendenceDegreeAt_lt_top h.left u

/-- The finite residue-field transcendence degree of a locally finite type morphism. -/
noncomputable def residueFieldTrdegAt {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [LocallyOfFiniteType f] (x : Points X) : ℕ :=
  (residueFieldTranscendenceDegreeAt f x).toNat

/-- The natural-valued finite degree recovers the general extended degree. -/
theorem residueFieldTrdegAt_coe {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [LocallyOfFiniteType f] (x : Points X) :
    (residueFieldTrdegAt f x : ℕ∞) = residueFieldTranscendenceDegreeAt f x := by
  exact ENat.coe_toNat (ne_top_of_lt (residueFieldTranscendenceDegreeAt_lt_top f x))

/-- The finite degree is computed on any étale scheme square through the point. -/
theorem residueFieldTrdegAt_eq {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [LocallyOfFiniteType f] {U V : Over S}
    (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y) (h : U ⟶ V)
    (ha : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = ofOverMap h ≫ b) (u : U.left) {x : Points X}
    (hx : Points.mapOfOver a u = x) :
    residueFieldTrdegAt f x = Scheme.Hom.residueFieldTrdegAt h.left u := by
  exact congrArg ENat.toNat (residueFieldTranscendenceDegreeAt_eq f a b h ha hb w u hx)

/-- On a locally finite type scheme morphism the finite degree is the scheme degree. -/
theorem residueFieldTrdegAt_ofOverMap {S : Scheme.{u}} {U V : Over S}
    (h : U ⟶ V) [LocallyOfFiniteType (ofOverMap h)] (u : U.left) :
    residueFieldTrdegAt (ofOverMap h) (ofOver.pointsEquiv U u) =
      Scheme.Hom.residueFieldTrdegAt h.left u := by
  exact congrArg ENat.toNat (residueFieldTranscendenceDegreeAt_ofOverMap h u)

namespace residueFieldTrdegAt

/-- Every point of the source of a morphism of algebraic spaces lies on an étale
scheme square over that morphism. -/
theorem exists_etaleSquare {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (x : Points X) :
    ∃ (U V : Over S) (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y) (h : U ⟶ V)
      (u : U.left),
      (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf a ∧
        (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf b ∧
          a ≫ f = ofOverMap h ≫ b ∧ Points.mapOfOver a u = x := by
  have hQ : Scheme.Germ.MorphismProperty.IsEtaleLocal
      (⊤ : MorphismProperty Scheme.Germ.{u}) := by
    intro U' V' U V a h' h b _ _ _
    rfl
  obtain ⟨U, V, a, b, h, u, ha, hb, w, hx, _⟩ :=
    (forallEtaleSquareAt_iff_existsEtaleSquareAt hQ f x).mp
      (by intro U V a b h u ha hb w hx; trivial)
  exact ⟨U, V, a, b, h, u, ha, hb, w, hx⟩

/-- A locally quasi-finite first morphism preserves the residue-field transcendence
degree over the image under a locally finite type second morphism. -/
@[stacks 06RX]
theorem comp_eq_of_locallyQuasiFinite
    {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z)
    [LocallyQuasiFinite f] [LocallyOfFiniteType g] (x : Points X) :
    residueFieldTrdegAt (f ≫ g) x = residueFieldTrdegAt g (Points.map f x) := by
  obtain ⟨W, c, hc, hcs⟩ := Z.atlas
  obtain ⟨V, k, b, hb, hbs, wg⟩ := exists_etale_atlas_lift g c hc hcs
  obtain ⟨U, h, a, ha, has, wf⟩ := exists_etale_atlas_lift f b hb hbs
  change ofOver W ⟶ Z at c
  change ofOver V ⟶ Y at b
  change ofOver U ⟶ X at a
  change b ≫ g = ofOverMap k ≫ c at wg
  change a ≫ f = ofOverMap h ≫ b at wf
  obtain ⟨u, hu⟩ := (Points.isOpenQuotientMap_mapOfOver a ha has).surjective x
  have hmap : ofOverMap (h ≫ k) = ofOverMap h ≫ ofOverMap k := yoneda.map_comp h k
  have wfg : a ≫ (f ≫ g) = ofOverMap (h ≫ k) ≫ c := by
    calc
      a ≫ (f ≫ g) = (a ≫ f) ≫ g := (Category.assoc _ _ _).symm
      _ = (ofOverMap h ≫ b) ≫ g := congrArg (fun m ↦ m ≫ g) wf
      _ = ofOverMap h ≫ (ofOverMap k ≫ c) := by rw [Category.assoc, wg]
      _ = ofOverMap (h ≫ k) ≫ c := by rw [hmap, Category.assoc]
  have hv : Points.mapOfOver b (h.left u) = Points.map f x := by
    change Points.map b ((ofOver.pointsEquiv V) (h.left u)) = _
    rw [ofOver.pointsEquiv_naturality, ← Points.map_comp, ← wf, Points.map_comp]
    exact congrArg (Points.map f) hu
  rw [residueFieldTrdegAt_eq (f ≫ g) a c (h ≫ k) ha hc wfg u hu,
    residueFieldTrdegAt_eq g b c k hb hc wg (h.left u) hv]
  letI : AlgebraicGeometry.LocallyQuasiFinite h.left :=
    LocallyQuasiFinite.of_etale a b h ha hb wf
  exact scheme_residueFieldTrdegAt_comp_eq_of_locallyQuasiFinite h.left k.left u

end residueFieldTrdegAt

open Scheme.Germ.MorphismProperty

/-- The residue-field transcendence degree of a source point over its image
equals the prescribed extended natural number `r`. -/
def ResidueFieldTrdegEqAt {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (r : ℕ∞) (x : Points X) : Prop :=
  residueFieldTranscendenceDegreeAt f x = r

/-- Residue-field transcendence degree `r` at `x` is the existence of an étale
scheme square through `x` whose induced germ morphism has residue-field
transcendence degree `r`. -/
theorem residueFieldTrdegEqAt_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (r : ℕ∞) (x : Points X) :
    ResidueFieldTrdegEqAt f r x ↔ existsEtaleSquareAt (residueFieldTrdegEq r) f x := by
  constructor
  · intro hr
    obtain ⟨U, V, a, b, h, u, ha, hb, w, hx⟩ := residueFieldTrdegAt.exists_etaleSquare f x
    refine ⟨U, V, a, b, h, u, ha, hb, w, hx, ?_⟩
    change Scheme.Germ.Hom.residueFieldTrdeg (ofOverGermHom h u) = r
    rw [residueFieldTrdeg_ofOverGermHom,
      ← residueFieldTranscendenceDegreeAt_eq f a b h ha hb w u hx]
    exact hr
  · rintro ⟨U, V, a, b, h, u, ha, hb, w, hx, hr⟩
    change Scheme.Germ.Hom.residueFieldTrdeg (ofOverGermHom h u) = r at hr
    rw [residueFieldTrdeg_ofOverGermHom] at hr
    exact (residueFieldTranscendenceDegreeAt_eq f a b h ha hb w u hx).trans hr

/-- Residue-field transcendence degree `r` at `x` holds if and only if every
étale scheme square through `x` has residue-field transcendence degree `r` on
the induced germ morphism. -/
theorem residueFieldTrdegEqAt_iff_forall {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (r : ℕ∞) (x : Points X) :
    ResidueFieldTrdegEqAt f r x ↔ forallEtaleSquareAt (residueFieldTrdegEq r) f x := by
  exact (residueFieldTrdegEqAt_iff f r x).trans
    (forallEtaleSquareAt_iff_existsEtaleSquareAt
      (residueFieldTrdegEq_isEtaleLocal r) f x).symm

namespace ResidueFieldTrdegEqAt

/-- An étale scheme square over `f` through `x` whose induced germ morphism has
residue-field transcendence degree `r` witnesses `ResidueFieldTrdegEqAt f r x`. -/
theorem of {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y} {r : ℕ∞}
    {x : Points X} {U V : Over S} (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y)
    (h : U ⟶ V) (u : U.left)
    (ha : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = ofOverMap h ≫ b) (hx : Points.mapOfOver a u = x)
    (hr : residueFieldTrdegEq r (ofOverGermHom h u)) :
    ResidueFieldTrdegEqAt f r x := by
  exact (residueFieldTrdegEqAt_iff f r x).mpr
    ⟨U, V, a, b, h, u, ha, hb, w, hx, hr⟩

/-- If the residue-field transcendence degree of `x / f(x)` is `r`, then the
induced germ morphism of any étale scheme square through `x` has residue-field
transcendence degree `r`. -/
theorem apply {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y} {r : ℕ∞}
    {x : Points X} (hf : ResidueFieldTrdegEqAt f r x) {U V : Over S}
    (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y) (h : U ⟶ V) (u : U.left)
    (ha : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = ofOverMap h ≫ b) (hx : Points.mapOfOver a u = x) :
    residueFieldTrdegEq r (ofOverGermHom h u) := by
  exact (residueFieldTrdegEqAt_iff_forall f r x).mp hf U V a b h u ha hb w hx

end ResidueFieldTrdegEqAt

/-- Given one étale scheme square over `f` through `x`, the residue-field
transcendence degree of `x / f(x)` is `r` if and only if the induced germ
morphism has residue-field transcendence degree `r`. -/
theorem residueFieldTrdegEqAt_iff_of_etale {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} {f : X ⟶ Y} {r : ℕ∞} {x : Points X}
    {U V : Over S} (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y) (h : U ⟶ V)
    (u : U.left)
    (ha : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = ofOverMap h ≫ b) (hx : Points.mapOfOver a u = x) :
    ResidueFieldTrdegEqAt f r x ↔ residueFieldTrdegEq r (ofOverGermHom h u) := by
  exact ⟨fun hf ↦ hf.apply a b h u ha hb w hx,
    fun hr ↦ ResidueFieldTrdegEqAt.of a b h u ha hb w hx hr⟩

/-- On a morphism of schemes over `S`, viewed as a morphism of algebraic spaces,
the residue-field transcendence degree at the image of `u` is `r` if and only
if the induced germ morphism has residue-field transcendence degree `r`. -/
theorem residueFieldTrdegEqAt_ofOverMap_iff {S : Scheme.{u}} {U V : Over S}
    (h : U ⟶ V) (r : ℕ∞) (u : U.left) :
    ResidueFieldTrdegEqAt (ofOverMap h) r (ofOver.pointsEquiv U u) ↔
      residueFieldTrdegEq r (ofOverGermHom h u) := by
  change residueFieldTranscendenceDegreeAt (ofOverMap h) (ofOver.pointsEquiv U u) = r ↔
    Scheme.Germ.Hom.residueFieldTrdeg (ofOverGermHom h u) = r
  rw [residueFieldTranscendenceDegreeAt_ofOverMap, residueFieldTrdeg_ofOverGermHom]

end AlgebraicGeometry.AlgebraicSpace
