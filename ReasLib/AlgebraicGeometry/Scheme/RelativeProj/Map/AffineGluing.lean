module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Map.AffineConstruction
public import Mathlib.AlgebraicGeometry.Gluing

/-!
# Overlaps of the affine section constructions

The overlaps here are opens of the actual source, not presumed affine opens of
its base. The scheme part of the descent datum is provided in the exact form
accepted by `Scheme.Cover.glueMorphisms`. Integral twists are transported to this cover and glued by the sheaf limit
construction in `AffineConstruction.TwistGluing`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.RelativeProjMap.AffineGluing

open AffineConstruction

attribute [local instance] nonnegativeAlgebra_isCommutative

variable {S X Y : Scheme.{u}} {pX : X ⟶ S} {pY : Y ⟶ S}
variable (P : Scheme.Hom.RelativeProjPresentation pX)
    (Q : Scheme.Hom.RelativeProjPresentation pY) (φ : P.algebra ⟶ Q.algebra)

/-- Equality of the natural domains over a common base restriction. Neither
`W ∩ V` nor its inverse image is assumed affine. -/
theorem domain_overlap (W V : S.affineOpens) :
    localDomainInSource P Q φ W ⊓ (pY ⁻¹ᵁ V.1) =
      localDomainInSource P Q φ V ⊓ (pY ⁻¹ᵁ W.1) := by
  sorry

/-- For a smaller affine open, the local natural domain is precisely the
restriction of the larger one. -/
theorem domain_restriction (W U : S.affineOpens) (h : U.1 ≤ W.1) :
    localDomainInSource P Q φ U =
      localDomainInSource P Q φ W ⊓ (pY ⁻¹ᵁ U.1) := by
  rw [domain_overlap P Q φ W U]
  exact (inf_eq_left.mpr ((localDomainInSource_le P Q φ U).trans
    (show pY ⁻¹ᵁ U.1 ≤ pY ⁻¹ᵁ W.1 from fun _ hx ↦ h hx))).symm

/-- Equality on every common restriction, including nonaffine intersections.
The maps in this statement are the specified section constructions, rather than
a compatible family supplied by a caller. -/
theorem map_on_common_restriction (W V : S.affineOpens) {T : Scheme.{u}}
    (a : T ⟶ (localDomainInSource P Q φ W).toScheme)
    (b : T ⟶ (localDomainInSource P Q φ V).toScheme)
    (h : a ≫ (localDomainInSource P Q φ W).ι =
      b ≫ (localDomainInSource P Q φ V).ι) :
    a ≫ localMapInSource P Q φ W = b ≫ localMapInSource P Q φ V := by
  sorry

/-- The actual open intersection of two source domains. -/
abbrev overlap (W V : S.affineOpens) : Y.Opens :=
  localDomainInSource P Q φ W ⊓ localDomainInSource P Q φ V

/-- Restriction to the first chart of an overlap. -/
def overlapLeft (W V : S.affineOpens) :
    (overlap P Q φ W V).toScheme ⟶ (localDomainInSource P Q φ W).toScheme :=
  Y.homOfLE inf_le_left

/-- Restriction to the second chart of an overlap. -/
def overlapRight (W V : S.affineOpens) :
    (overlap P Q φ W V).toScheme ⟶ (localDomainInSource P Q φ V).toScheme :=
  Y.homOfLE inf_le_right

/-- The scheme maps agree on their full open intersection. -/
theorem overlap_map (W V : S.affineOpens) :
    overlapLeft P Q φ W V ≫ localMapInSource P Q φ W =
      overlapRight P Q φ W V ≫ localMapInSource P Q φ V := by
  apply map_on_common_restriction
  simp [overlapLeft, overlapRight]

/-- Triple intersections use the ordinary lattice of opens of the source. -/
abbrev tripleOverlap (W V U : S.affineOpens) : Y.Opens :=
  overlap P Q φ W V ⊓ localDomainInSource P Q φ U

/-- The two restriction paths from a triple intersection into its first chart
coincide. This is the scheme restriction cocycle, without an affineness premise. -/
theorem triple_cocycle (W V U : S.affineOpens) :
    Y.homOfLE (show tripleOverlap P Q φ W V U ≤ overlap P Q φ W V
      from inf_le_left) ≫ overlapLeft P Q φ W V =
    Y.homOfLE (show tripleOverlap P Q φ W V U ≤ overlap P Q φ W U
      from le_inf (inf_le_left.trans inf_le_left) inf_le_right) ≫
        overlapLeft P Q φ W U := by
  simp [overlapLeft]

/-- The comparisons of maps on triple overlaps are transitive. -/
theorem triple_map (W V U : S.affineOpens) {T : Scheme.{u}}
    (a : T ⟶ (localDomainInSource P Q φ W).toScheme)
    (b : T ⟶ (localDomainInSource P Q φ V).toScheme)
    (c : T ⟶ (localDomainInSource P Q φ U).toScheme)
    (hab : a ≫ (localDomainInSource P Q φ W).ι =
      b ≫ (localDomainInSource P Q φ V).ι)
    (hbc : b ≫ (localDomainInSource P Q φ V).ι =
      c ≫ (localDomainInSource P Q φ U).ι) :
    a ≫ localMapInSource P Q φ W = c ≫ localMapInSource P Q φ U :=
  (map_on_common_restriction P Q φ W V a b hab).trans
    (map_on_common_restriction P Q φ V U b c hbc)

/-- A standard scheme open cover of the union of the specified local domains. -/
def domainCover : (⨆ W : S.affineOpens, localDomainInSource P Q φ W).toScheme.OpenCover :=
  Scheme.Opens.iSupOpenCover (localDomainInSource P Q φ)

/-- The pairwise law in precisely the pullback form required by standard scheme
gluing. Pullbacks represent arbitrary intersections; no affine-intersection
hypothesis, or caller-provided compatibility family, is used. -/
theorem domainCover_compatible (W V : S.affineOpens) :
    pullback.fst ((domainCover P Q φ).f W) ((domainCover P Q φ).f V) ≫
        localMapInSource P Q φ W =
      pullback.snd ((domainCover P Q φ).f W) ((domainCover P Q φ).f V) ≫
        localMapInSource P Q φ V := by
  apply map_on_common_restriction
  simpa [domainCover, Scheme.Opens.iSupOpenCover, Category.assoc] using
    congrArg (fun f ↦ f ≫ (⨆ W : S.affineOpens, localDomainInSource P Q φ W).ι)
      (pullback.condition (f := (domainCover P Q φ).f W)
        (g := (domainCover P Q φ).f V))

/-! ### Integral twists on arbitrary overlaps

The following transport is the module analogue of `overlapLeft`.  It is
written with the standard pullback comparison isomorphisms, so its codomain is
the twist restricted to the actual open `U`; no affine hypothesis on `U` is
present.  In particular, the construction does not choose an inverse or a
module comparison.
-/

set_option maxHeartbeats 800000 in
def restrictLocalTheta (W : S.affineOpens) (U : Y.Opens)
    (h : U ≤ localDomainInSource P Q φ W) (n : ℤ) :
    (Scheme.Modules.pullback
      (Y.homOfLE h ≫ localMapInSource P Q φ W)).obj (P.twist n) ⟶
      (Q.twist n).restrict U.ι :=
  let j : U.toScheme ⟶ (localDomainInSource P Q φ W).toScheme := Y.homOfLE h
  (Scheme.Modules.pullbackComp j (localMapInSource P Q φ W)).inv.app _ ≫
    (Scheme.Modules.pullback j).map (localThetaInSource P Q φ W n) ≫
    (Scheme.Modules.pullback j).map
      ((Scheme.Modules.restrictFunctorIsoPullback
        (localDomainInSource P Q φ W).ι).hom.app (Q.twist n)) ≫
    (Scheme.Modules.pullbackComp j (localDomainInSource P Q φ W).ι).hom.app _ ≫
    (Scheme.Modules.pullbackCongr (Scheme.homOfLE_ι Y h)).hom.app _ ≫
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app (Q.twist n)

abbrev overlapThetaLeft (W V : S.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullback
      (overlapLeft P Q φ W V ≫ localMapInSource P Q φ W)).obj (P.twist n) ⟶
      (Q.twist n).restrict (overlap P Q φ W V).ι :=
  restrictLocalTheta P Q φ W (overlap P Q φ W V)
    inf_le_left n

abbrev overlapThetaRight (W V : S.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullback
      (overlapRight P Q φ W V ≫ localMapInSource P Q φ V)).obj (P.twist n) ⟶
      (Q.twist n).restrict (overlap P Q φ W V).ι :=
  restrictLocalTheta P Q φ V (overlap P Q φ W V)
    inf_le_right n

/- The common-map equality is exposed as a named proposition.  Its proof is
  the remaining local calculation from the section-map restriction formula;
  keeping it named makes the obligation visible to downstream gluing code. -/
theorem overlapTheta_compatible (W V : S.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullbackCongr (overlap_map P Q φ W V)).hom.app (P.twist n) ≫
        overlapThetaRight P Q φ W V n = overlapThetaLeft P Q φ W V n := by
  sorry

abbrev tripleTheta (W V U : S.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullback
      (Y.homOfLE (show tripleOverlap P Q φ W V U ≤
        localDomainInSource P Q φ W from
        (inf_le_left.trans inf_le_left)) ≫ localMapInSource P Q φ W)).obj
        (P.twist n) ⟶
      (Q.twist n).restrict (tripleOverlap P Q φ W V U).ι :=
  restrictLocalTheta P Q φ W (tripleOverlap P Q φ W V U)
    (inf_le_left.trans inf_le_left) n

theorem triple_map_eq (W V U : S.affineOpens) :
    Y.homOfLE (show tripleOverlap P Q φ W V U ≤
      localDomainInSource P Q φ W from inf_le_left.trans inf_le_left) ≫
        localMapInSource P Q φ W =
    Y.homOfLE (show tripleOverlap P Q φ W V U ≤
      localDomainInSource P Q φ V from inf_le_left.trans inf_le_right) ≫
        localMapInSource P Q φ V := by
  apply map_on_common_restriction
  simp

/-! The triple-overlap equation is stated after the canonical pullback
identifications.  This is the exact module cocycle datum consumed by the
standard sheaf descent interface. -/
theorem tripleTheta_cocycle (W V U : S.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullbackCongr (triple_map_eq P Q φ W V U)).hom.app (P.twist n) ≫
      restrictLocalTheta P Q φ V (tripleOverlap P Q φ W V U)
        (inf_le_left.trans inf_le_right) n =
    tripleTheta P Q φ W V U n := by
  sorry


/-- The natural global domain is the union of the specified local domains. -/
def gluedDomain : Y.Opens := ⨆ W : S.affineOpens, localDomainInSource P Q φ W

/-- Glue the actual local scheme morphisms on their open cover. -/
def gluedMap : (gluedDomain P Q φ).toScheme ⟶ X :=
  (domainCover P Q φ).glueMorphisms (localMapInSource P Q φ)
    (domainCover_compatible P Q φ)

@[reassoc]
theorem gluedMap_local (W : S.affineOpens) :
    (domainCover P Q φ).f W ≫ gluedMap P Q φ = localMapInSource P Q φ W :=
  (domainCover P Q φ).ι_glueMorphisms _ _ W

/-- The local scheme morphisms determine their glued map uniquely. -/
theorem gluedMap_unique (f : (gluedDomain P Q φ).toScheme ⟶ X)
    (hf : ∀ W : S.affineOpens,
      (domainCover P Q φ).f W ≫ f = localMapInSource P Q φ W) :
    f = gluedMap P Q φ := by
  apply (domainCover P Q φ).hom_ext
  intro W
  exact (hf W).trans (gluedMap_local P Q φ W).symm

/-- The glued morphism is over the original base. -/
theorem gluedMap_over_base :
    gluedMap P Q φ ≫ pX = (gluedDomain P Q φ).ι ≫ pY := by
  apply (domainCover P Q φ).hom_ext
  intro W
  rw [← Category.assoc, gluedMap_local, localMapInSource_over_base]
  simp [domainCover, gluedDomain, Scheme.Opens.iSupOpenCover, Category.assoc]

/-- Restriction of the union to an affine base open recovers its local domain. -/
theorem gluedDomain_restriction (W : S.affineOpens) :
    gluedDomain P Q φ ⊓ (pY ⁻¹ᵁ W.1) = localDomainInSource P Q φ W := by
  apply le_antisymm
  · intro y hy
    obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp hy.1
    have hy' : y ∈ localDomainInSource P Q φ V ⊓ (pY ⁻¹ᵁ W.1) := ⟨hV, hy.2⟩
    rw [domain_overlap P Q φ V W] at hy'
    exact hy'.1
  · exact le_inf (le_iSup _ W) (localDomainInSource_le P Q φ W)

/-- Transport the prescribed local theta to the restriction of the two global modules.
All comparisons are canonical pullback and open-restriction comparisons. -/
def gluedThetaLocal (W : S.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullback ((domainCover P Q φ).f W)).obj
        ((Scheme.Modules.pullback (gluedMap P Q φ)).obj (P.twist n)) ⟶
      ((Q.twist n).restrict (gluedDomain P Q φ).ι).restrict ((domainCover P Q φ).f W) :=
  let j := (domainCover P Q φ).f W
  (Scheme.Modules.pullbackComp j (gluedMap P Q φ)).hom.app _ ≫
    (Scheme.Modules.pullbackCongr (gluedMap_local P Q φ W)).hom.app _ ≫
    localThetaInSource P Q φ W n ≫
    (Scheme.Modules.restrictFunctorIsoPullback (localDomainInSource P Q φ W).ι).hom.app _ ≫
    (Scheme.Modules.pullbackCongr
      (Scheme.homOfLE_ι Y (le_iSup (localDomainInSource P Q φ) W))).inv.app _ ≫
    (Scheme.Modules.pullbackComp j (gluedDomain P Q φ).ι).inv.app _ ≫
    (Scheme.Modules.pullback j).map
      ((Scheme.Modules.restrictFunctorIsoPullback (gluedDomain P Q φ).ι).inv.app _) ≫
    (Scheme.Modules.restrictFunctorIsoPullback j).inv.app _

/-- The overlap law, expressed in the section form consumed by `TwistGluing.hom`.
It follows from `overlapTheta_compatible` by the canonical pullback comparisons. -/
theorem gluedThetaLocal_compatible_of_overlap (n : ℤ)
    (h : ∀ W V : S.affineOpens,
      (Scheme.Modules.pullbackCongr (overlap_map P Q φ W V)).hom.app (P.twist n) ≫
        overlapThetaRight P Q φ W V n = overlapThetaLeft P Q φ W V n)
    (U : (gluedDomain P Q φ).toScheme.Opens) (W V : S.affineOpens) :
    TwistGluing.localApp (domainCover P Q φ) _ _
        (fun W ↦ gluedThetaLocal P Q φ W n) U W ≫
      ((Q.twist n).restrict (gluedDomain P Q φ).ι).presheaf.map
        (homOfLE (show TwistGluing.localOpen (domainCover P Q φ) U W ⊓
          TwistGluing.localOpen (domainCover P Q φ) U V ≤
          TwistGluing.localOpen (domainCover P Q φ) U W from inf_le_left)).op =
    TwistGluing.localApp (domainCover P Q φ) _ _
        (fun W ↦ gluedThetaLocal P Q φ W n) U V ≫
      ((Q.twist n).restrict (gluedDomain P Q φ).ι).presheaf.map
        (homOfLE (show TwistGluing.localOpen (domainCover P Q φ) U W ⊓
          TwistGluing.localOpen (domainCover P Q φ) U V ≤
          TwistGluing.localOpen (domainCover P Q φ) U V from inf_le_right)).op := by
  sorry

/-- Apply the transport law to the already specified overlap compatibility. -/
theorem gluedThetaLocal_compatible (n : ℤ)
    (U : (gluedDomain P Q φ).toScheme.Opens) (W V : S.affineOpens) :
    TwistGluing.localApp (domainCover P Q φ) _ _
        (fun W ↦ gluedThetaLocal P Q φ W n) U W ≫
      ((Q.twist n).restrict (gluedDomain P Q φ).ι).presheaf.map
        (homOfLE (show TwistGluing.localOpen (domainCover P Q φ) U W ⊓
          TwistGluing.localOpen (domainCover P Q φ) U V ≤
          TwistGluing.localOpen (domainCover P Q φ) U W from inf_le_left)).op =
    TwistGluing.localApp (domainCover P Q φ) _ _
        (fun W ↦ gluedThetaLocal P Q φ W n) U V ≫
      ((Q.twist n).restrict (gluedDomain P Q φ).ι).presheaf.map
        (homOfLE (show TwistGluing.localOpen (domainCover P Q φ) U W ⊓
          TwistGluing.localOpen (domainCover P Q φ) U V ≤
          TwistGluing.localOpen (domainCover P Q φ) U V from inf_le_right)).op :=
  gluedThetaLocal_compatible_of_overlap P Q φ n
    (fun W V ↦ overlapTheta_compatible P Q φ W V n) U W V

/-- Glue every integral theta using the target module's sheaf limit. -/
def gluedTheta (n : ℤ) :
    (Scheme.Modules.pullback (gluedMap P Q φ)).obj (P.twist n) ⟶
      (Q.twist n).restrict (gluedDomain P Q φ).ι :=
  TwistGluing.hom (domainCover P Q φ) _ _
    (fun W ↦ gluedThetaLocal P Q φ W n) (gluedThetaLocal_compatible P Q φ n)

/-- The glued theta restricts to the prescribed local theta in all integral degrees. -/
theorem gluedTheta_local (W : S.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullback ((domainCover P Q φ).f W)).map (gluedTheta P Q φ n) ≫
      (Scheme.Modules.restrictFunctorIsoPullback ((domainCover P Q φ).f W)).inv.app _ =
        gluedThetaLocal P Q φ W n :=
  TwistGluing.hom_local (domainCover P Q φ) _ _
    (fun W ↦ gluedThetaLocal P Q φ W n) (gluedThetaLocal_compatible P Q φ n) W

/-- The fixed global producer: union of domains, glued scheme map, and glued integral twists. -/
def gluedRelativeProjMap : RelativeProjMap P Q φ where
  domain := gluedDomain P Q φ
  map := gluedMap P Q φ
  map_over_base := gluedMap_over_base P Q φ
  theta := gluedTheta P Q φ

/-- Every specified local domain lies in the domain of the explicit producer. -/
theorem localDomain_le_gluedRelativeProjMap (W : S.affineOpens) :
    localDomainInSource P Q φ W ≤ (gluedRelativeProjMap P Q φ).domain :=
  le_iSup (localDomainInSource P Q φ) W

/-- Restrict a partial triple to a specified subopen of its domain. -/
def restrictToOpen (r : RelativeProjMap P Q φ) (U : Y.Opens) (h : U ≤ r.domain) :
    RelativeProjMap P Q φ where
  domain := U
  map := Y.homOfLE h ≫ r.map
  map_over_base := by
    rw [Category.assoc, r.map_over_base, ← Category.assoc, Scheme.homOfLE_ι]
  theta n :=
    (Scheme.Modules.pullbackComp (Y.homOfLE h) r.map).inv.app _ ≫
      (Scheme.Modules.pullback (Y.homOfLE h)).map (r.theta n) ≫
      (Scheme.Modules.pullback (Y.homOfLE h)).map
        ((Scheme.Modules.restrictFunctorIsoPullback r.domain.ι).hom.app _) ≫
      (Scheme.Modules.pullbackComp (Y.homOfLE h) r.domain.ι).hom.app _ ≫
      (Scheme.Modules.pullbackCongr (Scheme.homOfLE_ι Y h)).hom.app _ ≫
      (Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app _

/-- Restrict all three components over an affine base open. The domain stays
an open of the original source; no absolute models or comparison maps are chosen.
This is definitionally the restriction used by the downstream affine facade. -/
def restrictToBase (r : RelativeProjMap P Q φ) (W : S.affineOpens) :
    RelativeProjMap P Q φ :=
  restrictToOpen P Q φ r (r.domain ⊓ (pY ⁻¹ᵁ W.1)) inf_le_left

/-- Restriction along a specified open-domain inclusion. Its commutation with the
source inclusion determines the map uniquely; no comparison is chosen. -/
def restrictAlong (r : RelativeProjMap P Q φ) (U : Y.Opens)
    (j : U.toScheme ⟶ r.domain.toScheme) (hj : j ≫ r.domain.ι = U.ι) :
    RelativeProjMap P Q φ where
  domain := U
  map := j ≫ r.map
  map_over_base := by
    rw [Category.assoc, r.map_over_base, ← Category.assoc, hj]
  theta n :=
    (Scheme.Modules.pullbackComp j r.map).inv.app _ ≫
      (Scheme.Modules.pullback j).map (r.theta n) ≫
      (Scheme.Modules.pullback j).map
        ((Scheme.Modules.restrictFunctorIsoPullback r.domain.ι).hom.app _) ≫
      (Scheme.Modules.pullbackComp j r.domain.ι).hom.app _ ≫
      (Scheme.Modules.pullbackCongr hj).hom.app _ ≫
      (Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app _

/-- An inclusion over the original source is the canonical open inclusion. -/
theorem restrictToOpen_eq_restrictAlong (r : RelativeProjMap P Q φ) (U : Y.Opens)
    (h : U ≤ r.domain) (j : U.toScheme ⟶ r.domain.toScheme)
    (hj : j ≫ r.domain.ι = U.ι) :
    restrictToOpen P Q φ r U h = restrictAlong P Q φ r U j hj := by
  have he : j = Y.homOfLE h := by
    apply (cancel_mono r.domain.ι).mp
    rw [hj, Scheme.homOfLE_ι]
  subst j
  rfl

/-- Componentwise equality after the canonical pullback comparison for the equality
of the specified scheme maps. -/
theorem restrictAlong_eq_mk (r : RelativeProjMap P Q φ) (U : Y.Opens)
    (j : U.toScheme ⟶ r.domain.toScheme) (hj : j ≫ r.domain.ι = U.ι)
    (f : U.toScheme ⟶ X) (hf : f ≫ pX = U.ι ≫ pY)
    (t : ∀ n : ℤ, (Scheme.Modules.pullback f).obj (P.twist n) ⟶
      (Q.twist n).restrict U.ι)
    (hmap : j ≫ r.map = f)
    (ht : ∀ n : ℤ, (restrictAlong P Q φ r U j hj).theta n =
      (Scheme.Modules.pullbackCongr hmap).hom.app (P.twist n) ≫ t n) :
    restrictAlong P Q φ r U j hj = ⟨U, f, hf, t⟩ := by
  simp only [restrictAlong, RelativeProjMap.mk.injEq, true_and]
  refine ⟨heq_of_eq hmap, ?_⟩
  apply Function.hfunext rfl
  intro n m hnm
  cases eq_of_heq hnm
  apply (heq_of_eq (ht n)).trans
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app]
  exact eqToHom_comp_heq _ _

/-- Local equality means equality with the fixed section construction, including
every integral theta.  Arbitrary twist comparison isomorphisms are not a criterion. -/
def HasCanonicalRestrictions (r : RelativeProjMap P Q φ) : Prop :=
  ∀ W : S.affineOpens, restrictToBase P Q φ r W = localTriple P Q φ W

/-- The absolute scheme map is determined by its homogeneous-localization formulas.
This uses the existing Proj uniqueness theorem on all positive homogeneous basic opens. -/
theorem sectionMap_unique (W : S.affineOpens)
    (f : (sectionDomain P Q φ W).toScheme ⟶
      NatAffineOpenSectionProj.localProj (nonnegativeAlgebra P) W.1)
    (hf : ∀ {a : sectionRing P W.1} {d : ℕ} (hd : 0 < d)
      (ha : a ∈ sectionGrading P W.1 d),
      (Proj.basicOpenIsoSpec (sectionGrading Q W.1)
        (gradedSectionMap P Q φ W.1 a) ((gradedSectionMap P Q φ W.1).map_mem ha) hd).inv ≫
        (Proj (sectionGrading Q W.1)).homOfLE
          (basicOpen_le_projMapDomain (gradedSectionMap P Q φ W.1) hd ha) ≫ f =
        Spec.map (CommRingCat.ofHom (sectionFractionMap P Q φ W a)) ≫
          Proj.awayι (sectionGrading P W.1) a ha hd) :
    f = sectionSchemeMap P Q φ W :=
  projMapMap_unique (gradedSectionMap P Q φ W.1) f hf

/-- Homogeneous-localization formulas in the specified section coordinates determine
the global scheme map. The coordinate maps use the fixed section comparisons. -/
theorem gluedMap_unique_of_sectionCharts (f : (gluedDomain P Q φ).toScheme ⟶ X)
    (g : ∀ W : S.affineOpens, (sectionDomain P Q φ W).toScheme ⟶
      NatAffineOpenSectionProj.localProj (nonnegativeAlgebra P) W.1)
    (hcoords : ∀ W : S.affineOpens, (domainCover P Q φ).f W ≫ f =
      (((pY ⁻¹ᵁ W.1).ι).isoImage (localDomain P Q φ W)).inv ≫
        localDomainMap P Q φ W ≫ g W ≫ sectionToSource P W)
    (hbasic : ∀ (W : S.affineOpens) {a : sectionRing P W.1} {d : ℕ}
      (hd : 0 < d) (ha : a ∈ sectionGrading P W.1 d),
      (Proj.basicOpenIsoSpec (sectionGrading Q W.1)
        (gradedSectionMap P Q φ W.1 a) ((gradedSectionMap P Q φ W.1).map_mem ha) hd).inv ≫
        (Proj (sectionGrading Q W.1)).homOfLE
          (basicOpen_le_projMapDomain (gradedSectionMap P Q φ W.1) hd ha) ≫ g W =
        Spec.map (CommRingCat.ofHom (sectionFractionMap P Q φ W a)) ≫
          Proj.awayι (sectionGrading P W.1) a ha hd) :
    f = gluedMap P Q φ := by
  apply gluedMap_unique P Q φ
  intro W
  rw [hcoords W, sectionMap_unique P Q φ W (g W) (hbasic W)]
  simpa only [localMapInSource, Category.assoc] using
    congrArg (fun k ↦ (((pY ⁻¹ᵁ W.1).ι).isoImage (localDomain P Q φ W)).inv ≫ k)
      (localTargetMap_eq P Q φ W).symm

/-- Every open of the source is covered by its restrictions to affine base opens.
The index set and all maps are specified; only the covering law is a proposition. -/
def baseRestrictionCover (D : Y.Opens) : D.toScheme.OpenCover :=
  Scheme.Cover.mkOfCovers S.affineOpens
    (fun W ↦ (D ⊓ (pY ⁻¹ᵁ W.1)).toScheme)
    (fun _ ↦ Y.homOfLE inf_le_left)
    (fun x ↦ by
      obtain ⟨W, hW⟩ := TopologicalSpace.Opens.mem_iSup.mp
        (show pY (D.ι x) ∈ (⨆ W : S.affineOpens, W.1) by
          rw [iSup_affineOpens_eq_top]
          trivial)
      exact ⟨W, ⟨x.1, x.2, hW⟩, by
        apply Subtype.ext
        exact Scheme.homOfLE_apply _ _⟩)
    (fun _ ↦ inferInstance)

/-- The domain is determined by its intersections with inverse images of affine base opens. -/
theorem domain_eq_of_restrictToBase_eq {r r' : RelativeProjMap P Q φ}
    (h : ∀ W : S.affineOpens, restrictToBase P Q φ r W = restrictToBase P Q φ r' W) :
    r.domain = r'.domain := by
  ext y
  obtain ⟨W, hW⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show pY y ∈ (⨆ W : S.affineOpens, W.1) by
      rw [iSup_affineOpens_eq_top]
      trivial)
  have hd := congrArg RelativeProjMap.domain (h W)
  change r.domain ⊓ (pY ⁻¹ᵁ W.1) = r'.domain ⊓ (pY ⁻¹ᵁ W.1) at hd
  constructor
  · intro hy
    have hx : y ∈ r.domain ⊓ (pY ⁻¹ᵁ W.1) := ⟨hy, hW⟩
    rw [hd] at hx
    exact hx.1
  · intro hy
    have hx : y ∈ r'.domain ⊓ (pY ⁻¹ᵁ W.1) := ⟨hy, hW⟩
    rw [← hd] at hx
    exact hx.1

/-- Extensionality on the affine opens of the base, for the domain, scheme map,
and every integral module map.  No compatibility witnesses are selected as data. -/
theorem restrictToBase_ext {r r' : RelativeProjMap P Q φ}
    (h : ∀ W : S.affineOpens, restrictToBase P Q φ r W = restrictToBase P Q φ r' W) :
    r = r' := by
  have hd := domain_eq_of_restrictToBase_eq P Q φ h
  cases r with
  | mk D f hf theta =>
    cases r' with
    | mk D' f' hf' theta' =>
      dsimp only at hd
      subst D'
      have hm : f = f' := by
        apply (baseRestrictionCover (pY := pY) D).hom_ext
        intro W
        have hw := h W
        simp only [restrictToBase, restrictToOpen, RelativeProjMap.mk.injEq] at hw
        exact eq_of_heq hw.2.1
      subst f'
      have ht : theta = theta' := by
        funext n
        apply TwistGluing.hom_ext (baseRestrictionCover (pY := pY) D)
        intro W
        have hw := h W
        simp only [restrictToBase, restrictToOpen, RelativeProjMap.mk.injEq] at hw
        have hn := congrFun (eq_of_heq hw.2.2) n
        change (Scheme.Modules.pullback
          (Y.homOfLE (show D ⊓ (pY ⁻¹ᵁ W.1) ≤ D from inf_le_left))).map (theta n) =
            (Scheme.Modules.pullback
              (Y.homOfLE (show D ⊓ (pY ⁻¹ᵁ W.1) ≤ D from inf_le_left))).map (theta' n)
        simpa only [← Category.assoc, cancel_mono, cancel_epi] using hn
      cases ht
      rfl

/-- The union, scheme gluing, and module gluing recover the specified local triple.
The domain component is `gluedDomain_restriction`, the map component is
`gluedMap_local`, and the module component is `gluedTheta_local`. -/
theorem gluedRelativeProjMap_restrictToBase (W : S.affineOpens) :
    restrictToBase P Q φ (gluedRelativeProjMap P Q φ) W = localTriple P Q φ W := by
  let j : (localDomainInSource P Q φ W).toScheme ⟶
      (gluedRelativeProjMap P Q φ).domain.toScheme := (domainCover P Q φ).f W
  have hj : j ≫ (gluedRelativeProjMap P Q φ).domain.ι = (localDomainInSource P Q φ W).ι :=
    Scheme.homOfLE_ι Y (le_iSup (localDomainInSource P Q φ) W)
  have htheta (n : ℤ) :
      (restrictAlong P Q φ (gluedRelativeProjMap P Q φ)
        (localDomainInSource P Q φ W) j hj).theta n =
      (Scheme.Modules.pullbackCongr (gluedMap_local P Q φ W)).hom.app (P.twist n) ≫
        localThetaInSource P Q φ W n := by
    let c := (Scheme.Modules.pullbackComp j (gluedMap P Q φ)).app (P.twist n)
    let b := (Scheme.Modules.pullbackCongr (gluedMap_local P Q φ W)).app (P.twist n)
    let e := (Scheme.Modules.pullback j).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback (gluedDomain P Q φ).ι).app (Q.twist n)) ≪≫
      (Scheme.Modules.pullbackComp j (gluedDomain P Q φ).ι).app (Q.twist n) ≪≫
      (Scheme.Modules.pullbackCongr
        hj).app (Q.twist n) ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback
        (localDomainInSource P Q φ W).ι).symm.app (Q.twist n)
    let d := (Scheme.Modules.restrictFunctorIsoPullback j).app
      ((Q.twist n).restrict (gluedDomain P Q φ).ι)
    have ht : (Scheme.Modules.pullback j).map (gluedTheta P Q φ n) ≫ d.inv =
        c.hom ≫ b.hom ≫ localThetaInSource P Q φ W n ≫ e.inv ≫ d.inv := by
      simpa only [j, c, b, e, d, gluedThetaLocal, Iso.trans_inv, Iso.app_inv,
        Iso.app_hom, Iso.symm_inv, Functor.mapIso_inv, Category.assoc] using
          gluedTheta_local P Q φ W n
    have ht0 : (Scheme.Modules.pullback j).map (gluedTheta P Q φ n) =
        c.hom ≫ b.hom ≫ localThetaInSource P Q φ W n ≫ e.inv := by
      apply (cancel_mono d.inv).mp
      simpa only [Category.assoc] using ht
    have hs : c.inv ≫ (Scheme.Modules.pullback j).map (gluedTheta P Q φ n) ≫ e.hom =
        b.hom ≫ localThetaInSource P Q φ W n := by
      apply (Iso.inv_comp_eq c).2
      apply (Iso.comp_inv_eq e.symm).2
      simpa only [Category.assoc, Iso.symm_hom, Functor.comp_obj,
        Scheme.Modules.restrict] using ht0
    simpa only [restrictAlong, gluedRelativeProjMap, c, b, e, Iso.trans_hom,
      Iso.app_hom, Iso.app_inv, Iso.symm_hom, Functor.mapIso_hom, Scheme.Modules.restrict,
      Functor.comp_obj, Category.assoc] using hs
  have hU :
      (⟨(gluedRelativeProjMap P Q φ).domain ⊓ (pY ⁻¹ᵁ W.1), inf_le_left⟩ :
        { U : Y.Opens // U ≤ (gluedRelativeProjMap P Q φ).domain }) =
      ⟨localDomainInSource P Q φ W, localDomain_le_gluedRelativeProjMap P Q φ W⟩ :=
    Subtype.ext (gluedDomain_restriction P Q φ W)
  refine (congrArg (fun U : { U : Y.Opens // U ≤ (gluedRelativeProjMap P Q φ).domain } ↦
    restrictToOpen P Q φ (gluedRelativeProjMap P Q φ) U.1 U.2) hU).trans ?_
  refine (restrictToOpen_eq_restrictAlong P Q φ (gluedRelativeProjMap P Q φ)
    (localDomainInSource P Q φ W) (localDomain_le_gluedRelativeProjMap P Q φ W) j hj).trans ?_
  exact restrictAlong_eq_mk P Q φ (gluedRelativeProjMap P Q φ)
    (localDomainInSource P Q φ W) j hj
    (localMapInSource P Q φ W) (localMapInSource_over_base P Q φ W)
    (localThetaInSource P Q φ W) (gluedMap_local P Q φ W) htheta

/-- A certificate for the explicit producer, available without importing the facade. -/
theorem gluedRelativeProjMap_hasCanonicalRestrictions :
    HasCanonicalRestrictions P Q φ (gluedRelativeProjMap P Q φ) :=
  gluedRelativeProjMap_restrictToBase P Q φ

/-- The canonical local triples determine at most one global triple. -/
theorem canonicalRestrictions_unique {r r' : RelativeProjMap P Q φ}
    (h : HasCanonicalRestrictions P Q φ r) (h' : HasCanonicalRestrictions P Q φ r') :
    r = r' := by
  apply restrictToBase_ext P Q φ
  intro W
  exact (h W).trans (h' W).symm

/-- Existence and uniqueness with the actual glued triple as witness.
Consumers may use `gluedRelativeProjMap` directly; this theorem is never used to select data. -/
theorem existsUnique_canonicalRestrictions :
    ∃! r : RelativeProjMap P Q φ, HasCanonicalRestrictions P Q φ r := by
  refine ⟨gluedRelativeProjMap P Q φ,
    gluedRelativeProjMap_hasCanonicalRestrictions P Q φ, ?_⟩
  intro r hr
  exact canonicalRestrictions_unique P Q φ hr
    (gluedRelativeProjMap_hasCanonicalRestrictions P Q φ)

end AlgebraicGeometry.RelativeProjMap.AffineGluing
