module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.Scheme.RationalFunction
public import ReasLib.AlgebraicGeometry.Scheme.RationalFunction.GenericPoints

/-! 
# Rational functions on a supplied étale scheme chart

The open domain of a partial map already carries relative representability data. Pulling
that domain back to a supplied scheme chart gives a scheme and an actual open immersion.
Its native open-image isomorphism turns the coordinate function into a section on a dense
open of the chart, hence into a scheme rational function.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.RationalFunctionChart

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable (f : PartialMap X (affineLine S)) (T : Over S) (p : ofOver T ⟶ X)

/-- The scheme representing the actual pullback of the domain to the given chart. -/
def domainOver : Over S := f.domain.prop.presheaf.1.pullback p

/-- The represented pullback's actual morphism to the chart. -/
def domainInclusion : domainOver f T p ⟶ T := f.domain.prop.presheaf.1.snd p

/-- The projection from the pulled-back open domain to the chart is an open immersion. -/
def domainInclusion_isOpenImmersion :
    AlgebraicGeometry.IsOpenImmersion (domainInclusion f T p).left :=
  f.domain.prop.presheaf.property_snd p

local instance : AlgebraicGeometry.IsOpenImmersion (domainInclusion f T p).left :=
  domainInclusion_isOpenImmersion f T p

/-- The represented pullback square supplied by the input open-domain data. -/
theorem domain_isPullback :
    IsPullback (f.domain.prop.presheaf.1.fst p) (yoneda.map (domainInclusion f T p))
      f.domain.hom p :=
  f.domain.prop.presheaf.1.isPullback p

/-- The actual map to the affine line on the represented domain, extracted by native Yoneda. -/
def domainCoordinateMap : domainOver f T p ⟶ affineLineOver S :=
  yonedaEquiv (f.domain.prop.presheaf.1.fst p ≫ f.hom)

/-- The actual coordinate section on the represented scheme domain. -/
def domainSection : Γ((domainOver f T p).left, ⊤) :=
  coordHom (domainCoordinateMap f T p)

/-- The actual image open inside the supplied scheme chart. -/
def domainOpen : T.left.Opens :=
  @Scheme.Hom.opensRange _ _ (domainInclusion f T p).left
    (domainInclusion_isOpenImmersion f T p)

/-- Transport the actual section to the image open using the native open-immersion inverse. -/
def openSection : Γ(T.left, domainOpen f T p) :=
  (domainOpen f T p).topIso.hom
    ((@Scheme.Hom.isoOpensRange _ _ (domainInclusion f T p).left
      (domainInclusion_isOpenImmersion f T p)).inv.appTop (domainSection f T p))

/-- Étale pullback preserves the density of the supplied open domain. -/
theorem domainOpen_dense [Etale p] : Dense (domainOpen f T p : Set T.left) := sorry

/-- The scheme rational function defined by the pulled-back partial map. -/
def partialValue [Etale p] : Scheme.RationalFunction T.left :=
  Scheme.RationalFunction.stage T.left ⟨domainOpen f T p, domainOpen_dense f T p⟩
    (openSection f T p)

/-- Agreement on a dense open remains agreement after the actual chart pullback. -/
theorem partialValue_eq_of_equiv [Etale p] {g : PartialMap X (affineLine S)}
    (h : PartialMap.equiv f g) : partialValue f T p = partialValue g T p := sorry

/-- The rational function on a supplied étale scheme chart induced by a rational function. -/
def value [Etale p] : RationalFunction X → Scheme.RationalFunction T.left :=
  Quotient.lift (fun f ↦ partialValue f T p)
    (fun f g h ↦ partialValue_eq_of_equiv f T p h)

/-- Pullback to an étale scheme chart preserves the zero rational function. -/
theorem value_zero [Etale p] : value T p 0 = 0 := sorry

/-- Pullback to an étale scheme chart preserves the unit rational function. -/
theorem value_one [Etale p] : value T p 1 = 1 := sorry

/-- Pullback to an étale scheme chart preserves addition of rational functions. -/
theorem value_add [Etale p] (a b : RationalFunction X) :
    value T p (a + b) = value T p a + value T p b := sorry

/-- Pullback to an étale scheme chart preserves multiplication of rational functions. -/
theorem value_mul [Etale p] (a b : RationalFunction X) :
    value T p (a * b) = value T p a * value T p b := sorry

/-- Pull rational functions back to a supplied étale scheme chart. No affine or integral
hypothesis on the chart is required. -/
def map [Etale p] : RationalFunction X →+* Scheme.RationalFunction T.left where
  toFun := value T p
  map_zero' := value_zero T p
  map_one' := value_one T p
  map_add' := value_add T p
  map_mul' := value_mul T p

/-- The chart map computes on the actual partial-map representative. -/
theorem map_toRationalMap [Etale p] : map T p f.toRationalMap = partialValue f T p := rfl

/-- A representative is sent to its actual coordinate section on the image open. -/
theorem map_toRationalMap_stage [Etale p] : map T p f.toRationalMap =
    Scheme.RationalFunction.stage T.left ⟨domainOpen f T p, domainOpen_dense f T p⟩
      (openSection f T p) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The map between the two represented domains induced by a map of charts. -/
def domainMap {U : Over S} (q : U ⟶ T) :
    domainOver f U (ofOverMap q ≫ p) ⟶ domainOver f T p :=
  f.domain.prop.presheaf.1.lift
    (f.domain.prop.presheaf.1.fst (ofOverMap q ≫ p))
    (domainInclusion f U (ofOverMap q ≫ p) ≫ q)
    (by
      rw [Functor.map_comp, Category.assoc]
      exact f.domain.prop.presheaf.1.w (ofOverMap q ≫ p))

/-- The domain map commutes with the map into the original partial-map domain. -/
theorem domainMap_fst {U : Over S} (q : U ⟶ T) :
    yoneda.map (domainMap f T p q) ≫ f.domain.prop.presheaf.1.fst p =
      f.domain.prop.presheaf.1.fst (ofOverMap q ≫ p) :=
  f.domain.prop.presheaf.1.lift_fst _ _ _

/-- The domain map commutes with the inclusions in the charts. -/
theorem domainMap_inclusion {U : Over S} (q : U ⟶ T) :
    domainMap f T p q ≫ domainInclusion f T p =
      domainInclusion f U (ofOverMap q ≫ p) ≫ q :=
  f.domain.prop.presheaf.1.lift_snd _ _ _

/-- The actual coordinate map on the represented domain commutes with chart maps. -/
theorem domainCoordinateMap_naturality {U : Over S} (q : U ⟶ T) :
    domainMap f T p q ≫ domainCoordinateMap f T p =
      domainCoordinateMap f U (ofOverMap q ≫ p) := by
  change (yoneda.obj (affineLineOver S)).map (domainMap f T p q).op
    (yonedaEquiv (f.domain.prop.presheaf.1.fst p ≫ f.hom)) = _
  rw [yonedaEquiv_naturality, ← Category.assoc, domainMap_fst]
  rfl

/-- The coordinate section restricts by the actual structure-sheaf map. -/
theorem domainSection_naturality {U : Over S} (q : U ⟶ T) :
    (domainMap f T p q).left.appTop (domainSection f T p) =
      domainSection f U (ofOverMap q ≫ p) := by
  exact (coordHom_comp (domainMap f T p q) (domainCoordinateMap f T p)).symm.trans
    (congrArg coordHom (domainCoordinateMap_naturality f T p q))

/-- The image domain on the finer chart is contained in the inverse-image domain. -/
theorem domainOpen_le_preimage {U : Over S} (q : U ⟶ T) :
    domainOpen f U (ofOverMap q ≫ p) ≤ q.left ⁻¹ᵁ domainOpen f T p := by
  change Set.range (domainInclusion f U (ofOverMap q ≫ p)).left ⊆
    q.left ⁻¹' Set.range (domainInclusion f T p).left
  rintro _ ⟨z, rfl⟩
  refine ⟨(domainMap f T p q).left z, ?_⟩
  have h := congrArg (fun k : domainOver f U (ofOverMap q ≫ p) ⟶ T ↦ k.left z)
    (domainMap_inclusion f T p q)
  exact h

/-- On the open images, the induced domain map is the restriction of the chart map. -/
theorem domainMap_resLE {U : Over S} (q : U ⟶ T) :
    (domainInclusion f U (ofOverMap q ≫ p)).left.isoOpensRange.inv ≫
        (domainMap f T p q).left ≫ (domainInclusion f T p).left.isoOpensRange.hom =
      q.left.resLE (domainOpen f T p) (domainOpen f U (ofOverMap q ≫ p))
        (domainOpen_le_preimage f T p q) := by
  let jV := (domainInclusion f T p).left
  let jU := (domainInclusion f U (ofOverMap q ≫ p)).left
  let d := (domainMap f T p q).left
  have h : d ≫ jV = jU ≫ q.left :=
    congrArg (fun k : domainOver f U (ofOverMap q ≫ p) ⟶ T ↦ k.left)
      (domainMap_inclusion f T p q)
  apply (cancel_mono jV.opensRange.ι).mp
  change (jU.isoOpensRange.inv ≫ d ≫ jV.isoOpensRange.hom) ≫ jV.opensRange.ι = _
  calc
    _ = jU.isoOpensRange.inv ≫ (d ≫ jV) := by
      simp only [Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
    _ = jU.isoOpensRange.inv ≫ (jU ≫ q.left) := congrArg (fun k ↦ jU.isoOpensRange.inv ≫ k) h
    _ = jU.opensRange.ι ≫ q.left := by
      rw [← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    _ = _ := (Scheme.Hom.resLE_comp_ι _ _).symm

/-- Transport to the image open preserves the actual coordinate-section equation. -/
theorem openSection_naturality {U : Over S} (q : U ⟶ T) :
    q.left.appLE (domainOpen f T p) (domainOpen f U (ofOverMap q ≫ p))
        (domainOpen_le_preimage f T p q) (openSection f T p) =
      openSection f U (ofOverMap q ≫ p) := by
  let eV := (domainInclusion f T p).left.isoOpensRange
  let eU := (domainInclusion f U (ofOverMap q ≫ p)).left.isoOpensRange
  let d := (domainMap f T p q).left
  let OV := domainOpen f T p
  let OU := domainOpen f U (ofOverMap q ≫ p)
  let hsub := domainOpen_le_preimage f T p q
  have hc : eV.hom.appTop (eV.inv.appTop (domainSection f T p)) =
      domainSection f T p := by
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (congrArg Scheme.Hom.appTop eV.hom_inv_id)) _
  have hs : (q.left.resLE OV OU hsub).appTop
      (eV.inv.appTop (domainSection f T p)) =
        eU.inv.appTop (domainSection f U (ofOverMap q ≫ p)) := by
    rw [← domainMap_resLE f T p q]
    change eU.inv.appTop (d.appTop (eV.hom.appTop
      (eV.inv.appTop (domainSection f T p)))) = _
    exact congrArg eU.inv.appTop ((congrArg d.appTop hc).trans
      (domainSection_naturality f T p q))
  change q.left.appLE OV OU hsub (OV.topIso.hom _) = OU.topIso.hom _
  calc
    _ = OU.topIso.hom ((q.left.resLE OV OU hsub).appTop
        (eV.inv.appTop (domainSection f T p))) := by
      simp only [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top,
        CommRingCat.comp_apply, Iso.inv_hom_id_apply]
      rfl
    _ = _ := congrArg OU.topIso.hom hs

set_option backward.isDefEq.respectTransparency false in
/-- Pulling a represented partial map through a chart refinement commutes with
the dense-open direct-limit pullback. -/
theorem partialValue_naturality [Etale p] {U : Over S} (q : U ⟶ T)
    [Etale (ofOverMap q ≫ p)] (hq : IsOpenMap q.left) :
    Scheme.RationalFunction.pullbackOfIsOpenMap q.left hq (partialValue f T p) =
      partialValue f U (ofOverMap q ≫ p) := by
  rw [partialValue, Scheme.RationalFunction.pullbackOfIsOpenMap_stage]
  have h := Ring.DirectLimit.of_f
    (G := fun W : Scheme.RationalFunction.DenseOpenIndex U.left ↦
      Scheme.RationalFunction.sections U.left W)
    (f := fun W Z h ↦ (Scheme.RationalFunction.restriction U.left W Z h :
      Scheme.RationalFunction.sections U.left W → Scheme.RationalFunction.sections U.left Z))
    (i := ⟨q.left ⁻¹ᵁ domainOpen f T p, (domainOpen_dense f T p).preimage hq⟩)
    (j := ⟨domainOpen f U (ofOverMap q ≫ p), domainOpen_dense f U _⟩)
    (domainOpen_le_preimage f T p q) (q.left.app _ (openSection f T p))
  exact h.symm.trans (congrArg
    (Scheme.RationalFunction.stage U.left
      ⟨domainOpen f U (ofOverMap q ≫ p), domainOpen_dense f U _⟩)
    (openSection_naturality f T p q))

/-- The chart comparison is natural for maps of supplied étale charts. -/
theorem map_naturality [Etale p] {U : Over S} (q : U ⟶ T)
    [Etale (ofOverMap q ≫ p)] (hq : IsOpenMap q.left) (a : RationalFunction X) :
    Scheme.RationalFunction.pullbackOfIsOpenMap q.left hq (map T p a) =
      map U (ofOverMap q ≫ p) a := by
  refine Quotient.inductionOn a ?_
  intro f
  exact partialValue_naturality f T p q hq

end AlgebraicGeometry.AlgebraicSpace.RationalFunctionChart
