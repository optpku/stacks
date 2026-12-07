module

public import ReasLib.AlgebraicGeometry.Crystalline.Base
public import ReasLib.AlgebraicGeometry.Crystalline.StructureSheaf
public import ReasLib.AlgebraicGeometry.Crystalline.Derivation
public import ReasLib.AlgebraicGeometry.Crystalline.Module.Sections

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Crystalline

variable {p : ℕ} [Fact p.Prime] (B : Base.{u} p)
  (F : SheafOfModules.{u} (smallStructureSheaf (S := B.scheme) (I := B.ideal)
    (γ := B.dividedPowers) (h_compatible := B.compatible)
    (X := B.source) (x₀ := B.sourceToClosed)))

/-- An `S`-derivation into a sheaf of modules on the small crystalline site is a
natural family of additive Leibniz maps, vanishing on every factoring base open
and respecting divided powers on every affine open restriction. -/
structure SDerivation where
  /-- The additive map on sections over each small crystalline thickening. -/
  component : ∀ T : smallCrystallineSite B.scheme B.ideal B.dividedPowers
      B.compatible B.source B.sourceToClosed,
    Γ(T.obj.1.thickening, ⊤) →+ F.val.obj (op T)
  /-- The section maps commute with every morphism in the small crystalline site. -/
  natural : ∀ {T U : smallCrystallineSite B.scheme B.ideal B.dividedPowers
      B.compatible B.source B.sourceToClosed} (f : T ⟶ U)
      (a : Γ(U.obj.1.thickening, ⊤)),
    component T (f.hom.thickening.appTop a) = F.val.map f.op (component U a)
  /-- Each component satisfies the Leibniz rule over its ring of sections. -/
  leibniz : ∀ (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers
      B.compatible B.source B.sourceToClosed)
      (a b : (smallStructureSheaf (S := B.scheme) (I := B.ideal)
        (γ := B.dividedPowers) (h_compatible := B.compatible)
        (X := B.source) (x₀ := B.sourceToClosed)).obj.obj (op T)),
    component T (a * b) = a • component T b + b • component T a
  /-- Sections pulled back from every base open through which the thickening factors vanish. -/
  base_vanish : ∀ (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers
      B.compatible B.source B.sourceToClosed) (V : B.scheme.Opens)
      (h : ⊤ ≤ T.obj.1.thickeningToBase ⁻¹ᵁ V) (a : Γ(B.scheme, V)),
    component T (T.obj.1.thickeningToBase.appLE V ⊤ h a) = 0
  /-- Divided powers satisfy the derivation identity on each actual affine open restriction. -/
  dividedPower : ∀ (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers
      B.compatible B.source B.sourceToClosed) (W : T.obj.1.thickening.affineOpens)
      (n : ℕ+) (x : Γ(T.obj.1.thickening, W)), x ∈ T.obj.1.ideal.ideal W →
    let R := (smallStructureSheaf (S := B.scheme) (I := B.ideal)
      (γ := B.dividedPowers) (h_compatible := B.compatible)
      (X := B.source) (x₀ := B.sourceToClosed)).obj.obj
        (op ((smallOpensFunctor T).obj W.1))
    let restriction : Γ(T.obj.1.thickening, W) →+* R :=
      (W.1.ι.appLE W.1 ⊤ (fun y _ => y.property)).hom
    let D := component ((smallOpensFunctor T).obj W.1)
    D (restriction ((T.obj.1.gamma W).dpow (n : ℕ) x)) =
      restriction ((T.obj.1.gamma W).dpow ((n : ℕ) - 1) x) • D (restriction x)

/-- Construct a small crystalline `S`-derivation from additive maps and their
naturality, Leibniz, base-vanishing, and divided-power laws. -/
def SDerivation.of
    (component : ∀ T : smallCrystallineSite B.scheme B.ideal B.dividedPowers
        B.compatible B.source B.sourceToClosed,
      Γ(T.obj.1.thickening, ⊤) →+ F.val.obj (op T))
    (natural : ∀ {T U : smallCrystallineSite B.scheme B.ideal B.dividedPowers
        B.compatible B.source B.sourceToClosed} (f : T ⟶ U)
        (a : Γ(U.obj.1.thickening, ⊤)),
      component T (f.hom.thickening.appTop a) = F.val.map f.op (component U a))
    (leibniz : ∀ (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers
        B.compatible B.source B.sourceToClosed)
        (a b : (smallStructureSheaf (S := B.scheme) (I := B.ideal)
          (γ := B.dividedPowers) (h_compatible := B.compatible)
          (X := B.source) (x₀ := B.sourceToClosed)).obj.obj (op T)),
      component T (a * b) = a • component T b + b • component T a)
    (base_vanish : ∀ (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers
        B.compatible B.source B.sourceToClosed) (V : B.scheme.Opens)
        (h : ⊤ ≤ T.obj.1.thickeningToBase ⁻¹ᵁ V) (a : Γ(B.scheme, V)),
      component T (T.obj.1.thickeningToBase.appLE V ⊤ h a) = 0)
    (dividedPower : ∀ (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers
        B.compatible B.source B.sourceToClosed) (W : T.obj.1.thickening.affineOpens)
        (n : ℕ+) (x : Γ(T.obj.1.thickening, W)), x ∈ T.obj.1.ideal.ideal W →
      let R := (smallStructureSheaf (S := B.scheme) (I := B.ideal)
        (γ := B.dividedPowers) (h_compatible := B.compatible)
        (X := B.source) (x₀ := B.sourceToClosed)).obj.obj
          (op ((smallOpensFunctor T).obj W.1))
      let restriction : Γ(T.obj.1.thickening, W) →+* R :=
        (W.1.ι.appLE W.1 ⊤ (fun y _ => y.property)).hom
      let D := component ((smallOpensFunctor T).obj W.1)
      D (restriction ((T.obj.1.gamma W).dpow (n : ℕ) x)) =
        restriction ((T.obj.1.gamma W).dpow ((n : ℕ) - 1) x) • D (restriction x)) :
    SDerivation B F :=
  { component, natural, leibniz, base_vanish, dividedPower }

/-- A small crystalline `S`-derivation satisfies naturality, the Leibniz rule,
vanishing on every factoring base open, and affine-local divided-power compatibility. -/
theorem SDerivation.spec (D : SDerivation B F) :
    (∀ {T U : smallCrystallineSite B.scheme B.ideal B.dividedPowers
        B.compatible B.source B.sourceToClosed} (f : T ⟶ U)
        (a : Γ(U.obj.1.thickening, ⊤)),
      D.component T (f.hom.thickening.appTop a) = F.val.map f.op (D.component U a)) ∧
    (∀ (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers
        B.compatible B.source B.sourceToClosed)
        (a b : (smallStructureSheaf (S := B.scheme) (I := B.ideal)
          (γ := B.dividedPowers) (h_compatible := B.compatible)
          (X := B.source) (x₀ := B.sourceToClosed)).obj.obj (op T)),
      D.component T (a * b) = a • D.component T b + b • D.component T a) ∧
    (∀ (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers
        B.compatible B.source B.sourceToClosed) (V : B.scheme.Opens)
        (h : ⊤ ≤ T.obj.1.thickeningToBase ⁻¹ᵁ V) (a : Γ(B.scheme, V)),
      D.component T (T.obj.1.thickeningToBase.appLE V ⊤ h a) = 0) ∧
    (∀ (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers
        B.compatible B.source B.sourceToClosed) (W : T.obj.1.thickening.affineOpens)
        (n : ℕ+) (x : Γ(T.obj.1.thickening, W)), x ∈ T.obj.1.ideal.ideal W →
      let R := (smallStructureSheaf (S := B.scheme) (I := B.ideal)
        (γ := B.dividedPowers) (h_compatible := B.compatible)
        (X := B.source) (x₀ := B.sourceToClosed)).obj.obj
          (op ((smallOpensFunctor T).obj W.1))
      let restriction : Γ(T.obj.1.thickening, W) →+* R :=
        (W.1.ι.appLE W.1 ⊤ (fun y _ => y.property)).hom
      let d := D.component ((smallOpensFunctor T).obj W.1)
      d (restriction ((T.obj.1.gamma W).dpow (n : ℕ) x)) =
        restriction ((T.obj.1.gamma W).dpow ((n : ℕ) - 1) x) • d (restriction x)) :=
  ⟨D.natural, D.leibniz, D.base_vanish, D.dividedPower⟩

end AlgebraicGeometry.Scheme.Crystalline


namespace CrystallineModuleSheaf

open AlgebraicGeometry.Scheme.Crystalline

variable {p : ℕ} [Fact p.Prime] (B : Base.{u} p)
  (F : CrystallineModuleSheaf B.scheme B.ideal B.dividedPowers B.compatible
    B.source B.sourceToClosed)
  (hF : IsCrisSheaf p B.toSpec B.prime_nilpotent (restrictCrystallineModule F))
  (D : CrystallineModuleSheaf.SDerivation (S := B.scheme) (I := B.ideal)
    (γ := B.dividedPowers) (h_compatible := B.compatible)
    (X := B.source) (x₀ := B.sourceToClosed) F)

/-- On small objects the transported derivation is the original relative
sheaf derivation evaluated on the top open. The coefficient identification is
`smallCoefficients`, including its original module action and restriction maps. -/
def SDerivation.smallComponent
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) :
    Γ(T.obj.1.thickening, ⊤) →+
      (CrystallineModuleSheaf.smallCoefficients p B.toSpec B.prime_nilpotent F hF).val.obj (op T) :=
  (D.component T.obj.1).d (X := op ⊤)

/-- The three compatibility laws needed to transport a big-family derivation.

`toSmallWithLaws` accepts this structure as a low-level constructor.  The
public `toSmall` below obtains it from the named transport propositions. -/
structure SmallTransportLaws : Prop where
  natural : ∀ {T U : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed} (f : T ⟶ U) (a : Γ(U.obj.1.thickening, ⊤)),
    D.smallComponent B F hF T (f.hom.thickening.appTop a) =
      (CrystallineModuleSheaf.smallCoefficients p B.toSpec B.prime_nilpotent F hF).val.map f.op
        (D.smallComponent B F hF U a)
  base_vanish : ∀ (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (V : B.scheme.Opens)
      (h : ⊤ ≤ T.obj.1.thickeningToBase ⁻¹ᵁ V) (a : Γ(B.scheme, V)),
    D.smallComponent B F hF T (T.obj.1.thickeningToBase.appLE V ⊤ h a) = 0
  dividedPower : ∀ (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (W : T.obj.1.thickening.affineOpens)
      (n : ℕ+) (x : Γ(T.obj.1.thickening, W)), x ∈ T.obj.1.ideal.ideal W →
    let R := (smallStructureSheaf (S := B.scheme) (I := B.ideal)
      (γ := B.dividedPowers) (h_compatible := B.compatible)
      (X := B.source) (x₀ := B.sourceToClosed)).obj.obj
        (op ((smallOpensFunctor T).obj W.1))
    let restriction : Γ(T.obj.1.thickening, W) →+* R :=
      (W.1.ι.appLE W.1 ⊤ (fun y _ => y.property)).hom
    D.smallComponent B F hF ((smallOpensFunctor T).obj W.1)
        (restriction ((T.obj.1.gamma W).dpow (n : ℕ) x)) =
      restriction ((T.obj.1.gamma W).dpow ((n : ℕ) - 1) x) •
        D.smallComponent B F hF ((smallOpensFunctor T).obj W.1) (restriction x)

/-- Restrict a big-family derivation to the small crystalline site using the
explicitly supplied comparison laws. -/
def SDerivation.toSmallWithLaws (L : SmallTransportLaws B F hF D) :
    AlgebraicGeometry.Scheme.Crystalline.SDerivation B
      (CrystallineModuleSheaf.smallCoefficients p B.toSpec B.prime_nilpotent F hF) where
  component := D.smallComponent B F hF
  natural := L.natural
  leibniz T a b := (D.component T.obj.1).d_mul a b
  base_vanish := L.base_vanish
  dividedPower := L.dividedPower

/-- The transport uses the original derivation on each section, without an
arbitrary coefficient isomorphism or any choice of a preimage. -/
theorem SDerivation.toSmall_component
    (L : SmallTransportLaws B F hF D)
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (a : Γ(T.obj.1.thickening, ⊤)) :
    (D.toSmallWithLaws B F hF L).component T a = (D.component T.obj.1).d a := rfl

/-- Additivity is retained by the actual component maps. -/
theorem SDerivation.toSmall_add
    (L : SmallTransportLaws B F hF D)
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (a b : Γ(T.obj.1.thickening, ⊤)) :
    (D.toSmallWithLaws B F hF L).component T (a + b) =
      (D.toSmallWithLaws B F hF L).component T a + (D.toSmallWithLaws B F hF L).component T b :=
  map_add _ a b

/- The site-level laws are named propositions so that the public constructor
does not make callers manufacture an auxiliary law structure. -/
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem SDerivation.smallComponent_natural :
    ∀ {T U : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed} (f : T ⟶ U) (a : Γ(U.obj.1.thickening, ⊤)),
    D.smallComponent B F hF T (f.hom.thickening.appTop a) =
      (CrystallineModuleSheaf.smallCoefficients p B.toSpec B.prime_nilpotent F hF).val.map f.op
        (D.smallComponent B F hF U a) := by
  intro T U f a
  let sq : CommSq f.hom.thickening.toShHom T.obj.1.thickeningToBase.toShHom
      U.obj.1.thickeningToBase.toShHom (𝟙 B.scheme.toRingedSpace) :=
    ⟨by simpa only [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom,
        Category.comp_id] using
        congrArg (fun g : T.obj.1.thickening ⟶ B.scheme => g.toLRSHom.toShHom)
          f.hom.base_comm⟩
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f.hom.thickening
  have hn := congrArg (adj.homEquiv _ _) (D.natural f.hom)
  simp only [Adjunction.homEquiv_naturality_left] at hn
  have he := congrArg (fun k => k.val.app (op ⊤)
    ((RingedSpace.Hom.universalDerivation U.obj.1.thickeningToBase.toShHom).d a)) hn
  have eval_comp {M N P : U.obj.1.thickening.Modules} (c : M ⟶ N) (g : N ⟶ P)
      (x : M.val.obj (op ⊤)) :
      (c ≫ g).val.app (op ⊤) x = g.val.app (op ⊤) (c.val.app (op ⊤) x) := rfl
  have hc := RingedSpace.Hom.Differentials.comparison_d sq a
  have hU := congrArg (fun d => d.d (X := op ⊤) a)
    (RingedSpace.Hom.differentialDesc_fac U.obj.1.thickeningToBase.toShHom
      (D.component U.obj.1))
  have hT := congrArg (fun d => d.d (X := op ⊤) (f.hom.thickening.appTop a))
    (RingedSpace.Hom.differentialDesc_fac T.obj.1.thickeningToBase.toShHom
      (D.component T.obj.1))
  exact hT.symm.trans
    ((congrArg ((RingedSpace.Hom.differentialDesc T.obj.1.thickeningToBase.toShHom
      (D.component T.obj.1)).val.app (op ⊤)) hc.symm).trans
        (he.symm.trans (congrArg
          (((adj.homEquiv _ _) (F.comparison f.hom)).val.app (op ⊤)) hU)))


set_option backward.isDefEq.respectTransparency false in
theorem SDerivation.smallComponent_base_vanish :
    ∀ (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (V : B.scheme.Opens)
      (h : ⊤ ≤ T.obj.1.thickeningToBase ⁻¹ᵁ V) (a : Γ(B.scheme, V)),
    D.smallComponent B F hF T (T.obj.1.thickeningToBase.appLE V ⊤ h a) = 0 := by
  intro T V h a
  let f := T.obj.1.thickeningToBase
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.toShHom.hom.base
  let η := adj.unit.app B.scheme.sheaf
  have fac := (adj.homEquiv _ _).apply_symm_apply
    (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom)
  have he := CategoryTheory.congr_fun
    (congrArg (fun k => k.hom.app (op V)) fac) a
  change (RingedSpace.Hom.inverseImageStructureSheafHomComm f.toShHom).hom.app
    (op (f ⁻¹ᵁ V)) (η.hom.app (op V) a) = f.app V a at he
  have hz : (D.component T.obj.1).d (f.app V a) = 0 := by
    rw [← he]
    exact (D.component T.obj.1).d_app (η.hom.app (op V) a)
  change (D.component T.obj.1).d
    (T.obj.1.thickening.presheaf.map (homOfLE h).op (f.app V a)) = 0
  exact ((D.component T.obj.1).d_map (homOfLE h).op (f.app V a)).trans
    ((congrArg (fun m => (F.obj T.obj.1).val.map (homOfLE h).op m) hz).trans
      (map_zero _))

set_option backward.isDefEq.respectTransparency false in
theorem SDerivation.smallComponent_dividedPower :
    ∀ (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (W : T.obj.1.thickening.affineOpens)
      (n : ℕ+) (x : Γ(T.obj.1.thickening, W)), x ∈ T.obj.1.ideal.ideal W →
    let R := (smallStructureSheaf (S := B.scheme) (I := B.ideal)
      (γ := B.dividedPowers) (h_compatible := B.compatible)
      (X := B.source) (x₀ := B.sourceToClosed)).obj.obj
        (op ((smallOpensFunctor T).obj W.1))
    let restriction : Γ(T.obj.1.thickening, W) →+* R :=
      (W.1.ι.appLE W.1 ⊤ (fun y _ => y.property)).hom
    D.smallComponent B F hF ((smallOpensFunctor T).obj W.1)
        (restriction ((T.obj.1.gamma W).dpow (n : ℕ) x)) =
      restriction ((T.obj.1.gamma W).dpow ((n : ℕ) - 1) x) •
        D.smallComponent B F hF ((smallOpensFunctor T).obj W.1) (restriction x) := by
  intro T W n x hx
  let T' := ((smallOpensFunctor T).obj W.1).obj.1
  haveI : IsAffine T'.thickening := by
    change IsAffine W.1.toScheme
    exact W.2
  let V : T'.thickening.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let ρ := (W.1.ι.appLE W.1 ⊤ (fun y _ => y.property)).hom
  have hρ := smallOpenInclusion_dividedPowers T W.1 W V
    (fun y _ => y.property)
  have hx' : ρ x ∈ T'.ideal.ideal V := hρ.ideal_comp (Ideal.mem_map_of_mem ρ hx)
  change (D.component T').d (ρ ((T.obj.1.gamma W).dpow (n : ℕ) x)) =
    ρ ((T.obj.1.gamma W).dpow ((n : ℕ) - 1) x) • (D.component T').d (ρ x)
  have hn : ρ ((T.obj.1.gamma W).dpow (n : ℕ) x) =
      (T'.gamma V).dpow (n : ℕ) (ρ x) := hρ.map_dpow hx
  have hn' : ρ ((T.obj.1.gamma W).dpow ((n : ℕ) - 1) x) =
      (T'.gamma V).dpow ((n : ℕ) - 1) (ρ x) := hρ.map_dpow hx
  exact (congrArg (D.component T').d hn).trans
    ((D.dividedPower T' V n hx').trans
      (congrArg (fun r => r • (D.component T').d (ρ x)) hn').symm)

/-- The three site-level laws generated by a big derivation. -/
theorem SDerivation.smallTransportLaws : SmallTransportLaws B F hF D :=
  { natural := D.smallComponent_natural B F hF
    base_vanish := D.smallComponent_base_vanish B F hF
    dividedPower := D.smallComponent_dividedPower B F hF }

/-- Public forward transport: only the big derivation is supplied by callers. -/
def SDerivation.toSmall :
    AlgebraicGeometry.Scheme.Crystalline.SDerivation B
      (CrystallineModuleSheaf.smallCoefficients p B.toSpec B.prime_nilpotent F hF) :=
  D.toSmallWithLaws B F hF (D.smallTransportLaws B F hF)

/-- Equality of small sheaf derivations is equality of their component maps. -/
@[ext]
theorem _root_.AlgebraicGeometry.Scheme.Crystalline.SDerivation.ext
    {G : SheafOfModules.{u} (smallStructureSheaf (S := B.scheme) (I := B.ideal)
      (γ := B.dividedPowers) (h_compatible := B.compatible)
      (X := B.source) (x₀ := B.sourceToClosed))}
    {D E : AlgebraicGeometry.Scheme.Crystalline.SDerivation B G}
    (h : ∀ T, D.component T = E.component T) : D = E := by
  cases D
  cases E
  congr
  funext T
  exact h T

noncomputable section

variable (d : AlgebraicGeometry.Scheme.Crystalline.SDerivation B
  (smallCoefficients p B.toSpec B.prime_nilpotent F hF))

/-- Reconstruction on an open `W`: apply the small derivation on `T|W`
and then the inverse of the specified coefficient comparison. -/
def SmallRestrictionSDerivation.fromSmallSection
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (W : T.obj.1.thickening.Opens) :
    Γ(T.obj.1.thickening, W) →+ (F.obj T.obj.1).val.obj (op W) :=
  (smallSectionComparisonInv p B.toSpec B.prime_nilpotent F hF T W).hom.comp
    ((d.component ((smallOpensFunctor T).obj W)).comp
      (W.ι.appLE W ⊤ (fun y _ => y.property)).hom.toAddMonoidHom)

/-- The reconstruction has precisely the required image under the canonical
comparison; this is its local computation rule. -/
@[simp]
theorem SmallRestrictionSDerivation.fromSmallSection_compare
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (W : T.obj.1.thickening.Opens)
    (a : Γ(T.obj.1.thickening, W)) :
    smallSectionComparison F T W (fromSmallSection B F hF d T W a) =
      d.component ((smallOpensFunctor T).obj W)
        (W.ι.appLE W ⊤ (fun y _ => y.property) a) :=
  smallSectionComparison_apply_inv p B.toSpec B.prime_nilpotent F hF T W _

/-- Leibniz is transported along this semilinear coefficient comparison. -/
theorem SmallRestrictionSDerivation.fromSmallSection_mul
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (W : T.obj.1.thickening.Opens)
    (a b : Γ(T.obj.1.thickening, W)) :
    fromSmallSection B F hF d T W (a * b) =
      a • fromSmallSection B F hF d T W b + b • fromSmallSection B F hF d T W a := by
  apply smallSectionComparison_injective p B.toSpec B.prime_nilpotent F hF T W
  let ρ := (W.ι.appLE W ⊤ (fun y _ => y.property)).hom
  letI : Module Γ(W.toScheme, ⊤)
      (abelianGlobalSections (F.obj ((smallOpensFunctor T).obj W).obj.1)) :=
    abelianGlobalSectionsModule _
  let dW : Γ(W.toScheme, ⊤) →+
      abelianGlobalSections (F.obj ((smallOpensFunctor T).obj W).obj.1) :=
    d.component ((smallOpensFunctor T).obj W)
  let q := (smallSectionComparison F T W).hom
  let l := fromSmallSection B F hF d T W
  have hs (r z : Γ(T.obj.1.thickening, W)) :
      q (r • l z) = ρ r • dW (ρ z) :=
    (smallSectionComparison_smul F T W r (l z)).trans
      (congrArg (fun v : abelianGlobalSections (F.obj ((smallOpensFunctor T).obj W).obj.1) =>
        ρ r • v) (fromSmallSection_compare B F hF d T W z))
  calc
    q (l (a * b)) = dW (ρ (a * b)) := fromSmallSection_compare B F hF d T W _
    _ = dW (ρ a * ρ b) := congrArg dW (ρ.map_mul a b)
    _ = ρ a • dW (ρ b) + ρ b • dW (ρ a) := d.leibniz _ _ _
    _ = q (a • l b) + q (b • l a) := congrArg₂ (· + ·) (hs a b).symm (hs b a).symm
    _ = q (a • l b + b • l a) := (q.map_add _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Restriction naturality of the reconstructed sections, using the naturality
of `d` on actual restricted crystalline objects. -/
theorem SmallRestrictionSDerivation.fromSmallSection_map
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) {W V : T.obj.1.thickening.Opensᵒᵖ}
    (f : W ⟶ V) (a : T.obj.1.thickening.presheaf.obj W) :
    fromSmallSection B F hF d T V.unop (T.obj.1.thickening.presheaf.map f a) =
      (F.obj T.obj.1).val.map f (fromSmallSection B F hF d T W.unop a) := by
  apply smallSectionComparison_injective p B.toSpec B.prime_nilpotent F hF T V.unop
  let g := (smallOpensFunctor T).map f.unop
  have hr :
      V.unop.ι.appLE W.unop ⊤ (fun y _ => f.unop.le y.property) =
        W.unop.ι.appLE W.unop ⊤ (fun y _ => y.property) ≫
          g.hom.thickening.appTop := by
    change _ = _ ≫ (T.obj.1.thickening.homOfLE f.unop.le).appTop
    change _ = _ ≫ (T.obj.1.thickening.homOfLE f.unop.le).app ⊤
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    simp only [Scheme.homOfLE_ι, Scheme.Hom.preimage_top]
  have hr' := CategoryTheory.congr_fun
    ((Scheme.Hom.map_appLE V.unop.ι (fun y _ => y.property) f).trans hr) a
  have hn := d.natural g (W.unop.ι.appLE W.unop ⊤ (fun y _ => y.property) a)
  exact (fromSmallSection_compare B F hF d T V.unop _).trans
    ((congrArg (d.component ((smallOpensFunctor T).obj V.unop)) hr').trans
      (hn.trans ((congrArg
        (fun m => (smallCoefficients p B.toSpec B.prime_nilpotent F hF).val.map g.op m)
        (fromSmallSection_compare B F hF d T W.unop a).symm).trans
          (smallSectionComparison_naturality F T f.unop.le _).symm)))

/-- Base sections vanish on every factoring base open, as required by 07IX. -/
theorem SmallRestrictionSDerivation.fromSmallSection_base_vanish
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (W : T.obj.1.thickening.Opens) (V : B.scheme.Opens)
    (h : W ≤ T.obj.1.thickeningToBase ⁻¹ᵁ V) (a : Γ(B.scheme, V)) :
    fromSmallSection B F hF d T W (T.obj.1.thickeningToBase.appLE V W h a) = 0 := by
  apply smallSectionComparison_injective p B.toSpec B.prime_nilpotent F hF T W
  have h' : ⊤ ≤ ((smallOpensFunctor T).obj W).obj.1.thickeningToBase ⁻¹ᵁ V := by
    intro y _
    exact h y.property
  have hr := CategoryTheory.congr_fun
    (Scheme.Hom.appLE_comp_appLE W.ι T.obj.1.thickeningToBase V W ⊤ h
      (fun y _ => y.property)) a
  exact (fromSmallSection_compare B F hF d T W _).trans
    ((congrArg (d.component ((smallOpensFunctor T).obj W)) hr).trans
      ((d.base_vanish ((smallOpensFunctor T).obj W) V h' a).trans
        (smallSectionComparison F T W).hom.map_zero.symm))

set_option backward.isDefEq.respectTransparency false in
/-- Local vanishing on base opens implies vanishing on the inverse-image
structure sheaf used by the relative-derivation owner. -/
theorem SmallRestrictionSDerivation.fromSmallSection_app
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (W : T.obj.1.thickening.Opens)
    (a : ((TopCat.Sheaf.pullback CommRingCat.{u}
      T.obj.1.thickeningToBase.toShHom.hom.base).obj B.scheme.sheaf).obj.obj (op W)) :
    fromSmallSection B F hF d T W
      ((RingedSpace.Hom.inverseImageStructureSheafHomComm
        T.obj.1.thickeningToBase.toShHom).hom.app (op W) a) = 0 := by
  exact RingedSpace.Hom.derivation_d_app_of_base T.obj.1.thickeningToBase.toShHom
    (fun U => fromSmallSection B F hF d T U.unop)
    (fun U => fromSmallSection_mul B F hF d T U.unop)
    (fun f a => fromSmallSection_map B F hF d T f a)
    (fun V a => by
      change fromSmallSection B F hF d T
        (T.obj.1.thickeningToBase ⁻¹ᵁ V) (T.obj.1.thickeningToBase.app V a) = 0
      simpa only [Scheme.Hom.appLE_eq_app] using
        fromSmallSection_base_vanish B F hF d T
          (T.obj.1.thickeningToBase ⁻¹ᵁ V) V le_rfl a) a

/-- The relative sheaf derivation on each small thickening is assembled from
its actual local maps. Every non-Prop field is given by the displayed formula. -/
def SmallRestrictionSDerivation.fromSmallComponent
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) :
    RingedSpace.Hom.derivations T.obj.1.thickeningToBase.toShHom (F.obj T.obj.1) where
  d {W} := fromSmallSection B F hF d T W.unop
  d_mul {W} a b := fromSmallSection_mul B F hF d T W.unop a b
  d_map f a := fromSmallSection_map B F hF d T f a
  d_app {W} a := fromSmallSection_app B F hF d T W.unop a

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The reconstructed components commute with the original module comparisons. -/
theorem SmallRestrictionSDerivation.fromSmallComponent_natural
    {T U : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed} (f : T ⟶ U) :
    (Scheme.Modules.pullback f.hom.thickening).map
        (RingedSpace.Hom.differentialDesc U.obj.1.thickeningToBase.toShHom
          (fromSmallComponent B F hF d U)) ≫ F.comparison f.hom =
    RingedSpace.Hom.Differentials.comparison
        (⟨by simpa only [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom,
            Category.comp_id] using
            congrArg (fun g : T.obj.1.thickening ⟶ B.scheme => g.toLRSHom.toShHom)
              f.hom.base_comm⟩ :
          CommSq f.hom.thickening.toShHom T.obj.1.thickeningToBase.toShHom
            U.obj.1.thickeningToBase.toShHom (𝟙 B.scheme.toRingedSpace)) ≫
      RingedSpace.Hom.differentialDesc T.obj.1.thickeningToBase.toShHom
        (fromSmallComponent B F hF d T) := by
  let sq : CommSq f.hom.thickening.toShHom T.obj.1.thickeningToBase.toShHom
      U.obj.1.thickeningToBase.toShHom (𝟙 B.scheme.toRingedSpace) :=
    ⟨by simpa only [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom,
        Category.comp_id] using
        congrArg (fun g : T.obj.1.thickening ⟶ B.scheme => g.toLRSHom.toShHom)
          f.hom.base_comm⟩
  apply (RingedSpace.Hom.Differentials.comparison_differentialDesc_iff sq
    (fromSmallComponent B F hF d U) (fromSmallComponent B F hF d T)
    (F.comparison f.hom)).mpr
  intro W a
  let V : U.obj.1.thickening.Opens := W.unop
  erw [← smallCoefficientSectionMap_self F f V]
  change smallCoefficientSectionMap F f V (f.hom.thickening ⁻¹ᵁ V)
    le_rfl (fromSmallSection B F hF d U V a) =
    fromSmallSection B F hF d T (f.hom.thickening ⁻¹ᵁ V)
      (f.hom.thickening.app V a)
  apply smallSectionComparison_injective p B.toSpec B.prime_nilpotent F hF T _
  rw [smallSectionComparison_map, fromSmallSection_compare, fromSmallSection_compare]
  let k : (smallOpensFunctor T).obj (f.hom.thickening ⁻¹ᵁ V) ⟶
      (smallOpensFunctor U).obj V :=
    ObjectProperty.homMk (CrystallineObject.Hom.restrictOpen f.hom V)
  have hn := d.natural k
    (V.ι.appLE V ⊤ (fun y _ => y.property) a)
  change (smallCoefficients p B.toSpec B.prime_nilpotent F hF).val.map k.op _ = _
  rw [← hn]
  congr 1
  have hr : V.ι.appLE V ⊤ (fun y _ => y.property) ≫
      (f.hom.thickening ∣_ V).appTop =
      f.hom.thickening.app V ≫
        (f.hom.thickening ⁻¹ᵁ V).ι.appLE
          (f.hom.thickening ⁻¹ᵁ V) ⊤ (fun y _ => y.property) := by
    have appTop_eq {Y Z : Scheme.{u}} (g : Y ⟶ Z) :
        g.appTop = g.appLE ⊤ ⊤ (by simp) := by
      simp [Scheme.Hom.appLE]
    rw [appTop_eq]
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.app_eq_appLE,
      Scheme.Hom.appLE_comp_appLE]
    simp only [morphismRestrict_ι]
  exact CategoryTheory.congr_fun hr a

/-- The affine divided-power law is the given small law transported through
exactly the same comparison as the derivation values. -/
theorem SmallRestrictionSDerivation.fromSmallSection_dividedPower
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (W : T.obj.1.thickening.affineOpens)
    (n : ℕ+) (x : Γ(T.obj.1.thickening, W)) (hx : x ∈ T.obj.1.ideal.ideal W) :
    fromSmallSection B F hF d T W.1 ((T.obj.1.gamma W).dpow (n : ℕ) x) =
      (T.obj.1.gamma W).dpow ((n : ℕ) - 1) x • fromSmallSection B F hF d T W.1 x := by
  apply smallSectionComparison_injective p B.toSpec B.prime_nilpotent F hF T W.1
  letI : Module Γ(W.1.toScheme, ⊤)
      (abelianGlobalSections (F.obj ((smallOpensFunctor T).obj W.1).obj.1)) :=
    abelianGlobalSectionsModule _
  exact (fromSmallSection_compare B F hF d T W.1 _).trans
    ((d.dividedPower T W n x hx).trans
      ((smallSectionComparison_smul F T W.1
        ((T.obj.1.gamma W).dpow ((n : ℕ) - 1) x) _).trans
        (congrArg (fun v : abelianGlobalSections (F.obj ((smallOpensFunctor T).obj W.1).obj.1) =>
          (W.1.ι.appLE W.1 ⊤ (fun y _ => y.property)
            ((T.obj.1.gamma W).dpow ((n : ℕ) - 1) x) :
            Γ(((smallOpensFunctor T).obj W.1).obj.1.thickening, ⊤)) • v)
          (fromSmallSection_compare B F hF d T W.1 x))).symm)

/-- A small sheaf derivation determines a family only on small objects.
No component on another big object is constructed or selected. -/
def SmallRestrictionSDerivation.fromSmall :
    SmallRestrictionSDerivation B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed F where
  component := fromSmallComponent B F hF d
  natural := fromSmallComponent_natural B F hF d
  dividedPower T W n {x} hx := fromSmallSection_dividedPower B F hF d T W n x hx

/-- The reconstructed family has the displayed local formula, without any
choice of a big extension. -/
theorem SmallRestrictionSDerivation.fromSmall_component_d
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (W : T.obj.1.thickening.Opens)
    (a : Γ(T.obj.1.thickening, W)) :
    ((fromSmall B F hF d).component T).d (X := op W) a =
      smallSectionComparisonInv p B.toSpec B.prime_nilpotent F hF T W
        (d.component ((smallOpensFunctor T).obj W)
          (W.ι.appLE W ⊤ (fun y _ => y.property) a)) := rfl

variable (E : SmallRestrictionSDerivation B.scheme B.ideal B.dividedPowers B.compatible
  B.source B.sourceToClosed F)

set_option backward.isDefEq.respectTransparency false in
/-- On an open restriction, a small family satisfies the specified coefficient
comparison formula. This follows from its naturality for `T|W ⟶ T`. -/
theorem SmallRestrictionSDerivation.component_open
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (W : T.obj.1.thickening.Opens)
    (a : Γ(T.obj.1.thickening, W)) :
    smallSectionComparison F T W ((E.component T).d (X := op W) a) =
      (E.component ((smallOpensFunctor T).obj W)).d
        (W.ι.appLE W ⊤ (fun y _ => y.property) a) := by
  let f := smallOpenInclusion T W
  let sq : CommSq f.hom.thickening.toShHom
      ((smallOpensFunctor T).obj W).obj.1.thickeningToBase.toShHom
      T.obj.1.thickeningToBase.toShHom (𝟙 B.scheme.toRingedSpace) :=
    ⟨by simpa only [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom,
        Category.comp_id] using
        congrArg (fun g : ((smallOpensFunctor T).obj W).obj.1.thickening ⟶ B.scheme =>
          g.toLRSHom.toShHom) f.hom.base_comm⟩
  have hn := (RingedSpace.Hom.Differentials.comparison_differentialDesc_iff sq
    (E.component T) (E.component ((smallOpensFunctor T).obj W))
    (F.comparison f.hom)).mp (E.natural f)
  rw [smallSectionComparison_eq_adjoint]
  have hna := hn (op W) a
  change ((((Scheme.Modules.pullbackPushforwardAdjunction W.ι).homEquiv _ _)
    (F.comparison (smallOpenInclusion T W).hom)).val.app (op W)
      ((E.component T).d a)) =
    (E.component ((smallOpensFunctor T).obj W)).d (W.ι.app W a) at hna
  exact (congrArg (fun m => (F.obj ((smallOpensFunctor T).obj W).obj.1).val.map
    (homOfLE (show ⊤ ≤ W.ι ⁻¹ᵁ W from fun y _ => y.property)).op m) hna).trans
    ((E.component ((smallOpensFunctor T).obj W)).d_map
      (homOfLE (show ⊤ ≤ W.ι ⁻¹ᵁ W from fun y _ => y.property)).op
      (W.ι.app W a)).symm

/-- Naturality at the top open follows from the family naturality law. -/
theorem SmallRestrictionSDerivation.toSmall_natural
    {T U : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed} (f : T ⟶ U) (a : Γ(U.obj.1.thickening, ⊤)) :
    (E.component T).d (f.hom.thickening.appTop a) =
      (smallCoefficients p B.toSpec B.prime_nilpotent F hF).val.map f.op
        ((E.component U).d a) := by
  let sq : CommSq f.hom.thickening.toShHom T.obj.1.thickeningToBase.toShHom
      U.obj.1.thickeningToBase.toShHom (𝟙 B.scheme.toRingedSpace) :=
    ⟨by simpa only [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom,
        Category.comp_id] using
        congrArg (fun g : T.obj.1.thickening ⟶ B.scheme => g.toLRSHom.toShHom)
          f.hom.base_comm⟩
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f.hom.thickening
  have hn := congrArg (adj.homEquiv _ _) (E.natural f)
  simp only [Adjunction.homEquiv_naturality_left] at hn
  have he := congrArg (fun k => k.val.app (op ⊤)
    ((RingedSpace.Hom.universalDerivation U.obj.1.thickeningToBase.toShHom).d a)) hn
  have eval_comp {M N P : U.obj.1.thickening.Modules} (c : M ⟶ N) (g : N ⟶ P)
      (x : M.val.obj (op ⊤)) :
      (c ≫ g).val.app (op ⊤) x = g.val.app (op ⊤) (c.val.app (op ⊤) x) := rfl
  have hc := RingedSpace.Hom.Differentials.comparison_d sq a
  have hU := congrArg (fun d => d.d (X := op ⊤) a)
    (RingedSpace.Hom.differentialDesc_fac U.obj.1.thickeningToBase.toShHom
      (E.component U))
  have hT := congrArg (fun d => d.d (X := op ⊤) (f.hom.thickening.appTop a))
    (RingedSpace.Hom.differentialDesc_fac T.obj.1.thickeningToBase.toShHom
      (E.component T))
  exact hT.symm.trans
    ((congrArg ((RingedSpace.Hom.differentialDesc T.obj.1.thickeningToBase.toShHom
      (E.component T)).val.app (op ⊤)) hc.symm).trans
        (he.symm.trans (congrArg
          (((adj.homEquiv _ _) (F.comparison f.hom)).val.app (op ⊤)) hU)))

/-- Relative derivations annihilate sections from every factoring base open. -/
theorem SmallRestrictionSDerivation.toSmall_base_vanish
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (V : B.scheme.Opens)
    (h : ⊤ ≤ T.obj.1.thickeningToBase ⁻¹ᵁ V) (a : Γ(B.scheme, V)) :
    (E.component T).d (T.obj.1.thickeningToBase.appLE V ⊤ h a) = 0 := by
  let f := T.obj.1.thickeningToBase
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.toShHom.hom.base
  let η := adj.unit.app B.scheme.sheaf
  have fac := (adj.homEquiv _ _).apply_symm_apply
    (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom)
  have he := CategoryTheory.congr_fun
    (congrArg (fun k => k.hom.app (op V)) fac) a
  change (RingedSpace.Hom.inverseImageStructureSheafHomComm f.toShHom).hom.app
    (op (f ⁻¹ᵁ V)) (η.hom.app (op V) a) = f.app V a at he
  have hz : (E.component T).d (f.app V a) = 0 := by
    rw [← he]
    exact (E.component T).d_app (η.hom.app (op V) a)
  change (E.component T).d
    (T.obj.1.thickening.presheaf.map (homOfLE h).op (f.app V a)) = 0
  exact ((E.component T).d_map (homOfLE h).op (f.app V a)).trans
    ((congrArg (fun m => (F.obj T.obj.1).val.map (homOfLE h).op m) hz).trans
      (map_zero _))

/-- Affine divided powers are transported along the actual open comparison. -/
theorem SmallRestrictionSDerivation.toSmall_dividedPower
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (W : T.obj.1.thickening.affineOpens)
    (n : ℕ+) (x : Γ(T.obj.1.thickening, W)) (hx : x ∈ T.obj.1.ideal.ideal W) :
    (E.component ((smallOpensFunctor T).obj W.1)).d
        (W.1.ι.appLE W.1 ⊤ (fun y _ => y.property) ((T.obj.1.gamma W).dpow (n : ℕ) x)) =
      (W.1.ι.appLE W.1 ⊤ (fun y _ => y.property)
        ((T.obj.1.gamma W).dpow ((n : ℕ) - 1) x) :
          Γ(((smallOpensFunctor T).obj W.1).obj.1.thickening, ⊤)) •
        (E.component ((smallOpensFunctor T).obj W.1)).d
          (W.1.ι.appLE W.1 ⊤ (fun y _ => y.property) x) := by
  letI : Module Γ(W.1.toScheme, ⊤)
      (abelianGlobalSections (F.obj ((smallOpensFunctor T).obj W.1).obj.1)) :=
    abelianGlobalSectionsModule _
  calc
    _ = smallSectionComparison F T W.1
        ((E.component T).d ((T.obj.1.gamma W).dpow (n : ℕ) x)) :=
      (E.component_open B F T W.1 _).symm
    _ = smallSectionComparison F T W.1
        ((T.obj.1.gamma W).dpow ((n : ℕ) - 1) x • (E.component T).d x) :=
      congrArg (smallSectionComparison F T W.1) (E.dividedPower T W n hx)
    _ = _ :=
      (smallSectionComparison_smul F T W.1
        ((T.obj.1.gamma W).dpow ((n : ℕ) - 1) x) _).trans
        (congrArg (fun v : abelianGlobalSections (F.obj ((smallOpensFunctor T).obj W.1).obj.1) =>
          (W.1.ι.appLE W.1 ⊤ (fun y _ => y.property)
            ((T.obj.1.gamma W).dpow ((n : ℕ) - 1) x) : Γ(W.1.toScheme, ⊤)) • v)
          (E.component_open B F T W.1 x))

/-- Forward transport from a small family is evaluation at top opens. -/
def SmallRestrictionSDerivation.toSmall :
    AlgebraicGeometry.Scheme.Crystalline.SDerivation B
      (smallCoefficients p B.toSpec B.prime_nilpotent F hF) where
  component T := (E.component T).d (X := op ⊤)
  natural := toSmall_natural B F hF E
  leibniz T a b := (E.component T).d_mul a b
  base_vanish := toSmall_base_vanish B F E
  dividedPower := toSmall_dividedPower B F E

@[simp]
theorem SmallRestrictionSDerivation.toSmall_component
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (a : Γ(T.obj.1.thickening, ⊤)) :
    (E.toSmall B F hF).component T a = (E.component T).d a := rfl

/-- The small-family forward construction agrees with the original restriction
of an already supplied big derivation. -/
theorem SDerivation.smallRestriction_toSmall :
    D.smallRestriction.toSmall B F hF = D.toSmall B F hF := by
  apply AlgebraicGeometry.Scheme.Crystalline.SDerivation.ext
  intro T
  rfl

/-- On the top open the canonical comparison is the original small coefficient
restriction map. Hence reconstruction recovers the supplied small component. -/
theorem SmallRestrictionSDerivation.fromSmallSection_top
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (a : Γ(T.obj.1.thickening, ⊤)) :
    fromSmallSection B F hF d T ⊤ a = d.component T a := by
  apply smallSectionComparison_injective p B.toSpec B.prime_nilpotent F hF T ⊤
  have hr : (⊤ : T.obj.1.thickening.Opens).ι.appLE ⊤ ⊤
      (fun y _ => y.property) = (smallOpenInclusion T ⊤).hom.thickening.appTop :=
    Scheme.Hom.appLE_eq_app _
  exact (fromSmallSection_compare B F hF d T ⊤ a).trans
    ((congrArg (d.component ((smallOpensFunctor T).obj ⊤))
      (CategoryTheory.congr_fun hr a)).trans ((d.natural (smallOpenInclusion T ⊤) a).trans
      (smallSectionComparison_top F T (d.component T a)).symm))

@[simp]
theorem SmallRestrictionSDerivation.toSmall_fromSmall :
    (fromSmall B F hF d).toSmall B F hF = d := by
  apply AlgebraicGeometry.Scheme.Crystalline.SDerivation.ext
  intro T
  ext a
  exact fromSmallSection_top B F hF d T a

@[simp]
theorem SmallRestrictionSDerivation.fromSmall_toSmall :
    fromSmall B F hF (E.toSmall B F hF) = E := by
  apply SmallRestrictionSDerivation.ext
  intro T
  ext W a
  change fromSmallSection B F hF (E.toSmall B F hF) T W.unop a = _
  apply smallSectionComparison_injective p B.toSpec B.prime_nilpotent F hF T W.unop
  exact (fromSmallSection_compare B F hF (E.toSmall B F hF) T W.unop a).trans
    (E.component_open B F T W.unop a).symm

/-- The equivalence concerns precisely small families, with no claim about
recovering unrestricted big derivations. Both functions are explicit. -/
def smallRestrictionDerivationEquiv :
    SmallRestrictionSDerivation B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed F ≃
    AlgebraicGeometry.Scheme.Crystalline.SDerivation B
      (smallCoefficients p B.toSpec B.prime_nilpotent F hF) where
  toFun := SmallRestrictionSDerivation.toSmall B F hF
  invFun := SmallRestrictionSDerivation.fromSmall B F hF
  left_inv := SmallRestrictionSDerivation.fromSmall_toSmall B F hF
  right_inv := SmallRestrictionSDerivation.toSmall_fromSmall B F hF

end

end CrystallineModuleSheaf
