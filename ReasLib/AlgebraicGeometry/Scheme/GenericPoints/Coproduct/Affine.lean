module

public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Coproduct.FiniteComponents
public import ReasLib.RingTheory.Localization.TotalQuotient
public import ReasLib.RingTheory.Localization.TotalQuotient.Product
public import ReasLib.RingTheory.Normalization.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.Tactic.CrossRefAttribute

/-!
# Generic-point coproducts over affine opens

The map from a scheme to the coproduct of the spectra of its generic-point
residue fields gives an explicit algebra structure on sections over the
preimage of an affine open. For a reduced scheme with finitely many components
on compact opens, these sections form the total quotient ring.
-/

@[expose] public section

open scoped AlgebraicGeometry nonZeroDivisors
open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace GenericPointCoproduct.Affine

/-- The algebra structure on sections over an affine preimage induced by the
generic-point coproduct morphism. -/
@[reducible]
noncomputable instance sectionsAlgebra
    {X : Scheme.{u}} (U : X.affineOpens) :
    Algebra Γ(X, (U : X.Opens))
      Γ(genericPointSpectrumCoproduct X,
        genericPointSpectrumCoproductTo X ⁻¹ᵁ (U : X.Opens)) :=
  ((genericPointSpectrumCoproductTo X).app (U : X.Opens)).hom.toAlgebra

/-- The algebra map on affine-preimage sections is the map on sections induced
by the generic-point coproduct morphism. -/
theorem algebraMap_apply
    {X : Scheme.{u}} (U : X.affineOpens) :
    @algebraMap Γ(X, (U : X.Opens))
        Γ(genericPointSpectrumCoproduct X,
          genericPointSpectrumCoproductTo X ⁻¹ᵁ (U : X.Opens))
        _ _ (sectionsAlgebra U) =
      ((genericPointSpectrumCoproductTo X).app (U : X.Opens)).hom := rfl

section FractionPi

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

set_option maxHeartbeats 2000000 in
/-- An open embedding preserves and reflects generic points of components. -/
private theorem genericPoint_openEmbedding {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (f : A → B) (hf : Topology.IsOpenEmbedding f) (a : A) :
    a ∈ genericPoints A ↔ f a ∈ genericPoints B := by
  constructor
  · intro ha
    let C : irreducibleComponents B :=
      ⟨irreducibleComponent (f a), irreducibleComponent_mem_irreducibleComponents (f a)⟩
    have hpre := preimage_mem_irreducibleComponents C.2 hf
      ⟨f a, mem_irreducibleComponent, a, rfl⟩
    have hsub : closure ({a} : Set A) ⊆ f ⁻¹' (C : Set B) :=
      closure_minimal (by simpa using (mem_irreducibleComponent (x := f a)))
        ((isClosed_of_mem_irreducibleComponents C.1 C.2).preimage hf.continuous)
    have heq : closure ({a} : Set A) = f ⁻¹' (C : Set B) :=
      Set.Subset.antisymm hsub (ha.2 hpre.1 hsub)
    have hc : closure (f '' (f ⁻¹' (C : Set B))) = C :=
      closure_image_preimage_of_isPreirreducible f hf.isOpenMap C.1
        ⟨a, mem_irreducibleComponent⟩ C.2.1.2
        (isClosed_of_mem_irreducibleComponents C.1 C.2)
    change closure ({f a} : Set B) ∈ irreducibleComponents B
    convert C.2 using 1
    calc
      closure ({f a} : Set B) = closure (f '' closure ({a} : Set A)) := by
        rw [closure_image_closure hf.continuous]
        simp
      _ = closure (f '' (f ⁻¹' (C : Set B))) := by rw [heq]
      _ = C := hc
  · intro ha
    have hpre := preimage_mem_irreducibleComponents ha hf
      ⟨f a, subset_closure (Set.mem_singleton _), a, rfl⟩
    change closure ({a} : Set A) ∈ irreducibleComponents A
    convert hpre using 1
    rw [hf.isOpenMap.preimage_closure_eq_closure_preimage hf.continuous]
    rw [← Set.image_singleton, Set.preimage_image_eq _ hf.injective]

set_option maxHeartbeats 2000000 in
/-- The generic point corresponding to a minimal prime of an affine section ring. -/
noncomputable def genericPointOfMinimalPrime {X : Scheme.{u}} (U : X.affineOpens)
    (q : minimalPrimes Γ(X, (U : X.Opens))) : genericPoints X :=
  ⟨U.2.fromSpec ⟨q.1, q.2.isPrime⟩, by
    apply (genericPoint_openEmbedding U.2.fromSpec
      (inferInstance : IsOpenImmersion U.2.fromSpec).base_open _).mp
    change closure ({(⟨q.1, q.2.isPrime⟩ : PrimeSpectrum Γ(X, (U : X.Opens)))} : Set (PrimeSpectrum Γ(X, (U : X.Opens)))) ∈ irreducibleComponents (PrimeSpectrum Γ(X, (U : X.Opens)))
    rw [← PrimeSpectrum.vanishingIdeal_mem_minimalPrimes,
      PrimeSpectrum.vanishingIdeal_singleton]
    exact q.2⟩

set_option maxHeartbeats 2000000 in
/-- The residue field of this generic point is the fraction field of the domain quotient. -/
noncomputable def genericResidueFieldIso {X : Scheme.{u}} (U : X.affineOpens)
    (q : minimalPrimes Γ(X, (U : X.Opens))) :
    X.residueField (genericPointOfMinimalPrime U q).1 ≅
      CommRingCat.of (FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1)) := by
  let p : Spec Γ(X, (U : X.Opens)) := ⟨q.1, q.2.isPrime⟩
  change X.residueField (U.2.fromSpec p) ≅ _
  exact asIso (U.2.fromSpec.residueFieldMap p) ≪≫
    Scheme.Spec.residueFieldIso _ p ≪≫
      (IsLocalization.algEquiv (nonZeroDivisors (Γ(X, (U : X.Opens)) ⧸ q.1))
        q.1.ResidueField (FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1))).toRingEquiv.toCommRingCatIso

set_option maxHeartbeats 2000000 in
/-- Distinct minimal primes give distinct generic points in the scheme. -/
theorem genericPointOfMinimalPrime_injective {X : Scheme.{u}} (U : X.affineOpens) :
    Function.Injective (genericPointOfMinimalPrime U) := by
  intro q r h
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  change U.2.fromSpec ⟨q.1, q.2.isPrime⟩ = U.2.fromSpec ⟨r.1, r.2.isPrime⟩ at h'
  exact congrArg PrimeSpectrum.asIdeal
    ((inferInstance : IsOpenImmersion U.2.fromSpec).base_open.injective h')

set_option maxHeartbeats 2000000 in
/-- The coproduct of the fraction-field spectra embeds as the generic points over the affine open. -/
noncomputable def genericCoproductMap {X : Scheme.{u}} (U : X.affineOpens) :
    (∐ fun q : minimalPrimes Γ(X, (U : X.Opens)) ↦
      Spec (CommRingCat.of (FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1)))) ⟶
      genericPointSpectrumCoproduct X :=
  Sigma.desc fun q ↦ Spec.map (genericResidueFieldIso U q).hom ≫
    Sigma.ι (fun η : genericPoints X ↦ Spec (X.residueField η.1)) (genericPointOfMinimalPrime U q)

set_option maxHeartbeats 2000000 in
/-- The componentwise residue-field identifications give an open immersion of coproducts. -/
instance genericCoproductMap_open {X : Scheme.{u}} (U : X.affineOpens) :
    IsOpenImmersion (genericCoproductMap U) := by
  letI (q : minimalPrimes Γ(X, (U : X.Opens))) : IsOpenImmersion
      (Spec.map (genericResidueFieldIso U q).hom ≫
        Sigma.ι (fun η : genericPoints X ↦ Spec (X.residueField η.1)) (genericPointOfMinimalPrime U q)) := by
    change IsOpenImmersion ((Scheme.Spec.mapIso (genericResidueFieldIso U q).op).hom ≫ _)
    infer_instance
  apply isOpenImmersion_sigmaDesc
  intro q r hqr
  apply Set.disjoint_left.mpr
  rintro z ⟨a, rfl⟩ ⟨b, h⟩
  have h' := (sigmaι_eq_iff (fun η : genericPoints X ↦ Spec (X.residueField η.1))
    (genericPointOfMinimalPrime U r) (genericPointOfMinimalPrime U q) _ _).mp h
  exact hqr (genericPointOfMinimalPrime_injective U (congrArg Sigma.fst h').symm)

set_option maxHeartbeats 2000000 in
/-- This open immersion covers exactly the generic-point coproduct over the affine open. -/
theorem genericCoproductMap_range {X : Scheme.{u}} (U : X.affineOpens) :
    Set.range (genericCoproductMap U) =
      (genericPointSpectrumCoproductTo X) ⁻¹' (U : Set X) := by
  let F := fun q : minimalPrimes Γ(X, (U : X.Opens)) ↦
    Spec (CommRingCat.of (FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1)))
  let G := fun η : genericPoints X ↦ Spec (X.residueField η.1)
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨⟨q, a⟩, rfl⟩ := (sigmaMk F).surjective a
    rw [sigmaMk_mk]
    change (Sigma.ι F q ≫ genericCoproductMap U ≫ genericPointSpectrumCoproductTo X) a ∈ (U : X.Opens)
    simp only [genericCoproductMap, Sigma.ι_desc_assoc, Category.assoc,
      genericPointSpectrumCoproductTo_ι]
    change X.fromSpecResidueField (genericPointOfMinimalPrime U q).1 _ ∈ (U : X.Opens)
    rw [X.fromSpecResidueField_apply]
    change U.2.fromSpec ⟨q.1, q.2.isPrime⟩ ∈ (U : X.Opens)
    exact (congrArg (fun V : Set X ↦ U.2.fromSpec ⟨q.1, q.2.isPrime⟩ ∈ V)
      U.2.range_fromSpec).mp ⟨_, rfl⟩
  · intro hz
    obtain ⟨⟨η, a⟩, rfl⟩ := (sigmaMk G).surjective z
    rw [sigmaMk_mk] at hz ⊢
    have hη : η.1 ∈ (U : X.Opens) := by
      change (Sigma.ι G η ≫ genericPointSpectrumCoproductTo X) a ∈ (U : X.Opens) at hz
      rw [genericPointSpectrumCoproductTo_ι, X.fromSpecResidueField_apply] at hz
      exact hz
    obtain ⟨p, hp⟩ := (show η.1 ∈ Set.range U.2.fromSpec from U.2.range_fromSpec.symm ▸ hη)
    have hpg : p ∈ genericPoints (Spec Γ(X, (U : X.Opens))) := by
      apply (genericPoint_openEmbedding U.2.fromSpec
        (inferInstance : IsOpenImmersion U.2.fromSpec).base_open p).mpr
      exact hp.symm ▸ η.2
    have hpmin : p.asIdeal ∈ minimalPrimes Γ(X, (U : X.Opens)) := by
      rw [← PrimeSpectrum.vanishingIdeal_singleton p]
      exact PrimeSpectrum.vanishingIdeal_mem_minimalPrimes.mpr hpg
    let q : minimalPrimes Γ(X, (U : X.Opens)) := ⟨p.asIdeal, hpmin⟩
    have he : genericPointOfMinimalPrime U q = η := Subtype.ext hp
    let b := (Spec.map (genericResidueFieldIso U q).hom) ≫
      (eqToIso (congrArg G he)).hom
    obtain ⟨c, hc⟩ := ((TopCat.isIso_iff_isHomeomorph b.base).mp inferInstance).surjective a
    refine ⟨Sigma.ι F q c, ?_⟩
    change (Sigma.ι F q ≫ genericCoproductMap U) c = _
    rw [show Sigma.ι F q ≫ genericCoproductMap U = _ from Sigma.ι_desc _ _]
    have ht : b ≫ Sigma.ι G η = Spec.map (genericResidueFieldIso U q).hom ≫
        Sigma.ι G (genericPointOfMinimalPrime U q) := by
      dsimp only [b]
      subst he
      change Spec.map (genericResidueFieldIso U q).hom ≫
        𝟙 (Spec (X.residueField (genericPointOfMinimalPrime U q).1)) ≫ _ = _
      rw [Category.id_comp]
      rfl
    rw [← ht]
    change Sigma.ι G η (b c) = _
    rw [hc]


set_option maxHeartbeats 2000000 in
/-- Sections over the affine preimage are the finite product of the component fraction fields. -/
noncomputable def sectionsIsoFractionPi {X : Scheme.{u}}
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X] (U : X.affineOpens) :
    Γ(genericPointSpectrumCoproduct X, genericPointSpectrumCoproductTo X ⁻¹ᵁ (U : X.Opens)) ≅
      CommRingCat.of ((q : minimalPrimes Γ(X, (U : X.Opens))) →
        FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1)) := by
  letI : Finite (minimalPrimes Γ(X, (U : X.Opens))) :=
    Scheme.affineOpen_sections_finite_minimalPrimes U
  let j := genericCoproductMap U
  let h : j ''ᵁ ⊤ = genericPointSpectrumCoproductTo X ⁻¹ᵁ (U : X.Opens) := by
    rw [j.image_top_eq_opensRange]
    exact Opens.ext (genericCoproductMap_range U)
  exact (genericPointSpectrumCoproduct X).presheaf.mapIso (eqToIso h).op ≪≫
    j.appIso ⊤ ≪≫ (Scheme.Γ.mapIso (asIso (sigmaSpec fun q : minimalPrimes Γ(X, (U : X.Opens)) ↦
      CommRingCat.of (FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1)))).op).symm ≪≫ Scheme.ΓSpecIso _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The residue-field identification respects the canonical map from the affine chart. -/
theorem genericResidueFieldIso_to {X : Scheme.{u}} (U : X.affineOpens)
    (q : minimalPrimes Γ(X, (U : X.Opens))) :
    Spec.map (genericResidueFieldIso U q).hom ≫
        X.fromSpecResidueField (genericPointOfMinimalPrime U q).1 =
      Spec.map (CommRingCat.ofHom
        ((algebraMap (Γ(X, (U : X.Opens)) ⧸ q.1)
          (FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1))).comp (Ideal.Quotient.mk q.1))) ≫
        U.2.fromSpec := by
  let p : Spec Γ(X, (U : X.Opens)) := ⟨q.1, q.2.isPrime⟩
  let e := IsLocalization.algEquiv (nonZeroDivisors (Γ(X, (U : X.Opens)) ⧸ q.1))
    q.1.ResidueField (FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1))
  let a := Scheme.Spec.residueFieldIso Γ(X, (U : X.Opens)) p
  have ha : Spec.map a.hom ≫ (Spec Γ(X, (U : X.Opens))).fromSpecResidueField p =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, (U : X.Opens)) q.1.ResidueField)) := by
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
    rw [← Spec.map_comp_assoc]
    change Spec.map (a.inv ≫ a.hom) ≫ _ = _
    rw [a.inv_hom_id, Spec.map_id, Category.id_comp]
  have ha' := congrArg (fun t ↦ t ≫ U.2.fromSpec) ha
  have he : CommRingCat.ofHom (algebraMap Γ(X, (U : X.Opens)) q.1.ResidueField) ≫
      e.toRingEquiv.toCommRingCatIso.hom = CommRingCat.ofHom
        ((algebraMap (Γ(X, (U : X.Opens)) ⧸ q.1)
          (FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1))).comp (Ideal.Quotient.mk q.1)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change e (algebraMap (Γ(X, (U : X.Opens)) ⧸ q.1) _ (Ideal.Quotient.mk q.1 r)) = _
    exact e.commutes _
  change Spec.map ((U.2.fromSpec.residueFieldMap p) ≫ a.hom ≫
    e.toRingEquiv.toCommRingCatIso.hom) ≫ X.fromSpecResidueField (U.2.fromSpec p) = _
  simp only [Spec.map_comp, Category.assoc]
  rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  rw [← Category.assoc (Spec.map a.hom), ha', ← Spec.map_comp_assoc, he]


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The coproduct map respects the quotient maps from the affine section ring. -/
theorem genericCoproductMap_to {X : Scheme.{u}} (U : X.affineOpens) :
    genericCoproductMap U ≫ genericPointSpectrumCoproductTo X =
      sigmaSpec (fun q : minimalPrimes Γ(X, (U : X.Opens)) ↦
        CommRingCat.of (FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1))) ≫
        Spec.map (CommRingCat.ofHom (RingHom.pi fun q : minimalPrimes Γ(X, (U : X.Opens)) ↦
          (algebraMap (Γ(X, (U : X.Opens)) ⧸ q.1) (FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1))).comp
            (Ideal.Quotient.mk q.1))) ≫ U.2.fromSpec := by
  apply Sigma.hom_ext
  intro q
  simp only [genericCoproductMap, Sigma.ι_desc_assoc, Category.assoc,
    genericPointSpectrumCoproductTo_ι, genericResidueFieldIso_to, ι_sigmaSpec_assoc]
  rw [← Spec.map_comp_assoc]
  rfl


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The preceding compatibility on schemes gives the corresponding compatibility on sections. -/
theorem genericCoproductMap_app {X : Scheme.{u}} (U : X.affineOpens)
    (e : (⊤ : (∐ fun q : minimalPrimes Γ(X, (U : X.Opens)) ↦
      Spec (CommRingCat.of (FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1)))).Opens) ≤
      genericCoproductMap U ⁻¹ᵁ genericPointSpectrumCoproductTo X ⁻¹ᵁ (U : X.Opens)) :
    (genericPointSpectrumCoproductTo X).app (U : X.Opens) ≫
      (genericCoproductMap U).appLE _ ⊤ e =
      CommRingCat.ofHom (RingHom.pi fun q : minimalPrimes Γ(X, (U : X.Opens)) ↦
        (algebraMap (Γ(X, (U : X.Opens)) ⧸ q.1) (FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1))).comp
          (Ideal.Quotient.mk q.1)) ≫ (Scheme.ΓSpecIso _).inv ≫
        (sigmaSpec fun q : minimalPrimes Γ(X, (U : X.Opens)) ↦
          CommRingCat.of (FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1))).appTop := by
  let j := genericCoproductMap U
  let σ := sigmaSpec fun q : minimalPrimes Γ(X, (U : X.Opens)) ↦
    CommRingCat.of (FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1))
  let f := CommRingCat.ofHom (RingHom.pi fun q : minimalPrimes Γ(X, (U : X.Opens)) ↦
    (algebraMap (Γ(X, (U : X.Opens)) ⧸ q.1) (FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1))).comp
      (Ideal.Quotient.mk q.1))
  have hself : (⊤ : (Spec Γ(X, (U : X.Opens))).Opens) ≤ U.2.fromSpec ⁻¹ᵁ (U : X.Opens) := by simp
  have hs : U.2.fromSpec.appLE (U : X.Opens) ⊤ hself = (Scheme.ΓSpecIso _).inv := by
    simp only [Scheme.Hom.appLE, U.2.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    simp
  have hc {A B : Scheme.{u}} (f g : A ⟶ B) (h : f = g)
      (V : B.Opens) (W : A.Opens) (e₁ : W ≤ f ⁻¹ᵁ V) (e₂ : W ≤ g ⁻¹ᵁ V) :
      f.appLE V W e₁ = g.appLE V W e₂ := by subst h; rfl
  have h := hc _ _ (genericCoproductMap_to U) (U : X.Opens) ⊤ e (by simp)
  rw [Scheme.Hom.comp_appLE] at h
  have hright : (σ ≫ Spec.map f ≫ U.2.fromSpec).appLE (U : X.Opens) ⊤ (by simp) =
      U.2.fromSpec.appLE (U : X.Opens) ⊤ hself ≫ (Spec.map f).appTop ≫ σ.appTop := by
    have hcomp := Scheme.Hom.appLE_comp_appLE (σ ≫ Spec.map f) U.2.fromSpec
      (U : X.Opens) ⊤ ⊤ hself (show ⊤ ≤ (σ ≫ Spec.map f) ⁻¹ᵁ ⊤ by simp)
    have htop : (σ ≫ Spec.map f).appLE ⊤ ⊤ (show ⊤ ≤ (σ ≫ Spec.map f) ⁻¹ᵁ ⊤ by simp) =
        (σ ≫ Spec.map f).appTop := by
      simp [Scheme.Hom.appLE]
    calc
      _ = U.2.fromSpec.appLE (U : X.Opens) ⊤ hself ≫
          (σ ≫ Spec.map f).appLE ⊤ ⊤ (by simp) := hcomp.symm
      _ = U.2.fromSpec.appLE (U : X.Opens) ⊤ hself ≫
          (σ ≫ Spec.map f).appTop :=
        congrArg (fun t ↦ U.2.fromSpec.appLE (U : X.Opens) ⊤ hself ≫ t) htop
      _ = _ := rfl
  change (genericPointSpectrumCoproductTo X).app (U : X.Opens) ≫ j.appLE _ ⊤ e =
    f ≫ (Scheme.ΓSpecIso _).inv ≫ σ.appTop
  calc
    _ = (σ ≫ Spec.map f ≫ U.2.fromSpec).appLE (U : X.Opens) ⊤ (by simp) := h
    _ = U.2.fromSpec.appLE (U : X.Opens) ⊤ hself ≫ (Spec.map f).appTop ≫ σ.appTop := hright
    _ = (Scheme.ΓSpecIso Γ(X, (U : X.Opens))).inv ≫ (Spec.map f).appTop ≫ σ.appTop := by rw [hs]
    _ = _ := by
      simpa only [CommRingCat.of_carrier] using
        (Scheme.ΓSpecIso_inv_naturality_assoc f σ.appTop).symm


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The section comparison is compatible with the original affine section ring. -/
theorem sectionsIsoFractionPi_comp {X : Scheme.{u}}
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X] (U : X.affineOpens) :
    (genericPointSpectrumCoproductTo X).app (U : X.Opens) ≫
        (sectionsIsoFractionPi U).hom =
      CommRingCat.ofHom (RingHom.pi fun q : minimalPrimes Γ(X, (U : X.Opens)) ↦
        (algebraMap (Γ(X, (U : X.Opens)) ⧸ q.1) (FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1))).comp
          (Ideal.Quotient.mk q.1)) := by
  letI : Finite (minimalPrimes Γ(X, (U : X.Opens))) :=
    Scheme.affineOpen_sections_finite_minimalPrimes U
  let j := genericCoproductMap U
  let V := genericPointSpectrumCoproductTo X ⁻¹ᵁ (U : X.Opens)
  let h : j ''ᵁ ⊤ = V := by
    rw [j.image_top_eq_opensRange]
    exact Opens.ext (genericCoproductMap_range U)
  have hj : ⊤ ≤ j ⁻¹ᵁ V := by
    intro z hz
    exact (genericCoproductMap_range U).subset ⟨z, rfl⟩
  let k := (genericPointSpectrumCoproduct X).presheaf.mapIso (eqToIso h).op ≪≫ j.appIso ⊤
  have hk : k.hom = j.appLE V ⊤ hj := by
    apply (cancel_mono (j.appIso ⊤).inv).mp
    simp only [k, Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Scheme.Hom.appLE_appIso_inv]
    rfl
  let σ := sigmaSpec fun q : minimalPrimes Γ(X, (U : X.Opens)) ↦
    CommRingCat.of (FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1))
  let eσ := Scheme.Γ.mapIso (asIso σ).op
  let f := CommRingCat.ofHom (RingHom.pi fun q : minimalPrimes Γ(X, (U : X.Opens)) ↦
    (algebraMap (Γ(X, (U : X.Opens)) ⧸ q.1) (FractionRing (Γ(X, (U : X.Opens)) ⧸ q.1))).comp
      (Ideal.Quotient.mk q.1))
  change (genericPointSpectrumCoproductTo X).app (U : X.Opens) ≫
    k.hom ≫ eσ.inv ≫ (Scheme.ΓSpecIso _).hom = f
  rw [hk, ← Category.assoc, genericCoproductMap_app U hj]
  change (f ≫ (Scheme.ΓSpecIso _).inv ≫ eσ.hom) ≫ eσ.inv ≫ (Scheme.ΓSpecIso _).hom = f
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

end FractionPi

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Over a reduced scheme with finitely many components on compact opens,
sections of the generic-point coproduct over an affine open are a localization
of the affine section ring at its nonzerodivisors. -/
@[stacks 035P]
instance sectionsIsLocalization {X : Scheme.{u}} [IsReduced X]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (U : X.affineOpens) :
    @IsLocalization Γ(X, (U : X.Opens)) _
      (nonZeroDivisors Γ(X, (U : X.Opens)))
      Γ(genericPointSpectrumCoproduct X,
        genericPointSpectrumCoproductTo X ⁻¹ᵁ (U : X.Opens)) _
      (sectionsAlgebra U) := by
  let R := Γ(X, (U : X.Opens))
  let A := Γ(genericPointSpectrumCoproduct X, genericPointSpectrumCoproductTo X ⁻¹ᵁ (U : X.Opens))
  let F := (q : minimalPrimes R) → FractionRing (R ⧸ q.1)
  let e : A ≃ₐ[R] F :=
    { (sectionsIsoFractionPi U).commRingCatIsoToRingEquiv with
      commutes' := fun r ↦ by
        exact ConcreteCategory.congr_hom (sectionsIsoFractionPi_comp U) r }
  let eQ : FractionRing R ≃ₐ[R] F :=
    { Localization.totalQuotientEquivFractionRingPi R
        (Scheme.affineOpen_sections_finite_minimalPrimes U) with
      commutes' := fun r ↦ by
        funext q
        exact Localization.totalQuotientEquivFractionRingPi_algebraMap R
          (Scheme.affineOpen_sections_finite_minimalPrimes U) r q }
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors R) (eQ.trans e.symm)

namespace TotalQuotient

/-- The ring of sections over the generic-point coproduct preimage of an affine open
in a reduced scheme with finitely many irreducible components on compact opens is
its total quotient ring. -/
@[stacks 035P]
noncomputable def sectionsEquiv
    {X : Scheme.{u}} [IsReduced X]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (U : X.affineOpens) :
    Γ(genericPointSpectrumCoproduct X,
        genericPointSpectrumCoproductTo X ⁻¹ᵁ U) ≃ₐ[Γ(X, U)]
      Localization.totalQuotientRing Γ(X, U) :=
  IsLocalization.algEquiv (nonZeroDivisors Γ(X, U)) _ _

/-- The integral closure in the total quotient ring agrees with the integral
closure in sections over the affine preimage in the generic-point coproduct. -/
@[stacks 035P]
noncomputable def integralClosureEquiv
    {X : Scheme.{u}} [IsReduced X]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (U : X.affineOpens) :
    integralClosure Γ(X, U)
        Γ(genericPointSpectrumCoproduct X,
          genericPointSpectrumCoproductTo X ⁻¹ᵁ U) ≃ₐ[Γ(X, U)]
      integralClosure Γ(X, U) (Localization.totalQuotientRing Γ(X, U)) :=
  (sectionsEquiv U).mapIntegralClosure

/-- The preimage of an affine open in the normalization is the spectrum of the
integral closure of its section ring in its total quotient ring. -/
@[stacks 035P]
noncomputable def normalizationPreimageIso
    {X : Scheme.{u}} [IsReduced X]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
    (U : X.affineOpens) :
    (Scheme.Hom.fromNormalization (genericPointSpectrumCoproductTo X) ⁻¹ᵁ
        (U : X.Opens)).toScheme ≅
      Spec (CommRingCat.of (integralClosure Γ(X, U)
        (Localization.totalQuotientRing Γ(X, U)))) :=
  (U.2.preimage
      (Scheme.Hom.fromNormalization (genericPointSpectrumCoproductTo X))).isoSpec ≪≫
    (Scheme.Spec.mapIso (Scheme.Hom.normalizationObjIso
      (genericPointSpectrumCoproductTo X) U.2).op).symm ≪≫
    (Scheme.Spec.mapIso
      (integralClosureEquiv U).toRingEquiv.toCommRingCatIso.op).symm

section NormalizationChart

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The affine chart of the absolute normalization obtained from the canonical
integral-closure equivalence. -/
noncomputable def normalizationChart {X : Scheme.{u}} [IsReduced X]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X] (U : X.affineOpens) :
    Spec (CommRingCat.of (_root_.Normalization.normalizationRing Γ(X, U))) ⟶ X.normalization :=
  Spec.map (integralClosureEquiv U).toRingEquiv.toCommRingCatIso.hom ≫
    (genericPointSpectrumCoproductTo X).normalizationOpenCover.f U

/-- This chart is an open immersion into the existing relative normalization. -/
instance normalizationChart_open {X : Scheme.{u}} [IsReduced X]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X] (U : X.affineOpens) :
    IsOpenImmersion (normalizationChart U) := by
  change IsOpenImmersion
    ((Scheme.Spec.mapIso (integralClosureEquiv U).toRingEquiv.toCommRingCatIso.op).hom ≫ _)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The chart respects the algebra map from the original affine open. -/
@[reassoc]
theorem normalizationChart_to {X : Scheme.{u}} [IsReduced X]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X] (U : X.affineOpens) :
    normalizationChart U ≫ X.normalizationTo =
      Spec.map (CommRingCat.ofHom
        (algebraMap Γ(X, U) (_root_.Normalization.normalizationRing Γ(X, U)))) ≫ U.2.fromSpec := by
  dsimp only [normalizationChart]
  rw [Category.assoc, Scheme.Hom.ι_fromNormalization, ← Spec.map_comp_assoc]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (integralClosureEquiv U).commutes r

set_option backward.isDefEq.respectTransparency false in
/-- This chart covers exactly the inverse image of the original affine open. -/
theorem normalizationChart_range {X : Scheme.{u}} [IsReduced X]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X] (U : X.affineOpens) :
    Set.range (normalizationChart U) = X.normalizationTo ⁻¹' (U : Set X) := by
  have he : Function.Surjective
      (Spec.map (integralClosureEquiv U).toRingEquiv.toCommRingCatIso.hom) :=
    ((TopCat.isIso_iff_isHomeomorph _).mp inferInstance).surjective
  have hh : Set.range (normalizationChart U) =
      Set.range ((genericPointSpectrumCoproductTo X).normalizationOpenCover.f U) := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, rfl⟩ := he a
      exact ⟨b, rfl⟩
  exact hh.trans (congrArg (fun V : X.normalization.Opens ↦ (V : Set X.normalization))
    ((genericPointSpectrumCoproductTo X).fromNormalization_preimage U).symm)

end NormalizationChart

end TotalQuotient

end GenericPointCoproduct.Affine

end AlgebraicGeometry
