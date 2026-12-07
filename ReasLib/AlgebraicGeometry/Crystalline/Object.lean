module

public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.DividedPowerThickening
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.RingTheory.Localization.AtPrime.Int

open AlgebraicGeometry CategoryTheory

@[expose] public section

universe u

/-- Compatibility on basic opens implies compatibility on every inclusion of affine opens.
The comparison is checked on common basic open neighbourhoods. -/
theorem crystallineObject_isDPMorphism_restrict
    (T : Scheme.{u}) (J : T.IdealSheafData)
    (δ : ∀ V : T.affineOpens, DividedPowers (J.ideal V))
    (hδ : ∀ (V : T.affineOpens) (f : Γ(T, V)),
      (δ V).IsDPMorphism (δ (T.affineBasicOpen f))
        (T.presheaf.map (homOfLE (T.basicOpen_le f)).op).hom)
    (V W : T.affineOpens) (hWV : W.1 ≤ V.1) :
    (δ V).IsDPMorphism (δ W) (T.presheaf.map (homOfLE hWV).op).hom := by
  refine ⟨(J.map_ideal hWV).le, ?_⟩
  intro n a ha
  apply TopCat.Presheaf.IsSheaf.section_ext T.IsSheaf
  intro x hx
  obtain ⟨f, g, e, hxf⟩ :=
    exists_basicOpen_le_affine_inter V.2 W.2 x ⟨hWV hx, hx⟩
  have hD : T.basicOpen g ≤ V.1 := e.ge.trans (T.basicOpen_le f)
  have hf : (δ V).IsDPMorphism (δ (T.affineBasicOpen g))
      (T.presheaf.map (homOfLE hD).op).hom := by
    have basic_of_eq (D : T.affineOpens) (hD : D = T.affineBasicOpen f) :
        (δ V).IsDPMorphism (δ D)
          (T.presheaf.map (homOfLE (hD.le.trans (T.affineBasicOpen_le f))).op).hom := by
      subst D
      exact hδ V f
    exact basic_of_eq _ (Subtype.ext e.symm)
  refine ⟨T.basicOpen g, T.basicOpen_le g, e ▸ hxf, ?_⟩
  have hg := (hδ W g).dpow_comp
    ((T.presheaf.map (homOfLE hWV).op).hom a) (J.ideal_le_comap_ideal hWV ha)
      (n := n)
  have hfg (b : Γ(T, V)) : (T.presheaf.map (homOfLE (T.basicOpen_le g)).op).hom
      ((T.presheaf.map (homOfLE hWV).op).hom b) =
      (T.presheaf.map (homOfLE hD).op).hom b := by
    rw [← CommRingCat.comp_apply, ← T.presheaf.map_comp]
    rfl
  change (T.presheaf.map (homOfLE (T.basicOpen_le g)).op).hom
      ((δ W).dpow n ((T.presheaf.map (homOfLE hWV).op).hom a)) =
    (T.presheaf.map (homOfLE (T.basicOpen_le g)).op).hom
      ((T.presheaf.map (homOfLE hWV).op).hom ((δ V).dpow n a))
  exact hg.symm.trans ((congrArg ((δ (T.affineBasicOpen g)).dpow n) (hfg a)).trans
    ((hf.dpow_comp a ha).trans (hfg ((δ V).dpow n a)).symm))

set_option backward.isDefEq.respectTransparency false in
/-- Divided-power compatibility can be checked on a basic open neighbourhood of every point. -/
theorem crystallineObject_isDPMorphism_of_basicOpen
    {R : Type*} [CommRing R] {K : Ideal R} (ε : DividedPowers K)
    (T : Scheme.{u}) (J : T.IdealSheafData)
    (δ : ∀ V : T.affineOpens, DividedPowers (J.ideal V))
    (hδ : ∀ (V : T.affineOpens) (f : Γ(T, V)),
      (δ V).IsDPMorphism (δ (T.affineBasicOpen f))
        (T.presheaf.map (homOfLE (T.basicOpen_le f)).op).hom)
    (W : T.affineOpens) (φ : R →+* Γ(T, W))
    (hlocal : ∀ x ∈ W.1, ∃ s : Γ(T, W), x ∈ T.basicOpen s ∧
      ε.IsDPMorphism (δ (T.affineBasicOpen s))
        ((T.presheaf.map (homOfLE (T.basicOpen_le s)).op).hom.comp φ)) :
    ε.IsDPMorphism (δ W) φ := by
  have hmap : K.map φ ≤ J.ideal W := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    apply W.2.mem_ideal_iff.mpr
    intro x hx
    obtain ⟨s, hxs, hs⟩ := hlocal x hx
    have hi := hs.ideal_comp (Ideal.mem_map_of_mem _ ha)
    have hg := Ideal.mem_map_of_mem (T.presheaf.germ (T.basicOpen s) x hxs).hom hi
    rw [← J.map_ideal_basicOpen W s, Ideal.map_map,
      ← CommRingCat.hom_comp, T.presheaf.germ_res] at hg
    change (T.presheaf.map (homOfLE (T.basicOpen_le s)).op ≫
        T.presheaf.germ (T.basicOpen s) x hxs).hom (φ a) ∈
      (J.ideal W).map (T.presheaf.germ W.1 x hx).hom at hg
    rw [T.presheaf.germ_res] at hg
    exact hg
  refine ⟨hmap, ?_⟩
  intro n a ha
  apply T.IsSheaf.section_ext
  intro x hx
  obtain ⟨s, hxs, hs⟩ := hlocal x hx
  refine ⟨T.basicOpen s, T.basicOpen_le s, hxs, ?_⟩
  change (T.presheaf.map (homOfLE (T.basicOpen_le s)).op).hom
      ((δ W).dpow n (φ a)) =
    (T.presheaf.map (homOfLE (T.basicOpen_le s)).op).hom (φ (ε.dpow n a))
  exact ((hδ W s).dpow_comp (φ a) (hmap (Ideal.mem_map_of_mem _ ha))).symm.trans
    (hs.dpow_comp a ha)


/-- The canonical divided-power thickening condition follows from a thickening inclusion whose
kernel is the specified ideal. -/
theorem crystallineObject_isDividedPowerThickening_of_inclusion
    {T U : Scheme.{u}} (inclusion : U ⟶ T) (ideal : T.IdealSheafData)
    (gamma : ∀ V : T.affineOpens, DividedPowers (ideal.ideal V))
    (h_compatible :
      ∀ (V : T.affineOpens) (f : Γ(T, V)),
        (gamma V).IsDPMorphism (gamma (T.affineBasicOpen f))
          (T.presheaf.map (homOfLE (T.basicOpen_le f)).op).hom)
    (h_inclusion : IsThickening inclusion) (h_ideal : ideal = inclusion.ker) :
    IsDividedPowerThickening T ideal gamma h_compatible := by
  change IsThickening ideal.subschemeι
  have transport {J K : T.IdealSheafData} (h : J = K) :
      (eqToHom (congrArg Scheme.IdealSheafData.subscheme h) :
        J.subscheme ⟶ K.subscheme) ≫ K.subschemeι = J.subschemeι := by
    cases h
    simp
  let e : ideal.subscheme ≅ inclusion.ker.subscheme :=
    eqToIso (congrArg Scheme.IdealSheafData.subscheme h_ideal)
  have he : e.inv ≫ ideal.subschemeι = inclusion.ker.subschemeι := by
    simpa [e] using transport h_ideal.symm
  letI : IsThickening inclusion := h_inclusion
  letI : IsClosedImmersion inclusion := h_inclusion.toIsClosedImmersion
  letI : IsIso inclusion.toImage := inferInstance
  let g : U ⟶ ideal.subscheme := inclusion.toImage ≫ e.inv
  have hg : g ≫ ideal.subschemeι = inclusion := by
    rw [Category.assoc, he, inclusion.toImage_imageι]
  letI : Surjective (g ≫ ideal.subschemeι) := by
    rw [hg]
    infer_instance
  letI : Surjective ideal.subschemeι :=
    Surjective.of_comp (f := g) (g := ideal.subschemeι)
  exact IsThickening.mk

/-- A commuting square of closed immersions pulls back the target defining ideal
into the source defining ideal. -/
theorem crystallineObject_comap_ker_le_of_square
    {A B T U : Scheme.{u}} (i : A ⟶ T) (j : B ⟶ U)
    (s : A ⟶ B) (t : T ⟶ U) [IsClosedImmersion i]
    (h : s ≫ j = i ≫ t) : j.ker.comap t ≤ i.ker := by
  apply Scheme.IdealSheafData.le_map_iff_comap_le.mp
  rw [Scheme.IdealSheafData.map, ← Scheme.Hom.ker_comp_of_isIso i.toImage,
    ← Category.assoc, i.toImage_imageι, ← h]
  exact s.le_ker_comp j

/-- The explicit data of a crystalline object in the fixed divided-power setup: a source
object `U ⟶ X`, a divided-power thickening `U ⟶ T ⟶ S`, and its compatibility data. -/
structure CrystallineObject (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme) where
  /-- The source scheme over `X`. -/
  source : Over X
  /-- The thickening scheme and its structure morphism to `S`. -/
  thickening : Scheme.{u}
  thickeningToBase : thickening ⟶ S
  /-- The closed immersion from the source into the thickening. -/
  inclusion : source.left ⟶ thickening
  /-- The ideal sheaf carrying the divided-power structure on the thickening. -/
  ideal : thickening.IdealSheafData
  gamma : ∀ V : thickening.affineOpens, DividedPowers (ideal.ideal V)
  thickening_compatible :
    ∀ (V : thickening.affineOpens) (f : Γ(thickening, V)),
      (gamma V).IsDPMorphism (gamma (thickening.affineBasicOpen f))
        (thickening.presheaf.map (homOfLE (thickening.basicOpen_le f)).op).hom
  /-- The stored inclusion itself is a thickening, not merely the canonical
  immersion attached to an unrelated ideal. -/
  inclusion_isThickening : IsThickening inclusion
  /-- The divided-power ideal is exactly the ideal defining the stored inclusion. -/
  ideal_eq_ker : ideal = inclusion.ker
  /-- The structure morphisms commute with the fixed map from the special fibre. -/
  source_comm : inclusion ≫ thickeningToBase = source.hom ≫ x₀ ≫ I.subschemeι

/-- The canonical ideal immersion of a crystalline object is a thickening. -/
theorem CrystallineObject.isThickening
    {S : Scheme.{u}} {I : S.IdealSheafData}
    {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
    {h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
    {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
    (T : CrystallineObject S I γ h_compatible X x₀) :
    IsDividedPowerThickening T.thickening T.ideal T.gamma T.thickening_compatible :=
  crystallineObject_isDividedPowerThickening_of_inclusion T.inclusion T.ideal T.gamma
    T.thickening_compatible T.inclusion_isThickening T.ideal_eq_ker

/-- The crystalline compatibility predicate for an object in the fixed setup. -/
def IsCrystallineObject {S : Scheme.{u}} {I : S.IdealSheafData}
    {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
    {h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
    {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
    (T : CrystallineObject S I γ h_compatible X x₀) : Prop :=
  IsDividedPowerThickening T.thickening T.ideal T.gamma T.thickening_compatible ∧
    IsThickening T.inclusion ∧ T.ideal = T.inclusion.ker ∧
    (T.inclusion ≫ T.thickeningToBase = T.source.hom ≫ x₀ ≫ I.subschemeι)

/-- A crystalline object satisfies its thickening, defining-ideal, and structural-square conditions. -/
theorem CrystallineObject.spec {S : Scheme.{u}} {I : S.IdealSheafData}
    {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
    {h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
    {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
    (T : CrystallineObject S I γ h_compatible X x₀) : IsCrystallineObject T :=
  ⟨T.isThickening, T.inclusion_isThickening, T.ideal_eq_ker, T.source_comm⟩

/-- A morphism of crystalline objects consists of maps on the source and thickening together with
the square, base, ideal, and divided-power compatibility conditions. -/
structure CrystallineObject.Hom {S : Scheme.{u}} {I : S.IdealSheafData}
    {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
    {h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
    {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
    (A B : CrystallineObject S I γ h_compatible X x₀) where
  /-- The induced morphism between source objects over `X`. -/
  source : A.source ⟶ B.source
  /-- The induced morphism between the thickening schemes. -/
  thickening : A.thickening ⟶ B.thickening
  source_comm : source.left ≫ B.inclusion = A.inclusion ≫ thickening
  base_comm : thickening ≫ B.thickeningToBase = A.thickeningToBase
  /-- The pullback of the target ideal is contained in the source ideal. -/
  ideal_compatible : B.ideal.comap thickening ≤ A.ideal
  /-- The affine-section maps preserve the divided-power operations. -/
  dividedPowers_compatible :
    ∀ (V : B.thickening.affineOpens) (W : A.thickening.affineOpens)
      (hVW : W.1 ≤ thickening ⁻¹ᵁ V.1),
      (B.gamma V).IsDPMorphism (A.gamma W)
        (thickening.appLE V W hVW).hom

/-- A crystalline morphism commutes with source inclusions and base maps and preserves
both the defining ideals and their divided-power operations. -/
theorem CrystallineObject.Hom.spec {S : Scheme.{u}} {I : S.IdealSheafData}
    {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
    {h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
    {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
    (A B : CrystallineObject S I γ h_compatible X x₀)
    (f : CrystallineObject.Hom A B) :
    (f.source.left ≫ B.inclusion = A.inclusion ≫ f.thickening) ∧
    (f.thickening ≫ B.thickeningToBase = A.thickeningToBase) ∧
    (B.ideal.comap f.thickening ≤ A.ideal) ∧
    (∀ (V : B.thickening.affineOpens) (W : A.thickening.affineOpens)
      (hVW : W.1 ≤ f.thickening ⁻¹ᵁ V.1),
      (B.gamma V).IsDPMorphism (A.gamma W) (f.thickening.appLE V W hVW).hom) :=
  ⟨f.source_comm, f.base_comm, f.ideal_compatible, f.dividedPowers_compatible⟩

namespace CrystallineObject.Hom

/-- The identity morphism of a crystalline object. -/
def id {S : Scheme.{u}} {I : S.IdealSheafData}
    {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
    {h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
    {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
    (A : CrystallineObject S I γ h_compatible X x₀) :
    CrystallineObject.Hom A A where
  source := 𝟙 A.source
  thickening := 𝟙 A.thickening
  source_comm := by simp
  base_comm := by simp
  ideal_compatible := by simp
  dividedPowers_compatible := by
    intro V W hVW
    change (A.gamma V).IsDPMorphism (A.gamma W)
      (𝟙 Γ(A.thickening, V) ≫ A.thickening.presheaf.map (homOfLE hVW).op).hom
    rw [Category.id_comp]
    exact crystallineObject_isDPMorphism_restrict A.thickening A.ideal A.gamma
      A.thickening_compatible V W hVW

set_option backward.isDefEq.respectTransparency false in
/-- Composition of morphisms of crystalline objects. -/
def comp {S : Scheme.{u}} {I : S.IdealSheafData}
    {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
    {h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
    {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
    {A B C : CrystallineObject S I γ h_compatible X x₀}
    (f : CrystallineObject.Hom A B) (g : CrystallineObject.Hom B C) :
    CrystallineObject.Hom A C where
  source := f.source ≫ g.source
  thickening := f.thickening ≫ g.thickening
  source_comm := by
    change (f.source.left ≫ g.source.left) ≫ C.inclusion =
      A.inclusion ≫ (f.thickening ≫ g.thickening)
    rw [Category.assoc, g.source_comm, ← Category.assoc, f.source_comm, Category.assoc]
  base_comm := by
    rw [Category.assoc, g.base_comm, f.base_comm]
  ideal_compatible := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact (Scheme.IdealSheafData.comap_mono f.thickening g.ideal_compatible).trans
      f.ideal_compatible
  dividedPowers_compatible := by
    intro V W hVW
    apply crystallineObject_isDPMorphism_of_basicOpen (C.gamma V)
      A.thickening A.ideal A.gamma A.thickening_compatible W
    intro x hx
    obtain ⟨_, ⟨M, hM, rfl⟩, hxM, hMV⟩ :=
      B.thickening.isBasis_affineOpens.exists_subset_of_mem_open
        (show f.thickening x ∈ g.thickening ⁻¹ᵁ V.1 from hVW hx)
        (g.thickening ⁻¹ᵁ V.1).isOpen
    obtain ⟨s, hsM, hxs⟩ := W.2.exists_basicOpen_le
      (⟨x, hxM⟩ : f.thickening ⁻¹ᵁ M) hx
    refine ⟨s, hxs, ?_⟩
    have hcomp := (f.dividedPowers_compatible ⟨M, hM⟩
        (A.thickening.affineBasicOpen s) hsM).comp _
      (g.dividedPowers_compatible V ⟨M, hM⟩ hMV)
    simp only [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_map] at hcomp ⊢
    exact hcomp

/-- Crystalline morphisms are determined by their source and thickening maps. -/
theorem ext_maps {S : Scheme.{u}} {I : S.IdealSheafData}
    {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
    {h_compatible : ∀ (V : S.affineOpens) (f : Γ(S, V)),
      (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
        (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
    {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
    {A B : CrystallineObject S I γ h_compatible X x₀}
    (f g : CrystallineObject.Hom A B)
    (hs : f.source = g.source) (ht : f.thickening = g.thickening) : f = g := by
  cases f
  cases g
  cases hs
  cases ht
  rfl

end CrystallineObject.Hom

/-- The CRIS category of crystalline objects in the fixed divided-power setup. -/
def CRIS (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme) : Cat.{u, u + 1} :=
  @Cat.of.{u, u + 1} (CrystallineObject S I γ h_compatible X x₀)
    { Hom := fun (A B : CrystallineObject S I γ h_compatible X x₀) => CrystallineObject.Hom A B
      id := CrystallineObject.Hom.id
      comp := fun {A B C} f g => CrystallineObject.Hom.comp (A := A) (B := B) (C := C) f g
      id_comp := by
        intro A B f
        apply CrystallineObject.Hom.ext_maps
        · exact Category.id_comp _
        · exact Category.id_comp _
      comp_id := by
        intro A B f
        apply CrystallineObject.Hom.ext_maps
        · exact Category.comp_id _
        · exact Category.comp_id _
      assoc := by
        intro A B C D f g h
        apply CrystallineObject.Hom.ext_maps
        · exact Category.assoc _ _ _
        · exact Category.assoc _ _ _ }

/-- Construct a crystalline object from its source, thickening, divided powers, and compatibility
laws. The divided-power thickening condition is derived from `inclusion_isThickening`
and `ideal_eq_ker`. -/
noncomputable def CrystallineObject.of {S : Scheme.{u}} (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme) (source : Over X)
    (thickening : Scheme.{u}) (thickeningToBase : thickening ⟶ S)
    (inclusion : source.left ⟶ thickening) (ideal : thickening.IdealSheafData)
    (gamma : ∀ V : thickening.affineOpens, DividedPowers (ideal.ideal V))
    (thickening_compatible :
      ∀ (V : thickening.affineOpens) (f : Γ(thickening, V)),
        (gamma V).IsDPMorphism (gamma (thickening.affineBasicOpen f))
          (thickening.presheaf.map (homOfLE (thickening.basicOpen_le f)).op).hom)
    (inclusion_isThickening : IsThickening inclusion)
    (ideal_eq_ker : ideal = inclusion.ker)
    (source_comm : inclusion ≫ thickeningToBase = source.hom ≫ x₀ ≫ I.subschemeι) :
    CrystallineObject S I γ h_compatible X x₀ :=
  { source, thickening, thickeningToBase, inclusion, ideal, gamma, thickening_compatible,
    inclusion_isThickening, ideal_eq_ker, source_comm }

/-- The trivial crystalline object has identity thickening and the divided powers on the zero
ideal. -/
noncomputable def trivialCrystallineObject {S : Scheme.{u}} (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme) (U : Over X) :
    CRIS S I γ h_compatible X x₀ :=
  { source := U
    thickening := U.left
    thickeningToBase := U.hom ≫ x₀ ≫ I.subschemeι
    inclusion := 𝟙 U.left
    ideal := ⊥
    gamma := fun V => dividedPowersBot _
    thickening_compatible := by
      classical
      intro V f
      apply (DividedPowers.isDPMorphism_iff _ _ _).2
      refine ⟨by simp, ?_⟩
      intro n hn a ha
      have ha0 : a = 0 := Ideal.mem_bot.mp ha
      subst a
      simp [dividedPowersBot_dpow_eq, hn]
    inclusion_isThickening := ⟨⟩
    ideal_eq_ker := (Scheme.Hom.ker_eq_bot_of_isIso _).symm
    source_comm := by simp }

/-- The divided-power compatibility of a crystalline object with the fixed setup `(S, I, γ)`. -/
def CrystallineBaseCompatible {S : Scheme.{u}} (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (g : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen g))
          (S.presheaf.map (homOfLE (S.basicOpen_le g)).op).hom)
    {X : Scheme.{u}} (x₀ : X ⟶ I.subscheme)
    (c : CRIS S I γ h_compatible X x₀) : Prop :=
  ∀ (V : S.affineOpens) (W : c.thickening.affineOpens)
    (hVW : W.1 ≤ c.thickeningToBase ⁻¹ᵁ V.1),
    (γ V).IsDPMorphism (c.gamma W) (c.thickeningToBase.appLE V W hVW).hom

/-- The sectionwise characterization of `CrystallineBaseCompatible`. -/
theorem crystallineBaseCompatible_iff {S : Scheme.{u}} (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (g : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen g))
          (S.presheaf.map (homOfLE (S.basicOpen_le g)).op).hom)
    {X : Scheme.{u}} (x₀ : X ⟶ I.subscheme)
    (c : CRIS S I γ h_compatible X x₀) :
    CrystallineBaseCompatible I γ h_compatible x₀ c ↔
      ∀ (V : S.affineOpens) (W : c.thickening.affineOpens)
        (hVW : W.1 ≤ c.thickeningToBase ⁻¹ᵁ V.1),
        (γ V).IsDPMorphism (c.gamma W) (c.thickeningToBase.appLE V W hVW).hom := Iff.rfl

/-- The category of crystalline objects whose structure maps preserve the base divided powers. -/
def RelativeCRIS (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (g : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen g))
          (S.presheaf.map (homOfLE (S.basicOpen_le g)).op).hom)
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme) : Cat.{u, u + 1} :=
  @Cat.of.{u, u + 1} { c : CRIS S I γ h_compatible X x₀ //
      CrystallineBaseCompatible I γ h_compatible x₀ c }
    { Hom := fun A B => CrystallineObject.Hom A.1 B.1
      id := fun A => CrystallineObject.Hom.id A.1
      comp := fun {A B C} f g => CrystallineObject.Hom.comp (A := A.1) (B := B.1) (C := C.1) f g
      id_comp := fun {A B} f => @Category.id_comp _ (Cat.str (CRIS S I γ h_compatible X x₀)) A.1 B.1 f
      comp_id := fun {A B} f => @Category.comp_id _ (Cat.str (CRIS S I γ h_compatible X x₀)) A.1 B.1 f
      assoc := fun {A B C D} f g h => @Category.assoc _ (Cat.str (CRIS S I γ h_compatible X x₀)) A.1 B.1 C.1 D.1 f g h }

/-- The subtype witness of a `RelativeCRIS` object is its base divided-power compatibility. -/
theorem relativeCRIS_property {S : Scheme.{u}} (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (g : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen g))
          (S.presheaf.map (homOfLE (S.basicOpen_le g)).op).hom)
    {X : Scheme.{u}} (x₀ : X ⟶ I.subscheme)
    (c : RelativeCRIS S I γ h_compatible X x₀) :
    CrystallineBaseCompatible I γ h_compatible x₀ c.1 := c.2

/-- The forgetful functor from relative crystalline objects to schemes over `X` sends a crystalline
object `(U, T, δ)` to its source object `U` over `X`. -/
def crystallineForgetful
    (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (g : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen g))
          (S.presheaf.map (homOfLE (S.basicOpen_le g)).op).hom)
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme) :
    RelativeCRIS S I γ h_compatible X x₀ ⥤ Over X where
  obj := fun c ↦ c.1.source
  map := fun f ↦ CrystallineObject.Hom.source f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The forgetful functor sends a relative crystalline object to its full source object in `Over X`. -/
theorem crystallineForgetful_obj
    (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (g : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen g))
          (S.presheaf.map (homOfLE (S.basicOpen_le g)).op).hom)
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)
    (c : RelativeCRIS S I γ h_compatible X x₀) :
    (crystallineForgetful S I γ h_compatible X x₀).obj c = c.1.source := rfl


variable {S : Scheme.{u}} {I : S.IdealSheafData}
  {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
  {h_compatible : ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
  {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}

/-- Restrict a crystalline thickening to an open of its thickening scheme. -/
noncomputable def CrystallineObject.restrictOpen
    (T : CRIS S I γ h_compatible X x₀) (U : T.thickening.Opens) :
    CRIS S I γ h_compatible X x₀ where
  source := Over.mk ((T.inclusion ⁻¹ᵁ U).ι ≫ T.source.hom)
  thickening := U.toScheme
  thickeningToBase := U.ι ≫ T.thickeningToBase
  inclusion := T.inclusion ∣_ U
  ideal := (T.inclusion ∣_ U).ker
  gamma W := DividedPowers.ofRingEquiv
    (e := (U.ι.appIso W.1).commRingCatIsoToRingEquiv) (by
      letI : IsClosedImmersion T.inclusion := T.inclusion_isThickening.toIsClosedImmersion
      rw [Scheme.ker_ideal_of_isPullback_of_isOpenImmersion T.inclusion
        (T.inclusion ∣_ U) (T.inclusion ⁻¹ᵁ U).ι U.ι
        (isPullback_morphismRestrict T.inclusion U) W, ← T.ideal_eq_ker]
      exact Ideal.map_comap_of_equiv _)
    (T.gamma ⟨U.ι ''ᵁ W.1, W.2.image_of_isOpenImmersion _⟩)
  thickening_compatible := by
    letI : IsClosedImmersion T.inclusion := T.inclusion_isThickening.toIsClosedImmersion
    intro V f
    let V' : T.thickening.affineOpens :=
      ⟨U.ι ''ᵁ V.1, V.2.image_of_isOpenImmersion _⟩
    let W := U.toScheme.affineBasicOpen f
    let W' : T.thickening.affineOpens :=
      ⟨U.ι ''ᵁ W.1, W.2.image_of_isOpenImmersion _⟩
    have hf := (CrystallineObject.Hom.id T).dividedPowers_compatible V' W'
      (U.ι.image_mono (U.toScheme.basicOpen_le f))
    simp only [CrystallineObject.Hom.id, Scheme.Hom.appLE, Scheme.Hom.id_app] at hf
    refine ⟨?_, ?_⟩
    · change ((T.inclusion ∣_ U).ker.ideal V).map
        (U.toScheme.presheaf.map (homOfLE (U.toScheme.basicOpen_le f)).op).hom ≤
          (T.inclusion ∣_ U).ker.ideal W
      rw [Scheme.ker_morphismRestrict_ideal, Scheme.ker_morphismRestrict_ideal,
        ← T.ideal_eq_ker]
      exact hf.ideal_comp
    · intro n a ha
      simp only [DividedPowers.ofRingEquiv_dpow, Scheme.Opens.ι_appIso]
      apply hf.dpow_comp
      change a ∈ T.ideal.ideal V'
      rw [Scheme.ker_morphismRestrict_ideal, ← T.ideal_eq_ker] at ha
      exact ha
  inclusion_isThickening := by
    exact {
      toIsClosedImmersion := IsZariskiLocalAtTarget.restrict
        T.inclusion_isThickening.toIsClosedImmersion U
      toSurjective := IsZariskiLocalAtTarget.restrict
        T.inclusion_isThickening.toSurjective U }
  ideal_eq_ker := rfl
  source_comm := by
    change (T.inclusion ∣_ U) ≫ (U.ι ≫ T.thickeningToBase) =
      ((T.inclusion ⁻¹ᵁ U).ι ≫ T.source.hom) ≫ x₀ ≫ I.subschemeι
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, T.source_comm]
    simp only [Category.assoc]

/-- Open restriction leaves divided powers unchanged under the canonical identification
of sections with sections on the image open. -/
theorem CrystallineObject.restrictOpen_dpow
    (T : CRIS S I γ h_compatible X x₀) (U : T.thickening.Opens)
    (W : U.toScheme.affineOpens) (n : ℕ) (a : Γ(U.toScheme, W)) :
    ((CrystallineObject.restrictOpen T U).gamma W).dpow n a =
      (T.gamma ⟨U.ι ''ᵁ W.1, W.2.image_of_isOpenImmersion _⟩).dpow n a := by
  simp only [CrystallineObject.restrictOpen, DividedPowers.ofRingEquiv_dpow,
    Scheme.Opens.ι_appIso]
  rfl

/-- Inclusion of opens induces a morphism of restricted crystalline thickenings. -/
noncomputable def CrystallineObject.restrictOpenHom
    (T : CRIS S I γ h_compatible X x₀) {U V : T.thickening.Opens} (h : U ≤ V) :
    CrystallineObject.Hom (CrystallineObject.restrictOpen T U) (CrystallineObject.restrictOpen T V) where
  source := Over.homMk (T.source.left.homOfLE ((TopologicalSpace.Opens.map T.inclusion.base).monotone h)) (by
    change T.source.left.homOfLE _ ≫ ((T.inclusion ⁻¹ᵁ V).ι ≫ T.source.hom) =
      (T.inclusion ⁻¹ᵁ U).ι ≫ T.source.hom
    rw [← Category.assoc, Scheme.homOfLE_ι])
  thickening := T.thickening.homOfLE h
  source_comm := by
    exact (morphismRestrict_homOfLE T.inclusion U V h).symm
  base_comm := by
    change T.thickening.homOfLE h ≫ (V.ι ≫ T.thickeningToBase) =
      U.ι ≫ T.thickeningToBase
    rw [← Category.assoc, Scheme.homOfLE_ι]
  ideal_compatible := by
    change (T.inclusion ∣_ V).ker.comap (T.thickening.homOfLE h) ≤
      (T.inclusion ∣_ U).ker
    letI : IsClosedImmersion T.inclusion := T.inclusion_isThickening.toIsClosedImmersion
    letI : IsClosedImmersion (T.inclusion ∣_ U) :=
      IsZariskiLocalAtTarget.restrict T.inclusion_isThickening.toIsClosedImmersion U
    exact crystallineObject_comap_ker_le_of_square _ _ _ _
      (morphismRestrict_homOfLE T.inclusion U V h).symm
  dividedPowers_compatible := by
    change ∀ (V' : V.toScheme.affineOpens) (W : U.toScheme.affineOpens)
      (hVW : W.1 ≤ (T.thickening.homOfLE h) ⁻¹ᵁ V'.1),
      ((CrystallineObject.restrictOpen T V).gamma V').IsDPMorphism
        ((CrystallineObject.restrictOpen T U).gamma W)
          ((T.thickening.homOfLE h).appLE V' W hVW).hom
    letI : IsClosedImmersion T.inclusion := T.inclusion_isThickening.toIsClosedImmersion
    intro V' W hVW
    have hIW : U.ι ''ᵁ W.1 ≤ V.ι ''ᵁ V'.1 :=
      (U.ι.image_mono hVW).trans (Scheme.ι_image_homOfLE_le_ι_image ..)
    have hf := (CrystallineObject.Hom.id T).dividedPowers_compatible
      ⟨V.ι ''ᵁ V'.1, V'.2.image_of_isOpenImmersion _⟩
      ⟨U.ι ''ᵁ W.1, W.2.image_of_isOpenImmersion _⟩ hIW
    simp only [CrystallineObject.Hom.id, Scheme.Hom.appLE, Scheme.Hom.id_app] at hf
    refine ⟨?_, ?_⟩
    · change ((T.inclusion ∣_ V).ker.ideal V').map
        ((T.thickening.homOfLE h).appLE V' W hVW).hom ≤
          (T.inclusion ∣_ U).ker.ideal W
      rw [Scheme.ker_morphismRestrict_ideal, Scheme.ker_morphismRestrict_ideal,
        ← T.ideal_eq_ker, Scheme.homOfLE_appLE]
      exact hf.ideal_comp
    · intro n a ha
      simp only [CrystallineObject.restrictOpen_dpow, Scheme.homOfLE_appLE]
      apply hf.dpow_comp
      change a ∈ (T.inclusion ∣_ V).ker.ideal V' at ha
      rw [Scheme.ker_morphismRestrict_ideal, ← T.ideal_eq_ker] at ha
      exact ha

/-- A crystalline morphism restricts over every open of its target thickening. -/
noncomputable def CrystallineObject.Hom.restrictOpen
    {A B : CRIS S I γ h_compatible X x₀} (f : CrystallineObject.Hom A B)
    (U : B.thickening.Opens) :
    CrystallineObject.Hom (CrystallineObject.restrictOpen A (f.thickening ⁻¹ᵁ U)) (CrystallineObject.restrictOpen B U) where
  source := Over.homMk
    (A.source.left.homOfLE (by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, f.source_comm]) ≫
      (f.source.left ∣_ (B.inclusion ⁻¹ᵁ U))) (by
        change (A.source.left.homOfLE _ ≫ (f.source.left ∣_ (B.inclusion ⁻¹ᵁ U))) ≫
          ((B.inclusion ⁻¹ᵁ U).ι ≫ B.source.hom) =
          (A.inclusion ⁻¹ᵁ (f.thickening ⁻¹ᵁ U)).ι ≫ A.source.hom
        rw [Category.assoc, ← Category.assoc (f.source.left ∣_ _) _,
          morphismRestrict_ι, Category.assoc, Over.w,
          ← Category.assoc, Scheme.homOfLE_ι])
  thickening := f.thickening ∣_ U
  source_comm := by
    change (A.source.left.homOfLE _ ≫ (f.source.left ∣_ (B.inclusion ⁻¹ᵁ U))) ≫
      (B.inclusion ∣_ U) = (A.inclusion ∣_ (f.thickening ⁻¹ᵁ U)) ≫ (f.thickening ∣_ U)
    apply (cancel_mono U.ι).mp
    simp only [Category.assoc, morphismRestrict_ι_assoc, morphismRestrict_ι,
      Scheme.homOfLE_ι_assoc]
    simpa only [Category.assoc] using congrArg
      (fun g ↦ (A.inclusion ⁻¹ᵁ (f.thickening ⁻¹ᵁ U)).ι ≫ g) f.source_comm
  base_comm := by
    change (f.thickening ∣_ U) ≫ (U.ι ≫ B.thickeningToBase) =
      (f.thickening ⁻¹ᵁ U).ι ≫ A.thickeningToBase
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, f.base_comm]
  ideal_compatible := by
    change (B.inclusion ∣_ U).ker.comap (f.thickening ∣_ U) ≤
      (A.inclusion ∣_ (f.thickening ⁻¹ᵁ U)).ker
    letI : IsClosedImmersion A.inclusion := A.inclusion_isThickening.toIsClosedImmersion
    letI : IsClosedImmersion (A.inclusion ∣_ (f.thickening ⁻¹ᵁ U)) :=
      IsZariskiLocalAtTarget.restrict A.inclusion_isThickening.toIsClosedImmersion _
    apply crystallineObject_comap_ker_le_of_square _ _
      (A.source.left.homOfLE (by
        rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, f.source_comm]) ≫
        (f.source.left ∣_ (B.inclusion ⁻¹ᵁ U))) _
    apply (cancel_mono U.ι).mp
    simp only [Category.assoc, morphismRestrict_ι_assoc, morphismRestrict_ι,
      Scheme.homOfLE_ι_assoc]
    simpa only [Category.assoc] using congrArg
      (fun g ↦ (A.inclusion ⁻¹ᵁ (f.thickening ⁻¹ᵁ U)).ι ≫ g) f.source_comm
  dividedPowers_compatible := by
    change ∀ (V : U.toScheme.affineOpens)
      (W : (f.thickening ⁻¹ᵁ U).toScheme.affineOpens)
      (hVW : W.1 ≤ (f.thickening ∣_ U) ⁻¹ᵁ V.1),
      ((CrystallineObject.restrictOpen B U).gamma V).IsDPMorphism
        ((CrystallineObject.restrictOpen A (f.thickening ⁻¹ᵁ U)).gamma W)
          ((f.thickening ∣_ U).appLE V W hVW).hom
    letI : IsClosedImmersion A.inclusion := A.inclusion_isThickening.toIsClosedImmersion
    letI : IsClosedImmersion B.inclusion := B.inclusion_isThickening.toIsClosedImmersion
    intro V W hVW
    have hf := f.dividedPowers_compatible
      ⟨U.ι ''ᵁ V.1, V.2.image_of_isOpenImmersion _⟩
      ⟨(f.thickening ⁻¹ᵁ U).ι ''ᵁ W.1, W.2.image_of_isOpenImmersion _⟩
      ((Set.image_mono hVW).trans (image_morphismRestrict_preimage f.thickening U V.1).le)
    refine ⟨?_, ?_⟩
    · change ((B.inclusion ∣_ U).ker.ideal V).map
        ((f.thickening ∣_ U).appLE V W hVW).hom ≤
          (A.inclusion ∣_ (f.thickening ⁻¹ᵁ U)).ker.ideal W
      rw [Scheme.ker_morphismRestrict_ideal, Scheme.ker_morphismRestrict_ideal,
        ← B.ideal_eq_ker, ← A.ideal_eq_ker, morphismRestrict_appLE]
      exact hf.ideal_comp
    · intro n a ha
      simp only [CrystallineObject.restrictOpen_dpow, morphismRestrict_appLE]
      apply hf.dpow_comp
      change a ∈ (B.inclusion ∣_ U).ker.ideal V at ha
      rw [Scheme.ker_morphismRestrict_ideal, ← B.ideal_eq_ker] at ha
      exact ha

/-- Open restriction preserves compatibility with the base divided powers. -/
noncomputable def AlgebraicGeometry.Scheme.Crystalline.relativeRestrictOpen
    (T : RelativeCRIS S I γ h_compatible X x₀) (U : T.1.thickening.Opens) :
    RelativeCRIS S I γ h_compatible X x₀ :=
  ⟨CrystallineObject.restrictOpen T.1 U, by
    change ∀ (V : S.affineOpens) (W : U.toScheme.affineOpens)
      (hVW : W.1 ≤ (U.ι ≫ T.1.thickeningToBase) ⁻¹ᵁ V.1),
      (γ V).IsDPMorphism ((CrystallineObject.restrictOpen T.1 U).gamma W)
        ((U.ι ≫ T.1.thickeningToBase).appLE V W hVW).hom
    letI : IsClosedImmersion T.1.inclusion := T.1.inclusion_isThickening.toIsClosedImmersion
    intro V W hVW
    have ht := T.2 V ⟨U.ι ''ᵁ W.1, W.2.image_of_isOpenImmersion _⟩
      (Set.image_subset_iff.mpr hVW)
    have happ : (U.ι ≫ T.1.thickeningToBase).appLE V W hVW =
        T.1.thickeningToBase.appLE V (U.ι ''ᵁ W.1) (Set.image_subset_iff.mpr hVW) := by
      rw [Scheme.Hom.comp_appLE, Scheme.Opens.ι_appLE]
      rfl
    refine ⟨?_, ?_⟩
    · change (I.ideal V).map ((U.ι ≫ T.1.thickeningToBase).appLE V W hVW).hom ≤
        (T.1.inclusion ∣_ U).ker.ideal W
      rw [happ, Scheme.ker_morphismRestrict_ideal, ← T.1.ideal_eq_ker]
      exact ht.ideal_comp
    · intro n a ha
      change ((CrystallineObject.restrictOpen T.1 U).gamma W).dpow n
        (((U.ι ≫ T.1.thickeningToBase).appLE V W hVW).hom a) =
          ((U.ι ≫ T.1.thickeningToBase).appLE V W hVW).hom ((γ V).dpow n a)
      rw [CrystallineObject.restrictOpen_dpow, happ]
      exact ht.dpow_comp a ha⟩

end
