module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Relative
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.HomotopyCofiber

/-!
# Mapping cones and quasi-isomorphisms for relative K-flat complexes

For an additive bifunctor between different coefficient categories, totalization
commutes with mapping cones through explicit maps on the total summands.  This
gives quasi-isomorphism invariance in the tested variable, closure under cones,
and tensor acyclicity using a specified resolution in the opposite variable.
No monoidal symmetry or commutativity assumption is used.
-/

@[expose] public section
open CategoryTheory
open CategoryTheory.Limits ComplexShape

noncomputable section

namespace CochainComplex.IsKFlatFor

/-- A quasi-isomorphism is exactly a morphism with acyclic mapping cone. -/
theorem relative_quasiIso_iff_acyclic_mappingCone
    {C : Type*} [Category* C] [Abelian C] [CategoryWithHomology C]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    QuasiIso f ↔ (CochainComplex.mappingCone f).Acyclic :=
  quasiIso_iff_acyclic_mappingCone f

/-- Acyclicity is transported along a supplied complex isomorphism.  The
isomorphism is an argument, so this helper never obtains an inverse by choice. -/
theorem acyclic_of_iso
    {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℤ} (e : K ≅ L) (hK : K.Acyclic) : L.Acyclic := by
  intro n
  exact (hK n).of_iso e

/-- The forward direction of the cone criterion, with the cone proof kept
explicit for callers that do not want an inferred `QuasiIso` instance. -/
theorem acyclic_mappingCone_of_quasiIso
    {C : Type*} [Category* C] [Abelian C] [CategoryWithHomology C]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (hf : QuasiIso f) :
    (CochainComplex.mappingCone f).Acyclic :=
  (relative_quasiIso_iff_acyclic_mappingCone f).mp hf

/-- The reverse direction of the cone criterion. -/
theorem quasiIso_of_acyclic_mappingCone
    {C : Type*} [Category* C] [Abelian C] [CategoryWithHomology C]
    {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (hf : (CochainComplex.mappingCone f).Acyclic) : QuasiIso f :=
  (relative_quasiIso_iff_acyclic_mappingCone f).mpr hf

section BifunctorCone

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Preadditive A] [HasBinaryBiproducts A] [Preadditive B]
  [Preadditive D] [HasBinaryBiproducts D]
  (G : A ⥤ B ⥤ D) [G.Additive] [∀ X, (G.obj X).Additive]
  (K : CochainComplex B ℤ)
  [∀ X : CochainComplex A ℤ, HomologicalComplex.HasMapBifunctor X K G (up ℤ)]

@[reassoc]
theorem map_comp_app {X Y Z : A} (a : X ⟶ Y) (b : Y ⟶ Z) (T : B) :
    (G.map a).app T ≫ (G.map b).app T = (G.map (a ≫ b)).app T := by
  rw [Functor.map_comp, NatTrans.comp_app]

/-- The canonical cone comparison for an arbitrary additive bifunctor.  Its
restriction to the second cone summand is the image of the cone inclusion;
the first summand is the image of its canonical nullhomotopy. -/
def mapBifunctorMappingConeComparison {L M : CochainComplex A ℤ} (f : L ⟶ M) :
    CochainComplex.mappingCone (HomologicalComplex.mapBifunctorMap f (𝟙 K) G (up ℤ)) ⟶
      HomologicalComplex.mapBifunctor (CochainComplex.mappingCone f) K G (up ℤ) := by
  let h := HomologicalComplex.homotopyCofiber.inrCompHomotopy f
    (fun n : ℤ ↦ ⟨n - 1, by change n - 1 + 1 = n; omega⟩)
  have ht := HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 K) G (up ℤ)
  have hc :
      HomologicalComplex.mapBifunctorMap f (𝟙 K) G (up ℤ) ≫
        HomologicalComplex.mapBifunctorMap (CochainComplex.mappingCone.inr f) (𝟙 K) G (up ℤ) =
      HomologicalComplex.mapBifunctorMap (f ≫ CochainComplex.mappingCone.inr f) (𝟙 K) G (up ℤ) := by
    ext n p q hpq
    simp [Functor.map_comp, Category.assoc]
  have hz :
      HomologicalComplex.mapBifunctorMap (0 : L ⟶ CochainComplex.mappingCone f) (𝟙 K) G (up ℤ) = 0 := by
    ext n p q hpq
    simp
  exact HomologicalComplex.homotopyCofiber.desc _
    (HomologicalComplex.mapBifunctorMap (CochainComplex.mappingCone.inr f) (𝟙 K) G (up ℤ))
    ((Homotopy.ofEq hc).trans (ht.trans (Homotopy.ofEq hz)))

@[reassoc]
theorem inrX_mapBifunctorMappingConeComparison
    {L M : CochainComplex A ℤ} (f : L ⟶ M) (n : ℤ) :
    HomologicalComplex.homotopyCofiber.inrX
        (HomologicalComplex.mapBifunctorMap f (𝟙 K) G (up ℤ)) n ≫
      (mapBifunctorMappingConeComparison G K f).f n =
    (HomologicalComplex.mapBifunctorMap (CochainComplex.mappingCone.inr f) (𝟙 K) G (up ℤ)).f n := by
  simp [mapBifunctorMappingConeComparison]

@[reassoc]
theorem ι_inlX_mapBifunctorMappingConeComparison
    {L M : CochainComplex A ℤ} (f : L ⟶ M) (p q n : ℤ) (hpq : p + q = n) :
    HomologicalComplex.ιMapBifunctor L K G (up ℤ) (p + 1) q (n + 1) (by change (p + 1) + q = n + 1; omega) ≫
      HomologicalComplex.homotopyCofiber.inlX
        (HomologicalComplex.mapBifunctorMap f (𝟙 K) G (up ℤ)) (n + 1) n rfl ≫
      (mapBifunctorMappingConeComparison G K f).f n =
    (G.map (HomologicalComplex.homotopyCofiber.inlX f (p + 1) p rfl)).app (K.X q) ≫
      HomologicalComplex.ιMapBifunctor (CochainComplex.mappingCone f) K G (up ℤ) p q n hpq := by
  simp only [mapBifunctorMappingConeComparison,
    HomologicalComplex.homotopyCofiber.inlX_desc_f, Homotopy.trans_hom,
    Homotopy.ofEq_hom, Pi.add_apply, Pi.zero_apply, zero_add, add_zero,
    HomologicalComplex.mapBifunctorMapHomotopy₁]
  rw [HomologicalComplex.mapBifunctorMapHomotopy.ιMapBifunctor_hom₁
    _ (𝟙 K) G (up ℤ) p (p + 1) q (n + 1) n _ (by simp)]
  rw [HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ hpq]
  simp [HomologicalComplex.homotopyCofiber.inrCompHomotopy_hom f _ (p + 1) p rfl]
  rfl

/-- The inverse in degree `n`: apply the two cone projections and insert into
the corresponding total summands.  No existence or invertibility certificate
is used to define this morphism. -/
def mapBifunctorMappingConeInvX {L M : CochainComplex A ℤ} (f : L ⟶ M) (n : ℤ) :
    (HomologicalComplex.mapBifunctor (CochainComplex.mappingCone f) K G (up ℤ)).X n ⟶
      (CochainComplex.mappingCone (HomologicalComplex.mapBifunctorMap f (𝟙 K) G (up ℤ))).X n :=
  HomologicalComplex.mapBifunctorDesc (fun p q hpq ↦
    (G.map (HomologicalComplex.homotopyCofiber.fstX f p (p + 1) rfl)).app (K.X q) ≫
      HomologicalComplex.ιMapBifunctor L K G (up ℤ) (p + 1) q (n + 1)
        (by change (p + 1) + q = n + 1; change p + q = n at hpq; omega) ≫
      HomologicalComplex.homotopyCofiber.inlX
        (HomologicalComplex.mapBifunctorMap f (𝟙 K) G (up ℤ)) (n + 1) n rfl +
    (G.map (HomologicalComplex.homotopyCofiber.sndX f p)).app (K.X q) ≫
      HomologicalComplex.ιMapBifunctor M K G (up ℤ) p q n hpq ≫
      HomologicalComplex.homotopyCofiber.inrX
        (HomologicalComplex.mapBifunctorMap f (𝟙 K) G (up ℤ)) n)

@[reassoc (attr := simp)]
theorem ι_mapBifunctorMappingConeInvX
    {L M : CochainComplex A ℤ} (f : L ⟶ M) (p q n : ℤ) (hpq : p + q = n) :
    HomologicalComplex.ιMapBifunctor (CochainComplex.mappingCone f) K G (up ℤ) p q n hpq ≫
      mapBifunctorMappingConeInvX G K f n =
    (G.map (HomologicalComplex.homotopyCofiber.fstX f p (p + 1) rfl)).app (K.X q) ≫
      HomologicalComplex.ιMapBifunctor L K G (up ℤ) (p + 1) q (n + 1)
        (by change (p + 1) + q = n + 1; omega) ≫
      HomologicalComplex.homotopyCofiber.inlX
        (HomologicalComplex.mapBifunctorMap f (𝟙 K) G (up ℤ)) (n + 1) n rfl +
    (G.map (HomologicalComplex.homotopyCofiber.sndX f p)).app (K.X q) ≫
      HomologicalComplex.ιMapBifunctor M K G (up ℤ) p q n hpq ≫
      HomologicalComplex.homotopyCofiber.inrX
        (HomologicalComplex.mapBifunctorMap f (𝟙 K) G (up ℤ)) n := by
  apply HomologicalComplex.ι_mapBifunctorDesc

theorem mapBifunctorMappingCone_hom_inv_id
    {L M : CochainComplex A ℤ} (f : L ⟶ M) (n : ℤ) :
    (mapBifunctorMappingConeComparison G K f).f n ≫
      mapBifunctorMappingConeInvX G K f n = 𝟙 _ := by
  apply HomologicalComplex.homotopyCofiber.ext_from_X
    (HomologicalComplex.mapBifunctorMap f (𝟙 K) G (up ℤ)) (n + 1) n rfl
  · apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q hpq
    obtain ⟨p, rfl⟩ : ∃ r : ℤ, p = r + 1 := ⟨p - 1, by omega⟩
    have hpq' : p + q = n := by change (p + 1) + q = n + 1 at hpq; omega
    change HomologicalComplex.ιMapBifunctor L K G (up ℤ) (p + 1) q (n + 1) _ ≫
      HomologicalComplex.homotopyCofiber.inlX
        (HomologicalComplex.mapBifunctorMap f (𝟙 K) G (up ℤ))
        (n + 1) n rfl ≫ (mapBifunctorMappingConeComparison G K f).f n ≫
          mapBifunctorMappingConeInvX G K f n = _
    rw [ι_inlX_mapBifunctorMappingConeComparison_assoc G K f p q n hpq']
    simp [Category.assoc, map_comp_app_assoc]
    exact congrArg (fun t ↦ HomologicalComplex.ιMapBifunctor L K G (up ℤ)
      (p + 1) q (n + 1) hpq ≫ t)
      (Category.comp_id (HomologicalComplex.homotopyCofiber.inlX
        (HomologicalComplex.mapBifunctorMap f (𝟙 K) G (up ℤ)) (n + 1) n rfl)).symm
  · rw [inrX_mapBifunctorMappingConeComparison_assoc]
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q hpq
    simp [Category.assoc, CochainComplex.mappingCone.inr, map_comp_app_assoc]
    exact congrArg (fun t ↦ HomologicalComplex.ιMapBifunctor M K G (up ℤ) p q n hpq ≫ t)
      (Category.comp_id (HomologicalComplex.homotopyCofiber.inrX
        (HomologicalComplex.mapBifunctorMap f (𝟙 K) G (up ℤ)) n)).symm

theorem mapBifunctorMappingCone_inv_hom_id
    {L M : CochainComplex A ℤ} (f : L ⟶ M) (n : ℤ) :
    mapBifunctorMappingConeInvX G K f n ≫
      (mapBifunctorMappingConeComparison G K f).f n = 𝟙 _ := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  have hs :
      HomologicalComplex.homotopyCofiber.fstX f p (p + 1) rfl ≫
        HomologicalComplex.homotopyCofiber.inlX f (p + 1) p rfl +
      HomologicalComplex.homotopyCofiber.sndX f p ≫
        HomologicalComplex.homotopyCofiber.inrX f p = 𝟙 _ := by
    apply HomologicalComplex.homotopyCofiber.ext_from_X _ (p + 1) p rfl <;> simp
  simp only [ι_mapBifunctorMappingConeInvX_assoc, Preadditive.add_comp, Category.assoc,
    ι_inlX_mapBifunctorMappingConeComparison_assoc, inrX_mapBifunctorMappingConeComparison]
  rw [ι_inlX_mapBifunctorMappingConeComparison G K f p q n hpq]
  have he := congrArg (fun t ↦ (G.map t).app (K.X q) ≫
    HomologicalComplex.ιMapBifunctor (CochainComplex.mappingCone f) K G (up ℤ) p q n hpq) hs
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at he
  simpa only [CategoryTheory.Functor.map_add, NatTrans.app_add, CategoryTheory.Functor.map_comp,
    NatTrans.comp_app, Preadditive.add_comp, Category.assoc, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp, Category.comp_id, CochainComplex.mappingCone.inr,
    HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.id_f,
    HomologicalComplex.homotopyCofiber.inr_f] using he

/-- The specified cone comparison is invertible.  The two inverse laws above
exhibit the inverse explicitly in every degree. -/
theorem isIso_mapBifunctorMappingConeComparison
    {L M : CochainComplex A ℤ} (f : L ⟶ M) :
    IsIso (mapBifunctorMappingConeComparison G K f) := by
  letI (n : ℤ) : IsIso ((mapBifunctorMappingConeComparison G K f).f n) :=
    ⟨⟨mapBifunctorMappingConeInvX G K f n,
      mapBifunctorMappingCone_hom_inv_id G K f n,
      mapBifunctorMappingCone_inv_hom_id G K f n⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The canonical tensor-cone isomorphism for a general additive bifunctor. -/
def mapBifunctorMappingConeIso {L M : CochainComplex A ℤ} (f : L ⟶ M) :
    CochainComplex.mappingCone (HomologicalComplex.mapBifunctorMap f (𝟙 K) G (up ℤ)) ≅
      HomologicalComplex.mapBifunctor (CochainComplex.mappingCone f) K G (up ℤ) :=
  letI := isIso_mapBifunctorMappingConeComparison G K f
  asIso (mapBifunctorMappingConeComparison G K f)

end BifunctorCone

section FirstVariable

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Abelian A] [Preadditive B] [Abelian D]
  [CategoryWithHomology A] [CategoryWithHomology D]
  {G : A ⥤ B ⥤ D} [G.Additive] [∀ X, (G.obj X).Additive]
  {K : CochainComplex B ℤ}
  [∀ X : CochainComplex A ℤ, HomologicalComplex.HasMapBifunctor X K G (up ℤ)]

/-- A relatively K-flat second factor preserves quasi-isomorphisms in the
first factor.  The proof uses the actual mapping-cone comparison. -/
theorem quasiIso_mapBifunctorMap_left (hK : K.IsKFlatFor G)
    {L M : CochainComplex A ℤ} (f : L ⟶ M) (hf : QuasiIso f) :
    QuasiIso (HomologicalComplex.mapBifunctorMap f (𝟙 K) G (up ℤ)) := by
  apply quasiIso_of_acyclic_mappingCone
  have hc := acyclic_mappingCone_of_quasiIso f hf
  have ht := hK hc
  exact acyclic_of_iso (mapBifunctorMappingConeIso G K f).symm ht

end FirstVariable

section SecondVariable

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Abelian A] [Abelian B] [Abelian D]
  [CategoryWithHomology A] [CategoryWithHomology B] [CategoryWithHomology D]
  (G : A ⥤ B ⥤ D) [G.Additive] [∀ X, (G.obj X).Additive]
  [∀ (X : CochainComplex A ℤ) (Y : CochainComplex B ℤ),
    HomologicalComplex.HasMapBifunctor X Y G (up ℤ)]

/-- The second-variable cone comparison uses the general totalization flip,
including its Koszul signs, rather than a symmetry of the coefficient tensor. -/
def mapBifunctorMappingConeIsoRight (N : CochainComplex A ℤ)
    {K L : CochainComplex B ℤ} (f : K ⟶ L) :
    HomologicalComplex.mapBifunctor N (CochainComplex.mappingCone f) G (up ℤ) ≅
      CochainComplex.mappingCone (HomologicalComplex.mapBifunctorMap (𝟙 N) f G (up ℤ)) :=
  (HomologicalComplex.mapBifunctorFlipIso N (CochainComplex.mappingCone f) G (up ℤ)).symm ≪≫
    (mapBifunctorMappingConeIso G.flip N f).symm ≪≫
      HomologicalComplex.homotopyCofiber.mapArrowIso _ _
        (fun n : ℤ ↦ ⟨n - 1, by change n - 1 + 1 = n; omega⟩)
        (Arrow.isoMk
          (HomologicalComplex.mapBifunctorFlipIso N K G (up ℤ))
          (HomologicalComplex.mapBifunctorFlipIso N L G (up ℤ))
          (HomologicalComplex.mapBifunctorFlipIso_hom_naturality (𝟙 N) f G (up ℤ)).symm)

/-- Cones of maps between relatively K-flat complexes are relatively K-flat. -/
theorem mappingCone_isKFlatFor {K L : CochainComplex B ℤ}
    (hK : K.IsKFlatFor G) (hL : L.IsKFlatFor G) (f : K ⟶ L) :
    (CochainComplex.mappingCone f).IsKFlatFor G := by
  intro N _ hN
  have hk := hK hN
  have hl := hL hN
  have hf : QuasiIso (HomologicalComplex.mapBifunctorMap (𝟙 N) f G (up ℤ)) :=
    ⟨fun n ↦ (quasiIsoAt_iff_exactAt _ n (hk n)).mpr (hl n)⟩
  exact acyclic_of_iso (mapBifunctorMappingConeIsoRight G N f).symm
    (acyclic_mappingCone_of_quasiIso _ hf)

/-- If an acyclic relatively K-flat complex is tensored with a test complex,
it suffices to resolve that test by a complex relatively K-flat for the
flipped bifunctor.  The quasi-isomorphism is used only to prove this proposition. -/
theorem acyclic_mapBifunctor_of_resolution
    {K : CochainComplex B ℤ} (hK : K.IsKFlatFor G) (hKa : K.Acyclic)
    {P N : CochainComplex A ℤ} (p : P ⟶ N) (hp : QuasiIso p)
    (hP : P.IsKFlatFor G.flip) :
    (HomologicalComplex.mapBifunctor N K G (up ℤ)).Acyclic := by
  have ht := hP hKa
  have ht' := acyclic_of_iso (HomologicalComplex.mapBifunctorFlipIso P K G (up ℤ)) ht
  letI := quasiIso_mapBifunctorMap_left hK p hp
  intro n
  exact (exactAt_iff_of_quasiIsoAt
    (HomologicalComplex.mapBifunctorMap p (𝟙 K) G (up ℤ)) n).mp (ht' n)

end SecondVariable

section SingleRight

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Preadditive A] [Preadditive B] [HasZeroObject B] [Preadditive D]
  (G : A ⥤ B ⥤ D) [G.Additive] [∀ X, (G.obj X).Additive]
  (K : CochainComplex A ℤ) (N : B)
  [HomologicalComplex.HasMapBifunctor K ((HomologicalComplex.single B (up ℤ) 0).obj N) G (up ℤ)]

/-- Collapse to the sole nonzero column, without choosing a representative of
the total coproduct. -/
def mapBifunctorSingleCollapse (n : ℤ) :
    (HomologicalComplex.mapBifunctor K ((HomologicalComplex.single B (up ℤ) 0).obj N) G (up ℤ)).X n ⟶
      (G.obj (K.X n)).obj N :=
  HomologicalComplex.mapBifunctorDesc (fun p q h ↦ if hq : q = 0 then by
    subst q
    have hp : p = n := by simpa [ComplexShape.π] using h
    subst p
    exact (G.obj (K.X n)).map (HomologicalComplex.singleObjXSelf (up ℤ) 0 N).hom
  else 0)

/-- Insert the sole nonzero column into the total coproduct. -/
def mapBifunctorSingleInclusion (n : ℤ) :
    (G.obj (K.X n)).obj N ⟶
      (HomologicalComplex.mapBifunctor K ((HomologicalComplex.single B (up ℤ) 0).obj N) G (up ℤ)).X n :=
  (G.obj (K.X n)).map (HomologicalComplex.singleObjXSelf (up ℤ) 0 N).inv ≫
    HomologicalComplex.ιMapBifunctor K ((HomologicalComplex.single B (up ℤ) 0).obj N)
      G (up ℤ) n 0 n (add_zero n)

theorem mapBifunctorSingleInclusion_collapse (n : ℤ) :
    mapBifunctorSingleInclusion G K N n ≫ mapBifunctorSingleCollapse G K N n = 𝟙 _ := by
  simp [mapBifunctorSingleInclusion, mapBifunctorSingleCollapse, ← Functor.map_comp]

theorem mapBifunctorSingleCollapse_inclusion (n : ℤ) :
    mapBifunctorSingleCollapse G K N n ≫ mapBifunctorSingleInclusion G K N n = 𝟙 _ := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  by_cases hq : q = 0
  · subst q
    have hp : p = n := by simpa [ComplexShape.π] using h
    subst p
    simp [mapBifunctorSingleCollapse, mapBifunctorSingleInclusion, ← Functor.map_comp_assoc]
  · exact ((G.obj (K.X p)).map_isZero
      (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 N q hq)).eq_of_src _ _

theorem mapBifunctorSingle_d₂ (p q n : ℤ) :
    HomologicalComplex.mapBifunctor.d₂ K ((HomologicalComplex.single B (up ℤ) 0).obj N)
      G (up ℤ) p q n = 0 := by
  by_cases h₁ : (up ℤ).Rel q ((up ℤ).next q)
  · by_cases h₂ : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (p, (up ℤ).next q) = n
    · rw [HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ _ h₁ _ h₂]
      simp
    · rw [HomologicalComplex.mapBifunctor.d₂_eq_zero' _ _ _ _ _ h₁ _ h₂]
  · rw [HomologicalComplex.mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ h₁]

theorem mapBifunctorSingleInclusion_comm (i j : ℤ) (hij : (up ℤ).Rel i j) :
    mapBifunctorSingleInclusion G K N i ≫
        (HomologicalComplex.mapBifunctor K ((HomologicalComplex.single B (up ℤ) 0).obj N) G (up ℤ)).d i j =
      (G.map (K.d i j)).app N ≫ mapBifunctorSingleInclusion G K N j := by
  simp only [mapBifunctorSingleInclusion, Category.assoc,
    HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add]
  erw [HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂]
  rw [mapBifunctorSingle_d₂]
  simp only [comp_zero, add_zero]
  erw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ hij 0 j (by simp [ComplexShape.π])]
  dsimp
  simp [NatTrans.naturality_assoc]

/-- Totalization against a complex in degree zero equals degreewise application
of the bifunctor.  Both maps are the explicit collapse and inclusion above. -/
def mapBifunctorSingleIso :
    HomologicalComplex.mapBifunctor K ((HomologicalComplex.single B (up ℤ) 0).obj N) G (up ℤ) ≅
      ((G.flip.obj N).mapHomologicalComplex (up ℤ)).obj K :=
  (HomologicalComplex.Hom.isoOfComponents (fun n ↦
    { hom := mapBifunctorSingleInclusion G K N n
      inv := mapBifunctorSingleCollapse G K N n
      hom_inv_id := mapBifunctorSingleInclusion_collapse G K N n
      inv_hom_id := mapBifunctorSingleCollapse_inclusion G K N n })
    (fun i j h ↦ mapBifunctorSingleInclusion_comm G K N i j h)).symm

end SingleRight

end CochainComplex.IsKFlatFor
