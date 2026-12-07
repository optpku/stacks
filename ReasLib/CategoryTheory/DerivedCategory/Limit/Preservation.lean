module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Preservation
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Limit
public import ReasLib.Algebra.Homology.HomotopyCategory.Limits
public import ReasLib.CategoryTheory.DerivedCategory.Limit.CountableProduct
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Global
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Total Right Derived Functors Preserve Homotopy Limits

This leaf specializes the neutral homotopy-limit preservation API to the
canonical total right derived functor of an additive functor.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe w wA wB u₁ v₁ u₂ v₂

namespace CategoryTheory.Functor.RightDerived.KInjective

variable {A : Type u₁} {B : Type u₂}
variable [Category.{v₁} A] [Abelian A]
variable [Category.{v₂} B] [Abelian B]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wB} B]

open ComplexShape

/-- K-injective replacement gives the everywhere-definedness needed by the canonical
shift and triangulated structures on the total right derived functor. -/
instance homotopyEverywhereDefined (F : A ⥤ B) [F.Additive]
    [IsGrothendieckAbelian.{w} A] :
    Functor.RightDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ)) := by
  apply Functor.KInjective.RightDerived.EverywhereDefined.of_kInjective_resolutions
  intro K
  exact ⟨CochainComplex.KInjectiveResolution.mk _
    (CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective A K)
    ((CochainComplex.KInjectiveResolution.Construction.augmentation A).app K)
    (CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso A K)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual localized projections of a product of K-injectives form a product fan.
The homotopy product and the K-injective hom-set bijections prove its universal property. -/
theorem kInjectiveProduct_isLimit [HasCountableProducts A]
    (I : ℕ → CochainComplex A ℤ) [∀ n, (I n).IsKInjective] :
    Nonempty (IsLimit (Fan.mk (DerivedCategory.Q.obj (∏ᶜ I))
      (fun n ↦ DerivedCategory.Q.map (Pi.π I n)))) := by
  classical
  let q := HomotopyCategory.quotient A (up ℤ)
  let L := DerivedCategory.Qh (C := A)
  let hq := isLimitOfHasProductOfPreservesLimit q I
  have hL : Nonempty (IsLimit (Fan.mk (L.obj (q.obj (∏ᶜ I)))
      (fun n ↦ L.map (q.map (Pi.π I n))))) := by
    refine ⟨IsLimit.ofExistsUnique ?_⟩
    intro s
    obtain ⟨M, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage L s.pt
    let f (n : ℕ) : M ⟶ q.obj (I n) :=
      (Equiv.ofBijective L.map (CochainComplex.IsKInjective.Qh_map_bijective M (I n))).symm
        (e.hom ≫ s.π.app ⟨n⟩)
    have hf (n : ℕ) : L.map (f n) = e.hom ≫ s.π.app ⟨n⟩ :=
      (Equiv.ofBijective L.map
        (CochainComplex.IsKInjective.Qh_map_bijective M (I n))).apply_symm_apply _
    let t := Fan.mk M f
    refine ⟨e.inv ≫ L.map (hq.lift t), ?_, ?_⟩
    · rintro ⟨n⟩
      change (e.inv ≫ L.map (hq.lift t)) ≫ L.map (q.map (Pi.π I n)) = _
      rw [Category.assoc, ← L.map_comp]
      erw [hq.fac t ⟨n⟩]
      change e.inv ≫ L.map (f n) = s.π.app ⟨n⟩
      rw [hf, Iso.inv_hom_id_assoc]
    · intro m hm
      obtain ⟨g, hg⟩ :=
        (CochainComplex.IsKInjective.Qh_map_bijective M (∏ᶜ I)).surjective (e.hom ≫ m)
      have hg' : g = hq.lift t := by
        apply hq.uniq t g
        rintro ⟨n⟩
        apply (CochainComplex.IsKInjective.Qh_map_bijective M (I n)).injective
        change L.map (g ≫ q.map (Pi.π I n)) = L.map (f n)
        rw [L.map_comp, hg, Category.assoc]
        erw [hm ⟨n⟩]
        exact (hf n).symm
      rw [hg'] at hg
      rw [hg, Iso.inv_hom_id_assoc]
  obtain ⟨hL⟩ := hL
  let e := DerivedCategory.quotientCompQhIso A
  let eI : Discrete.functor (fun n ↦ L.obj (q.obj (I n))) ≅
      Discrete.functor (fun n ↦ DerivedCategory.Q.obj (I n)) :=
    Discrete.natIso (fun n ↦ e.app (I n.as))
  let h := (IsLimit.postcomposeHomEquiv eI _).symm hL
  refine ⟨IsLimit.ofIsoLimit h (Cone.ext (e.app (∏ᶜ I)) ?_)⟩
  rintro ⟨n⟩
  exact e.hom.naturality (Pi.π I n)

set_option backward.isDefEq.respectTransparency false in
/-- RF preserves the particular product diagram of localized K-injectives, through its
specified cochain unit and the termwise product in the target. -/
theorem preservesKInjectiveProduct
    (F : A ⥤ B) [F.Additive] [IsGrothendieckAbelian.{w} A]
    [HasCountableProducts A] [HasCountableProducts B] [CountableAB4Star B]
    [PreservesLimitsOfShape (Discrete ℕ) F]
    (I : ℕ → CochainComplex A ℤ) [∀ n, (I n).IsKInjective] :
    PreservesLimit (Discrete.functor (fun n ↦ DerivedCategory.Q.obj (I n))) (functor F) := by
  let FC := F.mapHomologicalComplex (up ℤ)
  letI : PreservesLimitsOfShape (Discrete ℕ) FC :=
    HomologicalComplex.preservesLimitsOfShape_of_eval FC (fun i ↦
      inferInstanceAs (PreservesLimitsOfShape (Discrete ℕ)
        (HomologicalComplex.eval A (up ℤ) i ⋙ F)))
  let G := FC ⋙ DerivedCategory.Q
  letI : PreservesLimit (Discrete.functor I ⋙ FC) (DerivedCategory.Q (C := B)) :=
    preservesLimit_of_iso_diagram _ (Discrete.compNatIsoDiscrete I FC).symm
  letI : PreservesLimit (Discrete.functor I) G := Limits.comp_preservesLimit _ _
  let hG := isLimitOfHasProductOfPreservesLimit G I
  let α := Functor.RightDerived.Homotopy.cochainUnit F
  let eI : Discrete.functor (fun n ↦ G.obj (I n)) ≅
      Discrete.functor (fun n ↦ (functor F).obj (DerivedCategory.Q.obj (I n))) :=
    Discrete.natIso (fun n ↦ Functor.RightDerived.Homotopy.kInjectiveCochainIso F (I n.as))
  let h := (IsLimit.postcomposeHomEquiv eI _).symm hG
  let eP : G.obj (∏ᶜ I) ≅ (functor F).obj (DerivedCategory.Q.obj (∏ᶜ I)) :=
    Functor.RightDerived.Homotopy.kInjectiveCochainIso F (∏ᶜ I)
  have hRF : IsLimit (Fan.mk ((functor F).obj (DerivedCategory.Q.obj (∏ᶜ I)))
      (fun n ↦ (functor F).map (DerivedCategory.Q.map (Pi.π I n)))) := by
    refine IsLimit.ofIsoLimit h (Cone.ext ?_ ?_)
    · exact eP
    · rintro ⟨n⟩
      exact α.naturality (Pi.π I n)
  obtain ⟨hI⟩ := kInjectiveProduct_isLimit I
  apply preservesLimit_of_preserves_limit_cone hI
  exact (isLimitMapConeFanMkEquiv (functor F) _ _).symm hRF

set_option backward.isDefEq.respectTransparency false in
/-- Under the hypotheses of 08U1, RF preserves countable products. Representatives are
used only in this proof of a property; the presentation map below chooses no representatives. -/
instance preservesCountableProducts
    (F : A ⥤ B) [F.Additive] [IsGrothendieckAbelian.{w} A]
    [HasCountableProducts B] [CountableAB4Star B]
    [PreservesLimitsOfShape (Discrete ℕ) F] :
    PreservesLimitsOfShape (Discrete ℕ) (functor F) := by
  classical
  let R := CochainComplex.KInjectiveResolution.Construction.replacement.{w} A
  let η := CochainComplex.KInjectiveResolution.Construction.augmentation.{w} A
  letI (X : ℕ → DerivedCategory A) : PreservesLimit (Discrete.functor X) (functor F) := by
    let M (n : ℕ) : CochainComplex A ℤ := DerivedCategory.Q.objPreimage (X n)
    let I (n : ℕ) := R.obj (M n)
    letI (n : ℕ) : (I n).IsKInjective :=
      CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective A (M n)
    letI (n : ℕ) : QuasiIso (η.app (M n)) :=
      CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso A (M n)
    let e (n : ℕ) : DerivedCategory.Q.obj (I n) ≅ X n :=
      (asIso (DerivedCategory.Q.map (η.app (M n)))).symm ≪≫
        DerivedCategory.Q.objObjPreimageIso (X n)
    letI := preservesKInjectiveProduct F I
    let eD : Discrete.functor (fun n ↦ DerivedCategory.Q.obj (I n)) ≅
        Discrete.functor X := Discrete.natIso (fun n ↦ e n.as)
    exact preservesLimit_of_iso_diagram (functor F) eD
  exact preservesLimitsOfShape_of_discrete (functor F)

/-- RF carries the supplied Milnor presentation to its actual mapped product cone and
mapped first arrow. No homotopy-limit object or triangle is selected from an existence proof. -/
noncomputable def mapHomotopyLimitPresentation
    (F : A ⥤ B) [F.Additive] [IsGrothendieckAbelian.{w} A]
    [HasCountableProducts B] [CountableAB4Star B]
    [PreservesLimitsOfShape (Discrete ℕ) F]
    {Ksys : SequentialInverseSystem (DerivedCategory A)} {K : DerivedCategory A}
    (P : HomotopyLimit.Presentation Ksys K) :
    HomotopyLimit.Presentation (Ksys ⋙ functor F) ((functor F).obj K) :=
  P.map (functor F)

/-- The transported first arrow is precisely RF applied to the supplied first arrow. -/
@[simp]
theorem mapHomotopyLimitPresentation_ι
    (F : A ⥤ B) [F.Additive] [IsGrothendieckAbelian.{w} A]
    [HasCountableProducts B] [CountableAB4Star B]
    [PreservesLimitsOfShape (Discrete ℕ) F]
    {Ksys : SequentialInverseSystem (DerivedCategory A)} {K : DerivedCategory A}
    (P : HomotopyLimit.Presentation Ksys K) :
    (mapHomotopyLimitPresentation F P).ι = (functor F).map P.ι := rfl

/-- RF transports each specified stage projection to exactly its image. -/
@[simp]
theorem mapHomotopyLimitPresentation_stageProjection
    (F : A ⥤ B) [F.Additive] [IsGrothendieckAbelian.{w} A]
    [HasCountableProducts B] [CountableAB4Star B]
    [PreservesLimitsOfShape (Discrete ℕ) F]
    {Ksys : SequentialInverseSystem (DerivedCategory A)} {K : DerivedCategory A}
    (P : HomotopyLimit.Presentation Ksys K) (n : ℕ) :
    (mapHomotopyLimitPresentation F P).stageProjection n =
      (functor F).map (P.stageProjection n) :=
  P.map_stageProjection (functor F) n

/-- Lemma 19.13.6 (Stacks 08U1): the canonical total right derived functor of an additive
functor preserves sequential homotopy limits when the source is Grothendieck and the target has
exact countable products. -/
@[stacks 08U1]
theorem preservesHomotopyLimit
    (F : A ⥤ B) [F.Additive] [IsGrothendieckAbelian.{w} A]
    [HasCountableProducts B] [CountableAB4Star B]
    [PreservesLimitsOfShape (Discrete ℕ) F]
    {Ksys : SequentialInverseSystem (DerivedCategory A)} {K : DerivedCategory A}
    (hK : HomotopyLimit.IsOf Ksys K) :
    HomotopyLimit.IsOf (Ksys ⋙ functor F) ((functor F).obj K) := by
  obtain ⟨P⟩ := hK.nonemptyPresentation
  exact (mapHomotopyLimitPresentation F P).isOf

end CategoryTheory.Functor.RightDerived.KInjective
