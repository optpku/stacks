module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Universe
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ZMod
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import Mathlib.CategoryTheory.Localization.Prod
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.KFlatResolution
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Coefficients
public import ReasLib.CategoryTheory.Adjunction.FullyFaithful

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Sheaf CategoryTheory.DerivedCategory
open CategoryTheory.Adjunction.Derived ComplexShape

noncomputable section

universe u w

namespace CategoryTheory.Adjunction

set_option backward.isDefEq.respectTransparency false in
/-- A binary map lifted through the specified monoidal reflection recovers its
presheaf map on composing with the right-adjoint tensor map. -/
theorem tensorLift_μ
    {P C : Type*} [Category* P] [Category* C]
    [MonoidalCategory P] [MonoidalCategory C]
    {S : P ⥤ C} {U : C ⥤ P} [S.Monoidal]
    (adj : S ⊣ U) (e : U ⋙ S ≅ 𝟭 C) (he : e.hom = adj.counit)
    {H K N : C} (a : U.obj H ⊗ U.obj K ⟶ U.obj N) :
    adj.rightAdjointLaxMonoidal.μ H K ≫
      U.map (((e.inv.app H ⊗ₘ e.inv.app K) ≫
        Functor.LaxMonoidal.μ S _ _) ≫ (adj.homEquiv _ _).symm a) = a := by
  change adj.homEquiv _ _
    (Functor.OplaxMonoidal.δ S _ _ ≫ (adj.counit.app H ⊗ₘ adj.counit.app K)) ≫ _ = a
  rw [← adj.homEquiv_naturality_right]
  suffices (Functor.OplaxMonoidal.δ S _ _ ≫
      (adj.counit.app H ⊗ₘ adj.counit.app K)) ≫
      (((e.inv.app H ⊗ₘ e.inv.app K) ≫ Functor.LaxMonoidal.μ S _ _) ≫
        (adj.homEquiv _ _).symm a) = (adj.homEquiv _ _).symm a by
    rw [this, Equiv.apply_symm_apply]
  rw [← he]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, e.hom_inv_id_app]
  erw [id_tensorHom_id, Category.id_comp, Functor.Monoidal.δ_μ_assoc]

/-- Naturality of a binary map lifted through a monoidal reflection. Only the
specified adjuncts and the specified counit inverse enter this square. -/
theorem tensorLift_naturality
    {P C D : Type*} [Category* P] [Category* C] [Category* D]
    [MonoidalCategory P] [MonoidalCategory C] [MonoidalCategory D]
    {S : P ⥤ C} {U : C ⥤ P} [S.Monoidal]
    (adj : S ⊣ U) (e : U ⋙ S ≅ 𝟭 C) (R : D ⥤ C)
    {F F' G G' : D} (f : F ⟶ F') (g : G ⟶ G')
    (a : U.obj (R.obj F) ⊗ U.obj (R.obj G) ⟶ U.obj (R.obj (F ⊗ G)))
    (a' : U.obj (R.obj F') ⊗ U.obj (R.obj G') ⟶ U.obj (R.obj (F' ⊗ G')))
    (ha : (U.map (R.map f) ⊗ₘ U.map (R.map g)) ≫ a' =
      a ≫ U.map (R.map (f ⊗ₘ g))) :
    (R.map f ⊗ₘ R.map g) ≫
        ((e.inv.app (R.obj F') ⊗ₘ e.inv.app (R.obj G')) ≫
          Functor.LaxMonoidal.μ S _ _) ≫ (adj.homEquiv _ _).symm a' =
      (((e.inv.app (R.obj F) ⊗ₘ e.inv.app (R.obj G)) ≫
        Functor.LaxMonoidal.μ S _ _) ≫ (adj.homEquiv _ _).symm a) ≫
          R.map (f ⊗ₘ g) := by
  have hf := e.inv.naturality (R.map f)
  have hg := e.inv.naturality (R.map g)
  dsimp only [Functor.id_map, Functor.comp_map] at hf hg
  simp only [Category.assoc]
  rw [← Category.assoc, tensorHom_comp_tensorHom]
  erw [hf, hg]
  erw [← tensorHom_comp_tensorHom, Category.assoc,
    Functor.LaxMonoidal.μ_natural_assoc,
    ← adj.homEquiv_naturality_left_symm,
    ← adj.homEquiv_naturality_right_symm]
  exact congrArg (fun k ↦ (e.inv.app (R.obj F) ⊗ₘ e.inv.app (R.obj G)) ≫
    Functor.LaxMonoidal.μ S _ _ ≫ (adj.homEquiv _ _).symm k) ha

end CategoryTheory.Adjunction

namespace CategoryTheory.Functor.LeftDerived.Deformation

set_option backward.isDefEq.respectTransparency false in
/-- An augmented replacement detects the universal property of the specified counit.
Only its components on replacement objects need to be invertible. -/
theorem isRightKanExtension_of_replacement
    {C D H : Type*} [Category* C] [Category* D] [Category* H]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    (R : C ⥤ C) (η : R ⟶ 𝟭 C) (hη : ∀ A, W (η.app A))
    (F : C ⥤ H) (T : D ⥤ H) (ε : L ⋙ T ⟶ F)
    (hε : ∀ A, IsIso (ε.app (R.obj A))) : T.IsRightKanExtension ε := by
  letI : IsIso (whiskerRight η L) := by
    letI : ∀ A, IsIso ((whiskerRight η L).app A) := fun A ↦
      Localization.inverts L W _ (hη A)
    exact NatIso.isIso_of_isIso_app _
  letI : IsIso (whiskerLeft R ε) := by
    letI : ∀ A, IsIso ((whiskerLeft R ε).app A) := hε
    exact NatIso.isIso_of_isIso_app _
  let j : R ⋙ L ≅ L := asIso (whiskerRight η L) ≪≫ leftUnitor L
  let e : L ⋙ T ≅ R ⋙ F :=
    isoWhiskerRight j.symm T ≪≫ associator R L T ≪≫ asIso (whiskerLeft R ε)
  have he : counit L R η F T e = ε := by
    ext A
    simp only [counit, e, Iso.trans_hom, isoWhiskerRight_hom,
      NatTrans.comp_app, whiskerRight_app, Iso.symm_hom, associator_hom_app,
      asIso_hom, whiskerLeft_app, leftUnitor_hom_app,
      Category.id_comp, Category.comp_id, Category.assoc]
    erw [Category.comp_id, ← ε.naturality]
    change T.map (j.inv.app A) ≫ T.map (L.map (η.app A)) ≫ ε.app A = _
    rw [← T.map_comp_assoc]
    have hj : j.inv.app A ≫ L.map (η.app A) = 𝟙 _ := by
      simpa [j] using j.inv_hom_id_app A
    rw [hj, T.map_id, Category.id_comp]
  have hAug (A : C) : IsIso (F.map (η.app (R.obj A))) := by
    letI := hε A
    letI := hε (R.obj A)
    letI := Localization.inverts L W _ (hη (R.obj A))
    have h := ε.naturality (η.app (R.obj A))
    haveI : IsIso (ε.app (R.obj (R.obj A)) ≫ F.map (η.app (R.obj A))) := by
      rw [← h]
      change IsIso (T.map (L.map (η.app (R.obj A))) ≫ ε.app (R.obj A))
      infer_instance
    exact IsIso.of_isIso_comp_left (ε.app (R.obj (R.obj A))) _
  rw [← he]
  exact ⟨⟨terminalWitness L W R η hη F T e hAug⟩⟩

end CategoryTheory.Functor.LeftDerived.Deformation

namespace HomologicalComplex

set_option backward.isDefEq.respectTransparency false in
/-- The summand formula for the cochain tensor differential, obtained from the
two differentials of the actual bicomplex totalization. -/
@[reassoc]
theorem ιTensorObj_d_up {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [HasZeroObject C] [MonoidalPreadditive C]
    (K L : CochainComplex C ℤ) [HasTensor K L] (a b : ℤ) :
    ιTensorObj K L a b (a + b) rfl ≫ (tensorObj K L).d (a + b) (a + b + 1) =
      (K.d a (a + 1) ⊗ₘ 𝟙 (L.X b)) ≫
        ιTensorObj K L (a + 1) b (a + b + 1) (add_right_comm a 1 b) +
      a.negOnePow • ((𝟙 (K.X a) ⊗ₘ L.d b (b + 1)) ≫
        ιTensorObj K L a (b + 1) (a + b + 1) (add_assoc a b 1).symm) := by
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁,
    mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq K L (curriedTensor C) (up ℤ) (show (up ℤ).Rel a (a + 1) from rfl) b _
      (show (a + 1) + b = a + b + 1 from add_right_comm a 1 b),
    mapBifunctor.d₂_eq K L (curriedTensor C) (up ℤ) a (show (up ℤ).Rel b (b + 1) from rfl) _
      (show a + (b + 1) = a + b + 1 from (add_assoc a b 1).symm)]
  change (1 : ℤˣ) • _ + a.negOnePow • _ = _
  simp only [one_smul, tensorHom_id, id_tensorHom]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The tensor map on total complexes restricts to the tensor of the two maps
on each summand. -/
@[reassoc]
theorem ιTensorObj_tensorHom_f {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [HasZeroObject C] [MonoidalPreadditive C]
    {K K' L L' : CochainComplex C ℤ} [HasTensor K L] [HasTensor K' L']
    (f : K ⟶ K') (g : L ⟶ L') (a b j : ℤ) (h : a + b = j) :
    ιTensorObj K L a b j h ≫ (tensorHom f g).f j =
      (f.f a ⊗ₘ g.f b) ≫ ιTensorObj K' L' a b j h := by
  simpa only [curriedTensor_map_app, curriedTensor_obj_map, tensorHom_def_assoc] using
    ι_mapBifunctorMap f g (curriedTensor C) (up ℤ) a b j h

end HomologicalComplex

namespace AlgebraicGeometry.Scheme.Etale

section ZModCoefficients

open scoped ModuleCat.MonoidalCategoryMax

variable {A B : Scheme.{u}} (p : A ⟶ B) (n : ℕ)
variable [(A.smallEtaleTopology.W (A := ModuleCat.{u} (ZMod n))).IsMonoidal]
variable [(B.smallEtaleTopology.W (A := ModuleCat.{u} (ZMod n))).IsMonoidal]

/-- Direct image carries a canonical tensor comparison induced by restriction of
presheaves and the universal map of sheafification. -/
def zmodSheafPushforwardTensorHom
    (F G : Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :
    (zmodSheafPushforward p n).obj F ⊗ (zmodSheafPushforward p n).obj G ⟶
      (zmodSheafPushforward p n).obj (F ⊗ G) :=
  let adj := sheafificationAdjunction B.smallEtaleTopology (ModuleCat.{u} (ZMod n))
  let R := zmodSheafPushforward p n
  let counitIso := adj.counitIsoOfRFullyFaithful
    (fullyFaithfulSheafToPresheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n)))
  ((tensorIso (counitIso.app (R.obj F)).symm
      (counitIso.app (R.obj G)).symm) ≪≫
    Functor.Monoidal.μIso (presheafToSheaf B.smallEtaleTopology
      (ModuleCat.{u} (ZMod n))) (R.obj F).obj (R.obj G).obj).hom ≫
    ((sheafificationAdjunction B.smallEtaleTopology (ModuleCat.{u} (ZMod n))).homEquiv
      _ _).symm
      ((Functor.Monoidal.μIso
          ((Functor.whiskeringLeft _ _ (ModuleCat.{u} (ZMod n))).obj
            (smallEtalePullback p).op) F.obj G.obj).hom ≫
        Functor.whiskerLeft (smallEtalePullback p).op
          (((sheafificationAdjunction A.smallEtaleTopology
            (ModuleCat.{u} (ZMod n))).rightAdjointLaxMonoidal).μ F G))

/-- The direct-image tensor comparison is natural in both sheaves. -/
theorem zmodSheafPushforwardTensorHom_naturality
    {F F' G G' : Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))}
    (f : F ⟶ F') (g : G ⟶ G') :
    ((zmodSheafPushforward p n).map f ⊗ₘ (zmodSheafPushforward p n).map g) ≫
        zmodSheafPushforwardTensorHom p n F' G' =
      zmodSheafPushforwardTensorHom p n F G ≫
        (zmodSheafPushforward p n).map (f ⊗ₘ g) := sorry

/-- The inverse-image tensor comparison is the adjunction mate of the direct-image
comparison composed with the two adjunction units. -/
def zmodSheafPullbackTensorHom
    (F G : Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :
    (zmodSheafPullback p n).obj (F ⊗ G) ⟶
      (zmodSheafPullback p n).obj F ⊗ (zmodSheafPullback p n).obj G :=
  ((zmodSheafAdjunction p n).homEquiv _ _).symm
    (((zmodSheafAdjunction p n).unit.app F ⊗ₘ
        (zmodSheafAdjunction p n).unit.app G) ≫
      zmodSheafPushforwardTensorHom p n
        ((zmodSheafPullback p n).obj F) ((zmodSheafPullback p n).obj G))

/-- The inverse-image tensor comparison is natural in both sheaves. -/
theorem zmodSheafPullbackTensorHom_naturality
    {F F' G G' : Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))}
    (f : F ⟶ F') (g : G ⟶ G') :
    (zmodSheafPullback p n).map (f ⊗ₘ g) ≫ zmodSheafPullbackTensorHom p n F' G' =
      zmodSheafPullbackTensorHom p n F G ≫
        ((zmodSheafPullback p n).map f ⊗ₘ (zmodSheafPullback p n).map g) := sorry

variable [MonoidalPreadditive (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [MonoidalPreadditive (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [∀ G₁ G₂ : GradedObject ℤ
    (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))), GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ : GradedObject ℤ
    (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))), GradedObject.HasTensor G₁ G₂]

/-- On each degree of a total tensor complex, inverse image is compared with the
tensor of inverse images by adjunction and the coproduct inclusions. -/
def zmodPullbackComplexTensorHomComponent
    (K L : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))) ℤ)
    (j : ℤ) :
    (zmodSheafPullback p n).obj ((HomologicalComplex.tensorObj K L).X j) ⟶
      (HomologicalComplex.tensorObj
        ((zmodSheafPullback p n).mapHomologicalComplex (up ℤ) |>.obj K)
        ((zmodSheafPullback p n).mapHomologicalComplex (up ℤ) |>.obj L)).X j :=
  ((zmodSheafAdjunction p n).homEquiv _ _).symm
    (HomologicalComplex.mapBifunctorDesc (fun i₁ i₂ hij =>
      (((zmodSheafAdjunction p n).unit.app (K.X i₁) ⊗ₘ
        (zmodSheafAdjunction p n).unit.app (L.X i₂)) ≫
        zmodSheafPushforwardTensorHom p n
          ((zmodSheafPullback p n).obj (K.X i₁))
          ((zmodSheafPullback p n).obj (L.X i₂))) ≫
        (zmodSheafPushforward p n).map
          (HomologicalComplex.ιTensorObj
            ((zmodSheafPullback p n).mapHomologicalComplex (up ℤ) |>.obj K)
            ((zmodSheafPullback p n).mapHomologicalComplex (up ℤ) |>.obj L)
            i₁ i₂ j hij)))

/-- The degreewise inverse-image tensor comparison commutes with the total
differential, including the cochain signs. -/
theorem zmodPullbackComplexTensorHom_comm
    (K L : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))) ℤ)
    (i j : ℤ) :
    (zmodSheafPullback p n).map ((HomologicalComplex.tensorObj K L).d i j) ≫
        zmodPullbackComplexTensorHomComponent p n K L j =
      zmodPullbackComplexTensorHomComponent p n K L i ≫
        (HomologicalComplex.tensorObj
          ((zmodSheafPullback p n).mapHomologicalComplex (up ℤ) |>.obj K)
          ((zmodSheafPullback p n).mapHomologicalComplex (up ℤ) |>.obj L)).d i j := sorry

/-- The tensor comparison of inverse image on cochain complexes has the canonical
adjunction-mate maps in each degree. -/
def zmodPullbackComplexTensorHom
    (K L : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))) ℤ) :
    ((zmodSheafPullback p n).mapHomologicalComplex (up ℤ)).obj
        (HomologicalComplex.tensorObj K L) ⟶
      HomologicalComplex.tensorObj
        ((zmodSheafPullback p n).mapHomologicalComplex (up ℤ) |>.obj K)
        ((zmodSheafPullback p n).mapHomologicalComplex (up ℤ) |>.obj L) where
  f j := zmodPullbackComplexTensorHomComponent p n K L j
  comm' i j _ := (zmodPullbackComplexTensorHom_comm p n K L i j).symm

/-- The cochain inverse-image tensor comparison is natural in both complexes. -/
theorem zmodPullbackComplexTensorHom_naturality
    {K K' L L' : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    ((zmodSheafPullback p n).mapHomologicalComplex (up ℤ)).map
        (HomologicalComplex.tensorHom f g) ≫ zmodPullbackComplexTensorHom p n K' L' =
      zmodPullbackComplexTensorHom p n K L ≫ HomologicalComplex.tensorHom
        (((zmodSheafPullback p n).mapHomologicalComplex (up ℤ)).map f)
        (((zmodSheafPullback p n).mapHomologicalComplex (up ℤ)).map g) := sorry

variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))),
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))),
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))),
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends (C := (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))))]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))),
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))),
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))),
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends (C := (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))))]

variable [HasDerivedCategory.{w} (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [HasDerivedCategory.{w} (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]

/-- Inverse image of the ordinary totalized homotopy tensor, localized in the target. -/
abbrev zmodInverseImageTensorSource :
    HomotopyCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (up ℤ) ×
      HomotopyCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (up ℤ) ⥤
      DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
  tensor _ ⋙ (zmodSheafPullback p n).mapHomotopyCategory (up ℤ) ⋙ DerivedCategory.Qh

/-- The ordinary homotopy tensor after applying inverse image in both variables,
localized in the target. -/
abbrev zmodInverseImageTensorTarget :
    HomotopyCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (up ℤ) ×
      HomotopyCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (up ℤ) ⥤
      DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
  ((zmodSheafPullback p n).mapHomotopyCategory (up ℤ)).prod
    ((zmodSheafPullback p n).mapHomotopyCategory (up ℤ)) ⋙ tensor _ ⋙ DerivedCategory.Qh

/-- The inverse-image tensor comparison on homotopy objects is the localization
descent of the concrete comparison of total complexes. -/
def zmodPullbackHomotopyTensorHom :
    zmodInverseImageTensorSource p n ⟶ zmodInverseImageTensorTarget p n :=
  let C := Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n))
  let D := Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))
  let qC := HomotopyCategory.quotient C (up ℤ)
  let qD := HomotopyCategory.quotient D (up ℤ)
  let L := (zmodSheafPullback p n).mapHomologicalComplex (up ℤ)
  let P := (zmodSheafPullback p n).mapHomotopyCategory (up ℤ)
  let QD := (DerivedCategory.Q : CochainComplex D ℤ ⥤ DerivedCategory D)
  let QhD := (DerivedCategory.Qh : HomotopyCategory D (up ℤ) ⥤ DerivedCategory D)
  let ε := (zmodSheafPullback p n).mapHomotopyCategoryFactors (up ℤ)
  let sourceIso :
      qC.prod qC ⋙ zmodInverseImageTensorSource p n ≅ tensor _ ⋙ L ⋙ QD :=
    Functor.isoWhiskerRight (Functor.Monoidal.μNatIso qC) (P ⋙ QhD) ≪≫
      Functor.isoWhiskerLeft (tensor _)
        (Functor.isoWhiskerRight ε QhD ≪≫
          Functor.isoWhiskerLeft L (DerivedCategory.quotientCompQhIso D))
  let targetIso :
      qC.prod qC ⋙ zmodInverseImageTensorTarget p n ≅ L.prod L ⋙ tensor _ ⋙ QD :=
    Functor.isoWhiskerRight (NatIso.prod ε ε) (tensor _ ⋙ QhD) ≪≫
      Functor.isoWhiskerLeft (L.prod L)
        (Functor.isoWhiskerRight (Functor.Monoidal.μNatIso qD) QhD ≪≫
          Functor.isoWhiskerLeft (tensor _) (DerivedCategory.quotientCompQhIso D))
  let τ : tensor _ ⋙ L ⋙ QD ⟶ L.prod L ⋙ tensor _ ⋙ QD :=
    { app K := QD.map (zmodPullbackComplexTensorHom p n K.1 K.2)
      naturality K L f := by
        change QD.map _ ≫ QD.map _ = QD.map _ ≫ QD.map _
        rw [← QD.map_comp, ← QD.map_comp]
        exact congrArg QD.map (zmodPullbackComplexTensorHom_naturality p n f.1 f.2) }
  Localization.liftNatTrans (qC.prod qC)
    ((HomologicalComplex.homotopyEquivalences C (up ℤ)).prod
      (HomologicalComplex.homotopyEquivalences C (up ℤ)))
    _ _ (zmodInverseImageTensorSource p n) (zmodInverseImageTensorTarget p n)
    (sourceIso.hom ≫ τ ≫ targetIso.inv)

variable [DerivedTensor.Bifunctor.Has
    (C := Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [DerivedTensor.Bifunctor.Has
    (C := Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]

/-- The source iterated model counit first compares derived and homotopy tensor,
then applies the exact inverse-image localization factor. -/
def zmodDerivedInverseImageTensorSourceCounit :
    DerivedTensor.Bifunctor.localization ⋙
        (DerivedTensor.Bifunctor.functor ⋙ zmodDerivedInverseImage p n) ⟶
      zmodInverseImageTensorSource p n :=
  Functor.whiskerRight
      (DerivedTensor.Bifunctor.counit ≫ DerivedTensor.Bifunctor.sourceFunctorIso.inv)
      (zmodDerivedInverseImage p n) ≫
    Functor.whiskerLeft (tensor _)
      (zmodPullbackExact p n).obj.mapDerivedCategoryFactorsh.hom

/-- The target iterated model counit uses the exact inverse-image factor in each
variable, followed by the canonical two-variable derived-tensor counit. -/
def zmodDerivedInverseImageTensorTargetCounit :
    DerivedTensor.Bifunctor.localization ⋙
        ((zmodDerivedInverseImage p n).prod (zmodDerivedInverseImage p n) ⋙
          DerivedTensor.Bifunctor.functor) ⟶
      zmodInverseImageTensorTarget p n :=
  Functor.whiskerRight
      (NatTrans.prod (zmodPullbackExact p n).obj.mapDerivedCategoryFactorsh.hom
        (zmodPullbackExact p n).obj.mapDerivedCategoryFactorsh.hom)
      DerivedTensor.Bifunctor.functor ≫
    Functor.whiskerLeft
      (((zmodSheafPullback p n).mapHomotopyCategory (up ℤ)).prod
        ((zmodSheafPullback p n).mapHomotopyCategory (up ℤ)))
      (DerivedTensor.Bifunctor.counit ≫ DerivedTensor.Bifunctor.sourceFunctorIso.inv)

/-- The tensor of the two exact inverse images, with its canonical counit,
is the left-derived model of the ordinary inverse-image tensor. -/
instance zmodDerivedInverseImageTensorTarget_isLeftDerived :
    ((zmodDerivedInverseImage p n).prod (zmodDerivedInverseImage p n) ⋙
      DerivedTensor.Bifunctor.functor).IsLeftDerivedFunctor
        (zmodDerivedInverseImageTensorTargetCounit p n) DerivedTensor.Bifunctor.qis := sorry

/-- The derived inverse-image tensor comparison is induced by the concrete
homotopy comparison using the target left-derived universal property. -/
def zmodDerivedInverseImageTensorNatTrans :
    DerivedTensor.Bifunctor.functor ⋙ zmodDerivedInverseImage p n ⟶
      (zmodDerivedInverseImage p n).prod (zmodDerivedInverseImage p n) ⋙
        DerivedTensor.Bifunctor.functor :=
  Functor.leftDerivedNatTrans _ _
    (zmodDerivedInverseImageTensorSourceCounit p n)
    (zmodDerivedInverseImageTensorTargetCounit p n)
    DerivedTensor.Bifunctor.qis (zmodPullbackHomotopyTensorHom p n)

/-- The derived inverse-image tensor comparison identifies the canonical source
and target counits through the ordinary tensor comparison. -/
theorem zmodDerivedInverseImageTensorNatTrans_counit :
    Functor.whiskerLeft DerivedTensor.Bifunctor.localization
        (zmodDerivedInverseImageTensorNatTrans p n) ≫
      zmodDerivedInverseImageTensorTargetCounit p n =
    zmodDerivedInverseImageTensorSourceCounit p n ≫ zmodPullbackHomotopyTensorHom p n :=
  Functor.leftDerivedNatTrans_fac _ _ _ _ _ _

/-- The component of the canonical derived inverse-image tensor comparison. -/
def zmodDerivedInverseImageTensorHom
    (K L : DerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :
    (zmodDerivedInverseImage p n).obj (DerivedTensor.Bifunctor.obj K L) ⟶
      DerivedTensor.Bifunctor.obj
        ((zmodDerivedInverseImage p n).obj K) ((zmodDerivedInverseImage p n).obj L) :=
  (zmodDerivedInverseImageTensorNatTrans p n).app (K, L)


end ZModCoefficients

section GeneralCoefficients

/-! The same construction for any commutative coefficient ring.  Its normalization is fixed
at the sheaf level by the sheafification adjunction and sectionwise tensor, then transported through cochain totalization
and the two-variable derived-tensor counits.  A supplied comparison carries an explicit
normalization witness; no data are selected from an admitted existence theorem. -/

variable {A B : Scheme.{u}} (p : A ⟶ B) (Λ : Type u) [CommRing Λ]
variable [HasSheafify A.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify B.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ V : A.Etale, HasWeakSheafify (A.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
variable [∀ V : B.Etale, HasWeakSheafify (B.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
variable [∀ F : B.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback p).op.HasLeftKanExtension F]
variable [(A.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]
variable [(B.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]

local instance : HasProducts.{u} (ModuleCat.{u} Λ) :=
  fun _ ↦ ModuleCat.hasLimitsOfShape

local instance : LocallySmall.{u} A.Etale := locallySmall_self _
local instance : LocallySmall.{u} B.Etale := locallySmall_self _

/-- Direct image carries a canonical tensor comparison induced by restriction of
presheaves and the universal map of sheafification. -/
def moduleTensorPushforward
    (F G : Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (etaleModulePushforward p Λ).obj F ⊗ (etaleModulePushforward p Λ).obj G ⟶
      (etaleModulePushforward p Λ).obj (F ⊗ G) :=
  let adj := sheafificationAdjunction B.smallEtaleTopology (ModuleCat.{u} Λ)
  let R := etaleModulePushforward p Λ
  let counitIso := adj.counitIsoOfRFullyFaithful
    (fullyFaithfulSheafToPresheaf B.smallEtaleTopology (ModuleCat.{u} Λ))
  ((tensorIso (counitIso.app (R.obj F)).symm
      (counitIso.app (R.obj G)).symm) ≪≫
    Functor.Monoidal.μIso (presheafToSheaf B.smallEtaleTopology
      (ModuleCat.{u} Λ)) (R.obj F).obj (R.obj G).obj).hom ≫
    ((sheafificationAdjunction B.smallEtaleTopology (ModuleCat.{u} Λ)).homEquiv
      _ _).symm
      ((Functor.Monoidal.μIso
          ((Functor.whiskeringLeft _ _ (ModuleCat.{u} Λ)).obj
            (smallEtalePullback p).op) F.obj G.obj).hom ≫
        Functor.whiskerLeft (smallEtalePullback p).op
          (((sheafificationAdjunction A.smallEtaleTopology
            (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal).μ F G))

omit [∀ V : A.Etale, HasWeakSheafify (A.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
  [∀ V : B.Etale, HasWeakSheafify (B.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
  [∀ F : B.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
    (smallEtalePullback p).op.HasLeftKanExtension F] in
set_option backward.isDefEq.respectTransparency false in
/-- The specified direct-image tensor comparison is the original section tensor
on each pulled-back neighborhood. -/
@[reassoc]
theorem moduleTensorPushforward_section
    (F G : Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)) (U : B.Etaleᵒᵖ) :
    moduleTensorSectionHom Λ ((etaleModulePushforward p Λ).obj F)
        ((etaleModulePushforward p Λ).obj G) U ≫
      (moduleTensorPushforward p Λ F G).hom.app U =
    moduleTensorSectionHom Λ F G ((smallEtalePullback p).op.obj U) := by
  let adj := sheafificationAdjunction B.smallEtaleTopology (ModuleCat.{u} Λ)
  let R := etaleModulePushforward p Λ
  let e := adj.counitIsoOfRFullyFaithful
    (fullyFaithfulSheafToPresheaf B.smallEtaleTopology (ModuleCat.{u} Λ))
  let W := ((Functor.whiskeringLeft _ _ (ModuleCat.{u} Λ)).obj
    (smallEtalePullback p).op)
  let a : (R.obj F).obj ⊗ (R.obj G).obj ⟶ (R.obj (F ⊗ G)).obj :=
    (Functor.Monoidal.μIso W F.obj G.obj).hom ≫
    Functor.whiskerLeft (smallEtalePullback p).op
      (((sheafificationAdjunction A.smallEtaleTopology
        (ModuleCat.{u} Λ)).rightAdjointLaxMonoidal).μ F G)
  have h : adj.rightAdjointLaxMonoidal.μ (R.obj F) (R.obj G) ≫
      (moduleTensorPushforward p Λ F G).hom = a := by
    convert adj.tensorLift_μ e rfl (H := R.obj F) (K := R.obj G)
      (N := R.obj (F ⊗ G)) a using 1 <;> rfl
  have hU := congrArg (fun k ↦ k.app U) h
  change moduleTensorSectionHom Λ (R.obj F) (R.obj G) U ≫
    (moduleTensorPushforward p Λ F G).hom.app U =
    𝟙 _ ≫ moduleTensorSectionHom Λ F G ((smallEtalePullback p).op.obj U) at hU
  exact hU.trans (Category.id_comp _)

omit [∀ V : A.Etale, HasWeakSheafify (A.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
  [∀ V : B.Etale, HasWeakSheafify (B.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
  [∀ F : B.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
    (smallEtalePullback p).op.HasLeftKanExtension F] in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the specified direct-image comparison. -/
theorem moduleTensorPushforward_naturality
    {F F' G G' : Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)}
    (f : F ⟶ F') (g : G ⟶ G') :
    ((etaleModulePushforward p Λ).map f ⊗ₘ (etaleModulePushforward p Λ).map g) ≫
      moduleTensorPushforward p Λ F' G' =
    moduleTensorPushforward p Λ F G ≫ (etaleModulePushforward p Λ).map (f ⊗ₘ g) := by
  let adj := sheafificationAdjunction B.smallEtaleTopology (ModuleCat.{u} Λ)
  let R := etaleModulePushforward p Λ
  let e := adj.counitIsoOfRFullyFaithful
    (fullyFaithfulSheafToPresheaf B.smallEtaleTopology (ModuleCat.{u} Λ))
  let W := ((Functor.whiskeringLeft _ _ (ModuleCat.{u} Λ)).obj
    (smallEtalePullback p).op)
  let adjA := sheafificationAdjunction A.smallEtaleTopology (ModuleCat.{u} Λ)
  letI := adjA.rightAdjointLaxMonoidal
  have hα : ((R.map f).hom ⊗ₘ (R.map g).hom) ≫
      (Functor.Monoidal.μIso W F'.obj G'.obj).hom ≫
        W.map (Functor.LaxMonoidal.μ (sheafToPresheaf A.smallEtaleTopology
          (ModuleCat.{u} Λ)) F' G') =
    (Functor.Monoidal.μIso W F.obj G.obj).hom ≫
      W.map (Functor.LaxMonoidal.μ (sheafToPresheaf A.smallEtaleTopology
        (ModuleCat.{u} Λ)) F G) ≫ (R.map (f ⊗ₘ g)).hom := by
    change (W.map f.hom ⊗ₘ W.map g.hom) ≫ _ ≫ _ =
      _ ≫ _ ≫ W.map (f ⊗ₘ g).hom
    simp only [Functor.Monoidal.μIso_hom, Functor.LaxMonoidal.μ_natural_assoc,
      ← W.map_comp]
    have hU := Functor.LaxMonoidal.μ_natural
      (F := sheafToPresheaf A.smallEtaleTopology (ModuleCat.{u} Λ)) f g
    change (f.hom ⊗ₘ g.hom) ≫ _ = _ ≫ (f ⊗ₘ g).hom at hU
    rw [hU]
  have ht := adj.tensorLift_naturality e R f g
    ((Functor.Monoidal.μIso W F.obj G.obj).hom ≫
      W.map (Functor.LaxMonoidal.μ (sheafToPresheaf A.smallEtaleTopology
        (ModuleCat.{u} Λ)) F G))
    ((Functor.Monoidal.μIso W F'.obj G'.obj).hom ≫
      W.map (Functor.LaxMonoidal.μ (sheafToPresheaf A.smallEtaleTopology
        (ModuleCat.{u} Λ)) F' G'))
    (by simpa only [Category.assoc, sheafToPresheaf, ObjectProperty.ι_obj,
      ObjectProperty.ι_map] using hα)
  simp only [moduleTensorPushforward, Iso.trans_hom, tensorIso_hom, Iso.symm_hom,
    Iso.app_inv, Functor.Monoidal.μIso_hom]
  simp only [Functor.Monoidal.μIso_hom, ObjectProperty.ι_obj] at ht
  convert ht using 1 <;> rfl

/-- The inverse-image tensor comparison is the adjunction mate of the direct-image
comparison composed with the two adjunction units. -/
def moduleSheafPullbackTensorHom
    (F G : Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).obj (F ⊗ G) ⟶
      (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).obj F ⊗ (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).obj G :=
  (((smallEtalePullback p).sheafAdjunctionContinuous (ModuleCat.{u} Λ) B.smallEtaleTopology A.smallEtaleTopology).homEquiv _ _).symm
    ((((smallEtalePullback p).sheafAdjunctionContinuous (ModuleCat.{u} Λ) B.smallEtaleTopology A.smallEtaleTopology).unit.app F ⊗ₘ
        ((smallEtalePullback p).sheafAdjunctionContinuous (ModuleCat.{u} Λ) B.smallEtaleTopology A.smallEtaleTopology).unit.app G) ≫
      moduleTensorPushforward p Λ
        ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).obj F) ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).obj G))

omit [∀ V : A.Etale, HasWeakSheafify (A.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
  [∀ V : B.Etale, HasWeakSheafify (B.smallEtaleTopology.over V) (ModuleCat.{u} Λ)] in
set_option backward.isDefEq.respectTransparency false in
/-- The actual adjunction mate sends the unit of a section tensor to the tensor
of the two section units. -/
@[reassoc]
theorem moduleSheafPullbackTensorHom_section
    (F G : Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) (U : B.Etaleᵒᵖ) :
    let L := Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)
    let adj := (smallEtalePullback p).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
      B.smallEtaleTopology A.smallEtaleTopology
    moduleTensorSectionHom Λ F G U ≫ (adj.unit.app (F ⊗ G)).hom.app U ≫
        (moduleSheafPullbackTensorHom p Λ F G).hom.app
          ((smallEtalePullback p).op.obj U) =
      ((adj.unit.app F).hom.app U ⊗ₘ (adj.unit.app G).hom.app U) ≫
        moduleTensorSectionHom Λ (L.obj F) (L.obj G)
          ((smallEtalePullback p).op.obj U) := by
  let L := Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)
  let adj := (smallEtalePullback p).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
    B.smallEtaleTopology A.smallEtaleTopology
  have hm : adj.unit.app (F ⊗ G) ≫
      (etaleModulePushforward p Λ).map (moduleSheafPullbackTensorHom p Λ F G) =
      (adj.unit.app F ⊗ₘ adj.unit.app G) ≫
        moduleTensorPushforward p Λ (L.obj F) (L.obj G) :=
    (adj.homEquiv _ _).apply_symm_apply _
  have hn := moduleTensorSectionHom_naturality Λ (adj.unit.app F) (adj.unit.app G) U
  have hmU : (adj.unit.app (F ⊗ G)).hom.app U ≫
      (moduleSheafPullbackTensorHom p Λ F G).hom.app
        ((smallEtalePullback p).op.obj U) =
      (adj.unit.app F ⊗ₘ adj.unit.app G).hom.app U ≫
        (moduleTensorPushforward p Λ (L.obj F) (L.obj G)).hom.app U :=
    congrArg (fun k ↦ k.hom.app U) hm
  change moduleTensorSectionHom Λ F G U ≫
    ((adj.unit.app (F ⊗ G)).hom.app U ≫ _) = _
  erw [hmU, ← Category.assoc, hn, Category.assoc, moduleTensorPushforward_section]

-- The étale Hom universe already matches the coefficient universe.
attribute [local instance 2000] locallySmall_self

omit [∀ V : A.Etale, HasWeakSheafify (A.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
  [∀ V : B.Etale, HasWeakSheafify (B.smallEtaleTopology.over V) (ModuleCat.{u} Λ)] in
set_option backward.isDefEq.respectTransparency false in
/-- Geometric stalk normalization of the specified inverse-image tensor mate.
The comparison of inverse-image fibers is the one induced by the slice
adjunction; the tensor comparisons are the canonical tensor-stalk maps. -/
@[reassoc]
theorem moduleSheafPullbackTensorHom_stalk {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (geometricPoint : Spec (.of Ω) ⟶ A)
    (F G : Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) :
    let L := Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)
    let P := Scheme.pointSmallEtale geometricPoint
    let Q := Scheme.pointSmallEtale (geometricPoint ≫ p)
    let i := modulePullbackSheafFiberIso p Λ geometricPoint
    i.hom.app (F ⊗ G) ≫ P.sheafFiber.map (moduleSheafPullbackTensorHom p Λ F G) ≫
        (moduleTensorStalkIso Λ P (L.obj F) (L.obj G)).hom =
      (moduleTensorStalkIso Λ Q F G).hom ≫ (i.hom.app F ⊗ₘ i.hom.app G) := by
  let L := Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)
  let P := Scheme.pointSmallEtale geometricPoint
  let Q := Scheme.pointSmallEtale (geometricPoint ≫ p)
  let adj := (smallEtalePullback p).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
    B.smallEtaleTopology A.smallEtaleTopology
  apply moduleTensorStalk_hom_ext Λ Q F G
  intro U x s t
  let V := (smallEtalePullback p).obj U
  let y : P.fiber.obj V := (smallEtalePullback_fiberIso p Ω geometricPoint).inv.app U x
  let z := moduleTensorSectionHom Λ F G (Opposite.op U) (s ⊗ₜ[Λ] t)
  have hiFG := ConcreteCategory.congr_hom
    (modulePullbackSheafFiberIso_germ p Λ geometricPoint (F ⊗ G) U x) z
  have hiF := ConcreteCategory.congr_hom
    (modulePullbackSheafFiberIso_germ p Λ geometricPoint F U x) s
  have hiG := ConcreteCategory.congr_hom
    (modulePullbackSheafFiberIso_germ p Λ geometricPoint G U x) t
  have hm := P.toPresheafFiber_naturality_apply
    (moduleSheafPullbackTensorHom p Λ F G).hom V y
    ((adj.unit.app (F ⊗ G)).hom.app (Opposite.op U) z)
  have hu := ConcreteCategory.congr_hom
    (moduleSheafPullbackTensorHom_section p Λ F G (Opposite.op U)) (s ⊗ₜ[Λ] t)
  simp only [ModuleCat.comp_apply] at hiFG hiF hiG hu
  change (moduleTensorStalkIso Λ P (L.obj F) (L.obj G)).hom
    (P.presheafFiber.map (moduleSheafPullbackTensorHom p Λ F G).hom
      ((modulePullbackSheafFiberIso p Λ geometricPoint).hom.app (F ⊗ G)
        (Q.toPresheafFiber U x (F ⊗ G).obj z))) = _
  erw [hiFG, hm, hu, moduleTensorStalkIso_germ]
  simp only [ModuleCat.comp_apply]
  erw [moduleTensorStalkIso_germ]
  change _ =
    (modulePullbackSheafFiberIso p Λ geometricPoint).hom.app F
      (Q.toPresheafFiber U x F.obj s) ⊗ₜ[Λ]
    (modulePullbackSheafFiberIso p Λ geometricPoint).hom.app G
      (Q.toPresheafFiber U x G.obj t)
  erw [hiF, hiG]
  rfl

omit [∀ V : A.Etale, HasWeakSheafify (A.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
  [∀ V : B.Etale, HasWeakSheafify (B.smallEtaleTopology.over V) (ModuleCat.{u} Λ)] in
set_option backward.isDefEq.respectTransparency false in
/-- The specified inverse-image tensor mate is an isomorphism, detected on
geometric module stalks by the preceding normalization formula. -/
theorem moduleSheafPullbackTensorHom_isIso
    (F G : Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) :
    IsIso (moduleSheafPullbackTensorHom p Λ F G) := by
  apply moduleSheaf_isIso_of_stalk
  intro Ω _ _ geometricPoint
  let L := Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)
  let P := Scheme.pointSmallEtale geometricPoint
  let i := modulePullbackSheafFiberIso p Λ geometricPoint
  let t := moduleTensorStalkIso Λ P (L.obj F) (L.obj G)
  haveI : IsIso (i.hom.app (F ⊗ G)) := by
    dsimp [i]
    infer_instance
  haveI : IsIso (i.hom.app F) := by
    dsimp [i]
    infer_instance
  haveI : IsIso (i.hom.app G) := by
    dsimp [i]
    infer_instance
  haveI : IsIso t.hom := by
    dsimp [t]
    infer_instance
  haveI : IsIso (i.hom.app (F ⊗ G) ≫
      P.sheafFiber.map (moduleSheafPullbackTensorHom p Λ F G) ≫ t.hom) := by
    rw [moduleSheafPullbackTensorHom_stalk p Λ geometricPoint F G]
    infer_instance
  letI : IsIso (P.sheafFiber.map (moduleSheafPullbackTensorHom p Λ F G) ≫ t.hom) :=
    IsIso.of_isIso_comp_left (i.hom.app (F ⊗ G)) _
  exact IsIso.of_isIso_comp_right _ t.hom

omit [∀ V : A.Etale, HasWeakSheafify (A.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
  [∀ V : B.Etale, HasWeakSheafify (B.smallEtaleTopology.over V) (ModuleCat.{u} Λ)] in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse-image tensor comparison is natural in both sheaves. -/
theorem moduleSheafPullbackTensorHom_naturality
    {F F' G G' : Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)}
    (f : F ⟶ F') (g : G ⟶ G') :
    (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).map (f ⊗ₘ g) ≫ moduleSheafPullbackTensorHom p Λ F' G' =
      moduleSheafPullbackTensorHom p Λ F G ≫
        ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).map f ⊗ₘ (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).map g) := by
  let adj := (smallEtalePullback p).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
    B.smallEtaleTopology A.smallEtaleTopology
  unfold moduleSheafPullbackTensorHom
  apply adj.homEquiv_naturality_right_square
  have hf := adj.unit.naturality f
  have hg := adj.unit.naturality g
  dsimp only [Functor.id_map, Functor.comp_map] at hf hg
  rw [← Category.assoc, tensorHom_comp_tensorHom, hf, hg,
    ← tensorHom_comp_tensorHom, Category.assoc]
  simpa only [Category.assoc, etaleModulePushforward] using congrArg
    (fun k ↦ (adj.unit.app F ⊗ₘ adj.unit.app G) ≫ k)
    (moduleTensorPushforward_naturality p Λ
      ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).map f)
      ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).map g))


variable [MonoidalPreadditive (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [MonoidalPreadditive (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [∀ G₁ G₂ : GradedObject ℤ
    (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)), GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ : GradedObject ℤ
    (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)), GradedObject.HasTensor G₁ G₂]

/-- On each degree of a total tensor complex, inverse image is compared with the
tensor of inverse images by adjunction and the coproduct inclusions. -/
def modulePullbackComplexTensorHomComponent
    (K L : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (j : ℤ) :
    (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).obj ((HomologicalComplex.tensorObj K L).X j) ⟶
      (HomologicalComplex.tensorObj
        ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ) |>.obj K)
        ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ) |>.obj L)).X j :=
  (((smallEtalePullback p).sheafAdjunctionContinuous (ModuleCat.{u} Λ) B.smallEtaleTopology A.smallEtaleTopology).homEquiv _ _).symm
    (HomologicalComplex.mapBifunctorDesc (fun i₁ i₂ hij =>
      ((((smallEtalePullback p).sheafAdjunctionContinuous (ModuleCat.{u} Λ) B.smallEtaleTopology A.smallEtaleTopology).unit.app (K.X i₁) ⊗ₘ
        ((smallEtalePullback p).sheafAdjunctionContinuous (ModuleCat.{u} Λ) B.smallEtaleTopology A.smallEtaleTopology).unit.app (L.X i₂)) ≫
        moduleTensorPushforward p Λ
          ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).obj (K.X i₁))
          ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).obj (L.X i₂))) ≫
        (etaleModulePushforward p Λ).map
          (HomologicalComplex.ιTensorObj
            ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ) |>.obj K)
            ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ) |>.obj L)
            i₁ i₂ j hij)))

set_option backward.isDefEq.respectTransparency false in
/-- The specified total comparison restricts on every summand to the specified
sheaf comparison, followed by the inclusion of that summand. -/
@[reassoc]
theorem modulePullbackComplexTensorHomComponent_ι
    (K L : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (i₁ i₂ j : ℤ) (h : i₁ + i₂ = j) :
    (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).map
        (HomologicalComplex.ιTensorObj K L i₁ i₂ j h) ≫
      modulePullbackComplexTensorHomComponent p Λ K L j =
    moduleSheafPullbackTensorHom p Λ (K.X i₁) (L.X i₂) ≫
      HomologicalComplex.ιTensorObj
        ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ) |>.obj K)
        ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ) |>.obj L)
        i₁ i₂ j h := by
  simp only [modulePullbackComplexTensorHomComponent, moduleSheafPullbackTensorHom,
    ← Adjunction.homEquiv_naturality_left_symm,
    ← Adjunction.homEquiv_naturality_right_symm,
    HomologicalComplex.ι_mapBifunctorDesc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Maps from inverse image of a tensor totalization are determined on its
mapped summand inclusions. This uses the actual inverse-image adjunction. -/
theorem modulePullbackComplexTensor_hom_ext
    (K L : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (j : ℤ) {M : Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)}
    {f g : (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).obj
      ((HomologicalComplex.tensorObj K L).X j) ⟶ M}
    (h : ∀ (i₁ i₂ : ℤ) (hij : i₁ + i₂ = j),
      (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).map
        (HomologicalComplex.ιTensorObj K L i₁ i₂ j hij) ≫ f =
      (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).map
        (HomologicalComplex.ιTensorObj K L i₁ i₂ j hij) ≫ g) : f = g := by
  let adj := (smallEtalePullback p).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
    B.smallEtaleTopology A.smallEtaleTopology
  apply (adj.homEquiv _ _).injective
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i₁ i₂ hij
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
  exact congrArg (adj.homEquiv _ _) (h i₁ i₂ hij)

set_option backward.isDefEq.respectTransparency false in
/-- Invertibility of the specified summand comparisons implies invertibility of
its total comparison in each degree. The inverse is forced by the summand formula. -/
theorem modulePullbackComplexTensorHomComponent_isIso_of_sheaf
    (K L : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (h : ∀ a b : ℤ, IsIso (moduleSheafPullbackTensorHom p Λ (K.X a) (L.X b)))
    (j : ℤ) : IsIso (modulePullbackComplexTensorHomComponent p Λ K L j) := by
  letI := h
  let inverse :
      (HomologicalComplex.tensorObj
        ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ) |>.obj K)
        ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ) |>.obj L)).X j ⟶
      (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).obj
        ((HomologicalComplex.tensorObj K L).X j) :=
    HomologicalComplex.mapBifunctorDesc (fun a b hab =>
    inv (moduleSheafPullbackTensorHom p Λ (K.X a) (L.X b)) ≫
      (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).map
        (HomologicalComplex.ιTensorObj K L a b j hab))
  refine ⟨⟨inverse, ?_, ?_⟩⟩
  · apply modulePullbackComplexTensor_hom_ext p Λ K L j
    intro a b hab
    simp only [modulePullbackComplexTensorHomComponent_ι_assoc, inverse,
      HomologicalComplex.ι_mapBifunctorDesc,
      IsIso.hom_inv_id_assoc, Category.comp_id]
  · apply HomologicalComplex.mapBifunctor.hom_ext
    intro a b hab
    simp only [inverse, HomologicalComplex.ι_mapBifunctorDesc_assoc,
      Category.assoc, modulePullbackComplexTensorHomComponent_ι,
      IsIso.inv_hom_id_assoc, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The degreewise inverse-image tensor comparison commutes with the total
differential, including the cochain signs. -/
theorem modulePullbackComplexTensorHom_comm
    (K L : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (i j : ℤ) :
    (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).map ((HomologicalComplex.tensorObj K L).d i j) ≫
        modulePullbackComplexTensorHomComponent p Λ K L j =
      modulePullbackComplexTensorHomComponent p Λ K L i ≫
        (HomologicalComplex.tensorObj
          ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ) |>.obj K)
          ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ) |>.obj L)).d i j  := by
  by_cases hij : (up ℤ).Rel i j
  · obtain rfl : j = i + 1 := hij.symm
    apply modulePullbackComplexTensor_hom_ext p Λ K L i
    intro a b hab
    subst i
    rw [← Category.assoc, ← Functor.map_comp, HomologicalComplex.ιTensorObj_d_up]
    simp only [Functor.map_add, Functor.map_units_smul, Functor.map_comp,
      Preadditive.add_comp, Linear.units_smul_comp, Category.assoc,
      modulePullbackComplexTensorHomComponent_ι]
    rw [modulePullbackComplexTensorHomComponent_ι_assoc,
      HomologicalComplex.ιTensorObj_d_up]
    simp only [Preadditive.comp_add, Linear.comp_units_smul, ← Category.assoc]
    congr 1
    · have hn := moduleSheafPullbackTensorHom_naturality p Λ
        (K.d a (a + 1)) (𝟙 (L.X b))
      erw [CategoryTheory.Functor.map_id] at hn
      convert (congrArg
        (fun k ↦ k ≫ HomologicalComplex.ιTensorObj
          ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ) |>.obj K)
          ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ) |>.obj L)
          (a + 1) b (a + b + 1) (add_right_comm a 1 b))
        hn) using 1
      rfl
    · congr 1
      have hn := moduleSheafPullbackTensorHom_naturality p Λ
        (𝟙 (K.X a)) (L.d b (b + 1))
      erw [CategoryTheory.Functor.map_id] at hn
      convert (congrArg
        (fun k ↦ k ≫ HomologicalComplex.ιTensorObj
          ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ) |>.obj K)
          ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ) |>.obj L)
          a (b + 1) (a + b + 1) (add_assoc a b 1).symm)
        hn) using 1
      rfl
  · rw [HomologicalComplex.shape _ i j hij, Functor.map_zero,
      HomologicalComplex.shape _ i j hij, zero_comp, comp_zero]


/-- The tensor comparison of inverse image on cochain complexes has the canonical
adjunction-mate maps in each degree. -/
def modulePullbackComplexTensorHom
    (K L : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) :
    ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ)).obj
        (HomologicalComplex.tensorObj K L) ⟶
      HomologicalComplex.tensorObj
        ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ) |>.obj K)
        ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ) |>.obj L) where
  f j := modulePullbackComplexTensorHomComponent p Λ K L j
  comm' i j _ := (modulePullbackComplexTensorHom_comm p Λ K L i j).symm

/-- The total-complex comparison is invertible as soon as its specified sheaf
comparisons are invertible; no unrelated isomorphism is chosen. -/
theorem modulePullbackComplexTensorHom_isIso_of_sheaf
    (K L : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (h : ∀ a b : ℤ, IsIso (moduleSheafPullbackTensorHom p Λ (K.X a) (L.X b))) :
    IsIso (modulePullbackComplexTensorHom p Λ K L) := by
  letI : ∀ j, IsIso ((modulePullbackComplexTensorHom p Λ K L).f j) :=
    modulePullbackComplexTensorHomComponent_isIso_of_sheaf p Λ K L h
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The total-complex inverse-image tensor comparison is unconditionally an
isomorphism, since every sheaf summand comparison is the specified canonical
isomorphism proved above. -/
theorem modulePullbackComplexTensorHom_isIso
    (K L : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) :
    IsIso (modulePullbackComplexTensorHom p Λ K L) := by
  apply modulePullbackComplexTensorHom_isIso_of_sheaf p Λ K L
  intro a b
  exact moduleSheafPullbackTensorHom_isIso p Λ (K.X a) (L.X b)

set_option backward.isDefEq.respectTransparency false in
/-- The cochain inverse-image tensor comparison is natural in both complexes. -/
theorem modulePullbackComplexTensorHom_naturality
    {K K' L L' : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ)).map
        (HomologicalComplex.tensorHom f g) ≫ modulePullbackComplexTensorHom p Λ K' L' =
      modulePullbackComplexTensorHom p Λ K L ≫ HomologicalComplex.tensorHom
        (((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ)).map f)
        (((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ)).map g) := by
  apply HomologicalComplex.Hom.ext
  funext j
  apply modulePullbackComplexTensor_hom_ext p Λ K L j
  intro a b hab
  change (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).map
      (HomologicalComplex.ιTensorObj K L a b j hab) ≫
      ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).map
        ((HomologicalComplex.tensorHom f g).f j) ≫
        modulePullbackComplexTensorHomComponent p Λ K' L' j) =
    (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).map
      (HomologicalComplex.ιTensorObj K L a b j hab) ≫
      (modulePullbackComplexTensorHomComponent p Λ K L j ≫ _)
  rw [← Category.assoc, ← Functor.map_comp, HomologicalComplex.ιTensorObj_tensorHom_f]
  simp only [Functor.map_comp, Category.assoc]
  rw [modulePullbackComplexTensorHomComponent_ι,
    modulePullbackComplexTensorHomComponent_ι_assoc,
    HomologicalComplex.ιTensorObj_tensorHom_f]
  simpa only [Category.assoc, Functor.mapHomologicalComplex_map_f] using congrArg
    (fun k ↦ k ≫ HomologicalComplex.ιTensorObj
      ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ) |>.obj K')
      ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ) |>.obj L')
      a b j hab)
    (moduleSheafPullbackTensorHom_naturality p Λ (f.f a) (g.f b))


variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)),
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)),
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)),
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends (C := (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)))]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)),
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)),
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)),
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends (C := (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)))]

variable [HasDerivedCategory.{w} (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory.{w} (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ))]

/-- Inverse image of the ordinary totalized homotopy tensor, localized in the target. -/
abbrev moduleInverseImageTensorSource :
    HomotopyCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ) ×
      HomotopyCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ) ⥤
      DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)) :=
  tensor _ ⋙ (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomotopyCategory (up ℤ) ⋙ DerivedCategory.Qh

/-- The ordinary homotopy tensor after applying inverse image in both variables,
localized in the target. -/
abbrev moduleInverseImageTensorTarget :
    HomotopyCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ) ×
      HomotopyCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ) ⥤
      DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)) :=
  ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomotopyCategory (up ℤ)).prod
    ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomotopyCategory (up ℤ)) ⋙ tensor _ ⋙ DerivedCategory.Qh

/-- The inverse-image tensor comparison on homotopy objects is the localization
descent of the concrete comparison of total complexes. -/
def modulePullbackHomotopyTensorHom :
    moduleInverseImageTensorSource p Λ ⟶ moduleInverseImageTensorTarget p Λ :=
  let C := Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)
  let D := Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)
  let qC := HomotopyCategory.quotient C (up ℤ)
  let qD := HomotopyCategory.quotient D (up ℤ)
  let L := (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ)
  let P := (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomotopyCategory (up ℤ)
  let QD := (DerivedCategory.Q : CochainComplex D ℤ ⥤ DerivedCategory D)
  let QhD := (DerivedCategory.Qh : HomotopyCategory D (up ℤ) ⥤ DerivedCategory D)
  let ε := (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomotopyCategoryFactors (up ℤ)
  let sourceIso :
      qC.prod qC ⋙ moduleInverseImageTensorSource p Λ ≅ tensor _ ⋙ L ⋙ QD :=
    Functor.isoWhiskerRight (Functor.Monoidal.μNatIso qC) (P ⋙ QhD) ≪≫
      Functor.isoWhiskerLeft (tensor _)
        (Functor.isoWhiskerRight ε QhD ≪≫
          Functor.isoWhiskerLeft L (DerivedCategory.quotientCompQhIso D))
  let targetIso :
      qC.prod qC ⋙ moduleInverseImageTensorTarget p Λ ≅ L.prod L ⋙ tensor _ ⋙ QD :=
    Functor.isoWhiskerRight (NatIso.prod ε ε) (tensor _ ⋙ QhD) ≪≫
      Functor.isoWhiskerLeft (L.prod L)
        (Functor.isoWhiskerRight (Functor.Monoidal.μNatIso qD) QhD ≪≫
          Functor.isoWhiskerLeft (tensor _) (DerivedCategory.quotientCompQhIso D))
  let τ : tensor _ ⋙ L ⋙ QD ⟶ L.prod L ⋙ tensor _ ⋙ QD :=
    { app K := QD.map (modulePullbackComplexTensorHom p Λ K.1 K.2)
      naturality K L f := by
        change QD.map _ ≫ QD.map _ = QD.map _ ≫ QD.map _
        rw [← QD.map_comp, ← QD.map_comp]
        exact congrArg QD.map (modulePullbackComplexTensorHom_naturality p Λ f.1 f.2) }
  Localization.liftNatTrans (qC.prod qC)
    ((HomologicalComplex.homotopyEquivalences C (up ℤ)).prod
      (HomologicalComplex.homotopyEquivalences C (up ℤ)))
    _ _ (moduleInverseImageTensorSource p Λ) (moduleInverseImageTensorTarget p Λ)
    (sourceIso.hom ≫ τ ≫ targetIso.inv)

variable [DerivedTensor.Bifunctor.Has
    (C := Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [DerivedTensor.Bifunctor.Has
    (C := Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ))]

/-- The source iterated model counit first compares derived and homotopy tensor,
then applies the exact inverse-image localization factor. -/
def moduleDerivedInverseImageTensorSourceCounit :
    DerivedTensor.Bifunctor.localization ⋙
        (DerivedTensor.Bifunctor.functor ⋙ etaleModuleDerivedInverseImage p Λ) ⟶
      moduleInverseImageTensorSource p Λ :=
  Functor.whiskerRight
      (DerivedTensor.Bifunctor.counit ≫ DerivedTensor.Bifunctor.sourceFunctorIso.inv)
      (etaleModuleDerivedInverseImage p Λ) ≫
    Functor.whiskerLeft (tensor _)
      (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapDerivedCategoryFactorsh.hom

/-- The target iterated model counit uses the exact inverse-image factor in each
variable, followed by the canonical two-variable derived-tensor counit. -/
def moduleDerivedInverseImageTensorTargetCounit :
    DerivedTensor.Bifunctor.localization ⋙
        ((etaleModuleDerivedInverseImage p Λ).prod (etaleModuleDerivedInverseImage p Λ) ⋙
          DerivedTensor.Bifunctor.functor) ⟶
      moduleInverseImageTensorTarget p Λ :=
  Functor.whiskerRight
      (NatTrans.prod (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapDerivedCategoryFactorsh.hom
        (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapDerivedCategoryFactorsh.hom)
      DerivedTensor.Bifunctor.functor ≫
    Functor.whiskerLeft
      (((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomotopyCategory (up ℤ)).prod
        ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomotopyCategory (up ℤ)))
      (DerivedTensor.Bifunctor.counit ≫ DerivedTensor.Bifunctor.sourceFunctorIso.inv)

set_option backward.isDefEq.respectTransparency false in
/-- The original tensor counit computes on K-flat complexes, by the actual
cell replacement model and its unique derived-functor comparison. -/
theorem moduleTensorCounit_isIso_of_isKFlat
    (K L : CochainComplex (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (hK : K.IsKFlat) (hL : L.IsKFlat) :
    IsIso (DerivedTensor.Bifunctor.counit.app
      ((HomotopyCategory.quotient _ (up ℤ)).obj K,
       (HomotopyCategory.quotient _ (up ℤ)).obj L)) := by
  let M := Module.KFlatResolution.replacementTensorModel Λ A
  letI : M.functor.IsLeftDerivedFunctor M.counit
      (DerivedTensor.Bifunctor.qis (C := Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ))) :=
    M.isLeftDerived
  haveI : IsIso (M.counit.app
      ((HomotopyCategory.quotient _ (up ℤ)).obj K,
       (HomotopyCategory.quotient _ (up ℤ)).obj L)) :=
    Module.KFlatResolution.replacementTensorModel_counit_isIso Λ A K L hK hL
  have h := NatTrans.congr_app (DerivedTensor.Bifunctor.counitOfIso_modelIso
    M.functor M.counit)
    ((HomotopyCategory.quotient _ (up ℤ)).obj K,
     (HomotopyCategory.quotient _ (up ℤ)).obj L)
  haveI : IsIso ((DerivedTensor.Bifunctor.modelIso M.functor M.counit).inv.app
      (DerivedTensor.Bifunctor.localization.obj
        ((HomotopyCategory.quotient _ (up ℤ)).obj K,
         (HomotopyCategory.quotient _ (up ℤ)).obj L)) ≫
      DerivedTensor.Bifunctor.counit.app
        ((HomotopyCategory.quotient _ (up ℤ)).obj K,
         (HomotopyCategory.quotient _ (up ℤ)).obj L)) := by
    change IsIso ((DerivedTensor.Bifunctor.counitOfIso M.functor
      (DerivedTensor.Bifunctor.modelIso M.functor M.counit)).app _)
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((DerivedTensor.Bifunctor.modelIso M.functor M.counit).inv.app
      (DerivedTensor.Bifunctor.localization.obj
        ((HomotopyCategory.quotient _ (up ℤ)).obj K,
         (HomotopyCategory.quotient _ (up ℤ)).obj L))) _

set_option backward.isDefEq.respectTransparency false in
/-- The displayed target counit has the complex-level universal property on the
actual cell replacements. Inverse image preserves their K-flatness and flat
terms, and the replacement tensor calculation certifies this very counit.
The augmentation criterion then constructs all universal extension maps. -/
theorem moduleDerivedInverseImageTensorTarget_complexRightKanExtension :
    let C := Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)
    let q := (HomotopyCategory.quotient C (up ℤ)).prod
      (HomotopyCategory.quotient C (up ℤ))
    let T := (etaleModuleDerivedInverseImage p Λ).prod
      (etaleModuleDerivedInverseImage p Λ) ⋙ DerivedTensor.Bifunctor.functor
    T.IsRightKanExtension
      ((Functor.associator q DerivedTensor.Bifunctor.localization T).hom ≫
        Functor.whiskerLeft q (moduleDerivedInverseImageTensorTargetCounit p Λ)) := by
  let C := Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)
  let q := (HomotopyCategory.quotient C (up ℤ)).prod
    (HomotopyCategory.quotient C (up ℤ))
  let U := (HomologicalComplex.quasiIso C (up ℤ)).prod
    (HomologicalComplex.quasiIso C (up ℤ))
  letI : (q ⋙ DerivedTensor.Bifunctor.localization).IsLocalization U :=
    Functor.IsLocalization.of_iso U
      (DerivedTensor.Bifunctor.complexLocalizationIso (C := C)).symm
  apply Functor.LeftDerived.Deformation.isRightKanExtension_of_replacement
    (q ⋙ DerivedTensor.Bifunctor.localization) U
    (Module.KFlatResolution.replacementFunctor Λ B)
    (Module.KFlatResolution.replacementAugmentation Λ B)
    (Module.KFlatResolution.replacementAugmentation_quasiIso Λ B)
    (q ⋙ moduleInverseImageTensorTarget p Λ)
  intro Z
  let P := (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex (up ℤ)
  let K := Module.KFlatResolution.resolution Λ B Z.1
  let L := Module.KFlatResolution.resolution Λ B Z.2
  have hK := modulePullbackComplex_isKFlat p Λ K
    (Module.KFlatResolution.resolution_isKFlat Λ B Z.1)
  have hL := modulePullbackComplex_isKFlat p Λ L
    (Module.KFlatResolution.resolution_isKFlat Λ B Z.2)
  have hKflat := modulePullbackComplex_isTermwiseFlat p Λ K
    (Module.KFlatResolution.resolution_termwiseFlat Λ B Z.1)
  have hLflat := modulePullbackComplex_isTermwiseFlat p Λ L
    (Module.KFlatResolution.resolution_termwiseFlat Λ B Z.2)
  let ε := (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomotopyCategoryFactors (up ℤ)
  let e := (ε.app K).prod (ε.app L)
  let c := DerivedTensor.Bifunctor.counit (C := Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)) ≫
    DerivedTensor.Bifunctor.sourceFunctorIso.inv
  have hcomp : IsIso (c.app
      ((HomotopyCategory.quotient _ (up ℤ)).obj (P.obj K),
       (HomotopyCategory.quotient _ (up ℤ)).obj (P.obj L))) := by
    dsimp [c]
    letI := moduleTensorCounit_isIso_of_isKFlat (Λ := Λ) (P.obj K) (P.obj L) hK hL
    infer_instance
  have hc : IsIso (c.app
      (((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomotopyCategory (up ℤ)).obj
        ((HomotopyCategory.quotient C (up ℤ)).obj K),
       ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomotopyCategory (up ℤ)).obj
        ((HomotopyCategory.quotient C (up ℤ)).obj L))) := by
    change IsIso (c.app
      ((HomotopyCategory.quotient C (up ℤ) ⋙
        (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomotopyCategory (up ℤ)).obj K,
       (HomotopyCategory.quotient C (up ℤ) ⋙
        (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomotopyCategory (up ℤ)).obj L))
    have hn := c.naturality e.hom
    haveI : IsIso (DerivedTensor.Bifunctor.tensorSource.map e.hom) := Functor.map_isIso _ _
    haveI : IsIso (c.app
        ((HomotopyCategory.quotient C (up ℤ) ⋙
          (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomotopyCategory (up ℤ)).obj K,
         (HomotopyCategory.quotient C (up ℤ) ⋙
          (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomotopyCategory (up ℤ)).obj L) ≫
        DerivedTensor.Bifunctor.tensorSource.map e.hom) := by
      rw [← hn]
      exact IsIso.comp_isIso' (Functor.map_isIso _ _) hcomp
    exact IsIso.of_isIso_comp_right _ (DerivedTensor.Bifunctor.tensorSource.map e.hom)
  let H := (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomotopyCategory (up ℤ)
  let qK := (HomotopyCategory.quotient C (up ℤ)).obj K
  let qL := (HomotopyCategory.quotient C (up ℤ)).obj L
  let d := (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapDerivedCategoryFactorsh
  change IsIso (𝟙 _ ≫ DerivedTensor.Bifunctor.functor.map
    (Prod.mkHom (d.hom.app qK) (d.hom.app qL)) ≫ c.app (H.obj qK, H.obj qL))
  have hd : IsIso (DerivedTensor.Bifunctor.functor.map
      (Prod.mkHom (d.hom.app qK) (d.hom.app qL))) :=
    Functor.map_isIso _ ((d.app qK).prod (d.app qL)).hom
  exact IsIso.comp_isIso' (IsIso.id _) (IsIso.comp_isIso' hd hc)

/- The target displayed counit therefore descends through the existing
localization interface as a two-variable left-derived functor. -/
instance moduleDerivedInverseImageTensorTarget_isLeftDerived_from_complex :
    ((etaleModuleDerivedInverseImage p Λ).prod
      (etaleModuleDerivedInverseImage p Λ) ⋙ DerivedTensor.Bifunctor.functor).IsLeftDerivedFunctor
        (moduleDerivedInverseImageTensorTargetCounit p Λ)
        (DerivedTensor.Bifunctor.qis
          (C := Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ))) := by
  apply DerivedTensor.Bifunctor.isLeftDerivedFunctor_of_complexCounit
    (F := moduleInverseImageTensorTarget p Λ)
    (T := (etaleModuleDerivedInverseImage p Λ).prod
      (etaleModuleDerivedInverseImage p Λ) ⋙ DerivedTensor.Bifunctor.functor)
    (ε := moduleDerivedInverseImageTensorTargetCounit p Λ)
  exact moduleDerivedInverseImageTensorTarget_complexRightKanExtension p Λ

/-- The type of functorial derived inverse-image tensor comparisons.  Supplying such a
natural transformation is data; `moduleDerivedInverseImageTensorIsNormalized` separately
specifies its canonical normalization. -/
abbrev moduleDerivedInverseImageTensorComparison :=
  DerivedTensor.Bifunctor.functor ⋙ etaleModuleDerivedInverseImage p Λ ⟶
    (etaleModuleDerivedInverseImage p Λ).prod (etaleModuleDerivedInverseImage p Λ) ⋙
      DerivedTensor.Bifunctor.functor

/-- A chosen comparison must induce the concrete total-complex tensor comparison through
the canonical derived-tensor counits and exact inverse-image localization factors.
This fixes the comparison, rather than merely imposing naturality on an arbitrary family. -/
abbrev moduleDerivedInverseImageTensorIsNormalized
    (comparison : moduleDerivedInverseImageTensorComparison p Λ) : Prop :=
  Functor.whiskerLeft DerivedTensor.Bifunctor.localization comparison ≫
      moduleDerivedInverseImageTensorTargetCounit p Λ =
    moduleDerivedInverseImageTensorSourceCounit p Λ ≫ modulePullbackHomotopyTensorHom p Λ

/-- The normalization determines the comparison uniquely.  This proposition is never used
to select a comparison: callers supply its actual natural transformation. -/
theorem moduleDerivedInverseImageTensorComparison_unique
    (α β : moduleDerivedInverseImageTensorComparison p Λ)
    (hα : moduleDerivedInverseImageTensorIsNormalized p Λ α)
    (hβ : moduleDerivedInverseImageTensorIsNormalized p Λ β) : α = β := sorry

/-- A component of a supplied functorial inverse-image tensor comparison. -/
def moduleDerivedInverseImageTensorHom
    (comparison : moduleDerivedInverseImageTensorComparison p Λ)
    (K L : DerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ))) :
    (etaleModuleDerivedInverseImage p Λ).obj (DerivedTensor.Bifunctor.obj K L) ⟶
      DerivedTensor.Bifunctor.obj
        ((etaleModuleDerivedInverseImage p Λ).obj K) ((etaleModuleDerivedInverseImage p Λ).obj L) :=
  comparison.app (K, L)

/-- Naturality in both derived inputs is part of the functor-level comparison. -/
theorem moduleDerivedInverseImageTensorHom_naturality
    (comparison : moduleDerivedInverseImageTensorComparison p Λ)
    {K K' L L' : DerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ))}
    (f : K ⟶ K') (g : L ⟶ L') :
    (etaleModuleDerivedInverseImage p Λ).map (DerivedTensor.Bifunctor.functor.map (f, g)) ≫
        moduleDerivedInverseImageTensorHom p Λ comparison K' L' =
      moduleDerivedInverseImageTensorHom p Λ comparison K L ≫
        DerivedTensor.Bifunctor.functor.map
          ((etaleModuleDerivedInverseImage p Λ).map f,
            (etaleModuleDerivedInverseImage p Λ).map g) :=
  comparison.naturality (X := (K, L)) (Y := (K', L')) (f, g)

/-- A normalized comparison is invertible.  No inverse is selected from this proposition. -/
theorem moduleDerivedInverseImageTensorHom_isIso
    (comparison : moduleDerivedInverseImageTensorComparison p Λ)
    (hcomparison : moduleDerivedInverseImageTensorIsNormalized p Λ comparison)
    (K L : DerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ))) :
    IsIso (moduleDerivedInverseImageTensorHom p Λ comparison K L) := sorry

end GeneralCoefficients

end AlgebraicGeometry.Scheme.Etale
