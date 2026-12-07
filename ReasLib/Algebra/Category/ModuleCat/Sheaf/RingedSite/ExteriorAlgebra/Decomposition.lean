module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorAlgebra.Decomposition
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorAlgebra
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorAlgebra.Monoid
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.DegreeOne
public import ReasLib.CategoryTheory.GradedObject.Total.PreservesCoproduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# The exterior algebra as the total of exterior powers

The sectionwise exterior-algebra construction followed by sheafification is naturally the
underlying module of the canonical total exterior-algebra monoid. Every comparison component is
an explicit composite of the presheaf decomposition and coproduct-preservation isomorphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace SheafOfModules.RingedSite.ExteriorAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})

/-- The explicit comparison between the sheafified sectionwise exterior algebra and the
underlying object of the total exterior monoid. -/
@[stacks 01CF "exterior algebra as the total of exterior powers"]
noncomputable def decompositionAppIso
    (F : ringedSiteModuleCategory J O) :
    (functor O).obj F ≅ ((monFunctor O).obj F).X :=
  (moduleSheafification O).mapIso
      (PresheafOfModules.ExteriorAlgebra.decompositionIso O.obj F.val) ≪≫
    (GradedObject.Total.mapIso (I := ℕ) (moduleSheafification O)).app
      (PresheafOfModules.ExteriorPower.Total.gradedObject O.obj F.val) ≪≫
    Limits.Sigma.mapIso (fun n : ℕ ↦ ExteriorPower.sheafificationIso O F n) ≪≫
    (totalMonIso O).app F

/-- The exterior-algebra comparison components are natural in the module sheaf. -/
@[stacks 01CF "exterior-algebra sheaf decomposition forward naturality"]
theorem decompositionAppIso_hom_naturality
    {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) :
    (functor O).map f ≫ (decompositionAppIso O G).hom =
      (decompositionAppIso O F).hom ≫
        (monFunctor O ⋙ Mon.forget (ringedSiteModuleCategory J O)).map f := by
  let S := moduleSheafification O
  let X := fun (H : ringedSiteModuleCategory J O) ↦
    PresheafOfModules.ExteriorPower.Total.gradedObject O.obj H.val
  let b := GradedObject.Total.mapIso (I := ℕ) S
  have hSigma (H : ringedSiteModuleCategory J O) :
      (Limits.Sigma.mapIso (fun n : ℕ ↦ ExteriorPower.sheafificationIso O H n)).hom =
        𝟙 _ := by
    change Limits.Sigma.map
      (fun n : ℕ ↦ 𝟙 (S.obj (ExteriorPower.presheaf O H n))) = 𝟙 _
    exact Limits.Sigma.map_id
  have h₁ := congrArg S.map
    (PresheafOfModules.ExteriorAlgebra.decompositionIso_naturality O.obj f.val)
  simp only [Functor.map_comp] at h₁
  have h₂ := b.hom.naturality
    (show X F ⟶ X G from fun n ↦ PresheafOfModules.ExteriorPower.hom O.obj f.val n)
  have h₃ := (totalMonIso O).hom.naturality f
  change Limits.Sigma.map
      (fun n : ℕ ↦ S.map (PresheafOfModules.ExteriorPower.hom O.obj f.val n)) ≫
      (totalMonIso O).hom.app G =
    (totalMonIso O).hom.app F ≫
      (monFunctor O ⋙ Mon.forget (ringedSiteModuleCategory J O)).map f at h₃
  change S.map ((PresheafOfModules.ExteriorPower.Total.functor O.obj).map f.val) ≫
      b.hom.app (X G) = b.hom.app (X F) ≫
      Limits.Sigma.map
        (fun n : ℕ ↦ S.map (PresheafOfModules.ExteriorPower.hom O.obj f.val n)) at h₂
  simp only [decompositionAppIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [hSigma, hSigma]
  simp only [Category.assoc]
  change S.map (PresheafOfModules.ExteriorAlgebra.hom O.obj f.val) ≫
      S.map (PresheafOfModules.ExteriorAlgebra.decompositionIso O.obj G.val).hom ≫
      b.hom.app (X G) ≫ (totalMonIso O).hom.app G =
    S.map (PresheafOfModules.ExteriorAlgebra.decompositionIso O.obj F.val).hom ≫
      b.hom.app (X F) ≫ (totalMonIso O).hom.app F ≫
        (monFunctor O ⋙ Mon.forget (ringedSiteModuleCategory J O)).map f
  rw [← Category.assoc, ← Category.assoc, h₁]
  simp only [Category.assoc]
  rw [← Category.assoc (S.map ((PresheafOfModules.ExteriorPower.Total.functor O.obj).map f.val)), h₂]
  simp only [Category.assoc]
  rw [h₃]

/-- The inverse exterior-algebra comparison components are natural in the module sheaf. -/
@[stacks 01CF "exterior-algebra sheaf decomposition inverse naturality"]
theorem decompositionAppIso_inv_naturality
    {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) :
    (monFunctor O ⋙ Mon.forget (ringedSiteModuleCategory J O)).map f ≫
        (decompositionAppIso O G).inv =
      (decompositionAppIso O F).inv ≫ (functor O).map f := by
  apply (cancel_epi (decompositionAppIso O F).hom).1
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using
    congrArg (fun k ↦ k ≫ (decompositionAppIso O G).inv)
      (decompositionAppIso_hom_naturality O f).symm

/-- The forward exterior-algebra comparison components form a natural transformation to the
underlying total exterior-algebra monoid. -/
@[stacks 01CF "exterior-algebra sheaf decomposition natural transformation"]
noncomputable def decompositionNatTrans :
    functor O ⟶ monFunctor O ⋙ Mon.forget (ringedSiteModuleCategory J O) where
  app F := (decompositionAppIso O F).hom
  naturality _ _ f := decompositionAppIso_hom_naturality O f

/-- The inverse exterior-algebra comparison components form a natural transformation from the
underlying total exterior-algebra monoid. -/
@[stacks 01CF "inverse exterior-algebra sheaf decomposition natural transformation"]
noncomputable def decompositionInvNatTrans :
    monFunctor O ⋙ Mon.forget (ringedSiteModuleCategory J O) ⟶ functor O where
  app F := (decompositionAppIso O F).inv
  naturality _ _ f := decompositionAppIso_inv_naturality O f

/-- A component of the forward exterior-algebra decomposition transformation is the forward
objectwise comparison. -/
@[simp, stacks 01CF "exterior-algebra sheaf decomposition natural transformation component"]
theorem decompositionNatTrans_app
    (F : ringedSiteModuleCategory J O) :
    (decompositionNatTrans O).app F = (decompositionAppIso O F).hom := by
  rfl

/-- A component of the inverse exterior-algebra decomposition transformation is the inverse
objectwise comparison. -/
@[simp, stacks 01CF "inverse exterior-algebra sheaf decomposition natural transformation component"]
theorem decompositionInvNatTrans_app
    (F : ringedSiteModuleCategory J O) :
    (decompositionInvNatTrans O).app F = (decompositionAppIso O F).inv := by
  rfl

/-- The forward exterior-algebra decomposition transformation followed by its inverse is the
identity. -/
@[simp, stacks 01CF "exterior-algebra sheaf decomposition forward-inverse law"]
theorem decompositionNatTrans_hom_inv_id :
    decompositionNatTrans O ≫ decompositionInvNatTrans O = 𝟙 _ := by
  apply NatTrans.ext
  funext F
  exact (decompositionAppIso O F).hom_inv_id

/-- The inverse exterior-algebra decomposition transformation followed by the forward one is
the identity. -/
@[simp, stacks 01CF "exterior-algebra sheaf decomposition inverse-forward law"]
theorem decompositionNatTrans_inv_hom_id :
    decompositionInvNatTrans O ≫ decompositionNatTrans O = 𝟙 _ := by
  apply NatTrans.ext
  funext F
  exact (decompositionAppIso O F).inv_hom_id

/-- The traditional exterior-algebra sheaf functor is naturally the underlying functor of the
canonical total exterior-algebra monoid. -/
@[stacks 01CF "natural exterior-algebra total decomposition"]
noncomputable def decompositionIso :
    functor O ≅ monFunctor O ⋙ Mon.forget (ringedSiteModuleCategory J O) where
  hom := decompositionNatTrans O
  inv := decompositionInvNatTrans O
  hom_inv_id := decompositionNatTrans_hom_inv_id O
  inv_hom_id := decompositionNatTrans_inv_hom_id O

/-- A component of the natural exterior-algebra decomposition is the explicit objectwise
comparison isomorphism. -/
@[simp, stacks 01CF "exterior-algebra sheaf decomposition natural isomorphism component"]
theorem decompositionIso_app
    (F : ringedSiteModuleCategory J O) :
    (decompositionIso O).app F = decompositionAppIso O F := by
  apply Iso.ext
  rfl

/-- The forward transformation of the natural exterior-algebra decomposition is explicit. -/
@[simp, stacks 01CF "exterior-algebra sheaf decomposition natural isomorphism hom"]
theorem decompositionIso_hom :
    (decompositionIso O).hom = decompositionNatTrans O := by
  rfl

/-- The inverse transformation of the natural exterior-algebra decomposition is explicit. -/
@[simp, stacks 01CF "exterior-algebra sheaf decomposition natural isomorphism inverse"]
theorem decompositionIso_inv :
    (decompositionIso O).inv = decompositionInvNatTrans O := by
  rfl

/-- A component of the natural exterior-algebra decomposition is the explicit comparison. -/
@[simp, stacks 01CF "exterior-algebra sheaf decomposition natural isomorphism hom component"]
theorem decompositionIso_hom_app
    (F : ringedSiteModuleCategory J O) :
    (decompositionIso O).hom.app F = (decompositionAppIso O F).hom := by
  rfl

/-- An inverse component of the natural exterior-algebra decomposition is the inverse explicit
comparison. -/
@[simp, stacks 01CF "exterior-algebra sheaf decomposition natural isomorphism inverse component"]
theorem decompositionIso_inv_app
    (F : ringedSiteModuleCategory J O) :
    (decompositionIso O).inv.app F = (decompositionAppIso O F).inv := by
  rfl

/-- The sheafified degree-`n` homogeneous inclusion into the traditional exterior-algebra
sheaf. -/
@[stacks 01CF "homogeneous inclusion into an exterior-algebra sheaf"]
noncomputable def powerι
    (F : ringedSiteModuleCategory J O) (n : ℕ) :
    ExteriorPower.sheaf O F n ⟶ sheaf O F :=
  (moduleSheafification O).map
    (PresheafOfModules.ExteriorAlgebra.powerι O.obj F.val n)

/-- Exterior-power sheaf maps commute with homogeneous inclusions. -/
@[reassoc]
theorem map_powerι
    {F G : ringedSiteModuleCategory J O} (f : F ⟶ G) (n : ℕ) :
    ExteriorPower.map O f n ≫ powerι O G n =
      powerι O F n ≫ map O f := by
  change (moduleSheafification O).map _ ≫ (moduleSheafification O).map _ =
    (moduleSheafification O).map _ ≫ (moduleSheafification O).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg ((moduleSheafification O).map)
    (PresheafOfModules.ExteriorAlgebra.map_powerι O.obj f.val n)

/-- For fixed degree, homogeneous inclusion is natural in the module sheaf. -/
@[stacks 01CF "natural homogeneous inclusion into an exterior-algebra sheaf"]
noncomputable def powerιNatTrans (n : ℕ) :
    ExteriorPower.functor O n ⟶ functor O where
  app F := powerι O F n
  naturality _ _ f := map_powerι O f n

/-- A component of the fixed-degree sheaf inclusion is `powerι`. -/
@[simp]
theorem powerιNatTrans_app
    (F : ringedSiteModuleCategory J O) (n : ℕ) :
    (powerιNatTrans O n).app F = powerι O F n := by
  rfl

/-- Under the total decomposition, a homogeneous exterior-power inclusion is the coproduct
inclusion. -/
@[reassoc (attr := simp)]
theorem powerι_decompositionAppIso_hom
    (F : ringedSiteModuleCategory J O) (n : ℕ) :
    powerι O F n ≫ (decompositionAppIso O F).hom =
      Limits.Sigma.ι (ExteriorPower.gradedObject O F) n := by
  let S := moduleSheafification O
  let X : GradedObject ℕ (PresheafOfModules (ringSheaf J O).obj) :=
    fun k ↦ ExteriorPower.presheaf O F k
  change S.map (PresheafOfModules.ExteriorAlgebra.powerι O.obj F.val n) ≫
      (S.map (PresheafOfModules.ExteriorAlgebra.decompositionIso O.obj F.val).hom ≫
        (GradedObject.Total.mapIso (I := ℕ) S).hom.app X ≫
        (Limits.Sigma.mapIso (fun k : ℕ ↦ ExteriorPower.sheafificationIso O F k)).hom ≫
        (totalMonIso O).hom.app F) = _
  rw [← Category.assoc, ← S.map_comp]
  have h := congrArg S.map
    (PresheafOfModules.ExteriorAlgebra.powerι_decompositionIso_hom O.obj F.val n)
  rw [h]
  change S.map (Limits.Sigma.ι X n) ≫
      ((GradedObject.Total.mapIso (I := ℕ) S).hom.app X ≫
        (Limits.Sigma.mapIso (fun k : ℕ ↦ ExteriorPower.sheafificationIso O F k)).hom ≫
        (totalMonIso O).hom.app F) = _
  rw [← Category.assoc, GradedObject.Total.map_ι_mapIso_hom S X n]
  rw [← Category.assoc, Limits.Sigma.ι_mapIso_hom]
  change (𝟙 _ ≫ Limits.Sigma.ι (ExteriorPower.gradedObject O F) n) ≫ 𝟙 _ =
    Limits.Sigma.ι (ExteriorPower.gradedObject O F) n
  simp only [Category.id_comp, Category.comp_id]

/-- The inverse total decomposition restricts on a homogeneous summand to its inclusion into
the traditional exterior-algebra sheaf. -/
@[reassoc (attr := simp)]
theorem ι_decompositionAppIso_inv
    (F : ringedSiteModuleCategory J O) (n : ℕ) :
    Limits.Sigma.ι (ExteriorPower.gradedObject O F) n ≫
        (decompositionAppIso O F).inv =
      powerι O F n := by
  apply (cancel_mono (decompositionAppIso O F).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    powerι_decompositionAppIso_hom]

/-- The degree-one exterior-power inclusion is the traditional exterior-algebra generator. -/
@[reassoc (attr := simp)]
theorem degreeOne_powerι (F : ringedSiteModuleCategory J O) :
    ExteriorPower.degreeOne O F ≫ powerι O F 1 = ι O F := by
  let S := moduleSheafification O
  change ((moduleSheafificationValIso O F).inv ≫
      S.map (PresheafOfModules.ExteriorPower.degreeOne O.obj F.val)) ≫
      S.map (PresheafOfModules.ExteriorAlgebra.powerι O.obj F.val 1) =
    (moduleSheafificationValIso O F).inv ≫
      S.map (PresheafOfModules.ExteriorAlgebra.ι O.obj F.val)
  rw [Category.assoc, ← S.map_comp]
  exact congrArg (fun k ↦ (moduleSheafificationValIso O F).inv ≫ S.map k)
    (PresheafOfModules.ExteriorAlgebra.degreeOne_powerι O.obj F.val)

/-- Under the total decomposition, the traditional exterior-algebra generator lands in the
degree-one summand. -/
@[reassoc (attr := simp)]
theorem ι_decompositionAppIso_hom
    (F : ringedSiteModuleCategory J O) :
    ι O F ≫ (decompositionAppIso O F).hom =
      ExteriorPower.degreeOne O F ≫
        Limits.Sigma.ι (ExteriorPower.gradedObject O F) 1 := by
  rw [← degreeOne_powerι, Category.assoc, powerι_decompositionAppIso_hom]

end SheafOfModules.RingedSite.ExteriorAlgebra
