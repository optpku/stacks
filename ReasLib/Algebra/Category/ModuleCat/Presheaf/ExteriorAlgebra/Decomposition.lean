module

public import ReasLib.Algebra.Category.ModuleCat.ExteriorAlgebra.Decomposition.RestrictScalars
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Coproduct
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorAlgebra
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Total
import Mathlib.Tactic.CrossRefAttribute

/-!
# Decomposition of exterior-algebra presheaves

The sectionwise exterior-algebra presheaf is naturally the coproduct of its sectionwise exterior
powers. Its objectwise isomorphism is assembled from the explicit `ModuleCat` decomposition and
the evaluation isomorphism for coproducts of module presheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace PresheafOfModules.ExteriorAlgebra

variable {C : Type u} [Category.{v} C]
variable (O : Cᵒᵖ ⥤ CommRingCat.{w})

/-- The explicit sectionwise decomposition of an exterior algebra into exterior powers. -/
@[stacks 01CF "sectionwise exterior-algebra decomposition"]
noncomputable def sectionIso
    (F : PresheafOfModules.{w} (RingPresheaf O)) (U : Cᵒᵖ) :
    obj O F U ≅ ((ExteriorPower.Total.functor O).obj F).obj U :=
  ModuleCat.exteriorAlgebra.decompositionIso (sectionObj O F U) ≪≫
    (PresheafOfModules.Coproduct.evaluationIso
      (fun n : ℕ ↦ ExteriorPower.presheaf O F n) U).symm

/-- The inverse sectionwise decomposition first evaluates the presheaf coproduct and then
reassembles the exterior algebra. -/
theorem sectionIso_inv
    (F : PresheafOfModules.{w} (RingPresheaf O)) (U : Cᵒᵖ) :
    (sectionIso O F U).inv =
      (PresheafOfModules.Coproduct.evaluationIso
        (fun n : ℕ ↦ ExteriorPower.presheaf O F n) U).hom ≫
        (ModuleCat.exteriorAlgebra.decompositionIso (sectionObj O F U)).inv := by
  rfl

set_option maxHeartbeats 2000000 in
/-- The sectionwise decomposition commutes with restriction morphisms. -/
theorem sectionIso_naturality
    (F : PresheafOfModules.{w} (RingPresheaf O))
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    map O F f ≫
        (ModuleCat.restrictScalars (O.map f).hom).map
          (sectionIso O F V).hom =
      (sectionIso O F U).hom ≫
        ((ExteriorPower.Total.functor O).obj F).map f := by
  let dU := ModuleCat.exteriorAlgebra.decompositionIso (sectionObj O F U)
  let dV := ModuleCat.exteriorAlgebra.decompositionIso (sectionObj O F V)
  let eU := PresheafOfModules.Coproduct.evaluationIso
    (fun n : ℕ ↦ ExteriorPower.presheaf O F n) U
  let eV := PresheafOfModules.Coproduct.evaluationIso
    (fun n : ℕ ↦ ExteriorPower.presheaf O F n) V
  let r := ModuleCat.restrictScalars (O.map f).hom
  let s := Limits.Sigma.map (fun n : ℕ ↦
    ModuleCat.exteriorPower.mapRestrictScalars (O.map f).hom (restriction O F f) n)
  let p := PreservesCoproduct.iso r
    (fun n : ℕ ↦ (sectionObj O F V).exteriorPower n)
  let t := (∐ fun n : ℕ ↦ ExteriorPower.presheaf O F n).map f
  change map O F f ≫ r.map (dV.hom ≫ eV.inv) = (dU.hom ≫ eU.inv) ≫ t
  calc
    _ = map O F f ≫ (r.map dV.hom ≫ r.map eV.inv) :=
      congrArg (fun k ↦ map O F f ≫ k) (r.map_comp dV.hom eV.inv)
    _ = (map O F f ≫ r.map dV.hom) ≫ r.map eV.inv :=
      (Category.assoc _ _ _).symm
    _ = (dU.hom ≫ s ≫ p.inv) ≫ r.map eV.inv :=
      congrArg (fun k ↦ k ≫ r.map eV.inv)
        (ModuleCat.exteriorAlgebra.mapRestrictScalars_decompositionIso_hom
          (O.map f).hom (restriction O F f))
    _ = dU.hom ≫ ((s ≫ p.inv) ≫ r.map eV.inv) := Category.assoc _ _ _
    _ = dU.hom ≫ (s ≫ p.inv ≫ r.map eV.inv) :=
      congrArg (fun k ↦ dU.hom ≫ k) (Category.assoc _ _ _)
    _ = dU.hom ≫ (eU.inv ≫ t) :=
      congrArg (fun k ↦ dU.hom ≫ k)
        (PresheafOfModules.Coproduct.evaluationIso_inv_restriction
          (fun n : ℕ ↦ ExteriorPower.presheaf O F n) f).symm
    _ = (dU.hom ≫ eU.inv) ≫ t := (Category.assoc _ _ _).symm

/-- The sectionwise exterior-algebra presheaf is the total exterior-power presheaf. -/
@[stacks 01CF "exterior-algebra presheaf decomposition"]
noncomputable def decompositionIso
    (F : PresheafOfModules.{w} (RingPresheaf O)) :
    presheaf O F ≅ (ExteriorPower.Total.functor O).obj F :=
  PresheafOfModules.isoMk (sectionIso O F)
    (fun _ _ f ↦ sectionIso_naturality O F f)

/-- A component of the presheaf decomposition is the explicit sectionwise decomposition. -/
@[simp]
theorem decompositionIso_hom_app
    (F : PresheafOfModules.{w} (RingPresheaf O)) (U : Cᵒᵖ) :
    (decompositionIso O F).hom.app U = (sectionIso O F U).hom := by
  rfl

/-- An inverse component of the presheaf decomposition is the inverse sectionwise
decomposition. -/
@[simp]
theorem decompositionIso_inv_app
    (F : PresheafOfModules.{w} (RingPresheaf O)) (U : Cᵒᵖ) :
    (decompositionIso O F).inv.app U = (sectionIso O F U).inv := by
  rfl

set_option maxHeartbeats 2000000 in
/-- Restriction compatibility for the homogeneous inclusion into the exterior algebra. -/
theorem powerι_app_naturality
    (F : PresheafOfModules.{w} (RingPresheaf O)) (n : ℕ)
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    ExteriorPower.map O F n f ≫
        (ModuleCat.restrictScalars (O.map f).hom).map
          (ModuleCat.exteriorAlgebra.powerι (sectionObj O F V) n) =
      ModuleCat.exteriorAlgebra.powerι (sectionObj O F U) n ≫
        map O F f := by
  apply ModuleCat.exteriorPower.hom_ext
  apply ModuleCat.AlternatingMap.ext
  intro x
  change ModuleCat.exteriorAlgebra.powerι (sectionObj O F V) n
      (ModuleCat.exteriorPower.mapRestrictScalars (O.map f).hom
        (restriction O F f) n (ModuleCat.exteriorPower.mk x)) =
    ModuleCat.exteriorAlgebra.mapRestrictScalarsRingHom (O.map f).hom
      (restriction O F f) (_root_.ExteriorAlgebra.ιMulti (O.obj U) n x)
  have h : ModuleCat.exteriorPower.mapRestrictScalars (O.map f).hom
      (restriction O F f) n (ModuleCat.exteriorPower.mk x) =
      ModuleCat.exteriorPower.mk (R := O.obj V) (M := sectionObj O F V)
        (fun i ↦ restriction O F f (x i)) := by
    exact _root_.exteriorPower.alternatingMapLinearEquiv_apply_ιMulti
      (R := O.obj U) (M := sectionObj O F U) (n := n)
      (N := (ModuleCat.restrictScalars (O.map f).hom).obj
        ((sectionObj O F V).exteriorPower n)) _ _
  rw [h]
  change _root_.ExteriorAlgebra.ιMulti (O.obj V) n
      (fun i ↦ restriction O F f (x i)) = _
  simp [_root_.ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn,
    Function.comp_def, ModuleCat.exteriorAlgebra.mapRestrictScalarsRingHom_ι]
  rfl

/-- The degree-`n` homogeneous inclusion into the sectionwise exterior-algebra presheaf. -/
@[stacks 01CF "homogeneous inclusion into an exterior-algebra presheaf"]
noncomputable def powerι
    (F : PresheafOfModules.{w} (RingPresheaf O)) (n : ℕ) :
    ExteriorPower.presheaf O F n ⟶ presheaf O F where
  app U := ModuleCat.exteriorAlgebra.powerι (sectionObj O F U) n
  naturality f := powerι_app_naturality O F n f

/-- Exterior-power presheaf maps commute with homogeneous inclusions. -/
@[reassoc]
theorem map_powerι
    {F G : PresheafOfModules.{w} (RingPresheaf O)} (f : F ⟶ G) (n : ℕ) :
    ExteriorPower.hom O f n ≫ powerι O G n =
      powerι O F n ≫ hom O f := by
  apply PresheafOfModules.hom_ext
  intro U
  exact ModuleCat.exteriorAlgebra.map_powerι (homApp O f U) n

/-- For fixed degree, homogeneous inclusion is natural in the module presheaf. -/
@[stacks 01CF "natural homogeneous inclusion into an exterior-algebra presheaf"]
noncomputable def powerιNatTrans (n : ℕ) :
    ExteriorPower.functor O n ⟶ ExteriorAlgebra.functor O where
  app F := powerι O F n
  naturality _ _ f := map_powerι O f n

/-- A component of the fixed-degree presheaf inclusion is `powerι`. -/
@[simp]
theorem powerιNatTrans_app
    (F : PresheafOfModules.{w} (RingPresheaf O)) (n : ℕ) :
    (powerιNatTrans O n).app F = powerι O F n := by
  rfl

/-- Under the presheaf decomposition, a homogeneous inclusion is the coproduct inclusion. -/
@[reassoc (attr := simp)]
theorem powerι_decompositionIso_hom
    (F : PresheafOfModules.{w} (RingPresheaf O)) (n : ℕ) :
    powerι O F n ≫ (decompositionIso O F).hom =
      Limits.Sigma.ι
        (fun n : ℕ ↦ ExteriorPower.presheaf O F n) n := by
  apply PresheafOfModules.hom_ext
  intro U
  apply (cancel_mono (PresheafOfModules.Coproduct.evaluationIso
    (fun n : ℕ ↦ ExteriorPower.presheaf O F n) U).hom).mp
  change (ModuleCat.exteriorAlgebra.powerι (sectionObj O F U) n ≫
      ((ModuleCat.exteriorAlgebra.decompositionIso (sectionObj O F U)).hom ≫
        (PresheafOfModules.Coproduct.evaluationIso
          (fun n : ℕ ↦ ExteriorPower.presheaf O F n) U).inv)) ≫ _ = _
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ModuleCat.exteriorAlgebra.powerι_decompositionIso_hom,
    PresheafOfModules.Coproduct.ι_evaluationIso_hom]
  rfl

/-- The degree-one exterior-power inclusion is the usual exterior-algebra presheaf generator. -/
@[reassoc (attr := simp)]
theorem degreeOne_powerι
    (F : PresheafOfModules.{w} (RingPresheaf O)) :
    ExteriorPower.degreeOne O F ≫ powerι O F 1 = ι O F := by
  apply PresheafOfModules.hom_ext
  intro U
  exact ModuleCat.exteriorAlgebra.degreeOne_powerι (sectionObj O F U)

/-- Under the total decomposition, the usual presheaf generator lands in degree one. -/
@[reassoc (attr := simp)]
theorem ι_decompositionIso_hom
    (F : PresheafOfModules.{w} (RingPresheaf O)) :
    ι O F ≫ (decompositionIso O F).hom =
      ExteriorPower.degreeOne O F ≫
        Limits.Sigma.ι
          (fun n : ℕ ↦ ExteriorPower.presheaf O F n) 1 := by
  rw [← degreeOne_powerι O F, Category.assoc, powerι_decompositionIso_hom]
  rfl

/-- The exterior-algebra presheaf decomposition is natural in the module presheaf. -/
theorem decompositionIso_naturality
    {F G : PresheafOfModules.{w} (RingPresheaf O)} (f : F ⟶ G) :
    hom O f ≫ (decompositionIso O G).hom =
      (decompositionIso O F).hom ≫
        (ExteriorPower.Total.functor O).map f := by
  apply PresheafOfModules.hom_ext
  intro U
  let dF := ModuleCat.exteriorAlgebra.decompositionIso (sectionObj O F U)
  let dG := ModuleCat.exteriorAlgebra.decompositionIso (sectionObj O G U)
  let eF := PresheafOfModules.Coproduct.evaluationIso
    (fun n : ℕ ↦ ExteriorPower.presheaf O F n) U
  let eG := PresheafOfModules.Coproduct.evaluationIso
    (fun n : ℕ ↦ ExteriorPower.presheaf O G n) U
  let s := (ModuleCat.exteriorPower.totalFunctor (R := O.obj U)).map (homApp O f U)
  let t := (Limits.Sigma.map (fun n : ℕ ↦ ExteriorPower.hom O f n)).app U
  change ModuleCat.exteriorAlgebra.map (homApp O f U) ≫ (dG.hom ≫ eG.inv) =
    (dF.hom ≫ eF.inv) ≫ t
  calc
    _ = (ModuleCat.exteriorAlgebra.map (homApp O f U) ≫ dG.hom) ≫ eG.inv :=
      (Category.assoc _ _ _).symm
    _ = (dF.hom ≫ s) ≫ eG.inv :=
      congrArg (fun k ↦ k ≫ eG.inv)
        (ModuleCat.exteriorAlgebra.map_decompositionIso_hom (homApp O f U))
    _ = dF.hom ≫ (s ≫ eG.inv) := Category.assoc _ _ _
    _ = dF.hom ≫ (eF.inv ≫ t) :=
      congrArg (fun k ↦ dF.hom ≫ k)
        (PresheafOfModules.Coproduct.evaluationIso_inv_map
          (fun n : ℕ ↦ ExteriorPower.hom O f n) U).symm
    _ = (dF.hom ≫ eF.inv) ≫ t := (Category.assoc _ _ _).symm

/-- The inverse exterior-algebra decomposition is natural in the module presheaf. -/
@[stacks 01CF "inverse naturality of the exterior-algebra presheaf decomposition"]
theorem decompositionIso_inv_naturality
    {F G : PresheafOfModules.{w} (RingPresheaf O)} (f : F ⟶ G) :
    (ExteriorPower.Total.functor O).map f ≫ (decompositionIso O G).inv =
      (decompositionIso O F).inv ≫ hom O f := by
  apply (cancel_mono (decompositionIso O G).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [decompositionIso_naturality O f, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- The forward decomposition maps form a natural transformation from exterior algebras to total
exterior powers. -/
@[stacks 01CF "forward exterior-algebra decomposition natural transformation"]
noncomputable def functorNatTrans :
    ExteriorAlgebra.functor O ⟶ ExteriorPower.Total.functor O where
  app F := (decompositionIso O F).hom
  naturality _ _ f := decompositionIso_naturality O f

/-- The inverse decomposition maps form the inverse natural transformation. -/
@[stacks 01CF "inverse exterior-algebra decomposition natural transformation"]
noncomputable def functorInvNatTrans :
    ExteriorPower.Total.functor O ⟶ ExteriorAlgebra.functor O where
  app F := (decompositionIso O F).inv
  naturality _ _ f := decompositionIso_inv_naturality O f

/-- A component of the forward decomposition natural transformation is the objectwise
decomposition map. -/
@[simp, stacks 01CF "forward exterior-algebra decomposition natural transformation component"]
theorem functorNatTrans_app
    (F : PresheafOfModules.{w} (RingPresheaf O)) :
    (functorNatTrans O).app F = (decompositionIso O F).hom := by
  rfl

/-- A component of the inverse decomposition natural transformation is the objectwise inverse
decomposition map. -/
@[simp, stacks 01CF "inverse exterior-algebra decomposition natural transformation component"]
theorem functorInvNatTrans_app
    (F : PresheafOfModules.{w} (RingPresheaf O)) :
    (functorInvNatTrans O).app F = (decompositionIso O F).inv := by
  rfl

/-- The forward decomposition natural transformation followed by its inverse is the identity. -/
@[simp, stacks 01CF "exterior-algebra decomposition natural transformation forward-inverse law"]
theorem functorNatTrans_hom_inv_id :
    functorNatTrans O ≫ functorInvNatTrans O = 𝟙 _ := by
  apply NatTrans.ext
  funext F
  exact (decompositionIso O F).hom_inv_id

/-- The inverse decomposition natural transformation followed by its forward map is the
identity. -/
@[simp, stacks 01CF "exterior-algebra decomposition natural transformation inverse-forward law"]
theorem functorNatTrans_inv_hom_id :
    functorInvNatTrans O ≫ functorNatTrans O = 𝟙 _ := by
  apply NatTrans.ext
  funext F
  exact (decompositionIso O F).inv_hom_id

/-- Exterior-algebra presheaves are naturally total exterior-power presheaves. -/
@[stacks 01CF "natural exterior-algebra presheaf decomposition"]
noncomputable def functorIso :
    ExteriorAlgebra.functor O ≅ ExteriorPower.Total.functor O :=
  { hom := functorNatTrans O
    inv := functorInvNatTrans O
    hom_inv_id := functorNatTrans_hom_inv_id O
    inv_hom_id := functorNatTrans_inv_hom_id O }

/-- The forward natural transformation of `functorIso` is explicit. -/
@[simp, stacks 01CF "exterior-algebra decomposition natural isomorphism hom"]
theorem functorIso_hom :
    (functorIso O).hom = functorNatTrans O := by
  rfl

/-- The inverse natural transformation of `functorIso` is explicit. -/
@[simp, stacks 01CF "exterior-algebra decomposition natural isomorphism inverse"]
theorem functorIso_inv :
    (functorIso O).inv = functorInvNatTrans O := by
  rfl

/-- A component of `functorIso` is the objectwise exterior-algebra decomposition. -/
@[simp, stacks 01CF "exterior-algebra decomposition natural isomorphism component"]
theorem functorIso_app
    (F : PresheafOfModules.{w} (RingPresheaf O)) :
    (functorIso O).app F = decompositionIso O F := by
  apply Iso.ext
  rfl

/-- The forward component of `functorIso` is the objectwise decomposition map. -/
@[simp, stacks 01CF "exterior-algebra decomposition natural isomorphism hom component"]
theorem functorIso_hom_app
    (F : PresheafOfModules.{w} (RingPresheaf O)) :
    (functorIso O).hom.app F = (decompositionIso O F).hom := by
  rfl

/-- The inverse component of `functorIso` is the objectwise inverse decomposition map. -/
@[simp, stacks 01CF "exterior-algebra decomposition natural isomorphism inverse component"]
theorem functorIso_inv_app
    (F : PresheafOfModules.{w} (RingPresheaf O)) :
    (functorIso O).inv.app F = (decompositionIso O F).inv := by
  rfl

end PresheafOfModules.ExteriorAlgebra
