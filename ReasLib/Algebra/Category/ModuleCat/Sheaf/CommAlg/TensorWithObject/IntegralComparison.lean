module

public import Mathlib.Tactic.CongrExclamation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CommAlg.TensorWithObject.Adjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject.Adjunction
/-!
# Comparing the integral sectionwise tensor presentations

The site-object and site-morphism universes remain independent.  This comparison uses
`O : Sheaf J (CommAlgCat.{max u v} ℤ)` and module carriers in `max u v`; it does not shrink
the general coefficient-linear API.  The ordinary complex carrier is shared, while the
integer linear structures are compared using uniqueness of integer module structures.

These are underived comparisons.  They do not identify derived localizations or migrate
Property-(P), Scheme, Space, or Beilinson consumers.
-/

@[expose] public section

open CategoryTheory
open CochainComplex.HomComplex
noncomputable section
universe u v
namespace SheafOfModules.CommAlg.TensorWithObject.IntegralComparison

theorem integralLinear_unique {A : Type*} [Category A] [Preadditive A]
    (L L' : Linear ℤ A) : L = L' := by
  cases L with
  | mk H h₁ h₂ =>
    cases L' with
    | mk H' h₁' h₂' =>
      have e : H = H' := funext fun X => funext fun Y => Subsingleton.elim _ _
      cases e
      rfl
set_option backward.isDefEq.respectTransparency false
theorem intLinearMap_heq {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (sX tX : Module ℤ X) (sY tY : Module ℤ Y)
    (f : letI := sX; letI := sY; X →ₗ[ℤ] Y)
    (g : letI := tX; letI := tY; X →ₗ[ℤ] Y)
    (h : ∀ x, f x = g x) : HEq f g := by
  have hx : sX = tX := Subsingleton.elim _ _
  subst tX
  have hy : sY = tY := Subsingleton.elim _ _
  subst tY
  exact heq_of_eq (LinearMap.ext h)

theorem intBilinearMap_heq {X Y Z : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (sX tX : Module ℤ X) (sY tY : Module ℤ Y) (sZ tZ : Module ℤ Z)
    (sH : letI := sY; letI := sZ; Module ℤ (Y →ₗ[ℤ] Z))
    (tH : letI := tY; letI := tZ; Module ℤ (Y →ₗ[ℤ] Z))
    (f : letI := sX; letI := sY; letI := sZ; letI := sH; X →ₗ[ℤ] Y →ₗ[ℤ] Z)
    (g : letI := tX; letI := tY; letI := tZ; letI := tH; X →ₗ[ℤ] Y →ₗ[ℤ] Z)
    (h : ∀ x y, f x y = g x y) : HEq f g := by
  have hx : sX = tX := Subsingleton.elim _ _
  subst tX
  have hy : sY = tY := Subsingleton.elim _ _
  subst tY
  have hz : sZ = tZ := Subsingleton.elim _ _
  subst tZ
  have hh : sH = tH := Subsingleton.elim _ _
  subst tH
  exact heq_of_eq (LinearMap.ext fun x => LinearMap.ext (h x))


def rebaseModule {A B : CochainDGAlgebra.{0, v} ℤ} (h : A = B)
    (M : DifferentialGradedModule.{0, v, v} A) : DifferentialGradedModule.{0, v, v} B where
  X := M.X
  d := M.d
  smul := by cases h; exact M.smul
  d_sq := M.d_sq
  smul_one := by cases h; exact M.smul_one
  smul_mul := by cases h; exact M.smul_mul
  comm_d := by cases h; exact M.comm_d

theorem rebaseModule_heq {A B : CochainDGAlgebra.{0, v} ℤ} (h : A = B)
    (M : DifferentialGradedModule.{0, v, v} A) : HEq M (rebaseModule h M) := by
  cases h
  rfl


theorem tensor_family_eq {A B : CochainDGAlgebra.{0, v} ℤ} (h : A = B)
    {M : DifferentialGradedModule.{0, v, v} A} {M' : DifferentialGradedModule.{0, v, v} B}
    {L : LeftDifferentialGradedModule.{0, v, v} A} {L' : LeftDifferentialGradedModule.{0, v, v} B}
    (hM : HEq M M') (hL : HEq L L') (n : ℤ) :
    DifferentialGradedModule.TensorProduct.family M L n = DifferentialGradedModule.TensorProduct.family M' L' n := by
  cases h
  cases hM
  cases hL
  rfl

theorem tensor_tmul_heq {A B : CochainDGAlgebra.{0, v} ℤ} (h : A = B)
    {M : DifferentialGradedModule.{0, v, v} A} {M' : DifferentialGradedModule.{0, v, v} B}
    {L : LeftDifferentialGradedModule.{0, v, v} A} {L' : LeftDifferentialGradedModule.{0, v, v} B}
    (hM : HEq M M') (hL : HEq L L') {p q : ℤ}
    {m : M.X p} {m' : M'.X p} {x : L.X q} {x' : L'.X q}
    (hm : HEq m m') (hx : HEq x x') :
    HEq (DifferentialGradedModule.TensorProduct.tmul M L m x)
      (DifferentialGradedModule.TensorProduct.tmul M' L' m' x') := by
  cases h
  cases hM
  cases hL
  cases hm
  cases hx
  rfl


theorem tensor_mapLeft_heq {A B : CochainDGAlgebra.{0, v} ℤ} (h : A = B)
    {M : DifferentialGradedModule.{0, v, v} A} {M' : DifferentialGradedModule.{0, v, v} B}
    {L N : LeftDifferentialGradedModule.{0, v, v} A} {L' N' : LeftDifferentialGradedModule.{0, v, v} B}
    (hM : HEq M M') (hL : HEq L L') (hN : HEq N N')
    {f : L ⟶ N} {f' : L' ⟶ N'} (hf : HEq f f') (n : ℤ) :
    HEq (DifferentialGradedModule.TensorProduct.mapLeftLinear M f n)
      (DifferentialGradedModule.TensorProduct.mapLeftLinear M' f' n) := by
  cases h
  cases hM
  cases hL
  cases hN
  cases hf
  rfl

theorem tensor_differential_heq {A B : CochainDGAlgebra.{0, v} ℤ} (h : A = B)
    {M : DifferentialGradedModule.{0, v, v} A} {M' : DifferentialGradedModule.{0, v, v} B}
    {L : LeftDifferentialGradedModule.{0, v, v} A} {L' : LeftDifferentialGradedModule.{0, v, v} B}
    (hM : HEq M M') (hL : HEq L L') (n : ℤ) :
    HEq (DifferentialGradedModule.TensorProduct.differential M L n)
      (DifferentialGradedModule.TensorProduct.differential M' L' n) := by
  cases h
  cases hM
  cases hL
  rfl


def rebaseGradedHom {A B : CochainDGAlgebra.{0, v} ℤ} (h : A = B)
    {M N : DifferentialGradedModule.{0, v, v} A} {j : ℤ}
    (g : DifferentialGradedModule.GradedHom A M N j) :
    DifferentialGradedModule.GradedHom B (rebaseModule h M) (rebaseModule h N) j :=
  ⟨g.1, by cases h; exact g.2⟩

def rebaseModuleFunctor {A B : CochainDGAlgebra.{0, v} ℤ} (h : A = B) :
    DifferentialGradedCategory.DgFunctor ℤ
      (DifferentialGradedModule.{0, v, v} A) (DifferentialGradedModule.{0, v, v} B) where
  obj := rebaseModule h
  map := rebaseGradedHom h
  map_add f g := by cases h; rfl
  map_smul r f := by cases h; rfl
  map_d f := by cases h; rfl
  map_id X := by cases h; rfl
  map_comp g f := by cases h; rfl

theorem gradedHom_type_eq {A B : CochainDGAlgebra.{0, v} ℤ} (h : A = B)
    {M N : DifferentialGradedModule.{0, v, v} A} {M' N' : DifferentialGradedModule.{0, v, v} B}
    (hM : HEq M M') (hN : HEq N N') (k : ℤ) :
    DifferentialGradedModule.GradedHom A M N k = DifferentialGradedModule.GradedHom B M' N' k := by
  cases h
  cases hM
  cases hN
  rfl

theorem representable_heq {A : Type*} {D D' : DifferentialGradedCategory ℤ A}
    (h : D = D') (x y : A) :
    HEq (@DifferentialGradedCategory.representableModule ℤ _ A D x y)
      (@DifferentialGradedCategory.representableModule ℤ _ A D' x y) := by
  cases h
  rfl


theorem rebaseGradedHom_heq {A B : CochainDGAlgebra.{0, v} ℤ} (h : A = B)
    {M N : DifferentialGradedModule.{0, v, v} A} {j : ℤ}
    (g : DifferentialGradedModule.GradedHom A M N j) : HEq g (rebaseGradedHom h g) := by
  cases h
  rfl

theorem tensor_map_heq {A B : CochainDGAlgebra.{0, v} ℤ} (h : A = B)
    {M N : DifferentialGradedModule.{0, v, v} A} {M' N' : DifferentialGradedModule.{0, v, v} B}
    {L : LeftDifferentialGradedModule.{0, v, v} A} {L' : LeftDifferentialGradedModule.{0, v, v} B}
    (hM : HEq M M') (hN : HEq N N') (hL : HEq L L') {j : ℤ}
    {g : DifferentialGradedModule.GradedHom A M N j}
    {g' : DifferentialGradedModule.GradedHom B M' N' j} (hg : HEq g g') (n : ℤ) :
    HEq (DifferentialGradedModule.TensorProduct.mapLinear L g n)
      (DifferentialGradedModule.TensorProduct.mapLinear L' g' n) := by
  cases h
  cases hM
  cases hN
  cases hL
  cases hg
  rfl

theorem equiv_symm_smul {S X Y : Type*} [SMul S X] [SMul S Y]
    (e : X ≃ Y) (h : ∀ (s : S) (x : X), e (s • x) = s • e x) (s : S) (y : Y) :
    e.symm (s • y) = s • e.symm y := by
  apply e.injective
  rw [e.apply_symm_apply, h, e.apply_symm_apply]

def localModuleIso {S : Type*} [Ring S] {X Y : ModuleCat.{v} ℤ}
    [Module S X] [Module S Y] (e : X ≃ₗ[ℤ] Y)
    (h : ∀ (s : S) (x : X), e (s • x) = s • e x) :
    ModuleCat.of S X ≅ ModuleCat.of S Y where
  hom := ModuleCat.ofHom { toFun := e, map_add' := e.map_add, map_smul' := h }
  inv := ModuleCat.ofHom
    { toFun := e.symm, map_add' := e.symm.map_add, map_smul' := equiv_symm_smul e.toEquiv h }
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext x; exact e.apply_symm_apply x

def moduleIsoOfEq {M N : ModuleCat.{v} ℤ} (h : M = N) : M ≅ N where
  hom := ModuleCat.ofHom
    { toFun := cast (congrArg (fun P : ModuleCat.{v} ℤ => (P : Type v)) h)
      map_add' := by cases h; intro x y; rfl
      map_smul' := by cases h; intro r x; rfl }
  inv := ModuleCat.ofHom
    { toFun := cast (congrArg (fun P : ModuleCat.{v} ℤ => (P : Type v)) h.symm)
      map_add' := by cases h; intro x y; rfl
      map_smul' := by cases h; intro r x; rfl }
  hom_inv_id := by cases h; rfl
  inv_hom_id := by cases h; rfl

theorem moduleIsoOfEq_apply_heq {M N : ModuleCat.{v} ℤ} (h : M = N) (x : M) :
    HEq ((moduleIsoOfEq h).hom x) x := by cases h; rfl

section AdjunctionNormalization
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 150000

/- Normalization of the existing ringed-site adjunction, before specializing its ring. -/
namespace RingedSiteNormalization
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable {O : Sheaf J CommRingCat.{max u v}}
open SheafOfModules.RingedSite.TensorWithObject
open DifferentialGradedCategory

def unitPost (K : SheafOfModules.RingedSite.TensorWithObject.Complex (J := J) (O := O)) (M : SheafOfModules.RingedSite.TensorWithObject.Modules K) (X : SheafOfModules.RingedSite.TensorWithObject.Complex (J := J) (O := O))
    (f : DifferentialGradedCategory.CompHom (SheafOfModules.RingedSite.TensorWithObject.obj K M) X) : DifferentialGradedCategory.CompHom M (DifferentialGradedCategory.representableModule K X) :=
  SheafOfModules.RingedSite.TensorWithObject.compHomEquiv K ⟨M⟩ ⟨X⟩ ⟨f.val, f.property⟩

theorem unitPost_val (K : SheafOfModules.RingedSite.TensorWithObject.Complex (J := J) (O := O)) (M : SheafOfModules.RingedSite.TensorWithObject.Modules K) (X : SheafOfModules.RingedSite.TensorWithObject.Complex (J := J) (O := O))
    (f : DifferentialGradedCategory.CompHom (SheafOfModules.RingedSite.TensorWithObject.obj K M) X) : (unitPost K M X f).val = SheafOfModules.RingedSite.TensorWithObject.homEquiv K M X 0 f.val := rfl

theorem unitPost_actual (K : SheafOfModules.RingedSite.TensorWithObject.Complex (J := J) (O := O)) (M : SheafOfModules.RingedSite.TensorWithObject.Modules K) (X : SheafOfModules.RingedSite.TensorWithObject.Complex (J := J) (O := O))
    (f : DifferentialGradedCategory.CompHom (SheafOfModules.RingedSite.TensorWithObject.obj K M) X) :
    HEq (unitPost K M X f)
      ((SheafOfModules.RingedSite.TensorWithObject.adjunction K).unit.app ⟨M⟩ ≫ (DifferentialGradedCategory.representableDgFunctor K).mapComp.map f) := by
  have h := (SheafOfModules.RingedSite.TensorWithObject.adjunction K).homEquiv_unit (f := f)
  rw [SheafOfModules.RingedSite.TensorWithObject.adjunction_homEquiv] at h
  exact heq_of_eq h

def counitPre (K : SheafOfModules.RingedSite.TensorWithObject.Complex (J := J) (O := O)) (M : SheafOfModules.RingedSite.TensorWithObject.Modules K) (X : SheafOfModules.RingedSite.TensorWithObject.Complex (J := J) (O := O))
    (g : DifferentialGradedCategory.CompHom M (DifferentialGradedCategory.representableModule K X)) : DifferentialGradedCategory.CompHom (SheafOfModules.RingedSite.TensorWithObject.obj K M) X :=
  (SheafOfModules.RingedSite.TensorWithObject.compHomEquiv K ⟨M⟩ ⟨X⟩).symm ⟨g.val, g.property⟩

theorem counitPre_val (K : SheafOfModules.RingedSite.TensorWithObject.Complex (J := J) (O := O)) (M : SheafOfModules.RingedSite.TensorWithObject.Modules K) (X : SheafOfModules.RingedSite.TensorWithObject.Complex (J := J) (O := O))
    (g : DifferentialGradedCategory.CompHom M (DifferentialGradedCategory.representableModule K X)) :
    (counitPre K M X g).val = (SheafOfModules.RingedSite.TensorWithObject.homEquiv K M X 0).symm g.val := rfl

theorem counitPre_actual (K : SheafOfModules.RingedSite.TensorWithObject.Complex (J := J) (O := O)) (M : SheafOfModules.RingedSite.TensorWithObject.Modules K) (X : SheafOfModules.RingedSite.TensorWithObject.Complex (J := J) (O := O))
    (g : DifferentialGradedCategory.CompHom M (DifferentialGradedCategory.representableModule K X)) :
    HEq (counitPre K M X g)
      ((SheafOfModules.RingedSite.TensorWithObject.tensorFunctor K).mapComp.map g ≫ (SheafOfModules.RingedSite.TensorWithObject.adjunction K).counit.app ⟨X⟩) := by
  have h := (SheafOfModules.RingedSite.TensorWithObject.adjunction K).homEquiv_counit (g := g)
  rw [SheafOfModules.RingedSite.TensorWithObject.adjunction_homEquiv] at h
  exact heq_of_eq h

theorem regularPresheaf_hom_apply (K : SheafOfModules.RingedSite.TensorWithObject.Complex (J := J) (O := O)) (n : ℤ) (U : Cᵒᵖ)
    (x : SheafOfModules.RingedSite.TensorWithObject.Family K (SheafOfModules.RingedSite.TensorWithObject.endDGA K).regularModule U n) :
    ModuleCat.Hom.hom (((SheafOfModules.RingedSite.TensorWithObject.regularPresheafIso K).hom.f n).app U) x =
      ModuleCat.Hom.hom ((DifferentialGradedModule.TensorProduct.regularTensorIso (SheafOfModules.RingedSite.TensorWithObject.sectionModule K U)).hom.f n) x := rfl

theorem regularPresheaf_inv_apply
    (K : SheafOfModules.RingedSite.TensorWithObject.Complex (J := J) (O := O))
    (n : ℤ) (U : Cᵒᵖ) (x : (K.X n).val.obj U) :
    ((((SheafOfModules.RingedSite.TensorWithObject.regularPresheafIso K).inv.f n).app U)) x =
      (((DifferentialGradedModule.TensorProduct.regularTensorIso
        (SheafOfModules.RingedSite.TensorWithObject.sectionModule K U)).inv.f n)) x := rfl

end RingedSiteNormalization

/- Normalization of the existing coefficient-linear adjunction. -/
namespace CommAlgNormalization
universe r
variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{max u v} R) CommRingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable {O : Sheaf J (CommAlgCat.{max u v} R)}
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
open SheafOfModules.CommAlg.TensorWithObject
open DifferentialGradedCategory
open scoped SheafOfModules.CommAlg

theorem unit_val (K : SheafOfModules.CommAlg.Complex.{r,u,v,max u v,max u v} O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) :
    ((SheafOfModules.CommAlg.TensorWithObject.adjunction K).unit.app ⟨M⟩).val =
      SheafOfModules.CommAlg.TensorWithObject.homEquiv K M (SheafOfModules.CommAlg.TensorWithObject.obj K M) 0 (Cochain.ofHom (𝟙 _)) := by
  have h := congrArg Subtype.val ((SheafOfModules.CommAlg.TensorWithObject.adjunction K).homEquiv_id ⟨M⟩)
  rw [SheafOfModules.CommAlg.TensorWithObject.adjunction_homEquiv] at h
  exact h.symm

theorem counit_val (K X : SheafOfModules.CommAlg.Complex.{r,u,v,max u v,max u v} O) :
    ((SheafOfModules.CommAlg.TensorWithObject.adjunction K).counit.app ⟨X⟩).val =
      (SheafOfModules.CommAlg.TensorWithObject.homEquiv K (DifferentialGradedCategory.representableModule K X) X 0).symm
        (DifferentialGradedCategory.CompHom.id (DifferentialGradedCategory.representableModule K X)).val := by
  have h := congrArg Subtype.val ((SheafOfModules.CommAlg.TensorWithObject.adjunction K).homEquiv_symm_id ⟨X⟩)
  rw [SheafOfModules.CommAlg.TensorWithObject.adjunction_homEquiv] at h
  exact h.symm
end CommAlgNormalization

end AdjunctionNormalization

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{max u v} ℤ) CommRingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable (O : Sheaf J (CommAlgCat.{max u v} ℤ))
abbrev LinearComplex := SheafOfModules.CommAlg.Complex.{0, u, v, max u v, max u v} O
abbrev IntegralComplex := SheafOfModules.RingedSite.TensorWithObject.Complex (O := Sheaf.CommAlg.commRing O)
abbrev integralComplex (K : LinearComplex O) : IntegralComplex O := K
theorem complex_eq : LinearComplex O = IntegralComplex O := rfl
theorem dgCategory_eq :
    SheafOfModules.CommAlg.complexDgCategory.{0, u, v, max u v, max u v} O =
      CochainComplex.complexesDifferentialGradedCategory
        (SheafOfModules.RingedSite.ringedSiteModuleCategory.{u, v, max u v, max u v} J
          (Sheaf.CommAlg.commRing O)) := by
  unfold SheafOfModules.CommAlg.complexDgCategory
    CochainComplex.complexesDifferentialGradedCategory
  congr 1
  apply integralLinear_unique

theorem dga_eq (K : LinearComplex O) : SheafOfModules.CommAlg.endDGA K =
    SheafOfModules.RingedSite.TensorWithObject.endDGA (integralComplex O K) := by
  unfold SheafOfModules.CommAlg.endDGA SheafOfModules.RingedSite.TensorWithObject.endDGA
  congr 1
  unfold CochainComplex.complexesDifferentialGradedCategory
  congr 1
  apply integralLinear_unique

theorem section_eq (K : LinearComplex O) (U : Cᵒᵖ) (n : ℤ) :
    SheafOfModules.CommAlg.TensorWithObject.Section K U n =
      SheafOfModules.RingedSite.TensorWithObject.Section (integralComplex O K) U n := by
  unfold SheafOfModules.CommAlg.TensorWithObject.Section
    SheafOfModules.RingedSite.TensorWithObject.Section
  dsimp [ModuleCat.restrictScalars, ModuleCat.RestrictScalars.obj']
  congr 1; exact Subsingleton.elim _ _

theorem hom_smul_eq (M N : SheafOfModules.CommAlg.Modules.{0, u, v, max u v, max u v} O)
    (n : ℤ) (f : M ⟶ N) :
    (SheafOfModules.CommAlg.intHomSMul O M N).smul n f =
      @SMul.smul ℤ (M ⟶ N) ZSMul.toSMul n f :=
  int_smul_eq_zsmul (SheafOfModules.CommAlg.homModuleDef O M N) n f

theorem actionValue_eq (K : LinearComplex O) (U : Cᵒᵖ) (i p : ℤ)
    (a : (SheafOfModules.CommAlg.endDGA K).X i)
    (x : SheafOfModules.CommAlg.TensorWithObject.Section K U p) :
    SheafOfModules.CommAlg.TensorWithObject.actionValue K U i p a x =
      SheafOfModules.RingedSite.TensorWithObject.actionValue (integralComplex O K) U i p a x := rfl

theorem sectionDifferential_eq (K : LinearComplex O) (U : Cᵒᵖ) (n : ℤ)
    (x : SheafOfModules.CommAlg.TensorWithObject.Section K U n) :
    (SheafOfModules.CommAlg.TensorWithObject.sectionModule K U).d n x =
      (SheafOfModules.RingedSite.TensorWithObject.sectionModule (integralComplex O K) U).d n x := rfl

theorem sectionRestriction_eq (K : LinearComplex O) {U V : Cᵒᵖ} (f : U ⟶ V) (n : ℤ)
    (x : SheafOfModules.CommAlg.TensorWithObject.Section K U n) :
    (SheafOfModules.CommAlg.TensorWithObject.restriction K f).hom n x =
      (SheafOfModules.RingedSite.TensorWithObject.restriction (integralComplex O K) f).hom n x := rfl


def integralModule (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) :
    SheafOfModules.RingedSite.TensorWithObject.Modules (integralComplex O K) := rebaseModule (dga_eq O K) M

theorem integralModule_heq (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) :
    HEq M (integralModule O K M) := rebaseModule_heq (dga_eq O K) M

theorem action_heq (K : LinearComplex O) (U : Cᵒᵖ) (i p : ℤ) :
    HEq (SheafOfModules.CommAlg.TensorWithObject.action K U i p)
      (SheafOfModules.RingedSite.TensorWithObject.action (integralComplex O K) U i p) := by
  apply intBilinearMap_heq
  intro a x
  rfl

theorem sectionModule_heq (K : LinearComplex O) (U : Cᵒᵖ) :
    HEq (SheafOfModules.CommAlg.TensorWithObject.sectionModule K U)
      (SheafOfModules.RingedSite.TensorWithObject.sectionModule (integralComplex O K) U) := by
  unfold SheafOfModules.CommAlg.TensorWithObject.sectionModule
    SheafOfModules.RingedSite.TensorWithObject.sectionModule
  congr! 1
  · exact dga_eq O K
  · funext n; exact section_eq O K U n
  · apply Function.hfunext rfl
    intro n n' hn
    cases hn
    apply intLinearMap_heq
    intro x
    rfl
  · apply Function.hfunext rfl
    intro i i' hi
    cases hi
    apply Function.hfunext rfl
    intro p p' hp
    cases hp
    exact action_heq O K U i p

theorem family_eq (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K)
    (U : Cᵒᵖ) (n : ℤ) :
    SheafOfModules.CommAlg.TensorWithObject.Family K M U n =
      SheafOfModules.RingedSite.TensorWithObject.Family (integralComplex O K) (integralModule O K M) U n := by
  exact tensor_family_eq (dga_eq O K) (integralModule_heq O K M) (sectionModule_heq O K U) n


def familyIso (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K)
    (U : Cᵒᵖ) (n : ℤ) :
    SheafOfModules.CommAlg.TensorWithObject.Family K M U n ≅
      SheafOfModules.RingedSite.TensorWithObject.Family (integralComplex O K) (integralModule O K M) U n :=
  moduleIsoOfEq (family_eq O K M U n)


set_option maxHeartbeats 800000 in
theorem familyIso_tmul (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K)
    (U : Cᵒᵖ) (p q : ℤ) (m : M.X p)
    (x : SheafOfModules.CommAlg.TensorWithObject.Section K U q) :
    (familyIso O K M U (p + q)).hom
        (DifferentialGradedModule.TensorProduct.tmul M
          (SheafOfModules.CommAlg.TensorWithObject.sectionModule K U) m x) =
      DifferentialGradedModule.TensorProduct.tmul (integralModule O K M)
        (SheafOfModules.RingedSite.TensorWithObject.sectionModule (integralComplex O K) U) m x := by
  have ht := tensor_tmul_heq (dga_eq O K) (integralModule_heq O K M) (sectionModule_heq O K U)
    (HEq.refl m) (HEq.refl x)
  exact eq_of_heq ((cast_heq _ _).trans ht)


theorem restriction_heq (K : LinearComplex O) {U V : Cᵒᵖ} (f : U ⟶ V) :
    HEq (SheafOfModules.CommAlg.TensorWithObject.restriction K f)
      (SheafOfModules.RingedSite.TensorWithObject.restriction (integralComplex O K) f) := by
  have hA := dga_eq O K
  have hU := sectionModule_heq O K U
  have hV := sectionModule_heq O K V
  unfold SheafOfModules.CommAlg.TensorWithObject.restriction
    SheafOfModules.RingedSite.TensorWithObject.restriction
  congr! 1
  apply Function.hfunext rfl
  intro n n' hn
  cases hn
  apply intLinearMap_heq
  intro x
  rfl

theorem scalarAction_heq (K : LinearComplex O) (U : Cᵒᵖ)
    (r : (CategoryTheory.Sheaf.CommAlg.ring O).obj.obj U) :
    HEq (SheafOfModules.CommAlg.TensorWithObject.scalarAction K U r)
      (SheafOfModules.RingedSite.TensorWithObject.scalarAction (integralComplex O K) U r) := by
  have hA := dga_eq O K
  have hU := sectionModule_heq O K U
  unfold SheafOfModules.CommAlg.TensorWithObject.scalarAction
    SheafOfModules.RingedSite.TensorWithObject.scalarAction
  congr! 1
  apply Function.hfunext rfl
  intro n n' hn
  cases hn
  apply intLinearMap_heq
  intro x
  rfl


theorem cast_naturality {X X' Y Y' : ModuleCat.{v} ℤ}
    (eX : X = X') (eY : Y = Y') (f : X →ₗ[ℤ] Y) (g : X' →ₗ[ℤ] Y')
    (h : HEq f g) (x : X) :
    (moduleIsoOfEq eY).hom (f x) = g ((moduleIsoOfEq eX).hom x) := by
  cases eX
  cases eY
  cases h
  rfl

theorem familyIso_scalar (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K)
    (U : Cᵒᵖ) (n : ℤ) (r : (CategoryTheory.Sheaf.CommAlg.ring O).obj.obj U)
    (x : SheafOfModules.CommAlg.TensorWithObject.Family K M U n) :
    (familyIso O K M U n).hom
      (SheafOfModules.CommAlg.TensorWithObject.familyAction K M U n r x) =
    SheafOfModules.RingedSite.TensorWithObject.familyAction (integralComplex O K) (integralModule O K M) U n r
      ((familyIso O K M U n).hom x) := by
  have hA := dga_eq O K
  have hM := integralModule_heq O K M
  have hS := sectionModule_heq O K U
  have hs := scalarAction_heq O K U r
  have hf : HEq
      (DifferentialGradedModule.TensorProduct.mapLeftLinear M
        (SheafOfModules.CommAlg.TensorWithObject.scalarAction K U r) n)
      (DifferentialGradedModule.TensorProduct.mapLeftLinear (integralModule O K M)
        (SheafOfModules.RingedSite.TensorWithObject.scalarAction (integralComplex O K) U r) n) := tensor_mapLeft_heq hA hM hS hS hs n
  exact cast_naturality (family_eq O K M U n) (family_eq O K M U n) _ _ hf x

theorem familyIso_restriction (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K)
    {U V : Cᵒᵖ} (f : U ⟶ V) (n : ℤ)
    (x : SheafOfModules.CommAlg.TensorWithObject.Family K M U n) :
    (familyIso O K M V n).hom
      (DifferentialGradedModule.TensorProduct.mapLeftLinear M
        (SheafOfModules.CommAlg.TensorWithObject.restriction K f) n x) =
    DifferentialGradedModule.TensorProduct.mapLeftLinear (integralModule O K M)
        (SheafOfModules.RingedSite.TensorWithObject.restriction (integralComplex O K) f) n
      ((familyIso O K M U n).hom x) := by
  have hA := dga_eq O K
  have hM := integralModule_heq O K M
  have hU := sectionModule_heq O K U
  have hV := sectionModule_heq O K V
  have hr := restriction_heq O K f
  exact cast_naturality _ _ _ _ (tensor_mapLeft_heq hA hM hU hV hr n) x

theorem familyIso_differential (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K)
    (U : Cᵒᵖ) (n : ℤ)
    (x : SheafOfModules.CommAlg.TensorWithObject.Family K M U n) :
    (familyIso O K M U (n + 1)).hom
      (DifferentialGradedModule.TensorProduct.differential M
        (SheafOfModules.CommAlg.TensorWithObject.sectionModule K U) n x) =
    DifferentialGradedModule.TensorProduct.differential (integralModule O K M)
        (SheafOfModules.RingedSite.TensorWithObject.sectionModule (integralComplex O K) U) n
      ((familyIso O K M U n).hom x) := by
  have hA := dga_eq O K
  have hM := integralModule_heq O K M
  have hS := sectionModule_heq O K U
  exact cast_naturality _ _ _ _ (tensor_differential_heq hA hM hS n) x


def localIso (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K)
    (U : Cᵒᵖ) (n : ℤ) :
    (SheafOfModules.CommAlg.TensorWithObject.term K M n).obj U ≅
      (SheafOfModules.RingedSite.TensorWithObject.term (integralComplex O K) (integralModule O K M) n).obj U :=
  localModuleIso (familyIso O K M U n).toLinearEquiv (familyIso_scalar O K M U n)

def termIso (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) (n : ℤ) :
    SheafOfModules.CommAlg.TensorWithObject.term K M n ≅
      SheafOfModules.RingedSite.TensorWithObject.term (integralComplex O K) (integralModule O K M) n :=
  PresheafOfModules.isoMk (fun U => localIso O K M U n) (by
    intro U V f
    ext x
    exact familyIso_restriction O K M f n x)

set_option maxHeartbeats 800000 in
def presheafIso (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) :
    SheafOfModules.CommAlg.TensorWithObject.presheafComplex K M ≅
      SheafOfModules.RingedSite.TensorWithObject.presheafComplex (integralComplex O K) (integralModule O K M) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => termIso O K M n) (by
    intro i j hij
    have h : i + 1 = j := hij
    subst j
    simp only [SheafOfModules.CommAlg.TensorWithObject.presheafComplex,
      SheafOfModules.RingedSite.TensorWithObject.presheafComplex, CochainComplex.of_d]
    apply PresheafOfModules.hom_ext
    intro U
    ext x
    exact (familyIso_differential O K M U i x).symm)

set_option maxHeartbeats 800000 in
theorem familyIso_map (K : LinearComplex O) {M N : SheafOfModules.CommAlg.TensorWithObject.Modules K}
    {j : ℤ} (g : DifferentialGradedModule.GradedHom (SheafOfModules.CommAlg.endDGA K) M N j)
    (U : Cᵒᵖ) (n : ℤ) (x : SheafOfModules.CommAlg.TensorWithObject.Family K M U n) :
    (familyIso O K N U (n + j)).hom
      (DifferentialGradedModule.TensorProduct.mapLinear
        (SheafOfModules.CommAlg.TensorWithObject.sectionModule K U) g n x) =
    DifferentialGradedModule.TensorProduct.mapLinear
        (SheafOfModules.RingedSite.TensorWithObject.sectionModule (integralComplex O K) U)
        (rebaseGradedHom (dga_eq O K) g) n ((familyIso O K M U n).hom x) :=
  cast_naturality _ _ _ _
    (tensor_map_heq (dga_eq O K) (integralModule_heq O K M) (integralModule_heq O K N)
      (sectionModule_heq O K U) (rebaseGradedHom_heq (dga_eq O K) g) n) x

set_option maxHeartbeats 800000 in
theorem termMap_naturality (K : LinearComplex O) {M N : SheafOfModules.CommAlg.TensorWithObject.Modules K}
    {j : ℤ} (g : DifferentialGradedModule.GradedHom (SheafOfModules.CommAlg.endDGA K) M N j) (n : ℤ) :
    SheafOfModules.CommAlg.TensorWithObject.termMap K g n ≫ (termIso O K N (n + j)).hom =
      (termIso O K M n).hom ≫ SheafOfModules.RingedSite.TensorWithObject.termMap
        (integralComplex O K) (rebaseGradedHom (dga_eq O K) g) n := by
  apply PresheafOfModules.hom_ext
  intro U
  ext x
  exact familyIso_map O K g U n x

theorem representableModule_heq (K X : LinearComplex O) :
    HEq (DifferentialGradedCategory.representableModule K X)
      (DifferentialGradedCategory.representableModule (integralComplex O K) (integralComplex O X)) :=
  representable_heq (dgCategory_eq O) K X

variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

set_option maxHeartbeats 800000 in
def tensorIso (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) :
    SheafOfModules.CommAlg.TensorWithObject.obj K M ≅
      SheafOfModules.RingedSite.TensorWithObject.obj (integralComplex O K) (integralModule O K M) :=
  ((moduleSheafification (Sheaf.CommAlg.commRing O)).mapHomologicalComplex
    (ComplexShape.up ℤ)).mapIso (presheafIso O K M)


def moduleFunctor (K : LinearComplex O) := rebaseModuleFunctor (dga_eq O K)


def homCompare (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K)
    (X : LinearComplex O) (k : ℤ) :
    DifferentialGradedModule.GradedHom (SheafOfModules.CommAlg.endDGA K) M
      (DifferentialGradedCategory.representableModule K X) k ≃
    DifferentialGradedModule.GradedHom (SheafOfModules.RingedSite.TensorWithObject.endDGA (integralComplex O K))
      (integralModule O K M)
      (DifferentialGradedCategory.representableModule (integralComplex O K) (integralComplex O X)) k :=
  Equiv.cast (gradedHom_type_eq (dga_eq O K) (integralModule_heq O K M)
    (representableModule_heq O K X) k)


/-! Homogeneous currying and sheafification use the same pure-tensor pairing. -/

theorem gradedHom_apply_heq {A B : CochainDGAlgebra.{0, v} ℤ} (h : A = B)
    {M N : DifferentialGradedModule.{0, v, v} A} {M' N' : DifferentialGradedModule.{0, v, v} B}
    (hM : HEq M M') (hN : HEq N N') {k p : ℤ}
    {g : DifferentialGradedModule.GradedHom A M N k}
    {g' : DifferentialGradedModule.GradedHom B M' N' k} (hg : HEq g g')
    {m : M.X p} {m' : M'.X p} (hm : HEq m m') : HEq (g p m) (g' p m') := by
  cases h
  cases hM
  cases hN
  cases hg
  cases hm
  rfl

def cochainIso {A : Type*} [Category A] [Preadditive A]
    {P Q X : CochainComplex A ℤ} (e : P ≅ Q) (k : ℤ) :
    Cochain P X k ≃ Cochain Q X k where
  toFun f := Cochain.mk fun p q h => e.inv.f p ≫ f.v p q h
  invFun f := Cochain.mk fun p q h => e.hom.f p ≫ f.v p q h
  left_inv f := by
    apply Cochain.ext
    intro p q h
    exact (HomologicalComplex.Hom.isoApp e p).hom_inv_id_assoc (f.v p q h)
  right_inv f := by
    apply Cochain.ext
    intro p q h
    exact (HomologicalComplex.Hom.isoApp e p).inv_hom_id_assoc (f.v p q h)

omit [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}] in
set_option maxHeartbeats 800000 in
theorem homCompare_apply (K : LinearComplex O)
    (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) (X : LinearComplex O) (k p : ℤ)
    (g : DifferentialGradedModule.GradedHom (SheafOfModules.CommAlg.endDGA K) M
      (DifferentialGradedCategory.representableModule K X) k) (m : M.X p) :
    homCompare O K M X k g p m = g p m := by
  have hg : HEq g (homCompare O K M X k g) :=
    (cast_heq (gradedHom_type_eq (dga_eq O K) (integralModule_heq O K M)
      (representableModule_heq O K X) k) g).symm
  exact eq_of_heq (gradedHom_apply_heq (dga_eq O K) (integralModule_heq O K M)
    (representableModule_heq O K X) hg (HEq.refl m)).symm

omit [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}] in
theorem tmulPresheaf_hom (K : LinearComplex O)
    (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) (p q : ℤ) (m : M.X p) :
    SheafOfModules.CommAlg.TensorWithObject.tmulPresheaf K M p q m ≫
      (presheafIso O K M).hom.f (p + q) =
    SheafOfModules.RingedSite.TensorWithObject.tmulPresheaf
      (integralComplex O K) (integralModule O K M) p q m := by
  apply PresheafOfModules.hom_ext
  intro U
  ext x
  exact familyIso_tmul O K M U p q m x

theorem tmulPresheaf_inv (K : LinearComplex O)
    (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) (p q : ℤ) (m : M.X p) :
    SheafOfModules.RingedSite.TensorWithObject.tmulPresheaf
      (integralComplex O K) (integralModule O K M) p q m ≫
      (presheafIso O K M).inv.f (p + q) =
    SheafOfModules.CommAlg.TensorWithObject.tmulPresheaf K M p q m := by
  rw [← tmulPresheaf_hom O K M p q m, Category.assoc]
  have hh : (presheafIso O K M).hom.f (p+q) ≫ (presheafIso O K M).inv.f (p+q) = 𝟙 _ :=
    congrArg (fun a => a.f (p+q)) (presheafIso O K M).hom_inv_id
  exact (congrArg (fun a => SheafOfModules.CommAlg.TensorWithObject.tmulPresheaf K M p q m ≫ a) hh).trans
    (Category.comp_id _)

theorem curry_comparison (K : LinearComplex O)
    (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) (X : LinearComplex O) (k : ℤ)
    (f : Cochain (SheafOfModules.CommAlg.TensorWithObject.presheafComplex K M)
      (SheafOfModules.RingedSite.ModuleSheafification.underlyingComplex (Sheaf.CommAlg.commRing O) X) k) :
    homCompare O K M X k (SheafOfModules.CommAlg.TensorWithObject.curry K M X f) =
    SheafOfModules.RingedSite.TensorWithObject.curry (integralComplex O K) (integralModule O K M)
      (integralComplex O X) (cochainIso (presheafIso O K M) k f) := by
  apply Subtype.ext
  funext p
  apply LinearMap.ext
  intro m
  rw [homCompare_apply]
  apply Cochain.ext
  intro q n h
  change (SheafOfModules.fullyFaithfulForget (Sheaf.CommAlg.ring O)).preimage
    (_ ≫ _) = (SheafOfModules.fullyFaithfulForget (Sheaf.CommAlg.ring O)).preimage
      (_ ≫ ((presheafIso O K M).inv.f (p+q) ≫ _))
  rw [← Category.assoc, tmulPresheaf_inv]

theorem sheafificationHom_naturality
    {P Q : PresheafOfModules.{max u v} (Sheaf.CommAlg.ring O).obj}
    {X : SheafOfModules.CommAlg.Modules.{0, u, v, max u v, max u v} O}
    (a : P ⟶ Q) (f : (moduleSheafification (Sheaf.CommAlg.commRing O)).obj Q ⟶ X) :
    SheafOfModules.RingedSite.moduleSheafificationHomEquiv (Sheaf.CommAlg.commRing O) P X
      ((moduleSheafification (Sheaf.CommAlg.commRing O)).map a ≫ f) =
    a ≫ SheafOfModules.RingedSite.moduleSheafificationHomEquiv (Sheaf.CommAlg.commRing O) Q X f := by
  unfold SheafOfModules.RingedSite.moduleSheafificationHomEquiv
  dsimp
  rw [Adjunction.homEquiv_naturality_left]
  simp only [Iso.homCongr, Equiv.coe_fn_mk, Iso.refl_inv, Category.id_comp, Category.assoc]

theorem sheafificationCochain_naturality (K : LinearComplex O)
    (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) (X : LinearComplex O) (k : ℤ)
    (f : Cochain (SheafOfModules.CommAlg.TensorWithObject.obj K M) X k) :
    SheafOfModules.RingedSite.ModuleSheafification.cochainEquiv (Sheaf.CommAlg.commRing O)
      (SheafOfModules.RingedSite.TensorWithObject.presheafComplex (integralComplex O K) (integralModule O K M)) X k
      (cochainIso (tensorIso O K M) k f) =
    cochainIso (presheafIso O K M) k
      (SheafOfModules.RingedSite.ModuleSheafification.cochainEquiv (Sheaf.CommAlg.commRing O)
        (SheafOfModules.CommAlg.TensorWithObject.presheafComplex K M) X k f) := by
  apply Cochain.ext
  intro p q h
  exact sheafificationHom_naturality O ((presheafIso O K M).inv.f p) (f.v p q h)

theorem homEquiv_forward (K : LinearComplex O)
    (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) (X : LinearComplex O) (k : ℤ)
    (f : Cochain (SheafOfModules.CommAlg.TensorWithObject.obj K M) X k) :
    homCompare O K M X k (SheafOfModules.CommAlg.TensorWithObject.homEquiv K M X k f) =
    SheafOfModules.RingedSite.TensorWithObject.homEquiv (integralComplex O K) (integralModule O K M)
      (integralComplex O X) k (cochainIso (tensorIso O K M) k f) := by
  change homCompare O K M X k (SheafOfModules.CommAlg.TensorWithObject.curry K M X _) =
    SheafOfModules.RingedSite.TensorWithObject.curry (integralComplex O K) (integralModule O K M)
      (integralComplex O X) _
  exact (curry_comparison O K M X k _).trans
    (congrArg (SheafOfModules.RingedSite.TensorWithObject.curry (integralComplex O K)
      (integralModule O K M) (integralComplex O X))
        (sheafificationCochain_naturality O K M X k f).symm)

theorem homEquiv_backward (K : LinearComplex O)
    (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) (X : LinearComplex O) (k : ℤ)
    (g : DifferentialGradedModule.GradedHom (SheafOfModules.CommAlg.endDGA K) M
      (DifferentialGradedCategory.representableModule K X) k) :
    cochainIso (tensorIso O K M) k ((SheafOfModules.CommAlg.TensorWithObject.homEquiv K M X k).symm g) =
    (SheafOfModules.RingedSite.TensorWithObject.homEquiv (integralComplex O K) (integralModule O K M)
      (integralComplex O X) k).symm (homCompare O K M X k g) := by
  apply (SheafOfModules.RingedSite.TensorWithObject.homEquiv (integralComplex O K)
    (integralModule O K M) (integralComplex O X) k).injective
  rw [LinearEquiv.apply_symm_apply, ← homEquiv_forward, LinearEquiv.apply_symm_apply]

set_option maxHeartbeats 800000 in
theorem tensorMap_naturality (K : LinearComplex O)
    {M N : SheafOfModules.CommAlg.TensorWithObject.Modules K} {j : ℤ}
    (g : DifferentialGradedModule.GradedHom (SheafOfModules.CommAlg.endDGA K) M N j)
    (p q : ℤ) (h : p + j = q) :
    (SheafOfModules.CommAlg.TensorWithObject.map K g).v p q h ≫ (tensorIso O K N).hom.f q =
    (tensorIso O K M).hom.f p ≫ (SheafOfModules.RingedSite.TensorWithObject.map
      (integralComplex O K) (rebaseGradedHom (dga_eq O K) g)).v p q h := by
  subst q
  simp only [SheafOfModules.CommAlg.TensorWithObject.map,
    SheafOfModules.RingedSite.TensorWithObject.map, Cochain.map_v,
    SheafOfModules.CommAlg.TensorWithObject.presheafMap,
    SheafOfModules.RingedSite.TensorWithObject.presheafMap, Cochain.mk_v,
    eqToHom_refl, Category.comp_id]
  change (moduleSheafification (Sheaf.CommAlg.commRing O)).map _ ≫
      (moduleSheafification (Sheaf.CommAlg.commRing O)).map (termIso O K N (p+j)).hom =
    (moduleSheafification (Sheaf.CommAlg.commRing O)).map (termIso O K M p).hom ≫
      (moduleSheafification (Sheaf.CommAlg.commRing O)).map _
  simpa only [Functor.map_comp] using
    congrArg (fun a => (moduleSheafification (Sheaf.CommAlg.commRing O)).map a)
      (termMap_naturality O K g p)

theorem int_smul_unique {X : Type*} [AddCommGroup X]
    (s t : Module ℤ X) (r : ℤ) (x : X) :
    @SMul.smul ℤ X s.toSMul r x = @SMul.smul ℤ X t.toSMul r x := by
  have h : s = t := Subsingleton.elim _ _
  cases h
  rfl

def complexFunctor : DifferentialGradedCategory.DgFunctor ℤ (LinearComplex O) (IntegralComplex O) where
  obj := integralComplex O
  map := fun f => f
  map_add f g := rfl
  map_smul {X Y} {n} r f := int_smul_unique
    ((SheafOfModules.CommAlg.complexDgCategory O).homModule X Y n)
    ((CochainComplex.complexesDifferentialGradedCategory
      (SheafOfModules.RingedSite.ringedSiteModuleCategory J (Sheaf.CommAlg.commRing O))).homModule X Y n) r f
  map_d f := rfl
  map_id X := rfl
  map_comp g f := rfl


def closedTensorIso (K : LinearComplex O)
    (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) :
    (⟨integralComplex O (SheafOfModules.CommAlg.TensorWithObject.obj K M)⟩ :
      DifferentialGradedCategory.Comp ℤ (IntegralComplex O)) ≅
    ⟨SheafOfModules.RingedSite.TensorWithObject.obj (integralComplex O K) (integralModule O K M)⟩ where
  hom := Cocycle.ofHom (tensorIso O K M).hom
  inv := Cocycle.ofHom (tensorIso O K M).inv
  hom_inv_id := by
    apply Subtype.ext
    change Cochain.comp (Cochain.ofHom (tensorIso O K M).hom)
      (Cochain.ofHom (tensorIso O K M).inv) rfl = Cochain.ofHom (𝟙 _)
    rw [← Cochain.ofHom_comp, (tensorIso O K M).hom_inv_id]
  inv_hom_id := by
    apply Subtype.ext
    change Cochain.comp (Cochain.ofHom (tensorIso O K M).inv)
      (Cochain.ofHom (tensorIso O K M).hom) rfl = Cochain.ofHom (𝟙 _)
    rw [← Cochain.ofHom_comp, (tensorIso O K M).inv_hom_id]


/-- Lift an objectwise complex comparison and its component formula to closed maps. -/
def liftComplexNatIso {A B : Type*} [Category A] [Category B] [Preadditive B]
    (F G : A ⥤ DifferentialGradedCategory.Comp ℤ (CochainComplex B ℤ))
    (e : ∀ X, (F.obj X).obj ≅ (G.obj X).obj)
    (h : ∀ {X Y} (f : X ⟶ Y) (p : ℤ),
      (F.map f).val.v p p (add_zero p) ≫ (e Y).hom.f p =
        (e X).hom.f p ≫ (G.map f).val.v p p (add_zero p)) : F ≅ G :=
  NatIso.ofComponents (fun X =>
    { hom := Cocycle.ofHom (e X).hom
      inv := Cocycle.ofHom (e X).inv
      hom_inv_id := by
        apply Subtype.ext
        change Cochain.comp (Cochain.ofHom (e X).hom) (Cochain.ofHom (e X).inv) rfl = Cochain.ofHom (𝟙 _)
        rw [← Cochain.ofHom_comp, (e X).hom_inv_id]
      inv_hom_id := by
        apply Subtype.ext
        change Cochain.comp (Cochain.ofHom (e X).inv) (Cochain.ofHom (e X).hom) rfl = Cochain.ofHom (𝟙 _)
        rw [← Cochain.ofHom_comp, (e X).inv_hom_id] }) (by
    intro X Y f
    apply Subtype.ext
    change Cochain.comp (F.map f).val (Cochain.ofHom (e Y).hom) rfl =
      Cochain.comp (Cochain.ofHom (e X).hom) (G.map f).val rfl
    apply Cochain.ext₀
    intro p
    simpa only [Cochain.comp_v _ _ rfl p p p (add_zero p) (add_zero p), Cochain.ofHom_v] using h f p)

set_option maxHeartbeats 600000 in
/-- The canonical natural comparison on closed degree-zero categories.
The same components satisfy naturality for every homogeneous degree by
`tensorMap_naturality`; no homotopy or derived localization is asserted here. -/
def tensorFunctorIso (K : LinearComplex O) :
    (SheafOfModules.CommAlg.TensorWithObject.tensorFunctor K).mapComp ⋙ (complexFunctor O).mapComp ≅
    (moduleFunctor O K).mapComp ⋙
      (SheafOfModules.RingedSite.TensorWithObject.tensorFunctor (integralComplex O K)).mapComp :=
  liftComplexNatIso _ _ (fun M => tensorIso O K M.obj) (by
    intro M N g p
    dsimp only [Functor.comp_map, DifferentialGradedCategory.DgFunctor.mapComp,
      DifferentialGradedCategory.DgFunctor.mapCompHom,
      moduleFunctor, rebaseModuleFunctor, complexFunctor,
      SheafOfModules.CommAlg.TensorWithObject.tensorFunctor,
      SheafOfModules.RingedSite.TensorWithObject.tensorFunctor]
    exact tensorMap_naturality O K g.val p p (add_zero p))


section AdjunctionComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 150000

/- The following formulas compare the actual currying/uncurrying maps and identify
   them with the actual unit and counit components. Closed-Hom transport uses the
   proved DGA and module equalities, never a choice from an existence proposition. -/
def closedGradedHomCast {A B : CochainDGAlgebra.{0, v} ℤ} (h : A = B)
    {M N : DifferentialGradedModule.{0, v, v} A}
    {M' N' : DifferentialGradedModule.{0, v, v} B} (hM : HEq M M') (hN : HEq N N') :
    DifferentialGradedCategory.CompHom M N ≃ DifferentialGradedCategory.CompHom M' N' := by
  cases h
  cases hM
  cases hN
  exact Equiv.refl _

theorem closedGradedHomCast_val {A B : CochainDGAlgebra.{0, v} ℤ} (h : A = B)
    {M N : DifferentialGradedModule.{0, v, v} A}
    {M' N' : DifferentialGradedModule.{0, v, v} B} (hM : HEq M M') (hN : HEq N N')
    (g : DifferentialGradedCategory.CompHom M N) :
    (closedGradedHomCast h hM hN g).val =
      Equiv.cast (gradedHom_type_eq h hM hN 0) g.val := by
  cases h
  cases hM
  cases hN
  rfl

set_option maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true in
theorem cochainIso_ofHom_id {A : Type*} [Category A] [Preadditive A]
    {P Q : CochainComplex A ℤ} (e : P ≅ Q) :
    cochainIso e 0 (Cochain.ofHom (𝟙 _)) = Cochain.ofHom e.inv := by
  apply Cochain.ext₀
  intro p
  change e.inv.f p ≫ (Cochain.ofHom (𝟙 P)).v p p (add_zero p) = _
  simp only [Cochain.ofHom_v, HomologicalComplex.id_f, Category.comp_id]

set_option maxHeartbeats 300000 in
def linearUnit (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) :
    DifferentialGradedCategory.CompHom M
      (DifferentialGradedCategory.representableModule K (SheafOfModules.CommAlg.TensorWithObject.obj K M)) :=
  (SheafOfModules.CommAlg.TensorWithObject.adjunction K).unit.app ⟨M⟩

set_option maxHeartbeats 300000 in
def unitSquareRight (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) :=
  RingedSiteNormalization.unitPost (O := Sheaf.CommAlg.commRing O) (integralComplex O K) (integralModule O K M) (integralComplex O (SheafOfModules.CommAlg.TensorWithObject.obj K M))
    (closedTensorIso O K M).inv

def linearUnitValue (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) :=
  SheafOfModules.CommAlg.TensorWithObject.homEquiv K M
    (SheafOfModules.CommAlg.TensorWithObject.obj K M) 0 (Cochain.ofHom (𝟙 _))

def integralUnitValue (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) :=
  SheafOfModules.RingedSite.TensorWithObject.homEquiv (J := J) (O := Sheaf.CommAlg.commRing O)
    (integralComplex O K) (integralModule O K M)
    (integralComplex O (SheafOfModules.CommAlg.TensorWithObject.obj K M)) 0
    (Cochain.ofHom (tensorIso O K M).inv)

def linearUnitValue_actual (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) :=
  CommAlgNormalization.unit_val K M

def integralUnitValue_actual (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) :=
  RingedSiteNormalization.unitPost_val (O := Sheaf.CommAlg.commRing O)
    (integralComplex O K) (integralModule O K M)
    (integralComplex O (SheafOfModules.CommAlg.TensorWithObject.obj K M)) (closedTensorIso O K M).inv

def unitSquareRight_actual (K : LinearComplex O) (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) :=
  RingedSiteNormalization.unitPost_actual (O := Sheaf.CommAlg.commRing O)
    (integralComplex O K) (integralModule O K M)
    (integralComplex O (SheafOfModules.CommAlg.TensorWithObject.obj K M)) (closedTensorIso O K M).inv

set_option maxHeartbeats 300000 in
theorem unit_comparison (K : LinearComplex O)
    (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) :
    homCompare O K M (SheafOfModules.CommAlg.TensorWithObject.obj K M) 0
      (linearUnitValue O K M) = integralUnitValue O K M := by
  have h := homEquiv_forward O K M (SheafOfModules.CommAlg.TensorWithObject.obj K M) 0
    (Cochain.ofHom (𝟙 _))
  rw [cochainIso_ofHom_id] at h
  exact h

def homClosedCompare (K : LinearComplex O)
    (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) (X : LinearComplex O) :=
  closedGradedHomCast (dga_eq O K) (integralModule_heq O K M) (representableModule_heq O K X)

def homClosedCompare_val (K : LinearComplex O)
    (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) (X : LinearComplex O) :=
  closedGradedHomCast_val (dga_eq O K) (integralModule_heq O K M) (representableModule_heq O K X)

set_option maxHeartbeats 300000 in
def linearCounit (K X : LinearComplex O) :
    DifferentialGradedCategory.CompHom
      (SheafOfModules.CommAlg.TensorWithObject.obj K (DifferentialGradedCategory.representableModule K X)) X :=
  (SheafOfModules.CommAlg.TensorWithObject.adjunction K).counit.app ⟨X⟩

set_option maxHeartbeats 300000 in
def representableClosedComparison (K X : LinearComplex O) :=
  homClosedCompare O K (DifferentialGradedCategory.representableModule K X) X
    (DifferentialGradedCategory.CompHom.id (DifferentialGradedCategory.representableModule K X))

set_option maxHeartbeats 300000 in
def counitSquareRight (K X : LinearComplex O) :=
  RingedSiteNormalization.counitPre (O := Sheaf.CommAlg.commRing O) (integralComplex O K)
    (integralModule O K (DifferentialGradedCategory.representableModule K X)) (integralComplex O X)
    (representableClosedComparison O K X)

def linearCounitValue (K X : LinearComplex O) :=
  (SheafOfModules.CommAlg.TensorWithObject.homEquiv K
    (DifferentialGradedCategory.representableModule K X) X 0).symm
    (DifferentialGradedCategory.CompHom.id (DifferentialGradedCategory.representableModule K X)).val

set_option maxHeartbeats 800000 in
def integralCounitValue (K X : LinearComplex O) :=
  (SheafOfModules.RingedSite.TensorWithObject.homEquiv (J := J) (O := Sheaf.CommAlg.commRing O)
    (integralComplex O K) (integralModule O K (DifferentialGradedCategory.representableModule K X))
    (integralComplex O X) 0).toEquiv.symm
    (homCompare O K (DifferentialGradedCategory.representableModule K X) X 0
      (DifferentialGradedCategory.CompHom.id (DifferentialGradedCategory.representableModule K X)).val)

def linearCounitValue_actual (K X : LinearComplex O) := CommAlgNormalization.counit_val K X

set_option maxHeartbeats 800000 in
def integralCounitValue_actual (K X : LinearComplex O) :=
  (RingedSiteNormalization.counitPre_val (O := Sheaf.CommAlg.commRing O) (integralComplex O K)
    (integralModule O K (DifferentialGradedCategory.representableModule K X)) (integralComplex O X)
    (representableClosedComparison O K X)).trans
      (congrArg
        (SheafOfModules.RingedSite.TensorWithObject.homEquiv (J := J) (O := Sheaf.CommAlg.commRing O)
          (integralComplex O K) (integralModule O K (DifferentialGradedCategory.representableModule K X))
          (integralComplex O X) 0).toEquiv.symm
        (homClosedCompare_val O K (DifferentialGradedCategory.representableModule K X) X
          (DifferentialGradedCategory.CompHom.id (DifferentialGradedCategory.representableModule K X))))

set_option maxHeartbeats 800000 in
def counitSquareRight_actual (K X : LinearComplex O) :=
  RingedSiteNormalization.counitPre_actual (O := Sheaf.CommAlg.commRing O) (integralComplex O K)
    (integralModule O K (DifferentialGradedCategory.representableModule K X)) (integralComplex O X)
    (representableClosedComparison O K X)

set_option maxHeartbeats 300000 in
theorem counit_comparison (K X : LinearComplex O) :
    cochainIso (tensorIso O K (DifferentialGradedCategory.representableModule K X)) 0
      (linearCounitValue O K X) = integralCounitValue O K X :=
  homEquiv_backward O K (DifferentialGradedCategory.representableModule K X) X 0
    (DifferentialGradedCategory.CompHom.id (DifferentialGradedCategory.representableModule K X)).val

set_option maxHeartbeats 800000 in
def unit_comparison_actual (K : LinearComplex O)
    (M : SheafOfModules.CommAlg.TensorWithObject.Modules K) :=
  ((congrArg (homCompare O K M (SheafOfModules.CommAlg.TensorWithObject.obj K M) 0)
    (linearUnitValue_actual O K M)).trans (unit_comparison O K M)).trans
      (integralUnitValue_actual O K M).symm

set_option maxHeartbeats 800000 in
def counit_comparison_actual (K X : LinearComplex O) :=
  ((congrArg (cochainIso (tensorIso O K (DifferentialGradedCategory.representableModule K X)) 0)
    (linearCounitValue_actual O K X)).trans (counit_comparison O K X)).trans
      (integralCounitValue_actual O K X).symm


end AdjunctionComparison

section RegularComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 150000

/- Regular evaluation and coevaluation are explicit existing maps. Their composite
   is identified below with the general tensor comparison on every section, and
   the evaluation diagram is then mapped by the common sheafification. -/
theorem regularModule_heq {A B : CochainDGAlgebra.{0, v} ℤ} (h : A = B) :
    HEq A.regularModule B.regularModule := by cases h; rfl

theorem integralModule_regular_eq (K : LinearComplex O) :
    integralModule O K (SheafOfModules.CommAlg.endDGA K).regularModule =
      (SheafOfModules.RingedSite.TensorWithObject.endDGA (integralComplex O K)).regularModule :=
  eq_of_heq ((integralModule_heq O K (SheafOfModules.CommAlg.endDGA K).regularModule).symm.trans
    (regularModule_heq (dga_eq O K)))

def regularFamilyIso (K : LinearComplex O) (U : Cᵒᵖ) (n : ℤ) :
    SheafOfModules.CommAlg.TensorWithObject.Family K (SheafOfModules.CommAlg.endDGA K).regularModule U n ≅
      SheafOfModules.RingedSite.TensorWithObject.Family (integralComplex O K)
        (SheafOfModules.RingedSite.TensorWithObject.endDGA (integralComplex O K)).regularModule U n :=
  moduleIsoOfEq (tensor_family_eq (dga_eq O K) (regularModule_heq (dga_eq O K))
    (sectionModule_heq O K U) n)

theorem regular_evaluation_heq {A B : CochainDGAlgebra.{0,v} ℤ} (h : A = B)
    {L : LeftDifferentialGradedModule.{0,v,v} A} {L' : LeftDifferentialGradedModule.{0,v,v} B}
    (hL : HEq L L') {n : ℤ}
    {x : DifferentialGradedModule.TensorProduct.family A.regularModule L n}
    {x' : DifferentialGradedModule.TensorProduct.family B.regularModule L' n} (hx : HEq x x') :
    HEq ((((DifferentialGradedModule.TensorProduct.regularTensorIso L).hom.f n)) x)
      ((((DifferentialGradedModule.TensorProduct.regularTensorIso L').hom.f n)) x') := by
  cases h
  cases hL
  cases hx
  rfl

set_option maxHeartbeats 800000 in
theorem regularFamilyIso_evaluation (K : LinearComplex O) (U : Cᵒᵖ) (n : ℤ)
    (x : SheafOfModules.CommAlg.TensorWithObject.Family K (SheafOfModules.CommAlg.endDGA K).regularModule U n) :
    (((DifferentialGradedModule.TensorProduct.regularTensorIso
      (SheafOfModules.RingedSite.TensorWithObject.sectionModule (integralComplex O K) U)).hom.f n))
      ((regularFamilyIso O K U n).hom x) =
    (((DifferentialGradedModule.TensorProduct.regularTensorIso
      (SheafOfModules.CommAlg.TensorWithObject.sectionModule K U)).hom.f n)) x := by
  have hx := moduleIsoOfEq_apply_heq
    (tensor_family_eq (dga_eq O K) (regularModule_heq (dga_eq O K))
      (sectionModule_heq O K U) n) x
  exact eq_of_heq (regular_evaluation_heq (dga_eq O K) (sectionModule_heq O K U) hx.symm).symm

set_option maxHeartbeats 800000 in
theorem regularFamilyIso_hom_heq (K : LinearComplex O) (U : Cᵒᵖ) (n : ℤ)
    (x : SheafOfModules.CommAlg.TensorWithObject.Family K (SheafOfModules.CommAlg.endDGA K).regularModule U n) :
    HEq ((regularFamilyIso O K U n).hom x)
      ((familyIso O K (SheafOfModules.CommAlg.endDGA K).regularModule U n).hom x) :=
  (moduleIsoOfEq_apply_heq
    (tensor_family_eq (dga_eq O K) (regularModule_heq (dga_eq O K))
      (sectionModule_heq O K U) n) x).trans
    (moduleIsoOfEq_apply_heq
      (family_eq O K (SheafOfModules.CommAlg.endDGA K).regularModule U n) x).symm

set_option maxHeartbeats 800000 in
theorem regularFamilyIso_tmul (K : LinearComplex O) (U : Cᵒᵖ) (p q : ℤ)
    (a : (SheafOfModules.CommAlg.endDGA K).X p)
    (x : SheafOfModules.CommAlg.TensorWithObject.Section K U q) :
    (regularFamilyIso O K U (p+q)).hom
      (DifferentialGradedModule.TensorProduct.tmul (SheafOfModules.CommAlg.endDGA K).regularModule
        (SheafOfModules.CommAlg.TensorWithObject.sectionModule K U) a x) =
    DifferentialGradedModule.TensorProduct.tmul
      (SheafOfModules.RingedSite.TensorWithObject.endDGA (integralComplex O K)).regularModule
      (SheafOfModules.RingedSite.TensorWithObject.sectionModule (integralComplex O K) U) a x := by
  have ht := tensor_tmul_heq (dga_eq O K) (regularModule_heq (dga_eq O K))
    (sectionModule_heq O K U) (HEq.refl a) (HEq.refl x)
  exact eq_of_heq ((moduleIsoOfEq_apply_heq
    (tensor_family_eq (dga_eq O K) (regularModule_heq (dga_eq O K))
      (sectionModule_heq O K U) (p+q)) _).trans ht)

theorem moduleIso_inverse_eq {S : Type*} [Ring S] {X Y : ModuleCat.{v} S}
    (e : X ≅ Y) (x : Y) (y : X)
    (h : (e.hom) y = x) :
    (e.inv) x = y := by
  change e.toLinearEquiv.symm x = y
  have hy : e.toLinearEquiv y = x := h
  rw [← hy, e.toLinearEquiv.symm_apply_apply]

theorem commAlg_regularPresheaf_hom_apply (K : LinearComplex O) (n : ℤ) (U : Cᵒᵖ)
    (x : SheafOfModules.CommAlg.TensorWithObject.Family K (SheafOfModules.CommAlg.endDGA K).regularModule U n) :
    ((((SheafOfModules.CommAlg.TensorWithObject.regularPresheafIso K).hom.f n).app U)) x =
      (((DifferentialGradedModule.TensorProduct.regularTensorIso
        (SheafOfModules.CommAlg.TensorWithObject.sectionModule K U)).hom.f n)) x := rfl

theorem commonEvaluation {A : Type*} [Category A] {P Q X : A} (p : P ≅ X) (q : Q ≅ X) :
    (p ≪≫ q.symm).hom ≫ q.hom = p.hom := by simp [Category.assoc]

def regularPresheafComparison (K : LinearComplex O) :=
  SheafOfModules.CommAlg.TensorWithObject.regularPresheafIso K ≪≫
    (SheafOfModules.RingedSite.TensorWithObject.regularPresheafIso
      (J := J) (O := Sheaf.CommAlg.commRing O) (integralComplex O K)).symm

set_option maxHeartbeats 800000 in
theorem regularPresheafComparison_apply (K : LinearComplex O) (n : ℤ) (U : Cᵒᵖ)
    (x : (((SheafOfModules.CommAlg.TensorWithObject.presheafComplex K
      (SheafOfModules.CommAlg.endDGA K).regularModule).X n).obj U)) :
    HEq (((((regularPresheafComparison O K).hom.f n).app U)) x)
      ((regularFamilyIso O K U n).hom x) := by
  let t := ((((SheafOfModules.CommAlg.TensorWithObject.regularPresheafIso K).hom.f n).app U)) x
  have he := RingedSiteNormalization.regularPresheaf_inv_apply
    (O := Sheaf.CommAlg.commRing O) (integralComplex O K) n U t
  have hp := commAlg_regularPresheaf_hom_apply O K n U x
  have hg := moduleIso_inverse_eq
    (HomologicalComplex.Hom.isoApp (DifferentialGradedModule.TensorProduct.regularTensorIso
      (SheafOfModules.RingedSite.TensorWithObject.sectionModule (integralComplex O K) U)) n)
    _ _ (regularFamilyIso_evaluation O K U n x)
  exact heq_of_eq (he.trans ((congrArg
    (fun z => (((DifferentialGradedModule.TensorProduct.regularTensorIso
      (SheafOfModules.RingedSite.TensorWithObject.sectionModule (integralComplex O K) U)).inv.f n)) z)
    hp).trans hg))

set_option maxHeartbeats 300000 in
theorem regularPresheafComparison_general (K : LinearComplex O) (n : ℤ) (U : Cᵒᵖ)
    (x : (((SheafOfModules.CommAlg.TensorWithObject.presheafComplex K
      (SheafOfModules.CommAlg.endDGA K).regularModule).X n).obj U)) :
    HEq (((((regularPresheafComparison O K).hom.f n).app U)) x)
      ((familyIso O K (SheafOfModules.CommAlg.endDGA K).regularModule U n).hom x) :=
  (regularPresheafComparison_apply O K n U x).trans (regularFamilyIso_hom_heq O K U n x)

def regularPresheafComparison_evaluation (K : LinearComplex O) :=
  commonEvaluation (SheafOfModules.CommAlg.TensorWithObject.regularPresheafIso K)
    (SheafOfModules.RingedSite.TensorWithObject.regularPresheafIso
      (J := J) (O := Sheaf.CommAlg.commRing O) (integralComplex O K))

def regularTensorComparison (K : LinearComplex O) :=
  ((moduleSheafification (Sheaf.CommAlg.commRing O)).mapHomologicalComplex
    (ComplexShape.up ℤ)).mapIso (regularPresheafComparison O K)

theorem mapIso_evaluation {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    {P Q X : A} {Y : B} (e : P ≅ Q) (q : Q ≅ X) (p : P ≅ X) (s : F.obj X ≅ Y)
    (h : e.hom ≫ q.hom = p.hom) :
    (F.mapIso e).hom ≫ ((F.mapIso q) ≪≫ s).hom = ((F.mapIso p) ≪≫ s).hom := by
  change F.map e.hom ≫ (F.map q.hom ≫ s.hom) = F.map p.hom ≫ s.hom
  rw [← Category.assoc, ← F.map_comp, h]

def regularTensorComparison_evaluation (K : LinearComplex O) :=
  mapIso_evaluation
    ((moduleSheafification (Sheaf.CommAlg.commRing O)).mapHomologicalComplex (ComplexShape.up ℤ))
    (regularPresheafComparison O K)
    (SheafOfModules.RingedSite.TensorWithObject.regularPresheafIso
      (J := J) (O := Sheaf.CommAlg.commRing O) (integralComplex O K))
    (SheafOfModules.CommAlg.TensorWithObject.regularPresheafIso K)
    (SheafOfModules.RingedSite.TensorWithObject.sheafifiedUnderlyingIso
      (J := J) (O := Sheaf.CommAlg.commRing O) (integralComplex O K))
    (regularPresheafComparison_evaluation O K)

end RegularComparison

end SheafOfModules.CommAlg.TensorWithObject.IntegralComparison
