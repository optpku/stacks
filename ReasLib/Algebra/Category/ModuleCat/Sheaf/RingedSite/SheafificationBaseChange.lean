module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SameSiteTensorExtension

/-!
# Change of rings for module sheafification

A morphism from a module presheaf to a restricted target presheaf descends canonically to a
morphism from its sheafification to the restriction of the target sheafification.  This is the
common adjunction layer used by sheaf-level base-change constructions.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe c v w

namespace SheafOfModules.RingedSite.ModuleSheafification

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O O' : Sheaf J CommRingCat.{w}}
variable (b : O ⟶ O')
variable {P : PresheafOfModules (ringSheaf J O).obj}
variable {Q : PresheafOfModules (ringSheaf J O').obj}

/-- A presheaf morphism into a restricted target descends to the corresponding morphism between
module sheafifications. -/
noncomputable def mapToRestriction
    (f : P ⟶ (PresheafOfModules.restrictScalars (ringSheafMap b).hom).obj Q) :
    (moduleSheafification O).obj P ⟶
      (restrictionAlong b).obj ((moduleSheafification O').obj Q) :=
  ((moduleSheafificationAdjunction O).homEquiv
    P ((restrictionAlong b).obj ((moduleSheafification O').obj Q))).symm
      (f ≫
        (PresheafOfModules.restrictScalars (ringSheafMap b).hom).map
          ((moduleSheafificationUnit O').app Q))

/-- Restrict a module presheaf before sheafifying it over the source ring sheaf. -/
abbrev restrictThenSheafify (b : O ⟶ O') :=
  PresheafOfModules.restrictScalars (ringSheafMap b).hom ⋙ moduleSheafification O

/-- Sheafify a module presheaf over the target ring sheaf and then restrict scalars. -/
abbrev sheafifyThenRestrict (b : O ⟶ O') :=
  moduleSheafification O' ⋙ restrictionAlong b

/-- The canonical adjunction comparison from sheafification after restriction to restriction
after sheafification. -/
noncomputable def restrictionComparison (b : O ⟶ O')
    (Q : PresheafOfModules (ringSheaf J O').obj) :
    (restrictThenSheafify b).obj Q ⟶ (sheafifyThenRestrict b).obj Q :=
  mapToRestriction b (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise additive identity intertwines the two scalar actions occurring when restriction
of scalars is exchanged with module sheafification. -/
theorem restrictionAppIso_smul (b : O ⟶ O')
    (Q : PresheafOfModules (ringSheaf J O').obj) (X : Cᵒᵖ)
    (r : (ringSheaf J O).obj.obj X) :
    (Iso.refl _).hom ≫ (((sheafifyThenRestrict b).obj Q).val.obj X).smul r =
      (((restrictThenSheafify b).obj Q).val.obj X).smul r ≫ (Iso.refl _).hom := by
  let T := (sheafifyThenRestrict b).obj Q
  let S := (restrictThenSheafify b).obj Q
  let φ := CategoryTheory.toSheafify J Q.presheaf
  let A := (presheafToSheaf J AddCommGrpCat.{w}).obj Q.presheaf
  let u₀ := moduleSheafificationUnitToVal O
    ((PresheafOfModules.restrictScalars (ringSheafMap b).hom).obj Q)
  let u₁ := (PresheafOfModules.restrictScalars (ringSheafMap b).hom).map
    (moduleSheafificationUnitToVal O' Q)
  ext m
  apply ((SheafOfModules.toSheaf (ringSheaf J O)).obj S).isSeparated _ _
    (Presheaf.imageSieve_mem J φ m)
  rintro Y f ⟨m₀, hm₀⟩
  change T.val.map f.op (r • (show T.val.obj X from m)) =
    S.val.map f.op (r • (show S.val.obj X from m))
  rw [T.val.map_smul, S.val.map_smul]
  change ((T.val.obj _).smul ((ringSheaf J O).obj.map f.op r)).hom (A.obj.map f.op m) =
    ((S.val.obj _).smul ((ringSheaf J O).obj.map f.op r)).hom (A.obj.map f.op m)
  rw [← hm₀]
  exact ((u₁.app _).hom.map_smul ((ringSheaf J O).obj.map f.op r) m₀).symm.trans
    ((u₀.app _).hom.map_smul ((ringSheaf J O).obj.map f.op r) m₀)


/-- The pointwise identity isomorphism between the two orders of restriction and
sheafification. -/
noncomputable def restrictionAppIso (b : O ⟶ O')
    (Q : PresheafOfModules (ringSheaf J O').obj) (X : Cᵒᵖ) :
    ((restrictThenSheafify b).obj Q).val.obj X ≅
      ((sheafifyThenRestrict b).obj Q).val.obj X :=
  ModuleCat.isoMk (Iso.refl _) (restrictionAppIso_smul b Q X)

/-- The pointwise restriction-sheafification isomorphisms commute with restriction maps. -/
theorem restrictionAppIso_naturality (b : O ⟶ O')
    (Q : PresheafOfModules (ringSheaf J O').obj) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    ((restrictThenSheafify b).obj Q).val.map f ≫
        (ModuleCat.restrictScalars (((ringSheaf J O).obj.map f).hom)).map
          (restrictionAppIso b Q Y).hom =
      (restrictionAppIso b Q X).hom ≫ ((sheafifyThenRestrict b).obj Q).val.map f := by
  ext x
  rfl

/-- The presheaves underlying the two orders of restriction and sheafification are canonically
isomorphic. -/
noncomputable def restrictionPresheafIso (b : O ⟶ O')
    (Q : PresheafOfModules (ringSheaf J O').obj) :
    ((restrictThenSheafify b).obj Q).val ≅ ((sheafifyThenRestrict b).obj Q).val :=
  PresheafOfModules.isoMk (restrictionAppIso b Q)
    (fun _ _ f ↦ restrictionAppIso_naturality b Q f)

/-- Restriction of scalars commutes with module sheafification on each module presheaf. -/
@[stacks 03CY "restriction-sheafification component isomorphism"]
noncomputable def restrictionComponentIso (b : O ⟶ O')
    (Q : PresheafOfModules (ringSheaf J O').obj) :
    (restrictThenSheafify b).obj Q ≅ (sheafifyThenRestrict b).obj Q :=
  (SheafOfModules.fullyFaithfulForget (ringSheaf J O)).preimageIso
    (restrictionPresheafIso b Q)

/-- The restriction-sheafification comparison is natural in the module presheaf. -/
@[stacks 03CY "restriction-sheafification comparison naturality"]
theorem restrictionComponentIso_naturality (b : O ⟶ O')
    {P Q : PresheafOfModules (ringSheaf J O').obj} (f : P ⟶ Q) :
      (restrictThenSheafify b).map f ≫ (restrictionComponentIso b Q).hom =
      (restrictionComponentIso b P).hom ≫ (sheafifyThenRestrict b).map f := by
  ext X x
  rfl

/-- The inverse restriction-sheafification comparison is natural in the module presheaf. -/
@[stacks 03CY "inverse restriction-sheafification comparison naturality"]
theorem restrictionComponentIso_inv_naturality (b : O ⟶ O')
    {P Q : PresheafOfModules (ringSheaf J O').obj} (f : P ⟶ Q) :
    (sheafifyThenRestrict b).map f ≫ (restrictionComponentIso b Q).inv =
      (restrictionComponentIso b P).inv ≫ (restrictThenSheafify b).map f := by
  ext X x
  rfl

/-- The forward restriction-sheafification comparisons form a natural transformation. -/
@[stacks 03CY "restriction-sheafification forward natural transformation"]
noncomputable def restrictionNatTrans (b : O ⟶ O') :
    restrictThenSheafify b ⟶ sheafifyThenRestrict b where
  app Q := (restrictionComponentIso b Q).hom
  naturality _ _ f := restrictionComponentIso_naturality b f

/-- The inverse restriction-sheafification comparisons form a natural transformation. -/
@[stacks 03CY "restriction-sheafification inverse natural transformation"]
noncomputable def restrictionInvNatTrans (b : O ⟶ O') :
    sheafifyThenRestrict b ⟶ restrictThenSheafify b where
  app Q := (restrictionComponentIso b Q).inv
  naturality _ _ f := restrictionComponentIso_inv_naturality b f

/-- A component of the forward restriction-sheafification comparison is the forward
component isomorphism. -/
@[simp, stacks 03CY "restriction-sheafification forward natural transformation component"]
theorem restrictionNatTrans_app (b : O ⟶ O')
    (Q : PresheafOfModules (ringSheaf J O').obj) :
    (restrictionNatTrans b).app Q = (restrictionComponentIso b Q).hom := rfl

/-- A component of the inverse restriction-sheafification comparison is the inverse
component isomorphism. -/
@[simp, stacks 03CY "restriction-sheafification inverse natural transformation component"]
theorem restrictionInvNatTrans_app (b : O ⟶ O')
    (Q : PresheafOfModules (ringSheaf J O').obj) :
    (restrictionInvNatTrans b).app Q = (restrictionComponentIso b Q).inv := rfl

/-- The forward restriction-sheafification natural transformation followed by its inverse
is the identity. -/
@[simp, stacks 03CY "restriction-sheafification forward-inverse law"]
theorem restrictionNatTrans_hom_inv_id (b : O ⟶ O') :
    restrictionNatTrans b ≫ restrictionInvNatTrans b = 𝟙 _ := by
  apply NatTrans.ext
  funext Q
  exact (restrictionComponentIso b Q).hom_inv_id

/-- The inverse restriction-sheafification natural transformation followed by its forward
map is the identity. -/
@[simp, stacks 03CY "restriction-sheafification inverse-forward law"]
theorem restrictionNatTrans_inv_hom_id (b : O ⟶ O') :
    restrictionInvNatTrans b ≫ restrictionNatTrans b = 𝟙 _ := by
  apply NatTrans.ext
  funext Q
  exact (restrictionComponentIso b Q).inv_hom_id

/-- Restriction of scalars and module sheafification commute by a canonical natural
isomorphism. -/
@[stacks 03CY "restriction and module sheafification natural isomorphism"]
noncomputable def restrictionIso (b : O ⟶ O') :
    restrictThenSheafify b ≅ sheafifyThenRestrict b where
  hom := restrictionNatTrans b
  inv := restrictionInvNatTrans b
  hom_inv_id := restrictionNatTrans_hom_inv_id b
  inv_hom_id := restrictionNatTrans_inv_hom_id b

/-- The forward map of `restrictionIso` is the explicit restriction-sheafification natural
transformation. -/
@[simp, stacks 03CY "restriction-sheafification natural isomorphism hom"]
theorem restrictionIso_hom (b : O ⟶ O') :
    (restrictionIso b).hom = restrictionNatTrans b := rfl

/-- The inverse map of `restrictionIso` is the explicit inverse restriction-sheafification
natural transformation. -/
@[simp, stacks 03CY "restriction-sheafification natural isomorphism inverse"]
theorem restrictionIso_inv (b : O ⟶ O') :
    (restrictionIso b).inv = restrictionInvNatTrans b := rfl

/-- A component of `restrictionIso` is the objectwise restriction-sheafification
isomorphism. -/
@[simp, stacks 03CY "restriction-sheafification natural isomorphism component"]
theorem restrictionIso_app (b : O ⟶ O')
    (Q : PresheafOfModules (ringSheaf J O').obj) :
    (restrictionIso b).app Q = restrictionComponentIso b Q := by
  apply Iso.ext
  rfl

/-- An inverse component of `restrictionIso` is the explicit objectwise inverse comparison. -/
@[simp, stacks 03CY "restriction-sheafification natural isomorphism inverse component"]
theorem restrictionIso_inv_app (b : O ⟶ O')
    (Q : PresheafOfModules (ringSheaf J O').obj) :
    (restrictionIso b).inv.app Q = (restrictionComponentIso b Q).inv := rfl

/-- Sheafify a morphism which is linear only after restricting scalars, while retaining the
target-ring module sheaves at both endpoints. -/
noncomputable def mapAfterRestriction (b : O ⟶ O')
    {P Q : PresheafOfModules (ringSheaf J O').obj}
    (f : (PresheafOfModules.restrictScalars (ringSheafMap b).hom).obj P ⟶
      (PresheafOfModules.restrictScalars (ringSheafMap b).hom).obj Q) :
    (restrictionAlong b).obj ((moduleSheafification O').obj P) ⟶
      (restrictionAlong b).obj ((moduleSheafification O').obj Q) :=
  (restrictionIso b).inv.app P ≫ (moduleSheafification O).map f ≫
    (restrictionIso b).hom.app Q

section AdjunctionSpec

variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]

/-- Under the module-sheafification adjunction, `mapToRestriction` is represented by the
original presheaf morphism followed by the restricted target sheafification unit. -/
theorem homEquiv_mapToRestriction
    (f : P ⟶ (PresheafOfModules.restrictScalars (ringSheafMap b).hom).obj Q) :
    (moduleSheafificationAdjunction O).homEquiv P
        ((restrictionAlong b).obj ((moduleSheafification O').obj Q))
        (mapToRestriction b f) =
      f ≫
        (PresheafOfModules.restrictScalars (ringSheafMap b).hom).map
          ((moduleSheafificationUnit O').app Q) := by
  exact Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
/-- The hom component of the restriction-sheafification isomorphism is the canonical adjunction
comparison. -/
@[simp, stacks 03CY "restriction-sheafification natural isomorphism hom component"]
theorem restrictionIso_hom_app
    (Q : PresheafOfModules (ringSheaf J O').obj) :
    (restrictionIso b).hom.app Q = restrictionComparison b Q := by
  apply ((moduleSheafificationAdjunction O).homEquiv _ _).injective
  change _ = (moduleSheafificationAdjunction O).homEquiv _ _ (mapToRestriction b (𝟙 _))
  rw [homEquiv_mapToRestriction]
  ext U x
  rfl

end AdjunctionSpec

section TensorExtension

set_option backward.isDefEq.respectTransparency false

/-- Pointwise scalar extension `O′(U) ⊗[O(U)] P(U)`, followed by module sheafification.

This reuses the sectionwise tensor owner, for sites of arbitrary object and arrow universes. -/
abbrev tensorExtension (b : O ⟶ O') :
    PresheafOfModules.{w} (ringSheaf J O).obj ⥤ SheafOfModules.{w} (ringSheaf J O') :=
  PresheafOfModules.SameSiteTensorExtension.functor b.hom ⋙ moduleSheafification O'

/-- Fixed-ring module sheafification is left adjoint to the ordinary forgetful functor.
The identity scalar-restriction comparison has explicit identity component functions. -/
def sheafificationForgetAdjunction (O : Sheaf J CommRingCat.{w}) :
    moduleSheafification O ⊣ SheafOfModules.forget (ringSheaf J O) :=
  (moduleSheafificationAdjunction O).ofNatIsoRight (ValRestriction.natIso O).symm

/-- The tensor/sheafification Hom correspondence against a restricted target sheaf.
Both directions are the composites of the sectionwise tensor and sheafification correspondences. -/
def tensorExtensionAdjunction (b : O ⟶ O') :
    tensorExtension b ⊣ restrictionAlong b ⋙ SheafOfModules.forget (ringSheaf J O) :=
  (PresheafOfModules.SameSiteTensorExtension.adjunction b.hom).comp
    (sheafificationForgetAdjunction O')

/-- The same explicit tensor Hom correspondence when the source is already a sheaf. -/
def tensorExtensionSheafHomEquiv (b : O ⟶ O')
    (M : SheafOfModules.{w} (ringSheaf J O))
    (N : SheafOfModules.{w} (ringSheaf J O')) :
    ((tensorExtension b).obj M.val ⟶ N) ≃ (M ⟶ (restrictionAlong b).obj N) :=
  ((tensorExtensionAdjunction b).homEquiv M.val N).trans
    (SheafOfModules.fullyFaithfulForget (ringSheaf J O)).homEquiv.symm

/-- Sheafifying the pointwise tensor of a module sheaf is left adjoint to restriction. -/
def tensorExtensionSheafAdjunction (b : O ⟶ O') :
    SheafOfModules.forget (ringSheaf J O) ⋙ tensorExtension b ⊣ restrictionAlong b :=
  Adjunction.mkOfHomEquiv
    { homEquiv := tensorExtensionSheafHomEquiv b
      homEquiv_naturality_left_symm := by
        intro M' M N f g
        change ((tensorExtensionAdjunction b).homEquiv _ _).symm (f.val ≫ g.val) = _
        exact (tensorExtensionAdjunction b).homEquiv_naturality_left_symm f.val g.val
      homEquiv_naturality_right := by
        intro M N N' f g
        apply (SheafOfModules.forget (ringSheaf J O)).map_injective
        exact (tensorExtensionAdjunction b).homEquiv_naturality_right f g }

/-- Sheafify the source before scalar extension, with the same specified right adjoint. -/
def tensorExtensionAfterSheafificationAdjunction (b : O ⟶ O') :
    moduleSheafification O ⋙ SheafOfModules.forget (ringSheaf J O) ⋙ tensorExtension b ⊣
      restrictionAlong b ⋙ SheafOfModules.forget (ringSheaf J O) :=
  (sheafificationForgetAdjunction O).comp (tensorExtensionSheafAdjunction b)

/-- Scalar extension commutes with sheafification of the source presheaf.

The two maps are mates of the identity of the common right adjoint, using the two explicit
Hom correspondences above. The following component formulas identify the forward map with
tensoring the sheafification unit and the inverse with its universal descent. -/
@[stacks 03CZ "scalar extension and source sheafification comparison"]
def tensorExtensionSheafificationIso (b : O ⟶ O') :
    tensorExtension b ≅
      moduleSheafification O ⋙ SheafOfModules.forget (ringSheaf J O) ⋙ tensorExtension b :=
  Adjunction.leftAdjointUniq (tensorExtensionAdjunction b)
    (tensorExtensionAfterSheafificationAdjunction b)
/-- The forward comparison is scalar extension of the source sheafification unit. -/
theorem tensorExtensionSheafificationIso_hom_app (b : O ⟶ O')
    (P : PresheafOfModules.{w} (ringSheaf J O).obj) :
    (tensorExtensionSheafificationIso b).hom.app P =
      (tensorExtension b).map (moduleSheafificationUnitToVal O P) := by
  apply ((tensorExtensionAdjunction b).homEquiv _ _).injective
  rw [tensorExtensionSheafificationIso, Adjunction.homEquiv_leftAdjointUniq_hom_app,
    Adjunction.homEquiv_unit]
  change _ = (tensorExtensionAdjunction b).unit.app P ≫
    (tensorExtension b ⋙ restrictionAlong b ⋙ SheafOfModules.forget (ringSheaf J O)).map
      (moduleSheafificationUnitToVal O P)
  rw [← (tensorExtensionAdjunction b).unit.naturality (moduleSheafificationUnitToVal O P)]
  rfl

/-- The scalar-extension unit, obtained from `m ↦ 1 ⊗ m` and the sheafification unit. -/
def tensorExtensionUnit (b : O ⟶ O')
    (P : PresheafOfModules.{w} (ringSheaf J O).obj) :
    P ⟶ ((restrictionAlong b).obj ((tensorExtension b).obj P)).val :=
  (tensorExtensionAdjunction b).unit.app P

open scoped ChangeOfRings in
/-- On local sections the extension unit is the sheafification of `1 ⊗ m`. -/
theorem tensorExtensionUnit_apply (b : O ⟶ O')
    (P : PresheafOfModules.{w} (ringSheaf J O).obj) (U : Cᵒᵖ) (m : P.obj U) :
    (tensorExtensionUnit b P).app U m =
      (moduleSheafificationUnitToVal O'
        ((PresheafOfModules.SameSiteTensorExtension.functor b.hom).obj P)).app U
          ((1 : O'.obj.obj U) ⊗ₜ[O.obj.obj U, (b.hom.app U).hom] m) := by
  rfl

/-- The forward comparison carries the pointwise extension unit to the sheafified source unit. -/
theorem tensorExtensionSheafificationIso_unit_hom (b : O ⟶ O')
    (P : PresheafOfModules.{w} (ringSheaf J O).obj) :
    tensorExtensionUnit b P ≫
        ((restrictionAlong b).map ((tensorExtensionSheafificationIso b).hom.app P)).val =
      moduleSheafificationUnitToVal O P ≫
        tensorExtensionUnit b ((moduleSheafification O).obj P).val := by
  rw [tensorExtensionSheafificationIso_hom_app]
  exact ((tensorExtensionAdjunction b).unit.naturality _).symm

/-- The inverse comparison descends the original tensor unit through source sheafification
and then applies the explicit inverse tensor Hom correspondence. -/
theorem tensorExtensionSheafificationIso_inv_app (b : O ⟶ O')
    (P : PresheafOfModules.{w} (ringSheaf J O).obj) :
    (tensorExtensionSheafificationIso b).inv.app P =
      ((tensorExtensionAdjunction b).homEquiv _ _).symm
        ((((sheafificationForgetAdjunction O).homEquiv _ _).symm
          (tensorExtensionUnit b P)).val) := by
  apply ((tensorExtensionAfterSheafificationAdjunction b).homEquiv _ _).injective
  rw [tensorExtensionSheafificationIso, Adjunction.leftAdjointUniq_inv_app,
    Adjunction.homEquiv_leftAdjointUniq_hom_app]
  dsimp [tensorExtensionAfterSheafificationAdjunction]
  rw [Adjunction.comp_homEquiv]
  rw [tensorExtensionSheafAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change tensorExtensionUnit b P =
    (sheafificationForgetAdjunction O).homEquiv P
      ((restrictionAlong b).obj ((tensorExtension b).obj P))
      ((SheafOfModules.fullyFaithfulForget (ringSheaf J O)).homEquiv.symm
        ((tensorExtensionAdjunction b).homEquiv _ _
          (((tensorExtensionAdjunction b).homEquiv _ _).symm
            ((((sheafificationForgetAdjunction O).homEquiv _ _).symm
              (tensorExtensionUnit b P)).val))))
  rw [Equiv.apply_symm_apply]
  change tensorExtensionUnit b P =
    (sheafificationForgetAdjunction O).homEquiv P
      ((restrictionAlong b).obj ((tensorExtension b).obj P))
      (((sheafificationForgetAdjunction O).homEquiv _ _).symm (tensorExtensionUnit b P))
  exact (Equiv.apply_symm_apply _ _).symm

/-- The inverse comparison carries the sheafified source unit back to the original unit. -/
theorem tensorExtensionSheafificationIso_unit_inv (b : O ⟶ O')
    (P : PresheafOfModules.{w} (ringSheaf J O).obj) :
    moduleSheafificationUnitToVal O P ≫
        tensorExtensionUnit b ((moduleSheafification O).obj P).val ≫
          ((restrictionAlong b).map ((tensorExtensionSheafificationIso b).inv.app P)).val =
      tensorExtensionUnit b P := by
  rw [← Category.assoc, ← tensorExtensionSheafificationIso_unit_hom]
  change (tensorExtensionUnit b P ≫
    (restrictionAlong b ⋙ SheafOfModules.forget (ringSheaf J O)).map
      ((tensorExtensionSheafificationIso b).hom.app P)) ≫
    (restrictionAlong b ⋙ SheafOfModules.forget (ringSheaf J O)).map
      ((tensorExtensionSheafificationIso b).inv.app P) = _
  rw [Category.assoc, ← Functor.map_comp,
    (tensorExtensionSheafificationIso b).hom_inv_id_app]
  rw [(restrictionAlong b ⋙ SheafOfModules.forget (ringSheaf J O)).map_id]
  exact Category.comp_id (tensorExtensionUnit b P)

/-- Both tensor-extension presentations are natural in the source presheaf. -/
theorem tensorExtensionSheafificationIso_hom_naturality (b : O ⟶ O')
    {P Q : PresheafOfModules.{w} (ringSheaf J O).obj} (f : P ⟶ Q) :
    (tensorExtension b).map f ≫ (tensorExtensionSheafificationIso b).hom.app Q =
      (tensorExtensionSheafificationIso b).hom.app P ≫
        (tensorExtension b).map ((moduleSheafification O).map f).val :=
  (tensorExtensionSheafificationIso b).hom.naturality f

/-- The inverse tensor-extension comparison is natural in the source presheaf. -/
theorem tensorExtensionSheafificationIso_inv_naturality (b : O ⟶ O')
    {P Q : PresheafOfModules.{w} (ringSheaf J O).obj} (f : P ⟶ Q) :
    (tensorExtension b).map ((moduleSheafification O).map f).val ≫
        (tensorExtensionSheafificationIso b).inv.app Q =
      (tensorExtensionSheafificationIso b).inv.app P ≫ (tensorExtension b).map f :=
  (tensorExtensionSheafificationIso b).inv.naturality f

/-- The two explicit comparison maps compose to the identity on the first presentation. -/
@[simp]
theorem tensorExtensionSheafificationIso_hom_inv_id (b : O ⟶ O')
    (P : PresheafOfModules.{w} (ringSheaf J O).obj) :
    (tensorExtensionSheafificationIso b).hom.app P ≫
      (tensorExtensionSheafificationIso b).inv.app P = 𝟙 _ :=
  (tensorExtensionSheafificationIso b).hom_inv_id_app P

/-- The reverse composite is the identity on the sheafified-source presentation. -/
@[simp]
theorem tensorExtensionSheafificationIso_inv_hom_id (b : O ⟶ O')
    (P : PresheafOfModules.{w} (ringSheaf J O).obj) :
    (tensorExtensionSheafificationIso b).inv.app P ≫
      (tensorExtensionSheafificationIso b).hom.app P = 𝟙 _ :=
  (tensorExtensionSheafificationIso b).inv_hom_id_app P

end TensorExtension

end SheafOfModules.RingedSite.ModuleSheafification


namespace SheafOfModules.RingedSite.ModuleSheafification

section PushforwardTensor

universe c' v'

variable {C : Type c} [Category.{v} C] {D : Type c'} [Category.{v'} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf J CommRingCat.{w}} {O' : Sheaf K CommRingCat.{w}}
variable {F : C ⥤ D} [F.IsContinuous J K]
variable (φ : ringSheaf J O ⟶ (F.sheafPushforwardContinuous RingCat.{w} J K).obj
  (ringSheaf K O'))

/-- The same structure map between commutative-ring presheaves. -/
noncomputable def pushforwardCommRingMap : O.obj ⟶ F.op ⋙ O'.obj where
  app U := CommRingCat.ofHom (φ.hom.app U).hom
  naturality _ _ f := by
    apply (forget₂ CommRingCat RingCat).map_injective
    exact φ.hom.naturality f

/-- The direct-image tensor comparison, obtained by sheafifying the pointwise pure-tensor
map. It uses neither a chosen inverse nor an existence theorem for bilinear maps. -/
noncomputable def pushforwardTensorComparison
    (M N : ringedSiteModuleCategory.{c', v', w, w} K O') :
    CategoryTheory.MonoidalCategory.tensorObj
        ((SheafOfModules.pushforward φ).obj M) ((SheafOfModules.pushforward φ).obj N) ⟶
      (SheafOfModules.pushforward φ).obj (CategoryTheory.MonoidalCategory.tensorObj M N) :=
  (ModuleSheafification.tensorObjIso O _ _).hom ≫
    (moduleSheafificationHomEquiv O _ _).symm
      (PresheafOfModules.Pushforward.tensorComparison F (pushforwardCommRingMap φ) M.val N.val ≫
        (PresheafOfModules.pushforward φ.hom).map (tensorSectionComparison O' M N))

set_option maxHeartbeats 1200000 in
/-- The specified direct-image comparison is computed on pure local tensors by the
pointwise scalar-restriction comparison and the sheaf tensor section comparison. -/
theorem pushforwardTensorComparison_tensorSection
    (M N : ringedSiteModuleCategory K O') (U : Cᵒᵖ)
    (x : ((SheafOfModules.pushforward φ).obj M).val.obj U)
    (y : ((SheafOfModules.pushforward φ).obj N).val.obj U) :
    (pushforwardTensorComparison φ M N).val.app U
        (SheafOfModules.RingedSite.tensorSection O U x y) =
      SheafOfModules.RingedSite.tensorSection O' (F.op.obj U) x y := by
  let ψ := pushforwardCommRingMap φ
  have hμ :
      (PresheafOfModules.Pushforward.tensorComparison F ψ M.val N.val).app U
        (x ⊗ₜ y) =
        (show M.val.obj (F.op.obj U) from x) ⊗ₜ[O'.obj.obj (F.op.obj U)]
          (show N.val.obj (F.op.obj U) from y) := by
    change Functor.LaxMonoidal.μ (ModuleCat.restrictScalars (ψ.app U).hom)
      (M.val.obj (F.op.obj U)) (N.val.obj (F.op.obj U)) (x ⊗ₜ y) = _
    exact ModuleCat.restrictScalars_μ_tmul (ψ.app U).hom _ _ x y
  let e := ModuleSheafification.tensorObjIso O
    ((SheafOfModules.pushforward φ).obj M) ((SheafOfModules.pushforward φ).obj N)
  let ep := (SheafOfModules.forget (ringSheaf J O)).mapIso e
  have hcomp : SheafOfModules.RingedSite.tensorSectionComparison O
        ((SheafOfModules.pushforward φ).obj M)
        ((SheafOfModules.pushforward φ).obj N) ≫
        (pushforwardTensorComparison φ M N).val =
      PresheafOfModules.Pushforward.tensorComparison F ψ M.val N.val ≫
        (PresheafOfModules.pushforward φ.hom).map
          (SheafOfModules.RingedSite.tensorSectionComparison O' M N) := by
    unfold pushforwardTensorComparison
    change (_ ≫ ep.inv) ≫ (ep.hom ≫ _) = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact (moduleSheafificationHomEquiv_apply _ _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  have h := congrArg (fun f ↦ f.app U (x ⊗ₜ y)) hcomp
  change (pushforwardTensorComparison φ M N).val.app U
      (SheafOfModules.RingedSite.tensorSection O U x y) =
    (SheafOfModules.RingedSite.tensorSectionComparison O' M N).app (F.op.obj U)
      ((PresheafOfModules.Pushforward.tensorComparison F ψ M.val N.val).app U
        (x ⊗ₜ y)) at h
  rw [hμ] at h
  exact h

end PushforwardTensor

end SheafOfModules.RingedSite.ModuleSheafification
