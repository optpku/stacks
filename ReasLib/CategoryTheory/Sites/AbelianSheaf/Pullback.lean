module

public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Inverse image of abelian sheaves from inverse image of sheaves of sets

The construction uses internal commutative groups. In particular it needs neither
abelian sheafification nor abelian presheaf Kan extensions.
-/

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj Opposite

universe u v u' v' w

namespace CategoryTheory.AbelianSheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The canonical cartesian braiding on sheaves of sets, used locally to avoid
competing monoidal structures. -/
@[implicit_reducible]
def typeSheafBraided : BraidedCategory (Sheaf J (Type w)) :=
  BraidedCategory.ofCartesianMonoidalCategory

attribute [local instance] typeSheafBraided

/-- The underlying sheaf of sets of an abelian sheaf. -/
abbrev underlying : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf J (Type w) :=
  sheafCompose J (forget AddCommGrpCat.{w})

/-- An abelian sheaf, regarded as an internal commutative group of sheaves of sets.
The internal multiplication is addition in the original sheaf. -/
@[implicit_reducible]
def internalGroup (A : Sheaf J AddCommGrpCat.{w}) : GrpObj ((underlying J).obj A) :=
    { one := ⟨{ app U := ↾fun _ => (0 : A.obj.obj U)
                naturality := by intros; ext; exact (A.obj.map _).hom.map_zero.symm }⟩
      mul := ⟨{ app U := ↾fun (p : A.obj.obj U × A.obj.obj U) => p.1 + p.2
                naturality := by intros; ext p; exact (A.obj.map _).hom.map_add p.1 p.2 |>.symm }⟩
      inv := ⟨{ app U := ↾fun (x : A.obj.obj U) => -x
                naturality := by intros; ext x; exact (A.obj.map _).hom.map_neg x |>.symm }⟩
      one_mul := by ext U p; exact @zero_add (A.obj.obj U) _ p.2
      mul_one := by ext U p; exact @add_zero (A.obj.obj U) _ p.1
      mul_assoc := by ext U p; exact @add_assoc (A.obj.obj U) _ p.1.1 p.1.2 p.2
      left_inv := by ext U x; exact @neg_add_cancel (A.obj.obj U) _ x
      right_inv := by ext U x; exact @add_neg_cancel (A.obj.obj U) _ x }

/-- Commutativity of the internal addition. -/
def internalObj (A : Sheaf J AddCommGrpCat.{w}) : CommGrp (Sheaf J (Type w)) :=
  letI := internalGroup J A
  { X := (underlying J).obj A
    comm := { mul_comm := by ext U p; exact @add_comm (A.obj.obj U) _ p.2 p.1 } }

/-- A morphism of abelian sheaves gives the same map of internal groups. -/
def internalMap {A B : Sheaf J AddCommGrpCat.{w}} (f : A ⟶ B) :
    internalObj J A ⟶ internalObj J B :=
  InducedCategory.homMk (Grp.homMk'' ((underlying J).map f)
    (by ext U x; exact (f.hom.app U).hom.map_zero)
    (by ext U p; exact (f.hom.app U).hom.map_add p.1 p.2))

/-- The internal-group presentation of abelian sheaves. -/
def toInternal : Sheaf J AddCommGrpCat.{w} ⥤ CommGrp (Sheaf J (Type w)) where
  obj := internalObj J
  map := internalMap J
  map_id _ := by apply CommGrp.hom_ext; rfl
  map_comp _ _ := by apply CommGrp.hom_ext; rfl

/-- Evaluation of an internal group at a site object, using the pointwise products. -/
@[implicit_reducible]
def sectionGroupStructure (A : CommGrp (Sheaf J (Type w))) (U : Cᵒᵖ) :
    GrpObj (A.X.obj.obj U) :=
    { one := η[A.X].hom.app U
      mul := μ[A.X].hom.app U
      inv := ι[A.X].hom.app U
      one_mul := congrArg (fun f => f.hom.app U) (MonObj.one_mul A.X)
      mul_one := congrArg (fun f => f.hom.app U) (MonObj.mul_one A.X)
      mul_assoc := congrArg (fun f => f.hom.app U) (MonObj.mul_assoc A.X)
      left_inv := congrArg (fun f => f.hom.app U) (GrpObj.left_inv A.X)
      right_inv := congrArg (fun f => f.hom.app U) (GrpObj.right_inv A.X) }

/-- The internal commutativity identity evaluated on sections. -/
def sectionGroup (A : CommGrp (Sheaf J (Type w))) (U : Cᵒᵖ) : CommGrp (Type w) :=
  letI := sectionGroupStructure J A U
  { X := A.X.obj.obj U
    comm := { mul_comm := congrArg (fun f => f.hom.app U) (IsCommMonObj.mul_comm A.X) } }

/-- Restriction is a homomorphism of the evaluated internal groups. -/
def sectionGroupMap (A : CommGrp (Sheaf J (Type w))) {U V : Cᵒᵖ} (f : U ⟶ V) :
    sectionGroup J A U ⟶ sectionGroup J A V :=
  InducedCategory.homMk (Grp.homMk'' (A.X.obj.map f)
    (by
      change η[A.X].hom.app U ≫ A.X.obj.map f = η[A.X].hom.app V
      have h := η[A.X].hom.naturality f
      change (𝟙 _) ≫ _ = _ at h
      rw [Category.id_comp] at h
      exact h.symm)
    (μ[A.X].hom.naturality f).symm)

/-- Reading internal multiplication as addition gives a presheaf of abelian groups. -/
def abelianPresheaf (A : CommGrp (Sheaf J (Type w))) : Cᵒᵖ ⥤ AddCommGrpCat.{w} :=
  { obj := sectionGroup J A
    map := sectionGroupMap J A
    map_id _ := by apply CommGrp.hom_ext; exact A.X.obj.map_id _
    map_comp _ _ := by apply CommGrp.hom_ext; exact A.X.obj.map_comp _ _ } ⋙
    commGrpTypeEquivalenceCommGrp.functor ⋙ CommGrpCat.toAddCommGrp

/-- The internal group has the original underlying sheaf of sets. -/
theorem abelianPresheaf_isSheaf (A : CommGrp (Sheaf J (Type w))) :
    Presheaf.IsSheaf J (abelianPresheaf J A) := by
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{w})
  exact A.X.property

/-- An internal commutative group gives an abelian sheaf with the specified operations. -/
def abelianObj (A : CommGrp (Sheaf J (Type w))) : Sheaf J AddCommGrpCat.{w} :=
  ⟨abelianPresheaf J A, abelianPresheaf_isSheaf J A⟩

/-- An internal group homomorphism gives a morphism of abelian sheaves. -/
def abelianMap {A B : CommGrp (Sheaf J (Type w))} (f : A ⟶ B) :
    abelianObj J A ⟶ abelianObj J B :=
  ⟨{ app U := CommGrpCat.toAddCommGrp.map
        (commGrpTypeEquivalenceCommGrp.functor.map
          (InducedCategory.homMk (Grp.homMk'' (f.hom.hom.hom.hom.app U)
            (congrArg (fun k => k.hom.app U) (IsMonHom.one_hom f.hom.hom.hom))
            (congrArg (fun k => k.hom.app U) (IsMonHom.mul_hom f.hom.hom.hom)))))
     naturality U V g := by
       ext x
       exact ConcreteCategory.congr_hom (f.hom.hom.hom.hom.naturality g) x }⟩

/-- Reading the operations of an internal group as an abelian sheaf. -/
def fromInternal : CommGrp (Sheaf J (Type w)) ⥤ Sheaf J AddCommGrpCat.{w} where
  obj := abelianObj J
  map := abelianMap J
  map_id A := by ext U x <;> rfl
  map_comp f g := by ext U x <;> rfl

/-- The native and internal presentations of abelian sheaves are equivalent.
Both comparison maps are the identity on sections. -/
def internalEquivalence : Sheaf J AddCommGrpCat.{w} ≌ CommGrp (Sheaf J (Type w)) where
  functor := toInternal J
  inverse := fromInternal J
  unitIso := NatIso.ofComponents (fun A =>
    { hom := ⟨{ app := fun U => AddCommGrpCat.ofHom { toFun := fun x => x, map_zero' := rfl, map_add' := fun _ _ => rfl }, naturality := by intros; rfl }⟩
      inv := ⟨{ app := fun U => AddCommGrpCat.ofHom { toFun := fun x => x, map_zero' := rfl, map_add' := fun _ _ => rfl }, naturality := by intros; rfl }⟩
      hom_inv_id := by ext U x <;> rfl
      inv_hom_id := by ext U x <;> rfl }) (by intros; rfl)
  counitIso := NatIso.ofComponents (fun A =>
    CommGrp.mkIso (Iso.refl _) (by ext U x <;> rfl) (by ext U p; rfl))
    (by intros; apply CommGrp.hom_ext; rfl)
  functor_unitIso_comp A := by apply CommGrp.hom_ext; rfl

variable {D : Type u'} [Category.{v'} D] (K : GrothendieckTopology D)


/-- A finite-product-preserving functor of sheaves of sets acts on abelian sheaves
by applying the functor to the internal zero, inverse, and addition maps. -/
def map (L : Sheaf J (Type w) ⥤ Sheaf K (Type w)) [L.Braided] :
    Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w} :=
  toInternal J ⋙ L.mapCommGrp ⋙ fromInternal K

/-- Forgetting the lifted abelian functor recovers the specified functor on
underlying sheaves of sets, on both objects and morphisms. -/
def mapUnderlyingIso (L : Sheaf J (Type w) ⥤ Sheaf K (Type w)) [L.Braided] :
    map J K L ⋙ underlying K ≅ underlying J ⋙ L :=
  Iso.refl _

/-- The actual adjunction on internal groups transports to native abelian sheaves. -/
def mapAdjunction
    {L : Sheaf J (Type w) ⥤ Sheaf K (Type w)}
    {R : Sheaf K (Type w) ⥤ Sheaf J (Type w)}
    [L.Braided] [R.Braided] (a : L ⊣ R) :
    map J K L ⊣ map K J R :=
  (((internalEquivalence J).toAdjunction.comp a.mapCommGrp).comp
    (internalEquivalence K).symm.toAdjunction).ofNatIsoLeft (Functor.associator _ _ _)

/-- Continuous direct image is strictly compatible with the pointwise finite products.
This explicit structure keeps its lift on internal groups equal on sections to
continuous direct image of native abelian sheaves. -/
@[implicit_reducible]
def pushforwardBraided (F : C ⥤ D) [F.IsContinuous J K] :
    (F.sheafPushforwardContinuous (Type w) J K).Braided where
  ε := 𝟙 _
  «μ» _ _ := 𝟙 _
  «η» := 𝟙 _
  «δ» _ _ := 𝟙 _
  μ_natural_left := by intros; ext U x <;> rfl
  μ_natural_right := by intros; ext U x <;> rfl
  associativity := by intros; ext U x <;> rfl
  left_unitality := by intros; ext U x <;> rfl
  right_unitality := by intros; ext U x <;> rfl
  δ_natural_left := by intros; ext U x <;> rfl
  δ_natural_right := by intros; ext U x <;> rfl
  oplax_associativity := by intros; ext U x <;> rfl
  oplax_left_unitality := by intros; ext U x <;> rfl
  oplax_right_unitality := by intros; ext U x <;> rfl
  braided := by intros; ext U x <;> rfl

/-- The lifted direct image is the usual continuous direct image of abelian sheaves.
The comparison and its inverse are identity maps on sections. -/
def mapPushforwardIso (F : C ⥤ D) [F.IsContinuous J K] :
    letI := pushforwardBraided J K F
    map K J (F.sheafPushforwardContinuous (Type w) J K) ≅
      F.sheafPushforwardContinuous AddCommGrpCat.{w} J K := by
  letI := pushforwardBraided J K F
  exact NatIso.ofComponents (fun A =>
    { hom := ⟨{ app := fun U => AddCommGrpCat.ofHom { toFun := fun x => x, map_zero' := rfl, map_add' := fun _ _ => rfl }, naturality := by intros; rfl }⟩
      inv := ⟨{ app := fun U => AddCommGrpCat.ofHom { toFun := fun x => x, map_zero' := rfl, map_add' := fun _ _ => rfl }, naturality := by intros; rfl }⟩
      hom_inv_id := by ext U x <;> rfl
      inv_hom_id := by ext U x <;> rfl }) (by intros; rfl)

/-- Inverse image of abelian sheaves obtained from the left-exact inverse image
of sheaves of sets, without any abelian sheafification or Kan hypothesis. -/
def pullback (F : C ⥤ D) [F.IsContinuous J K]
    [(F.sheafPushforwardContinuous (Type w) J K).IsRightAdjoint]
    [PreservesFiniteLimits (F.sheafPullback (Type w) J K)] :
    Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w} :=
  letI := Functor.Braided.ofChosenFiniteProducts (F.sheafPullback (Type w) J K)
  map J K (F.sheafPullback (Type w) J K)

/-- The constructed inverse image has the expected underlying Type inverse image. -/
def pullbackUnderlyingIso (F : C ⥤ D) [F.IsContinuous J K]
    [(F.sheafPushforwardContinuous (Type w) J K).IsRightAdjoint]
    [PreservesFiniteLimits (F.sheafPullback (Type w) J K)] :
    pullback J K F ⋙ underlying K ≅ underlying J ⋙ F.sheafPullback (Type w) J K :=
  letI := Functor.Braided.ofChosenFiniteProducts (F.sheafPullback (Type w) J K)
  mapUnderlyingIso J K (F.sheafPullback (Type w) J K)

/-- The abelian inverse image is left adjoint to continuous direct image.
The unit and counit come from the given Type adjunction and the internal-group
adjunction, with explicit identity comparisons on sections. -/
def pullbackAdjunction (F : C ⥤ D) [F.IsContinuous J K]
    [(F.sheafPushforwardContinuous (Type w) J K).IsRightAdjoint]
    [PreservesFiniteLimits (F.sheafPullback (Type w) J K)] :
    pullback J K F ⊣ F.sheafPushforwardContinuous AddCommGrpCat.{w} J K := by
  letI := Functor.Braided.ofChosenFiniteProducts (F.sheafPullback (Type w) J K)
  letI := pushforwardBraided J K F
  exact (mapAdjunction J K (F.sheafAdjunctionContinuous (Type w) J K)).ofNatIsoRight
    (mapPushforwardIso J K F)

end CategoryTheory.AbelianSheaf
