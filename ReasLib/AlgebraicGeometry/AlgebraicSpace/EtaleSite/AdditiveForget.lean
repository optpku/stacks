module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AdditiveAdjunction
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The additive structure on geometric inverse image

The geometric inverse image transports the actual zero, negation and addition
maps of an additive sheaf through its canonical finite-product comparisons.
The resulting adjunction compares with the small-chart additive construction.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.EtaleAdditive.ForgetComparison
variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- Forget only the additive structure, retaining the original section types. -/
abbrev forgetAdd (X : AlgebraicSpace S) :=
  sheafCompose (smallEtaleTopology X) (forget AddCommGrpCat.{u})

/-- The zero of the original additive sheaf, as a map of type-valued sheaves. -/
def zero (A : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u}) :
    𝟙_ (Sheaf (smallEtaleTopology Y) (Type u)) ⟶ (forgetAdd Y).obj A :=
  ⟨{ app := fun U ↦ TypeCat.ofHom (fun _ ↦ (0 : A.obj.obj U))
     naturality := by
       intro U V g
       ext x
       exact (A.obj.map g).hom.map_zero.symm }⟩

/-- The original negation map of the additive sheaf. -/
def neg (A : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u}) :
    (forgetAdd Y).obj A ⟶ (forgetAdd Y).obj A :=
  ⟨{ app := fun U ↦ TypeCat.ofHom (fun (x : A.obj.obj U) ↦ -x)
     naturality := by
       intro U V g
       ext x
       exact ((A.obj.map g).hom.map_neg x).symm }⟩

/-- The original addition map of the additive sheaf. -/
def add (A : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u}) :
    (forgetAdd Y).obj A ⊗ (forgetAdd Y).obj A ⟶ (forgetAdd Y).obj A :=
  ⟨{ app := fun U ↦ TypeCat.ofHom (fun (x : A.obj.obj U × A.obj.obj U) ↦ x.1 + x.2)
     naturality := by
       intro U V g
       ext x
       exact ((A.obj.map g).hom.map_add x.1 x.2).symm }⟩

/-- The monoidal data is the existing finite-product comparison for geometric inverse image. -/
@[implicit_reducible]
def geometricMonoidal (f : X ⟶ Y) : (EtaleTopos.inverseImage f).Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts (EtaleTopos.inverseImage f)

/-- The geometric inverse-image carrier is kept without a change of type. -/
abbrev carrier (f : X ⟶ Y) (A : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u}) :=
  (EtaleTopos.inverseImage f).obj ((forgetAdd Y).obj A)

/-- Transport the original zero through the canonical terminal-object comparison. -/
def zeroImage (f : X ⟶ Y) (A : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u}) :
    𝟙_ (Sheaf (smallEtaleTopology X) (Type u)) ⟶ carrier f A := by
  -- Local instance justification (defeq pin): fix the canonical finite-product comparison data used to transport zero.
  letI := geometricMonoidal f
  exact Functor.LaxMonoidal.ε (EtaleTopos.inverseImage f) ≫ (EtaleTopos.inverseImage f).map (zero A)

/-- Negation is the geometric image of the original negation map. -/
def negImage (f : X ⟶ Y) (A : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u}) :
    carrier f A ⟶ carrier f A := (EtaleTopos.inverseImage f).map (neg A)

/-- Addition is the geometric image of addition after the canonical product comparison. -/
def addImage (f : X ⟶ Y) (A : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u}) :
    carrier f A ⊗ carrier f A ⟶ carrier f A := by
  -- Local instance justification (defeq pin): fix the same canonical product comparison when transporting addition.
  letI := geometricMonoidal f
  exact Functor.LaxMonoidal.μ (EtaleTopos.inverseImage f) _ _ ≫ (EtaleTopos.inverseImage f).map (add A)

/-- The transported addition is natural in the original additive sheaf. -/
theorem addImage_naturality (f : X ⟶ Y)
    {A B : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u}} (g : A ⟶ B) :
    ((EtaleTopos.inverseImage f).map ((forgetAdd Y).map g) ⊗ₘ
      (EtaleTopos.inverseImage f).map ((forgetAdd Y).map g)) ≫ addImage f B =
      addImage f A ≫ (EtaleTopos.inverseImage f).map ((forgetAdd Y).map g) := by
  letI := geometricMonoidal f
  have hg : ((forgetAdd Y).map g ⊗ₘ (forgetAdd Y).map g) ≫ add B =
      add A ≫ (forgetAdd Y).map g := by
    ext U x
    exact ((g.hom.app U).hom.map_add x.1 x.2).symm
  dsimp only [addImage]
  rw [← Category.assoc, Functor.LaxMonoidal.μ_natural, Category.assoc,
    ← Functor.map_comp, hg, Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Finite-product transport preserves the group equations on every section type. -/
theorem image_group_laws (f : X ⟶ Y)
    (A : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})
    (U : (smallEtaleSite X)ᵒᵖ) :
    (∀ x y z : (carrier f A).obj.obj U,
      (addImage f A).hom.app U ((addImage f A).hom.app U (x, y), z) =
        (addImage f A).hom.app U (x, (addImage f A).hom.app U (y, z))) ∧
    (∀ x : (carrier f A).obj.obj U,
      (addImage f A).hom.app U ((zeroImage f A).hom.app U PUnit.unit, x) = x) ∧
    (∀ x : (carrier f A).obj.obj U,
      (addImage f A).hom.app U ((negImage f A).hom.app U x, x) =
        (zeroImage f A).hom.app U PUnit.unit) ∧
    (∀ x y : (carrier f A).obj.obj U,
      (addImage f A).hom.app U (x, y) = (addImage f A).hom.app U (y, x)) := by
  -- Interpret the specified additive operations as an internal group, without changing them.
  letI originalGroup : GrpObj ((forgetAdd Y).obj A) :=
    { one := zero A
      mul := add A
      inv := neg A
      one_mul := by
        ext V x
        exact zero_add (M := A.obj.obj V) x.2
      mul_one := by
        ext V x
        exact add_zero (M := A.obj.obj V) x.1
      mul_assoc := by
        ext V x
        exact add_assoc (G := A.obj.obj V) x.1.1 x.1.2 x.2
      left_inv := by
        ext V x
        exact neg_add_cancel (G := A.obj.obj V) x
      right_inv := by
        ext V x
        exact add_neg_cancel (G := A.obj.obj V) x }
  letI originalMon : MonObj ((forgetAdd Y).obj A) := originalGroup.toMonObj
  let F : Sheaf (smallEtaleTopology Y) (Type u) ⥤
      Sheaf (smallEtaleTopology X) (Type u) := EtaleTopos.inverseImage f
  letI imageMonoidal : F.Monoidal := geometricMonoidal f
  letI imageGroup : GrpObj (carrier f A) :=
    @Functor.grpObjObj (Sheaf (smallEtaleTopology Y) (Type u)) _ _
      (Sheaf (smallEtaleTopology X) (Type u)) _ _ F imageMonoidal
      ((forgetAdd Y).obj A) originalGroup
  letI imageMon : MonObj (carrier f A) := imageGroup.toMonObj
  have hcomm : CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.snd ((forgetAdd Y).obj A) ((forgetAdd Y).obj A))
      (CartesianMonoidalCategory.fst ((forgetAdd Y).obj A) ((forgetAdd Y).obj A)) ≫
        add A = add A := by
    ext V x
    exact add_comm (G := A.obj.obj V) x.2 x.1
  have hswap : CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.snd (carrier f A) (carrier f A))
      (CartesianMonoidalCategory.fst (carrier f A) (carrier f A)) ≫
        Functor.LaxMonoidal.μ F ((forgetAdd Y).obj A) ((forgetAdd Y).obj A) =
      Functor.LaxMonoidal.μ F ((forgetAdd Y).obj A) ((forgetAdd Y).obj A) ≫
        F.map (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.snd ((forgetAdd Y).obj A) ((forgetAdd Y).obj A))
          (CartesianMonoidalCategory.fst ((forgetAdd Y).obj A) ((forgetAdd Y).obj A))) := by
    apply (cancel_mono (Functor.OplaxMonoidal.δ F ((forgetAdd Y).obj A) ((forgetAdd Y).obj A))).1
    apply CartesianMonoidalCategory.hom_ext <;> simp [carrier, F]
  have hcommImage : CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.snd (carrier f A) (carrier f A))
      (CartesianMonoidalCategory.fst (carrier f A) (carrier f A)) ≫
        addImage f A = addImage f A := by
    change _ ≫ (Functor.LaxMonoidal.μ F _ _ ≫ F.map (add A)) =
      Functor.LaxMonoidal.μ F _ _ ≫ F.map (add A)
    rw [← Category.assoc, hswap, Category.assoc, ← F.map_comp, hcomm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (congrArg (fun k ↦ k.hom.app U) (MonObj.mul_assoc (carrier f A))) ((x, y), z)
  · intro x
    exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (congrArg (fun k ↦ k.hom.app U) (MonObj.one_mul (carrier f A))) (PUnit.unit, x)
  · intro x
    exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (congrArg (fun k ↦ k.hom.app U) (GrpObj.left_inv (carrier f A))) x
  · intro x y
    exact (ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (congrArg (fun k ↦ k.hom.app U) hcommImage) (x, y)).symm

/-- The section group uses those exact transported operations and the standard iterated sums. -/
@[implicit_reducible]
def sectionGroup (f : X ⟶ Y) (A : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})
    (U : (smallEtaleSite X)ᵒᵖ) : AddCommGroup ((carrier f A).obj.obj U) :=
  { @AddGroup.ofLeftAxioms ((carrier f A).obj.obj U)
      ⟨fun x y ↦ (addImage f A).hom.app U (x, y)⟩
      ⟨fun x ↦ (negImage f A).hom.app U x⟩
      ⟨(zeroImage f A).hom.app U PUnit.unit⟩
      (image_group_laws f A U).1 (image_group_laws f A U).2.1
      (image_group_laws f A U).2.2.1 with
    add_comm := (image_group_laws f A U).2.2.2 }

/-- The additive presheaf retains the geometric section types and restriction functions. -/
def presheaf (f : X ⟶ Y) (A : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u}) :
    (smallEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := @AddCommGrpCat.of ((carrier f A).obj.obj U) (sectionGroup f A U)
  map {U V} g := @AddCommGrpCat.ofHom ((carrier f A).obj.obj U) ((carrier f A).obj.obj V)
    (sectionGroup f A U) (sectionGroup f A V)
    (@AddMonoidHom.mk' ((carrier f A).obj.obj U) ((carrier f A).obj.obj V)
      (sectionGroup f A V).toAddGroup (sectionGroup f A U).toAddZeroClass
      ((carrier f A).obj.map g) (by
        intro x y
        exact (ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) ((addImage f A).hom.naturality g) (x, y)).symm))
  map_id U := by
    apply (forget AddCommGrpCat.{u}).map_injective
    exact (carrier f A).obj.map_id U
  map_comp g h := by
    apply (forget AddCommGrpCat.{u}).map_injective
    exact (carrier f A).obj.map_comp g h

/-- The additive lift is a sheaf because its underlying geometric carrier is a sheaf. -/
def sheaf (f : X ⟶ Y) (A : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u}) :
    Sheaf (smallEtaleTopology X) AddCommGrpCat.{u} :=
  ⟨presheaf f A, by
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u})
    exact (carrier f A).property⟩

/-- The lifted functor acts on maps by the original geometric inverse-image map. -/
def inverseImage (f : X ⟶ Y) :
    Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u} ⥤ Sheaf (smallEtaleTopology X) AddCommGrpCat.{u} where
  obj := sheaf f
  map {A B} g :=
    ⟨{ app := fun U ↦
        @AddCommGrpCat.ofHom ((carrier f A).obj.obj U) ((carrier f B).obj.obj U)
          (sectionGroup f A U) (sectionGroup f B U)
          (@AddMonoidHom.mk' ((carrier f A).obj.obj U) ((carrier f B).obj.obj U)
            (sectionGroup f B U).toAddGroup (sectionGroup f A U).toAddZeroClass
            (((EtaleTopos.inverseImage f).map ((forgetAdd Y).map g)).hom.app U) (by
              intro x y
              exact (ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
                (congrArg (fun k ↦ k.hom.app U) (addImage_naturality f g)) (x, y)).symm))
       naturality := by
         intro U V k
         ext x
         exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) (((EtaleTopos.inverseImage f).map ((forgetAdd Y).map g)).hom.naturality k) x }⟩
  map_id A := by
    ext U x
    exact congrArg (fun k : carrier f A ⟶ carrier f A ↦ k.hom.app U x)
      ((EtaleTopos.inverseImage f).map_id ((forgetAdd Y).obj A))
  map_comp {A B C} g h := by
    ext U x
    exact congrArg (fun k : carrier f A ⟶ carrier f C ↦ k.hom.app U x)
      ((EtaleTopos.inverseImage f).map_comp ((forgetAdd Y).map g) ((forgetAdd Y).map h))

/-- Forgetting the lifted additive structure is definitionally geometric inverse image. -/
def forgetIso (f : X ⟶ Y) :
    inverseImage f ⋙ forgetAdd X ≅ forgetAdd Y ⋙ EtaleTopos.inverseImage f := Iso.refl _

/-- Equip a specified type-valued sheaf map with its additive-homomorphism law. -/
def homOfUnderlying {A B : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}}
    (h : (forgetAdd X).obj A ⟶ (forgetAdd X).obj B)
    (hadd : ∀ U (x y : A.obj.obj U), h.hom.app U (x + y) =
      @Add.add (B.obj.obj U) inferInstance (h.hom.app U x) (h.hom.app U y)) : A ⟶ B :=
  ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk' (h.hom.app U) (hadd U))
     naturality := by
       intro U V g
       ext x
       exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) (h.hom.naturality g) x }⟩

/-- The Hom equivalence is geometric transposition followed by the actual direct-image comparison. -/
def underlyingHomEquiv (f : X ⟶ Y)
    (A : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})
    (B : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) :
    (carrier f A ⟶ (forgetAdd X).obj B) ≃
      ((forgetAdd Y).obj A ⟶ (forgetAdd Y).obj ((EtaleAdditive.directImage f).obj B)) :=
  ((EtaleTopos.adjunction f).homEquiv _ _).trans
    ((EtaleAdditive.directImageForgetIso f).app B).symm.homToEquiv

section Additivity
open CartesianMonoidalCategory

set_option backward.isDefEq.respectTransparency false in
/-- Finite-product transposition identifies the two multiplication-compatibility diagrams. -/
theorem transpose_mul_iff
    {C D : Type*} [Category* C] [Category* D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    (F : C ⥤ D) (G : D ⥤ C) [F.Monoidal] [G.Monoidal] (adj : F ⊣ G)
    {A : C} {B : D} (a : A ⊗ A ⟶ A) (b : B ⊗ B ⟶ B) (h : F.obj A ⟶ B) :
    (h ⊗ₘ h) ≫ b = (Functor.LaxMonoidal.μ F A A ≫ F.map a) ≫ h ↔
      ((adj.homEquiv A B h) ⊗ₘ (adj.homEquiv A B h)) ≫
        (Functor.LaxMonoidal.μ G B B ≫ G.map b) = a ≫ adj.homEquiv A B h := by
  let k := adj.homEquiv A B h
  let t : F.obj (A ⊗ A) ⟶ B ⊗ B :=
    lift (F.map (fst A A) ≫ h) (F.map (snd A A) ≫ h)
  have ht : Functor.LaxMonoidal.μ F A A ≫ t = h ⊗ₘ h := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [t]
  have hk : adj.homEquiv (A ⊗ A) (B ⊗ B) t =
      (k ⊗ₘ k) ≫ Functor.LaxMonoidal.μ G B B := by
    apply (cancel_mono (Functor.OplaxMonoidal.δ G B B)).1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, Functor.OplaxMonoidal.δ_fst,
        Functor.Monoidal.μ_fst, tensorHom_fst]
      rw [← adj.homEquiv_naturality_right, lift_fst,
        adj.homEquiv_naturality_left]
    · simp only [Category.assoc, Functor.OplaxMonoidal.δ_snd,
        Functor.Monoidal.μ_snd, tensorHom_snd]
      rw [← adj.homEquiv_naturality_right, lift_snd,
        adj.homEquiv_naturality_left]
  have he : F.map a ≫ h = t ≫ b ↔
      a ≫ k = (k ⊗ₘ k) ≫ (Functor.LaxMonoidal.μ G B B ≫ G.map b) := by
    constructor
    · intro eq
      have eq' := congrArg (adj.homEquiv (A ⊗ A) B) eq
      simpa only [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right,
        hk, Category.assoc] using eq'
    · intro eq
      apply (adj.homEquiv (A ⊗ A) B).injective
      simpa only [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right,
        hk, Category.assoc] using eq
  rw [← eq_comm (a := a ≫ k), ← he]
  rw [← cancel_epi (Functor.LaxMonoidal.μ F A A)]
  rw [← Category.assoc (Functor.LaxMonoidal.μ F A A) t b, ht]
  simp only [Category.assoc, eq_comm]

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting addition preserves finite products, as can be checked on presheaves. -/
theorem forgetAdd_preservesFiniteProducts (X : AlgebraicSpace S) :
    PreservesFiniteProducts (forgetAdd X) := by
  haveI : PreservesFiniteLimits
      (forgetAdd X ⋙ sheafToPresheaf (smallEtaleTopology X) (Type u)) := by
    change PreservesFiniteLimits
      (sheafToPresheaf (smallEtaleTopology X) AddCommGrpCat.{u} ⋙
        (Functor.whiskeringRight _ _ _).obj (forget AddCommGrpCat.{u}))
    infer_instance
  exact preservesFiniteProducts_of_reflects_of_preserves (forgetAdd X)
    (sheafToPresheaf (smallEtaleTopology X) (Type u))

set_option backward.isDefEq.respectTransparency false in
/-- The sum of the additive product projections induces the original addition map. -/
theorem forgetAdd_addition
    [CartesianMonoidalCategory (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})]
    [(forgetAdd X).Monoidal]
    (A : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) :
    Functor.LaxMonoidal.μ (forgetAdd X) A A ≫
      (forgetAdd X).map (fst A A + snd A A) = add A := by
  have hs : (forgetAdd X).map (fst A A + snd A A) =
      lift ((forgetAdd X).map (fst A A)) ((forgetAdd X).map (snd A A)) ≫ add A := by
    ext U x
    rfl
  rw [hs, ← Category.assoc, comp_lift]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The actual coefficient-forgetful direct-image comparison preserves addition. -/
theorem directImageForgetIso_add (f : X ⟶ Y)
    (B : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})
    [(EtaleTopos.directImage f).Monoidal] :
    ((EtaleAdditive.directImageForgetIso f).hom.app B ⊗ₘ
      (EtaleAdditive.directImageForgetIso f).hom.app B) ≫
      (Functor.LaxMonoidal.μ (EtaleTopos.directImage f) _ _ ≫
        (EtaleTopos.directImage f).map (add B)) =
      add ((EtaleAdditive.directImage f).obj B) ≫
        (EtaleAdditive.directImageForgetIso f).hom.app B := by
  letI := CartesianMonoidalCategory.ofHasFiniteProducts
    (C := Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})
  letI := CartesianMonoidalCategory.ofHasFiniteProducts
    (C := Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})
  let R := EtaleAdditive.directImage f
  let G := EtaleTopos.directImage f
  letI := (EtaleAdditive.adjunction f).isRightAdjoint
  letI : R.Additive := Functor.additive_of_preserves_binary_products R
  letI : R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts R
  letI := forgetAdd_preservesFiniteProducts X
  letI := forgetAdd_preservesFiniteProducts Y
  letI : (forgetAdd X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  letI : (forgetAdd Y).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let α : R ⋙ forgetAdd Y ≅ forgetAdd X ⋙ G := EtaleAdditive.directImageForgetIso f
  have hR : Functor.LaxMonoidal.μ R B B ≫ R.map (fst B B + snd B B) =
      fst (R.obj B) (R.obj B) + snd (R.obj B) (R.obj B) := by
    rw [Functor.map_add, Preadditive.comp_add, Functor.Monoidal.μ_fst,
      Functor.Monoidal.μ_snd]
  have hH : Functor.LaxMonoidal.μ (R ⋙ forgetAdd Y) B B ≫
      (R ⋙ forgetAdd Y).map (fst B B + snd B B) = add (R.obj B) := by
    rw [Functor.Monoidal.μ_comp]
    simp only [Functor.comp_map, Category.assoc,
      ← Functor.map_comp, hR]
    exact forgetAdd_addition _
  have hK : Functor.LaxMonoidal.μ (forgetAdd X ⋙ G) B B ≫
      (forgetAdd X ⋙ G).map (fst B B + snd B B) =
      Functor.LaxMonoidal.μ G _ _ ≫ G.map (add B) := by
    rw [Functor.Monoidal.μ_comp]
    simp only [Functor.comp_map, Category.assoc,
      ← Functor.map_comp, forgetAdd_addition]
  change (α.hom.app B ⊗ₘ α.hom.app B) ≫ _ = _ ≫ α.hom.app B
  rw [← hK, ← Category.assoc, ← NatTrans.IsMonoidal.tensor,
    Category.assoc, ← α.hom.naturality, ← Category.assoc, hH]

set_option backward.isDefEq.respectTransparency false in
/-- The fixed geometric Hom equivalence preserves and reflects addition compatibility. -/
theorem underlyingHomEquiv_add_iff (f : X ⟶ Y)
    (A : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})
    (B : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})
    (h : carrier f A ⟶ (forgetAdd X).obj B) :
    (h ⊗ₘ h) ≫ add B = addImage f A ≫ h ↔
      ((underlyingHomEquiv f A B h) ⊗ₘ (underlyingHomEquiv f A B h)) ≫
        add ((EtaleAdditive.directImage f).obj B) = add A ≫ underlyingHomEquiv f A B h := by
  letI := geometricMonoidal f
  letI := (EtaleTopos.adjunction f).isRightAdjoint
  letI := Functor.Monoidal.ofChosenFiniteProducts (EtaleTopos.directImage f)
  let k := underlyingHomEquiv f A B h
  let e := (EtaleAdditive.directImageForgetIso f).app B
  have hk : (EtaleTopos.adjunction f).homEquiv _ _ h = k ≫ e.hom := by
    change _ = (_ ≫ e.inv) ≫ e.hom
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  have he := transpose_mul_iff (EtaleTopos.inverseImage f)
    (EtaleTopos.directImage f) (EtaleTopos.adjunction f) (add A) (add B) h
  change (h ⊗ₘ h) ≫ add B = addImage f A ≫ h ↔ _ at he
  rw [hk] at he
  have hb := directImageForgetIso_add f B
  change (e.hom ⊗ₘ e.hom) ≫ _ = _ ≫ e.hom at hb
  have hc : (k ⊗ₘ k) ≫ add ((EtaleAdditive.directImage f).obj B) = add A ≫ k ↔
      ((k ≫ e.hom) ⊗ₘ (k ≫ e.hom)) ≫
        (Functor.LaxMonoidal.μ (EtaleTopos.directImage f) _ _ ≫
          (EtaleTopos.directImage f).map (add B)) = add A ≫ (k ≫ e.hom) := by
    rw [← tensorHom_comp_tensorHom, Category.assoc, hb,
      ← Category.assoc, ← Category.assoc, cancel_mono]
  exact he.trans hc.symm

end Additivity

set_option backward.isDefEq.respectTransparency false in
/-- The two additive transposes use those exact geometric functions. -/
def homEquiv (f : X ⟶ Y)
    (A : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})
    (B : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) :
    ((inverseImage f).obj A ⟶ B) ≃ (A ⟶ (EtaleAdditive.directImage f).obj B) where
  toFun h := homOfUnderlying (underlyingHomEquiv f A B ((forgetAdd X).map h)) (by
    have hh : (((forgetAdd X).map h) ⊗ₘ ((forgetAdd X).map h)) ≫ add B =
        addImage f A ≫ (forgetAdd X).map h := by
      ext U x
      exact ((h.hom.app U).hom.map_add x.1 x.2).symm
    have hk := (underlyingHomEquiv_add_iff f A B _).mp hh
    intro U x y
    exact (ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (congrArg (fun k ↦ k.hom.app U) hk) (x, y)).symm)
  invFun g := homOfUnderlying ((underlyingHomEquiv f A B).symm ((forgetAdd Y).map g)) (by
    have hg : (((forgetAdd Y).map g) ⊗ₘ ((forgetAdd Y).map g)) ≫
        add ((EtaleAdditive.directImage f).obj B) = add A ≫ (forgetAdd Y).map g := by
      ext U x
      exact ((g.hom.app U).hom.map_add x.1 x.2).symm
    have hh := (underlyingHomEquiv_add_iff f A B
      ((underlyingHomEquiv f A B).symm ((forgetAdd Y).map g))).mpr
        (by simpa only [Equiv.apply_symm_apply] using hg)
    intro U x y
    exact (ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (congrArg (fun k ↦ k.hom.app U) hh) (x, y)).symm)
  left_inv h := by
    apply (forgetAdd X).map_injective
    exact (underlyingHomEquiv f A B).symm_apply_apply ((forgetAdd X).map h)
  right_inv g := by
    apply (forgetAdd Y).map_injective
    exact (underlyingHomEquiv f A B).apply_symm_apply ((forgetAdd Y).map g)

/-- Naturality of the actual geometric transpose maps provides the adjunction. -/
def adjunctionCore (f : X ⟶ Y) :
    Adjunction.CoreHomEquiv (inverseImage f) (EtaleAdditive.directImage f) where
  homEquiv := homEquiv f
  homEquiv_naturality_left_symm := by
    intro A' A B g h
    apply (forgetAdd X).map_injective
    change ((EtaleTopos.adjunction f).homEquiv _ _).symm
        ((forgetAdd Y).map (g ≫ h) ≫ (EtaleAdditive.directImageForgetIso f).hom.app B) =
      (EtaleTopos.inverseImage f).map ((forgetAdd Y).map g) ≫
        ((EtaleTopos.adjunction f).homEquiv _ _).symm
          ((forgetAdd Y).map h ≫ (EtaleAdditive.directImageForgetIso f).hom.app B)
    rw [Functor.map_comp, Category.assoc,
      Adjunction.homEquiv_naturality_left_symm]
  homEquiv_naturality_right := by
    intro A B B' h g
    apply (forgetAdd Y).map_injective
    change (EtaleTopos.adjunction f).homEquiv _ _ ((forgetAdd X).map (h ≫ g)) ≫
        (EtaleAdditive.directImageForgetIso f).inv.app B' =
      ((EtaleTopos.adjunction f).homEquiv _ _ ((forgetAdd X).map h) ≫
        (EtaleAdditive.directImageForgetIso f).inv.app B) ≫
          (forgetAdd Y).map ((EtaleAdditive.directImage f).map g)
    rw [Functor.map_comp]
    erw [Adjunction.homEquiv_naturality_right]
    rw [Category.assoc, Category.assoc]
    exact congrArg ((EtaleTopos.adjunction f).homEquiv _ _ ((forgetAdd X).map h) ≫ ·)
      ((EtaleAdditive.directImageForgetIso f).inv.naturality g)

/-- The lifted additive inverse image carries the actual unit and counit from its Hom maps. -/
def adjunction (f : X ⟶ Y) : inverseImage f ⊣ EtaleAdditive.directImage f :=
  Adjunction.mkOfHomEquiv (adjunctionCore f)

/-- Uniqueness of left adjoints compares the lifted operations with small-chart Kan/sheafification. -/
def comparison (f : X ⟶ Y) : inverseImage f ≅ EtaleAdditive.inverseImage f :=
  Adjunction.leftAdjointUniq (adjunction f) (EtaleAdditive.adjunction f)

/-- Both arrows of the forgetful comparison are supplied by the explicit adjunction comparison. -/
def underlyingIso (f : X ⟶ Y) :
    forgetAdd Y ⋙ EtaleTopos.inverseImage f ≅ EtaleAdditive.inverseImage f ⋙ forgetAdd X :=
  (forgetIso f).symm ≪≫ Functor.isoWhiskerRight (comparison f) (forgetAdd X)

/-- Forgetting the lifted adjunct gives exactly geometric transposition and the fixed comparison. -/
theorem adjunction_homEquiv_underlying (f : X ⟶ Y)
    (A : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})
    (B : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})
    (h : (inverseImage f).obj A ⟶ B) :
    (forgetAdd Y).map ((adjunction f).homEquiv A B h) =
      (EtaleTopos.adjunction f).homEquiv _ _ ((forgetAdd X).map h) ≫
        (EtaleAdditive.directImageForgetIso f).inv.app B := by
  simp only [adjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The forward comparison is the original mate of the actual additive unit. -/
theorem underlyingIso_hom_mate (f : X ⟶ Y)
    (A : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u}) :
    (underlyingIso f).hom.app A =
      ((EtaleTopos.adjunction f).homEquiv _ _).symm
        ((forgetAdd Y).map ((EtaleAdditive.adjunction f).unit.app A) ≫
          (EtaleAdditive.directImageForgetIso f).hom.app ((EtaleAdditive.inverseImage f).obj A)) := by
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (adjunction f) (EtaleAdditive.adjunction f) A
  have h' := congrArg ((forgetAdd Y).map) h
  rw [adjunction_homEquiv_underlying] at h'
  let e := underlyingHomEquiv f A ((EtaleAdditive.inverseImage f).obj A)
  have he : e ((forgetAdd X).map ((comparison f).hom.app A)) =
      (forgetAdd Y).map ((EtaleAdditive.adjunction f).unit.app A) := h'
  exact (e.symm_apply_apply ((forgetAdd X).map ((comparison f).hom.app A))).symm.trans
    (congrArg e.symm he)

end AlgebraicGeometry.AlgebraicSpace.EtaleAdditive.ForgetComparison
