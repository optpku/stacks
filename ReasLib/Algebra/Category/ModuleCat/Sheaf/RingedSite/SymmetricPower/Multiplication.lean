module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricPower.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSiteTensorUnit
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Multiplication of symmetric-power sheaves

This leaf transports fixed-degree symmetric multiplication through the canonical monoidal module
sheafification comparison.  It supplies the multiplication maps underlying the symmetric graded
algebra on every commutative ringed site.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v

set_option backward.isDefEq.respectTransparency false

namespace SheafOfModules.RingedSite.SymmetricPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (𝒪 : Sheaf J CommRingCat.{max u v})

/-- The multiplication morphism
`sheaf 𝒪 F n ⊗ sheaf 𝒪 F m ⟶ sheaf 𝒪 F (n + m)` on a commutative ringed site. -/
@[stacks 01CF "multiplication of symmetric-power sheaves"]
noncomputable def mul
    (F : ringedSiteModuleCategory J 𝒪) (n m : ℕ) :
    tensorObj (sheaf 𝒪 F n) (sheaf 𝒪 F m) ⟶ sheaf 𝒪 F (n + m) :=
  (ModuleSheafification.tensorIso 𝒪
      (presheaf 𝒪 F n) (presheaf 𝒪 F m)).hom ≫
    (moduleSheafification 𝒪).map
      (PresheafOfModules.SymmetricPower.mulHom 𝒪.obj F.val n m)

set_option maxHeartbeats 800000 in
/-- Symmetric-power sheaf multiplication is natural in the module sheaf. -/
theorem mul_naturality
    {F G : ringedSiteModuleCategory J 𝒪} (f : F ⟶ G) (n m : ℕ) :
    tensorHom (map 𝒪 f n) (map 𝒪 f m) ≫ mul 𝒪 G n m =
      mul 𝒪 F n m ≫ map 𝒪 f (n + m) := by
  let S := moduleSheafification 𝒪
  change (S.map (presheafMap 𝒪 f n) ⊗ₘ S.map (presheafMap 𝒪 f m)) ≫
      Functor.LaxMonoidal.μ S _ _ ≫ S.map _ =
    Functor.LaxMonoidal.μ S _ _ ≫ S.map _ ≫ S.map (presheafMap 𝒪 f (n + m))
  rw (config := { transparency := .all })
    [Functor.LaxMonoidal.μ_natural_assoc S (presheafMap 𝒪 f n) (presheafMap 𝒪 f m)]
  have h := congrArg S.map
    (PresheafOfModules.SymmetricPower.mulHom_naturality 𝒪.obj f.val n m)
  simp only [S.map_comp] at h
  exact congrArg (fun g ↦
    Functor.LaxMonoidal.μ S (presheaf 𝒪 F n) (presheaf 𝒪 F m) ≫ g) h

/-- The degree-zero unit morphism from the structure module to `sheaf 𝒪 F 0` on a commutative
ringed site. -/
@[stacks 01CF "degree-zero unit of symmetric-power sheaves"]
noncomputable def one (F : ringedSiteModuleCategory J 𝒪) :
    unitModule J 𝒪 ⟶ sheaf 𝒪 F 0 :=
  (moduleSheafificationValIso 𝒪 (unitModule J 𝒪)).inv ≫
    (moduleSheafification 𝒪).map
      (PresheafOfModules.SymmetricPower.oneHom 𝒪.obj F.val)

/-- The degree-zero unit is the sheafification of the sectionwise empty symmetric product. -/
theorem one_eq_sheafification (F : ringedSiteModuleCategory J 𝒪) :
    one 𝒪 F =
      (moduleSheafificationValIso 𝒪 (unitModule J 𝒪)).inv ≫
        (moduleSheafification 𝒪).map
          (PresheafOfModules.SymmetricPower.oneHom 𝒪.obj F.val) := rfl

/-- The degree-zero symmetric unit is natural in the module sheaf. -/
theorem one_naturality
    {F G : ringedSiteModuleCategory J 𝒪} (f : F ⟶ G) :
    one 𝒪 F ≫ map 𝒪 f 0 = one 𝒪 G := by
  change (_ ≫ (moduleSheafification 𝒪).map
    (PresheafOfModules.SymmetricPower.oneHom 𝒪.obj F.val)) ≫
      (moduleSheafification 𝒪).map (presheafMap 𝒪 f 0) = _
  rw (config := { transparency := .all }) [Category.assoc, ← CategoryTheory.Functor.map_comp,
    PresheafOfModules.SymmetricPower.oneHom_naturality] <;> rfl

/-- Sheafification carries the degree transport to the same transport of sheaf degrees. -/
private theorem degree_map_eqToHom (F : ringedSiteModuleCategory J 𝒪)
    {n m : ℕ} (h : n = m) :
    (moduleSheafification 𝒪).map (eqToHom (congrArg (presheaf 𝒪 F) h)) =
      eqToHom (congrArg (sheaf 𝒪 F) h) := by
  subst m
  exact (moduleSheafification 𝒪).map_id _

/-- The structure-module normalization agrees with the monoidal sheafification unit. -/
private theorem unit_sheafification_comparison :
    (unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).inv ≫
        (moduleSheafificationValIso 𝒪 (unitModule J 𝒪)).inv =
      Functor.LaxMonoidal.ε (moduleSheafification 𝒪) := by
  have hc : (moduleSheafificationValIso 𝒪 (unitModule J 𝒪)).hom =
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringSheaf J 𝒪).obj)).counit.app (unitModule J 𝒪) := by
    change (moduleSheafification 𝒪).map (valRestrictionIso 𝒪 (unitModule J 𝒪)).hom ≫
      _ = _
    have hi : (valRestrictionIso 𝒪 (unitModule J 𝒪)).hom = 𝟙 _ := by
      ext U
      rfl
    rw (config := { transparency := .all }) [hi, CategoryTheory.Functor.map_id, Category.id_comp] <;> rfl
  apply (cancel_mono (moduleSheafificationValIso 𝒪 (unitModule J 𝒪)).hom).1
  rw (config := { transparency := .all }) [Category.assoc, Iso.inv_hom_id, Category.comp_id, hc] <;> rfl

/-- In the tensor-unit normalization the symmetric unit is the image of the presheaf unit. -/
private theorem normalized_one (F : ringedSiteModuleCategory J 𝒪) :
    (unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).inv ≫ one 𝒪 F =
      Functor.LaxMonoidal.ε (moduleSheafification 𝒪) ≫
        (moduleSheafification 𝒪).map
          (PresheafOfModules.SymmetricPower.oneHom 𝒪.obj F.val) := by
  rw (config := { transparency := .all }) [one, ← Category.assoc, unit_sheafification_comparison]

set_option maxHeartbeats 800000 in
/-- Symmetric-power sheaf multiplication is associative, with degree reindexing explicit. -/
theorem mul_assoc
    (F : ringedSiteModuleCategory J 𝒪) (n m k : ℕ) :
    (α_ (sheaf 𝒪 F n) (sheaf 𝒪 F m) (sheaf 𝒪 F k)).hom ≫
        (sheaf 𝒪 F n ◁ mul 𝒪 F m k) ≫ mul 𝒪 F n (m + k) =
      (mul 𝒪 F n m ▷ sheaf 𝒪 F k) ≫ mul 𝒪 F (n + m) k ≫
        eqToHom (congrArg (sheaf 𝒪 F) (Nat.add_assoc n m k)) := by
  let S := moduleSheafification 𝒪
  change (α_ (S.obj _) (S.obj _) (S.obj _)).hom ≫
      (S.obj _ ◁ (Functor.LaxMonoidal.μ S _ _ ≫ S.map _)) ≫
        Functor.LaxMonoidal.μ S _ _ ≫ S.map _ =
    ((Functor.LaxMonoidal.μ S _ _ ≫ S.map _) ▷ S.obj _) ≫
      Functor.LaxMonoidal.μ S _ _ ≫ S.map _ ≫ _
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw (config := { transparency := .all }) [Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc,
    ← Functor.LaxMonoidal.associativity_assoc,
    ← degree_map_eqToHom 𝒪 F (Nat.add_assoc n m k)]
  have h := congrArg S.map
    (PresheafOfModules.SymmetricPower.mulHom_assoc 𝒪.obj F.val n m k)
  simp only [S.map_comp] at h
  exact congrArg (fun f ↦
    (Functor.LaxMonoidal.μ S (presheaf 𝒪 F n) (presheaf 𝒪 F m) ▷
      S.obj (presheaf 𝒪 F k)) ≫
    Functor.LaxMonoidal.μ S
      (presheaf 𝒪 F n ⊗ presheaf 𝒪 F m) (presheaf 𝒪 F k) ≫ f) h

set_option maxHeartbeats 800000 in
/-- The degree-zero symmetric-power sheaf is a left unit. -/
theorem one_mul
    (F : ringedSiteModuleCategory J 𝒪) (n : ℕ) :
    (λ_ (sheaf 𝒪 F n)).hom =
      ((unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).inv ▷ sheaf 𝒪 F n) ≫
        (one 𝒪 F ▷ sheaf 𝒪 F n) ≫ mul 𝒪 F 0 n ≫
          eqToHom (congrArg (sheaf 𝒪 F) (Nat.zero_add n)) := by
  rw [← comp_whiskerRight_assoc, normalized_one 𝒪 F, comp_whiskerRight]
  let S := moduleSheafification 𝒪
  change (λ_ (S.obj (presheaf 𝒪 F n))).hom =
    (Functor.LaxMonoidal.ε S ▷ S.obj (presheaf 𝒪 F n)) ≫
      (S.map (PresheafOfModules.SymmetricPower.oneHom 𝒪.obj F.val) ▷
        S.obj (presheaf 𝒪 F n)) ≫
      Functor.LaxMonoidal.μ S (presheaf 𝒪 F 0) (presheaf 𝒪 F n) ≫
      S.map (PresheafOfModules.SymmetricPower.mulHom 𝒪.obj F.val 0 n) ≫
        eqToHom (congrArg (sheaf 𝒪 F) (Nat.zero_add n))
  rw (config := { transparency := .all }) [Functor.LaxMonoidal.left_unitality S,
    PresheafOfModules.SymmetricPower.oneHom_mul 𝒪.obj F.val n]
  simp only [S.map_comp, Category.assoc]
  rw (config := { transparency := .all })
    [Functor.LaxMonoidal.μ_natural_left_assoc S
      (PresheafOfModules.SymmetricPower.oneHom 𝒪.obj F.val) (presheaf 𝒪 F n),
      degree_map_eqToHom 𝒪 F (Nat.zero_add n)]
  rfl

set_option maxHeartbeats 800000 in
/-- The degree-zero symmetric-power sheaf is a right unit. -/
theorem mul_one
    (F : ringedSiteModuleCategory J 𝒪) (n : ℕ) :
    (ρ_ (sheaf 𝒪 F n)).hom =
      (sheaf 𝒪 F n ◁ (unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).inv) ≫
        (sheaf 𝒪 F n ◁ one 𝒪 F) ≫ mul 𝒪 F n 0 ≫
          eqToHom (congrArg (sheaf 𝒪 F) (Nat.add_zero n)) := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, normalized_one 𝒪 F,
    MonoidalCategory.whiskerLeft_comp]
  let S := moduleSheafification 𝒪
  change (ρ_ (S.obj (presheaf 𝒪 F n))).hom =
    (S.obj (presheaf 𝒪 F n) ◁ Functor.LaxMonoidal.ε S) ≫
      (S.obj (presheaf 𝒪 F n) ◁
        S.map (PresheafOfModules.SymmetricPower.oneHom 𝒪.obj F.val)) ≫
      Functor.LaxMonoidal.μ S (presheaf 𝒪 F n) (presheaf 𝒪 F 0) ≫
      S.map (PresheafOfModules.SymmetricPower.mulHom 𝒪.obj F.val n 0) ≫
        eqToHom (congrArg (sheaf 𝒪 F) (Nat.add_zero n))
  rw (config := { transparency := .all }) [Functor.LaxMonoidal.right_unitality S,
    PresheafOfModules.SymmetricPower.mulHom_one 𝒪.obj F.val n]
  simp only [S.map_comp, Category.assoc]
  rw (config := { transparency := .all })
    [Functor.LaxMonoidal.μ_natural_right_assoc S (presheaf 𝒪 F n)
      (PresheafOfModules.SymmetricPower.oneHom 𝒪.obj F.val),
      degree_map_eqToHom 𝒪 F (Nat.add_zero n)]
  rfl

set_option maxHeartbeats 800000 in
/-- Symmetric-power sheaf multiplication commutes with the symmetric braiding. -/
theorem mul_braiding
    (F : ringedSiteModuleCategory J 𝒪) (n m : ℕ) :
    (β_ (sheaf 𝒪 F n) (sheaf 𝒪 F m)).hom ≫ mul 𝒪 F m n =
      mul 𝒪 F n m ≫
        eqToHom (congrArg (sheaf 𝒪 F) (Nat.add_comm n m)) := by
  let S := moduleSheafification 𝒪
  letI : S.Braided :=
    inferInstanceAs (Localization.Monoidal.toMonoidalCategory
      (PresheafOfModules.sheafification (𝟙 (ringSheaf J 𝒪).obj))
      (Tensor.weakEquivalences 𝒪) (Iso.refl _)).Braided
  change (β_ (S.obj _) (S.obj _)).hom ≫
      Functor.LaxMonoidal.μ S _ _ ≫ S.map _ =
    Functor.LaxMonoidal.μ S _ _ ≫ S.map _ ≫ _
  rw (config := { transparency := .all })
    [← Functor.LaxBraided.braided_assoc (F := S) (presheaf 𝒪 F n) (presheaf 𝒪 F m)]
  have h := congrArg S.map
    (PresheafOfModules.SymmetricPower.mulHom_braiding 𝒪.obj F.val n m)
  simp only [S.map_comp] at h
  rw (config := { transparency := .all })
    [degree_map_eqToHom 𝒪 F (Nat.add_comm n m)] at h
  exact congrArg (fun f ↦
    Functor.LaxMonoidal.μ S (presheaf 𝒪 F n) (presheaf 𝒪 F m) ≫ f) h

end SheafOfModules.RingedSite.SymmetricPower
