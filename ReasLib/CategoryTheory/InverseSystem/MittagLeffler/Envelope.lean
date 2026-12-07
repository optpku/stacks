module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
public import ReasLib.CategoryTheory.ObjectProperty.Cover

/-!
# Mittag-Leffler Envelopes

Finite prefix products turn any sequential inverse system into a Mittag-Leffler system with a
monomorphic comparison map.  This leaf owns the concrete prefix-product tower, its comparison
morphism, the explicit finite-difference short exact decomposition, and the resulting
object-property interface.
@stack 07KW
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CategoryTheory.SequentialInverseSystem

variable {A : Type u} [Category.{v} A]

namespace FiniteProductEnvelope

section FiniteProducts

variable [HasFiniteProducts A]

/-- The product of the first `n + 1` stages of a sequential inverse system. -/
noncomputable abbrev obj (F : SequentialInverseSystem A) (n : ℕ) : A :=
  ∏ᶜ fun i : Fin (n + 1) ↦ F.obj (op (i : ℕ))

/-- The projection which drops the final coordinate of consecutive prefix products. -/
noncomputable def drop (F : SequentialInverseSystem A) (n : ℕ) :
    obj F (n + 1) ⟶ obj F n :=
  Pi.lift fun i ↦
    Pi.π (fun j : Fin (n + 2) ↦ F.obj (op (j : ℕ))) i.castSucc

/-- The sequential inverse system of finite prefix products. -/
noncomputable def tower (F : SequentialInverseSystem A) : SequentialInverseSystem A :=
  Functor.ofOpSequence (drop F)

/-- The successor transition of the prefix-product tower is its coordinate-dropping map. -/
theorem tower_step (F : SequentialInverseSystem A) (n : ℕ) :
    (tower F).stepMap n = drop F n := by
  exact Functor.ofOpSequence_map_homOfLE_succ (drop F) n

/-- The map from the `n`th stage of a system into its finite prefix product. -/
noncomputable def ιApp (F : SequentialInverseSystem A) (n : ℕ) :
    F.obj (op n) ⟶ obj F n :=
  Pi.lift fun i ↦ F.transitionMap (Nat.le_of_lt_succ i.isLt)

set_option backward.isDefEq.respectTransparency false in
/-- The naturality identity for the finite-prefix comparison maps. -/
theorem ιApp_naturality (F : SequentialInverseSystem A) (n : ℕ) :
    F.map (homOfLE (Nat.le_add_right n 1)).op ≫ ιApp F n =
      ιApp F (n + 1) ≫ (tower F).map (homOfLE (Nat.le_add_right n 1)).op := by
  change F.stepMap n ≫ ιApp F n = ιApp F (n + 1) ≫ (tower F).stepMap n
  rw [tower_step]
  apply Pi.hom_ext
  intro i
  simp only [ιApp, drop, Category.assoc, Pi.lift_π]
  rw [← F.map_comp]
  rfl

/-- The comparison from a sequential inverse system to its finite prefix-product tower. -/
noncomputable def ι (F : SequentialInverseSystem A) : F ⟶ tower F :=
  NatTrans.ofOpSequence (fun n ↦ ιApp F n) (fun n ↦ ιApp_naturality F n)

/-- The `n`th component of the finite-prefix comparison is the corresponding product lift. -/
theorem ι_app (F : SequentialInverseSystem A) (n : ℕ) :
    (ι F).app (op n) = ιApp F n := by
  rfl

/-- Projection to the final factor of a finite prefix product. -/
noncomputable def retraction (F : SequentialInverseSystem A) (n : ℕ) :
    obj F n ⟶ F.obj (op n) :=
  Pi.π (fun i : Fin (n + 1) ↦ F.obj (op (i : ℕ))) (Fin.last n)

set_option backward.isDefEq.respectTransparency false in
/-- The finite-prefix comparison at a stage is split by its final-coordinate projection. -/
theorem ιApp_comp_retraction (F : SequentialInverseSystem A) (n : ℕ) :
    ιApp F n ≫ retraction F n = 𝟙 _ := by
  simp only [ιApp, retraction, Pi.lift_π]
  change F.map (𝟙 (op n)) = 𝟙 _
  exact F.map_id (op n)

/-- Each component of the finite-prefix comparison is a split monomorphism. -/
instance ιApp_isSplitMono (F : SequentialInverseSystem A) (n : ℕ) :
    IsSplitMono (ιApp F n) := by
  exact IsSplitMono.mk' ⟨retraction F n, ιApp_comp_retraction F n⟩

/-- The finite-prefix comparison is monomorphic. -/
instance ι_mono (F : SequentialInverseSystem A) : Mono (ι F) := by
  haveI (n : ℕᵒᵖ) : Mono ((ι F).app n) := by
    change Mono (ιApp F n.unop)
    infer_instance
  exact NatTrans.mono_of_mono_app (ι F)

end FiniteProducts

section ZeroMorphisms

variable [HasFiniteProducts A] [HasZeroMorphisms A]

/-- The extension of a finite prefix product by a zero final coordinate. -/
noncomputable def zeroExtension (F : SequentialInverseSystem A) (n : ℕ) :
    obj F n ⟶ obj F (n + 1) :=
  Pi.lift fun i ↦
    Fin.lastCases
      (0 : obj F n ⟶ F.obj (op (n + 1)))
      (fun j ↦ Pi.π (fun k : Fin (n + 1) ↦ F.obj (op (k : ℕ))) j)
      i

set_option backward.isDefEq.respectTransparency false in
/-- Extending by zero is a section of the coordinate-dropping map. -/
theorem zeroExtension_comp_drop (F : SequentialInverseSystem A) (n : ℕ) :
    zeroExtension F n ≫ drop F n = 𝟙 _ := by
  apply Pi.hom_ext
  intro i
  simp [zeroExtension, drop, Category.assoc]

end ZeroMorphisms

/-- Every transition in the finite prefix-product tower is a split epimorphism. -/
instance drop_isSplitEpi [HasFiniteProducts A] [HasZeroMorphisms A]
    (F : SequentialInverseSystem A) (n : ℕ) :
    IsSplitEpi (drop F n) := by
  exact IsSplitEpi.mk' ⟨zeroExtension F n, zeroExtension_comp_drop F n⟩

section MittagLeffler

variable [HasFiniteProducts A] [HasZeroMorphisms A] [HasImages A]

set_option backward.isDefEq.respectTransparency false in
/-- The finite prefix-product tower satisfies the Mittag-Leffler condition. -/
theorem isMittagLeffler (F : SequentialInverseSystem A) :
    (tower F).IsMittagLeffler := by
  have hsplit : ∀ {i k : ℕ} (hik : i ≤ k),
      IsSplitEpi ((tower F).transitionMap hik) := by
    intro i k hik
    induction k, hik using Nat.le_induction with
    | base =>
        change IsSplitEpi ((tower F).map (𝟙 (op i)))
        rw [Functor.map_id]
        infer_instance
    | succ k hik ih =>
        have hmap : (tower F).transitionMap (Nat.le_succ_of_le hik) =
            (tower F).stepMap k ≫ (tower F).transitionMap hik :=
          (tower F).map_comp (homOfLE (Nat.le_succ k)).op (homOfLE hik).op
        rw [hmap, tower_step]
        obtain ⟨s⟩ := ih.exists_splitEpi
        exact IsSplitEpi.mk'
          ((⟨zeroExtension F k, zeroExtension_comp_drop F k⟩ : SplitEpi (drop F k)).comp s)
  have htop {i k : ℕ} (hik : i ≤ k) :
      imageSubobject ((tower F).transitionMap hik) = ⊤ := by
    letI := hsplit hik
    apply top_unique
    calc
      ⊤ = imageSubobject (𝟙 ((tower F).obj (op i))) := by
        rw [imageSubobject_mono]
        rfl
      _ = imageSubobject (section_ ((tower F).transitionMap hik) ≫
          (tower F).transitionMap hik) := by rw [IsSplitEpi.id]
      _ ≤ imageSubobject ((tower F).transitionMap hik) :=
        imageSubobject_comp_le _ _
  intro i
  refine ⟨i, le_refl i, ?_⟩
  intro k hik
  exact (htop hik).trans (htop (le_refl i)).symm

end MittagLeffler

section Prefix

variable [HasFiniteProducts A]

/-- The shorter prefix `Cₙ = ∏ i < n, Fᵢ`, including the empty prefix at zero. -/
noncomputable abbrev prefixObj (F : SequentialInverseSystem A) (n : ℕ) : A :=
  ∏ᶜ fun i : Fin n ↦ F.obj (op (i : ℕ))

/-- Truncation of the shorter prefix. -/
noncomputable def prefixDrop (F : SequentialInverseSystem A) (n : ℕ) :
    prefixObj F (n + 1) ⟶ prefixObj F n :=
  Pi.lift fun i ↦ Pi.π (fun j : Fin (n + 1) ↦ F.obj (op (j : ℕ))) i.castSucc

/-- The shorter prefix tower, with `C₀` the empty product. -/
noncomputable def prefixTower (F : SequentialInverseSystem A) : SequentialInverseSystem A :=
  Functor.ofOpSequence (prefixDrop F)

theorem prefixTower_step (F : SequentialInverseSystem A) (n : ℕ) :
    (prefixTower F).stepMap n = prefixDrop F n := by
  exact Functor.ofOpSequence_map_homOfLE_succ (prefixDrop F) n

variable [HasZeroMorphisms A]

set_option backward.isDefEq.respectTransparency false in
/-- The empty prefix is a zero object. -/
theorem prefixObj_zero_isZero (F : SequentialInverseSystem A) :
    IsZero (prefixObj F 0) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply Pi.hom_ext
  intro i
  exact Fin.elim0 i

/-- Append a zero coordinate to a shorter prefix. -/
noncomputable def prefixZeroExtension (F : SequentialInverseSystem A) (n : ℕ) :
    prefixObj F n ⟶ prefixObj F (n + 1) :=
  Pi.lift fun i ↦ Fin.lastCases (0 : prefixObj F n ⟶ F.obj (op n))
    (fun j ↦ Pi.π (fun k : Fin n ↦ F.obj (op (k : ℕ))) j) i

set_option backward.isDefEq.respectTransparency false in
theorem prefixZeroExtension_comp_drop (F : SequentialInverseSystem A) (n : ℕ) :
    prefixZeroExtension F n ≫ prefixDrop F n = 𝟙 _ := by
  apply Pi.hom_ext
  intro i
  simp [prefixZeroExtension, prefixDrop, Category.assoc]

instance prefixDrop_isSplitEpi (F : SequentialInverseSystem A) (n : ℕ) :
    IsSplitEpi (prefixDrop F n) :=
  IsSplitEpi.mk' ⟨prefixZeroExtension F n, prefixZeroExtension_comp_drop F n⟩

set_option backward.isDefEq.respectTransparency false in
/-- All transitions of the shorter prefix tower split, hence its images stabilize immediately. -/
theorem prefixTower_isMittagLeffler [HasImages A] (F : SequentialInverseSystem A) :
    (prefixTower F).IsMittagLeffler := by
  have hsplit : ∀ {i k : ℕ} (hik : i ≤ k),
      IsSplitEpi ((prefixTower F).transitionMap hik) := by
    intro i k hik
    induction k, hik using Nat.le_induction with
    | base =>
        change IsSplitEpi ((prefixTower F).map (𝟙 (op i)))
        rw [Functor.map_id]
        infer_instance
    | succ k hik ih =>
        have hmap : (prefixTower F).transitionMap (Nat.le_succ_of_le hik) =
            (prefixTower F).stepMap k ≫ (prefixTower F).transitionMap hik :=
          (prefixTower F).map_comp (homOfLE (Nat.le_succ k)).op (homOfLE hik).op
        rw [hmap, prefixTower_step]
        obtain ⟨s⟩ := ih.exists_splitEpi
        exact IsSplitEpi.mk'
          ((⟨prefixZeroExtension F k, prefixZeroExtension_comp_drop F k⟩ :
            SplitEpi (prefixDrop F k)).comp s)
  have htop {i k : ℕ} (hik : i ≤ k) :
      imageSubobject ((prefixTower F).transitionMap hik) = ⊤ := by
    letI := hsplit hik
    apply top_unique
    calc
      ⊤ = imageSubobject (𝟙 ((prefixTower F).obj (op i))) := by
        rw [imageSubobject_mono]
        rfl
      _ = imageSubobject (section_ ((prefixTower F).transitionMap hik) ≫
          (prefixTower F).transitionMap hik) := by rw [IsSplitEpi.id]
      _ ≤ imageSubobject ((prefixTower F).transitionMap hik) := imageSubobject_comp_le _ _
  intro i
  refine ⟨i, le_refl i, ?_⟩
  intro k hik
  exact (htop hik).trans (htop (le_refl i)).symm

end Prefix

section Difference

set_option backward.isDefEq.respectTransparency false

variable [HasFiniteProducts A] [Preadditive A]

/-- The finite Milnor difference: its `i`th coordinate is `xᵢ - fᵢ₊₁(xᵢ₊₁)`. -/
noncomputable def dApp (F : SequentialInverseSystem A) (n : ℕ) :
    obj F n ⟶ prefixObj F n :=
  Pi.lift fun i ↦
    @Sub.sub (obj F n ⟶ F.obj (op (i : ℕ))) _
      (Pi.π (fun j : Fin (n + 1) ↦ F.obj (op (j : ℕ))) i.castSucc)
      (Pi.π (fun j : Fin (n + 1) ↦ F.obj (op (j : ℕ))) i.succ ≫ F.stepMap i)

@[reassoc (attr := simp)]
theorem dApp_π (F : SequentialInverseSystem A) (n : ℕ) (i : Fin n) :
    dApp F n ≫ Pi.π (fun j : Fin n ↦ F.obj (op (j : ℕ))) i =
      @Sub.sub (obj F n ⟶ F.obj (op (i : ℕ))) _
        (Pi.π (fun j : Fin (n + 1) ↦ F.obj (op (j : ℕ))) i.castSucc)
        (Pi.π (fun j : Fin (n + 1) ↦ F.obj (op (j : ℕ))) i.succ ≫ F.stepMap i) := by
  simp [dApp]

set_option backward.isDefEq.respectTransparency false in
/-- The differences commute with truncation; their sections need not do so. -/
theorem dApp_naturality (F : SequentialInverseSystem A) (n : ℕ) :
    (tower F).stepMap n ≫ dApp F n =
      dApp F (n + 1) ≫ (prefixTower F).stepMap n := by
  rw [tower_step, prefixTower_step]
  apply Pi.hom_ext
  intro i
  simp only [dApp, drop, prefixDrop, Category.assoc, Pi.lift_π]
  erw [Preadditive.comp_sub]
  simp only [Pi.lift_π, Pi.lift_π_assoc]
  rfl

/-- The natural finite difference from the existing envelope to the shorter prefix tower. -/
noncomputable def d (F : SequentialInverseSystem A) : tower F ⟶ prefixTower F :=
  NatTrans.ofOpSequence (fun n ↦ dApp F n) (fun n ↦ dApp_naturality F n)

@[simp] theorem d_app (F : SequentialInverseSystem A) (n : ℕ) :
    (d F).app (op n) = dApp F n := rfl

/-- Backwards recursion for the section: start with `sₙ = 0`, then
`sᵢ = yᵢ + fᵢ₊₁(sᵢ₊₁)`. This is data, not a choice of a preimage. -/
noncomputable def sectionCoord (F : SequentialInverseSystem A) (n : ℕ)
    (i : Fin (n + 1)) : prefixObj F n ⟶ F.obj (op (i : ℕ)) :=
  Fin.reverseInduction (0 : prefixObj F n ⟶ F.obj (op n))
    (fun j next ↦ Pi.π (fun k : Fin n ↦ F.obj (op (k : ℕ))) j +
      next ≫ F.stepMap j) i

@[simp] theorem sectionCoord_last (F : SequentialInverseSystem A) (n : ℕ) :
    sectionCoord F n (Fin.last n) = 0 := by
  simp [sectionCoord]

@[simp] theorem sectionCoord_castSucc (F : SequentialInverseSystem A) (n : ℕ) (i : Fin n) :
    sectionCoord F n i.castSucc =
      Pi.π (fun k : Fin n ↦ F.obj (op (k : ℕ))) i +
        sectionCoord F n i.succ ≫ F.stepMap i := by
  simp [sectionCoord]

/-- The explicit recursively defined section of the finite difference. -/
noncomputable def sectionApp (F : SequentialInverseSystem A) (n : ℕ) :
    prefixObj F n ⟶ obj F n :=
  Pi.lift (sectionCoord F n)

@[reassoc (attr := simp)]
theorem sectionApp_π (F : SequentialInverseSystem A) (n : ℕ) (i : Fin (n + 1)) :
    sectionApp F n ≫ Pi.π (fun j : Fin (n + 1) ↦ F.obj (op (j : ℕ))) i =
      sectionCoord F n i := by simp [sectionApp]

theorem sectionApp_comp_retraction (F : SequentialInverseSystem A) (n : ℕ) :
    sectionApp F n ≫ retraction F n = 0 := by
  simp [retraction]

set_option backward.isDefEq.respectTransparency false in
theorem sectionApp_comp_dApp (F : SequentialInverseSystem A) (n : ℕ) :
    sectionApp F n ≫ dApp F n = 𝟙 _ := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, dApp_π, Category.id_comp]
  erw [Preadditive.comp_sub]
  simp only [sectionApp_π, sectionApp_π_assoc, sectionCoord_castSucc, add_sub_cancel_right]

set_option backward.isDefEq.respectTransparency false in
theorem ιApp_comp_dApp (F : SequentialInverseSystem A) (n : ℕ) :
    ιApp F n ≫ dApp F n = 0 := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, dApp_π, zero_comp]
  erw [Preadditive.comp_sub]
  simp only [ιApp, Pi.lift_π_assoc, Pi.lift_π]
  erw [← F.map_comp]
  exact sub_self _

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate identity expressing the decomposition into the original stage and differences. -/
theorem splitting_identity (F : SequentialInverseSystem A) (n : ℕ) :
    retraction F n ≫ ιApp F n + dApp F n ≫ sectionApp F n = 𝟙 _ := by
  apply Pi.hom_ext
  intro i
  simp only [Preadditive.add_comp, Category.assoc, ιApp, Pi.lift_π, sectionApp_π,
    Category.id_comp]
  induction i using Fin.reverseInduction with
  | last =>
      simp only [sectionCoord_last, comp_zero, add_zero, retraction]
      change Pi.π (fun j : Fin (n + 1) ↦ F.obj (op (j : ℕ))) (Fin.last n) ≫
        F.map (𝟙 (op n)) = _
      erw [F.map_id, Category.comp_id]
  | cast i ih =>
      have htrans : F.transitionMap (Nat.le_of_lt_succ i.castSucc.isLt) =
          F.transitionMap (Nat.le_of_lt_succ i.succ.isLt) ≫ F.stepMap i := by
        rw [← F.map_comp]
        rfl
      rw [sectionCoord_castSucc, htrans]
      calc
        _ = dApp F n ≫ Pi.π (fun k : Fin n ↦ F.obj (op (k : ℕ))) i +
            (retraction F n ≫ F.transitionMap (Nat.le_of_lt_succ i.succ.isLt) +
              dApp F n ≫ sectionCoord F n i.succ) ≫ F.stepMap i := by
                simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
                abel
        _ = dApp F n ≫ Pi.π (fun k : Fin n ↦ F.obj (op (k : ℕ))) i +
            Pi.π (fun k : Fin (n + 1) ↦ F.obj (op (k : ℕ))) i.succ ≫ F.stepMap i := by
              rw [ih]
        _ = _ := by rw [dApp_π]; exact sub_add_cancel _ _

/-- The stagewise short complex `Fₙ → Bₙ → Cₙ`. -/
noncomputable def stageComplex (F : SequentialInverseSystem A) (n : ℕ) : ShortComplex A :=
  ShortComplex.mk (ιApp F n) (dApp F n) (ιApp_comp_dApp F n)

/-- Its explicit splitting uses the final-coordinate projection and the recursive section. -/
noncomputable def stageSplitting (F : SequentialInverseSystem A) (n : ℕ) :
    (stageComplex F n).Splitting where
  r := retraction F n
  s := sectionApp F n
  f_r := ιApp_comp_retraction F n
  s_g := sectionApp_comp_dApp F n
  id := splitting_identity F n

/-- Each stage of the finite-prefix envelope decomposition is split short exact. -/
theorem stageComplex_shortExact (F : SequentialInverseSystem A) (n : ℕ) :
    (stageComplex F n).ShortExact := by
  letI : HasZeroObject A := hasZeroObject_of_hasTerminal_object
  exact (stageSplitting F n).shortExact

/-- The natural comparison followed by the natural difference is zero. -/
theorem ι_comp_d (F : SequentialInverseSystem A) : ι F ≫ d F = 0 := by
  apply NatTrans.ext
  funext n
  exact ιApp_comp_dApp F n.unop

/-- The natural short complex of towers underlying the stagewise split decomposition.
The chosen stagewise splittings are not asserted to be natural. -/
noncomputable def envelopeComplex (F : SequentialInverseSystem A) :
    ShortComplex (SequentialInverseSystem A) :=
  ShortComplex.mk (ι F) (d F) (ι_comp_d F)

end Difference

end FiniteProductEnvelope

variable [HasImages A]

/-- Every sequential inverse system embeds monomorphically into a Mittag-Leffler system whenever
the ambient category has zero morphisms, finite products, and images. -/
instance IsMittagLeffler.hasMonoEmbedding [HasZeroMorphisms A] [HasFiniteProducts A] :
    ObjectProperty.HasMonoEmbedding
      (fun F : SequentialInverseSystem A ↦ F.IsMittagLeffler) := by
  refine ⟨fun F ↦ ?_⟩
  exact ⟨FiniteProductEnvelope.tower F, FiniteProductEnvelope.isMittagLeffler F,
    FiniteProductEnvelope.ι F, inferInstance⟩

end CategoryTheory.SequentialInverseSystem
