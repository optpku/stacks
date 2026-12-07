module

public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Biproduct
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Forget
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Shift

/-!
# Mapping Cones of Differential Graded Modules

This leaf owns the mapping cone of a morphism of right differential graded modules.  The
construction uses the textbook ordering `L^n × K^(n + 1)`, exposes its two standard maps and
strict functoriality, and compares the underlying complex with Mathlib's canonical mapping cone.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace DifferentialGradedModule

set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true in
attribute [local reducible] biproduct shift toCochainComplex Hom.toCochainMap
  CochainComplex.mappingCone HomologicalComplex.homotopyCofiber homotopyCofiber.X ComplexShape.up ComplexShape.up'

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

/-- Reassociates the target degree of the second summand in the mapping-cone action. -/
theorem mappingCone_smul_index (p i : ℤ) :
    (p + 1) + i = (p + i) + 1 := by omega

/-- The degree-`n` term of the mapping cone of `f : K ⟶ L`. -/
def mappingConeTerm {K L : DifferentialGradedModule.{u, v} A} (n : ℤ) :
    ModuleCat.{v} R :=
  ModuleCat.of R (L.X n × K.X (n + 1))

set_option allowUnsafeReducibility true in
attribute [local reducible] mappingConeTerm

/-- The matrix differential `(d_L, f; 0, -d_K)` on a mapping cone. -/
def mappingConeDifferential {K L : DifferentialGradedModule.{u, v} A}
    (f : K ⟶ L) (n : ℤ) : mappingConeTerm (K := K) (L := L) n →ₗ[R]
      mappingConeTerm (K := K) (L := L) (n + 1) :=
  ((L.d n).coprod (f.hom (n + 1))).prod
    ((0 : L.X n →ₗ[R] K.X ((n + 1) + 1)).coprod (-K.d (n + 1)))

/-- The two coordinates of the cone differential. -/
private theorem mappingConeDifferential_pair {K L : DifferentialGradedModule.{u, v} A}
    (f : K ⟶ L) (n : ℤ) (x : mappingConeTerm (K := K) (L := L) n) :
    mappingConeDifferential f n x =
      (L.d n x.1 + f.hom (n + 1) x.2, -K.d (n + 1) x.2) := by
  dsimp only [mappingConeTerm] at x ⊢
  change (L.d n x.1 + f.hom (n + 1) x.2,
    (0 : K.X ((n + 1) + 1)) + -K.d (n + 1) x.2) = _
  rw [zero_add]

/-- Codomain transport preserves addition of linear maps. -/
private theorem mappingCone_cast_add {P : ModuleCat.{w} R} {N N' : ModuleCat.{v} R}
    (h : N = N') (f g : P →ₗ[R] N) :
    ModuleCat.castLinearMap h (f + g) =
      ModuleCat.castLinearMap h f + ModuleCat.castLinearMap h g := by
  cases h
  rfl

/-- Codomain transport preserves scalar multiplication of linear maps. -/
private theorem mappingCone_cast_smul {P : ModuleCat.{w} R} {N N' : ModuleCat.{v} R}
    (h : N = N') (r : R) (f : P →ₗ[R] N) :
    ModuleCat.castLinearMap h (r • f) = r • ModuleCat.castLinearMap h f := by
  cases h
  rfl

/-- The diagonal right action on a mapping-cone term. -/
def mappingConeSmul {K L : DifferentialGradedModule.{u, v} A} (p i : ℤ) :
    mappingConeTerm (K := K) (L := L) p →ₗ[R] A.X i →ₗ[R]
      mappingConeTerm (K := K) (L := L) (p + i) where
  toFun x :=
    (L.smul p i x.1).prod
      (ModuleCat.castLinearMap (congrArg K.X (mappingCone_smul_index p i))
        (K.smul (p + 1) i x.2))
  map_add' x y := by
    apply LinearMap.ext
    intro a
    apply Prod.ext
    · change L.smul p i (x.1 + y.1) a = L.smul p i x.1 a + L.smul p i y.1 a
      simp
    · change ModuleCat.castLinearMap _ (K.smul (p + 1) i (x.2 + y.2)) a =
        ModuleCat.castLinearMap _ (K.smul (p + 1) i x.2) a +
          ModuleCat.castLinearMap _ (K.smul (p + 1) i y.2) a
      rw [map_add, mappingCone_cast_add, LinearMap.add_apply]
  map_smul' r x := by
    apply LinearMap.ext
    intro a
    apply Prod.ext
    · change L.smul p i (r • x.1) a = r • L.smul p i x.1 a
      simp
    · change ModuleCat.castLinearMap _ (K.smul (p + 1) i (r • x.2)) a =
        r • ModuleCat.castLinearMap _ (K.smul (p + 1) i x.2) a
      rw [map_smul, mappingCone_cast_smul, LinearMap.smul_apply]

/-- Transport of the output of a curried linear map agrees with transport before evaluation. -/
private theorem mappingCone_cast_eval {P : ModuleCat.{v} R} {Q : ModuleCat.{w} R}
    {N N' : ModuleCat.{v} R}
    (h : N = N') (g : P →ₗ[R] Q →ₗ[R] N) (x : P) (a : Q) :
    ModuleCat.castLinearMap h (g x) a =
      ModuleCat.castLinearMap
        (congrArg (fun T : ModuleCat.{v} R => ModuleCat.of R (Q →ₗ[R] T)) h) g x a := by
  cases h
  rfl

/-- The diagonal cone action is the product action on the target and shifted source. -/
private theorem mappingConeSmul_eq {K L : DifferentialGradedModule.{u, v} A} (p i : ℤ) :
    mappingConeSmul (K := K) (L := L) p i = biproductSmul L (shift K 1) p i := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro a
  apply Prod.ext
  · rfl
  · exact mappingCone_cast_eval
      (congrArg K.X (mappingCone_smul_index p i)) (K.smul (p + 1) i) x.2 a

/-- Transport of an element through a transported linear map. -/
private theorem mappingCone_cast_apply {P : ModuleCat.{w} R} {N N' : ModuleCat.{v} R}
    (h : N = N') (g : P →ₗ[R] N) (x : P) :
    ModuleCat.castLinearMap h g x = cast (congrArg (fun T : ModuleCat.{v} R => (T : Type v)) h) (g x) := by
  cases h
  rfl

/-- A degree-preserving morphism commutes with degree transport. -/
private theorem mappingCone_hom_cast {K L : DifferentialGradedModule.{u, v} A}
    (f : K ⟶ L) {p q : ℤ} (h : p = q) (x : K.X p) :
    f.hom q (cast (congrArg (fun n => (K.X n : Type v)) h) x) =
      cast (congrArg (fun n => (L.X n : Type v)) h) (f.hom p x) := by
  subst q
  rfl

/-- Degree transport distributes over addition. -/
private theorem mappingCone_cast_add_element {M : ℤ → ModuleCat.{v} R} {p q : ℤ}
    (h : p = q) (hM : (M p : Type v) = M q) (x y : M p) :
    cast hM (x + y) = cast hM x + cast hM y := by
  subst q
  rfl

/-- Degree transport preserves the first-coordinate inclusion. -/
private theorem mappingCone_cast_inl {M N : ℤ → ModuleCat.{v} R} {p q : ℤ}
    (h : p = q) (hMN : (M p × N p) = (M q × N q))
    (hM : (M p : Type v) = M q) (x : M p) :
    cast hMN (x, (0 : N p)) = (cast hM x, (0 : N q)) := by
  subst q
  rfl

/-- The off-diagonal cone differential respects the right action. -/
private theorem mappingCone_cross_smul {K L : DifferentialGradedModule.{u, v} A}
    (f : K ⟶ L) (p i : ℤ) (x : mappingConeTerm (K := K) (L := L) p) (a : A.X i) :
    (f.hom ((p + i) + 1) (biproductSmul L (shift K 1) p i x a).2, (0 : K.X (((p + i) + 1) + 1))) =
      cast (dLeftActionTarget (M := fun n => mappingConeTerm (K := K) (L := L) n) p i)
        (biproductSmul L (shift K 1) (p + 1) i (f.hom (p + 1) x.2, 0) a) := by
  change (f.hom ((p + i) + 1) ((shift K 1).smul p i x.2 a), 0) =
    cast _ (L.smul (p + 1) i (f.hom (p + 1) x.2) a, (shift K 1).smul (p + 1) i 0 a)
  have hz : (shift K 1).smul (p + 1) i 0 a = 0 :=
    congrArg (fun g : A.X i →ₗ[R] (shift K 1).X ((p + 1) + i) => g a)
      (map_zero ((shift K 1).smul (p + 1) i))
  rw [hz, mappingCone_cast_inl (M := L.X) (N := fun n => K.X (n + 1))
    (mappingCone_smul_index p i) _ (dLeftActionTarget p i)]
  apply Prod.ext
  · change f.hom ((p + i) + 1)
        (ModuleCat.castLinearMap
          (congrArg (fun n => ModuleCat.of R (A.X i →ₗ[R] K.X n)) (shift_smul_index p i 1))
          (K.smul (p + 1) i) x.2 a) = _
    have he := mappingCone_cast_eval (congrArg K.X (mappingCone_smul_index p i))
      (K.smul (p + 1) i) x.2 a
    rw [← he, mappingCone_cast_apply, mappingCone_hom_cast f (mappingCone_smul_index p i),
      f.comm_smul]
  · rfl

/-- The cone differential is the product differential plus its off-diagonal entry. -/
private theorem mappingConeDifferential_apply {K L : DifferentialGradedModule.{u, v} A}
    (f : K ⟶ L) (n : ℤ) (x : mappingConeTerm (K := K) (L := L) n) :
    mappingConeDifferential f n x =
      (biproduct L (shift K 1)).d n x +
        (f.hom (n + 1) x.2, (0 : K.X ((n + 1) + 1))) := by
  dsimp only [mappingConeTerm, biproduct] at x ⊢
  apply Prod.ext
  · rfl
  · change 0 + (-K.d (n + 1)) x.2 =
      ((Int.negOnePow 1 : R) • K.d (n + 1)) x.2 + 0
    simp

/-- Definition 22.6.1: the mapping cone of a morphism of right differential graded modules,
with degree-`n` term `L^n × K^(n + 1)` and differential `(d_L, f; 0, -d_K)`. -/
@[stacks 09KA]
def mappingCone {K L : DifferentialGradedModule.{u, v} A} (f : K ⟶ L) :
    DifferentialGradedModule A where
  X := mappingConeTerm (K := K) (L := L)
  d := mappingConeDifferential f
  smul := mappingConeSmul (K := K) (L := L)
  d_sq n x := by
    dsimp only [mappingConeTerm] at x ⊢
    rw [mappingConeDifferential_pair, mappingConeDifferential_pair]
    apply Prod.ext
    · simp only [Prod.fst, Prod.snd]
      rw [map_add, map_neg, L.d_sq, f.comm_d]
      simp only [zero_add, add_neg_cancel]
      rfl
    · simp only [Prod.fst, Prod.snd, map_neg, neg_neg, K.d_sq]
      rfl
  smul_one r p x := by
    change mappingConeSmul p 0 x (r • A.one) = _
    rw [mappingConeSmul_eq]
    exact (biproduct L (shift K 1)).smul_one r p x
  smul_mul p i j x a b := by
    change mappingConeSmul p (i + j) x (A.mul i j a b) =
      cast _ (mappingConeSmul (p + i) j (mappingConeSmul p i x a) b)
    simp only [mappingConeSmul_eq]
    exact (biproduct L (shift K 1)).smul_mul p i j x a b
  comm_d p i x a := by
    dsimp only [mappingConeTerm] at x ⊢
    change mappingConeDifferential f (p + i) (mappingConeSmul p i x a) =
      cast _ (mappingConeSmul (p + 1) i (mappingConeDifferential f p x) a) +
        (p.negOnePow : R) • cast _ (mappingConeSmul p (i + 1) x (A.d i a))
    rw [mappingConeDifferential_apply f (p + i) (mappingConeSmul p i x a),
      mappingConeDifferential_apply f p x]
    simp only [mappingConeSmul_eq, map_add, LinearMap.add_apply]
    rw [mappingCone_cast_add_element (M := fun n => mappingConeTerm (K := K) (L := L) n)
      (mappingCone_smul_index p i), (biproduct L (shift K 1)).comm_d,
      mappingCone_cross_smul]
    abel

set_option allowUnsafeReducibility true in
attribute [local reducible] mappingCone

/-- The degree-`n` term of a mapping cone is `L^n × K^(n + 1)`. -/
@[simp] theorem mappingCone_X {K L : DifferentialGradedModule.{u, v} A}
    (f : K ⟶ L) (n : ℤ) :
    (mappingCone f).X n = ModuleCat.of R (L.X n × K.X (n + 1)) := rfl

/-- The mapping-cone differential is the textbook upper triangular matrix. -/
@[simp] theorem mappingCone_d {K L : DifferentialGradedModule.{u, v} A}
    (f : K ⟶ L) (n : ℤ) :
    (mappingCone f).d n = mappingConeDifferential f n := rfl

/-- The mapping-cone right action is diagonal on its two summands. -/
@[simp] theorem mappingCone_smul {K L : DifferentialGradedModule.{u, v} A}
    (f : K ⟶ L) (p i : ℤ) :
    (mappingCone f).smul p i = mappingConeSmul (K := K) (L := L) p i := rfl

namespace MappingCone

/-- Extensionality using the actual homogeneous linear maps. -/
private theorem mappingCone_hom_ext {M N : DifferentialGradedModule.{u, v} A}
    {f g : M ⟶ N} (h : ∀ n x, f.hom n x = g.hom n x) : f = g := by
  have h' : f.hom = g.hom := funext fun n ↦ LinearMap.ext (h n)
  cases f
  cases g
  cases h'
  rfl

/-- The canonical inclusion of the target into a mapping cone. -/
def inclusion {K L : DifferentialGradedModule.{u, v} A} (f : K ⟶ L) :
    L ⟶ mappingCone f where
  hom n := LinearMap.inl R (L.X n) (K.X (n + 1))
  comm_d n x := by
    change (L.d n x, (0 : K.X ((n + 1) + 1))) = mappingConeDifferential f n (x, 0)
    rw [mappingConeDifferential_pair]
    simp
  comm_smul p i x a := by
    change (L.smul p i x a, (0 : K.X ((p + i) + 1))) =
      mappingConeSmul (K := K) (L := L) p i (x, 0) a
    rw [mappingConeSmul_eq]
    exact Prod.ext rfl
      (congrArg (fun g : A.X i →ₗ[R] (shift K 1).X (p + i) => g a)
        (map_zero ((shift K 1).smul p i))).symm

/-- The canonical projection from a mapping cone to the shifted source. -/
def projection {K L : DifferentialGradedModule.{u, v} A} (f : K ⟶ L) :
    mappingCone f ⟶ (shift K 1 : DifferentialGradedModule.{u, v} A) where
  hom n := LinearMap.snd R (L.X n) (K.X (n + 1))
  comm_d n x := by
    change (mappingConeDifferential f n x).2 = (shift K 1).d n x.2
    rw [mappingConeDifferential_pair]
    change -K.d (n + 1) x.2 =
      ((Int.negOnePow 1 : R) • K.d (n + 1)) x.2
    simp
  comm_smul p i x a := by
    change (mappingConeSmul p i x a).2 = _
    rw [mappingConeSmul_eq]
    rfl

/-- The inclusion into a mapping cone is the first coordinate inclusion in every degree. -/
@[simp] theorem inclusion_hom {K L : DifferentialGradedModule.{u, v} A}
    (f : K ⟶ L) (n : ℤ) :
    (inclusion f).hom n = LinearMap.inl R (L.X n) (K.X (n + 1)) := rfl

/-- The projection from a mapping cone is the second coordinate projection in every degree. -/
@[simp] theorem projection_hom {K L : DifferentialGradedModule.{u, v} A}
    (f : K ⟶ L) (n : ℤ) :
    (projection f).hom n = LinearMap.snd R (L.X n) (K.X (n + 1)) := rfl

/-- A strictly commutative square induces the componentwise map between mapping cones. -/
def map {K₁ L₁ K₂ L₂ : DifferentialGradedModule.{u, v} A}
    {f₁ : K₁ ⟶ L₁} {f₂ : K₂ ⟶ L₂} (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
    (comm : f₁ ≫ b = a ≫ f₂) : mappingCone f₁ ⟶ mappingCone f₂ where
  hom n := (b.hom n).prodMap (a.hom (n + 1))
  comm_d n x := by
    have hc := congrArg (fun g => g.hom (n + 1) x.2) comm
    change b.hom (n + 1) (f₁.hom (n + 1) x.2) =
      f₂.hom (n + 1) (a.hom (n + 1) x.2) at hc
    apply Prod.ext
    · change b.hom (n + 1) (L₁.d n x.1 + f₁.hom (n + 1) x.2) =
        L₂.d n (b.hom n x.1) + f₂.hom (n + 1) (a.hom (n + 1) x.2)
      rw [map_add, b.comm_d, hc]
    · change a.hom ((n + 1) + 1) (mappingConeDifferential f₁ n x).2 =
        (mappingConeDifferential f₂ n ((b.hom n).prodMap (a.hom (n + 1)) x)).2
      rw [mappingConeDifferential_pair, mappingConeDifferential_pair]
      change a.hom ((n + 1) + 1) (-K₁.d (n + 1) x.2) =
        -K₂.d (n + 1) (a.hom (n + 1) x.2)
      rw [map_neg, a.comm_d]
  comm_smul p i x c := by
    change (b.hom (p + i) (mappingConeSmul p i x c).1,
      a.hom ((p + i) + 1) (mappingConeSmul p i x c).2) =
      mappingConeSmul p i (b.hom p x.1, a.hom (p + 1) x.2) c
    rw [mappingConeSmul_eq, mappingConeSmul_eq]
    exact Prod.ext (b.comm_smul p i x.1 c) ((shiftMap a 1).comm_smul p i x.2 c)

/-- The map of mapping cones induced by a strict square is componentwise. -/
@[simp] theorem map_hom {K₁ L₁ K₂ L₂ : DifferentialGradedModule.{u, v} A}
    {f₁ : K₁ ⟶ L₁} {f₂ : K₂ ⟶ L₂} (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
    (comm : f₁ ≫ b = a ≫ f₂) (n : ℤ) :
    (map a b comm).hom n = (b.hom n).prodMap (a.hom (n + 1)) := rfl

/-- A strict-square cone map commutes with the canonical target inclusions. -/
theorem inclusion_naturality {K₁ L₁ K₂ L₂ : DifferentialGradedModule.{u, v} A}
    {f₁ : K₁ ⟶ L₁} {f₂ : K₂ ⟶ L₂} (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
    (comm : f₁ ≫ b = a ≫ f₂) :
    inclusion f₁ ≫ map a b comm = b ≫ inclusion f₂ := by
  apply mappingCone_hom_ext
  intro n x
  change (b.hom n x, a.hom (n + 1) 0) = (b.hom n x, 0)
  rw [map_zero]

/-- A strict-square cone map commutes with the canonical shifted-source projections. -/
theorem projection_naturality {K₁ L₁ K₂ L₂ : DifferentialGradedModule.{u, v} A}
    {f₁ : K₁ ⟶ L₁} {f₂ : K₂ ⟶ L₂} (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
    (comm : f₁ ≫ b = a ≫ f₂) :
    map a b comm ≫ projection f₂ =
      projection f₁ ≫ (shiftMap a 1 : shift K₁ 1 ⟶ shift K₂ 1) := by
  apply mappingCone_hom_ext
  intro n x
  rfl

end MappingCone

/-- The textbook product order `L^n × K^(n + 1)` is canonically isomorphic to the degree-`n`
term of Mathlib's mapping cone of the underlying cochain map. -/
noncomputable def mappingConeXIsoCochainMappingCone
    {K L : DifferentialGradedModule.{u, v} A} (f : K ⟶ L) (n : ℤ) :
    (mappingCone f).toCochainComplex.X n ≅
      (CochainComplex.mappingCone (Hom.toCochainMap f)).X n :=
  (LinearEquiv.prodComm R (L.X n) (K.X (n + 1))).toModuleIso ≪≫
    (ModuleCat.biprodIsoProd (K.X (n + 1)) (L.X n)).symm ≪≫
      (homotopyCofiber.XIsoBiprod (Hom.toCochainMap f) n (n + 1) rfl).symm

/-- The comparison identifies the shifted-source projection with the second coordinate. -/
private theorem mappingConeXIso_fst
    {K L : DifferentialGradedModule.{u, v} A} (f : K ⟶ L) (n : ℤ) :
    (mappingConeXIsoCochainMappingCone f n).hom ≫
      homotopyCofiber.fstX (Hom.toCochainMap f) n (n + 1) rfl =
        ModuleCat.ofHom (LinearMap.snd R (L.X n) (K.X (n + 1))) := by
  simp only [mappingConeXIsoCochainMappingCone, Iso.trans_hom, Iso.symm_hom,
    homotopyCofiber.fstX, Category.assoc, Iso.inv_hom_id_assoc,
    ModuleCat.biprodIsoProd_inv_comp_fst]
  rfl

/-- The comparison identifies the target projection with the first coordinate. -/
private theorem mappingConeXIso_snd
    {K L : DifferentialGradedModule.{u, v} A} (f : K ⟶ L) (n : ℤ) :
    (mappingConeXIsoCochainMappingCone f n).hom ≫
      homotopyCofiber.sndX (Hom.toCochainMap f) n =
        ModuleCat.ofHom (LinearMap.fst R (L.X n) (K.X (n + 1))) := by
  have hs : homotopyCofiber.sndX (Hom.toCochainMap f) n =
      (homotopyCofiber.XIsoBiprod (Hom.toCochainMap f) n (n + 1) rfl).hom ≫ biprod.snd := by
    apply homotopyCofiber.ext_from_X (Hom.toCochainMap f) (n + 1) n rfl <;> simp
  rw [hs]
  simp only [mappingConeXIsoCochainMappingCone, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, ModuleCat.biprodIsoProd_inv_comp_snd]
  rfl

/-- The degreewise comparison with Mathlib's mapping cone commutes with differentials. -/
theorem mappingConeXIsoCochainMappingCone_comm
    {K L : DifferentialGradedModule.{u, v} A} (f : K ⟶ L) (i j : ℤ)
    (hij : (ComplexShape.up ℤ).Rel i j) :
    (mappingConeXIsoCochainMappingCone f i).hom ≫
        (CochainComplex.mappingCone (Hom.toCochainMap f)).d i j =
      (mappingCone f).toCochainComplex.d i j ≫
        (mappingConeXIsoCochainMappingCone f j).hom := by
  obtain rfl : j = i + 1 := by simpa using hij.symm
  change (mappingConeXIsoCochainMappingCone f i).hom ≫
      homotopyCofiber.d (Hom.toCochainMap f) i (i + 1) =
    (mappingCone f).toCochainComplex.d i (i + 1) ≫
      (mappingConeXIsoCochainMappingCone f (i + 1)).hom
  apply homotopyCofiber.ext_to_X (Hom.toCochainMap f) (i + 1) ((i + 1) + 1) rfl
  · rw [Category.assoc, homotopyCofiber.d_fstX _ i (i + 1) ((i + 1) + 1) rfl rfl,
      Preadditive.comp_neg, ← Category.assoc, mappingConeXIso_fst,
      Category.assoc, mappingConeXIso_fst]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp [toCochainComplex_d, mappingConeDifferential, mappingConeTerm]
  · rw [Category.assoc, homotopyCofiber.d_sndX _ i (i + 1) rfl,
      Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
      mappingConeXIso_fst, mappingConeXIso_snd, Category.assoc, mappingConeXIso_snd]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp [toCochainComplex_d, mappingConeDifferential, mappingConeTerm, add_comm]

/-- The underlying cochain complex of a differential graded mapping cone is canonically
isomorphic to Mathlib's mapping cone of the underlying cochain map. -/
noncomputable def mappingConeToCochainMappingCone
    {K L : DifferentialGradedModule.{u, v} A} (f : K ⟶ L) :
    (mappingCone f).toCochainComplex ≅
      CochainComplex.mappingCone (Hom.toCochainMap f) :=
  HomologicalComplex.Hom.isoOfComponents
    (mappingConeXIsoCochainMappingCone f)
    (mappingConeXIsoCochainMappingCone_comm f)

/-- Under the canonical comparison, the DG-module cone inclusion is Mathlib's mapping-cone
inclusion of the target complex. -/
theorem mappingCone_inclusion_toCochain
    {K L : DifferentialGradedModule.{u, v} A} (f : K ⟶ L) :
    Hom.toCochainMap (MappingCone.inclusion f) ≫
        (mappingConeToCochainMappingCone f).hom =
      CochainComplex.mappingCone.inr (Hom.toCochainMap f) := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (Hom.toCochainMap (MappingCone.inclusion f)).f n ≫
    (mappingConeXIsoCochainMappingCone f n).hom =
      homotopyCofiber.inrX (Hom.toCochainMap f) n
  apply homotopyCofiber.ext_to_X (Hom.toCochainMap f) n (n + 1) rfl
  · rw [Category.assoc, mappingConeXIso_fst, homotopyCofiber.inrX_fstX]
    rfl
  · rw [Category.assoc, mappingConeXIso_snd, homotopyCofiber.inrX_sndX]
    rfl

end DifferentialGradedModule
