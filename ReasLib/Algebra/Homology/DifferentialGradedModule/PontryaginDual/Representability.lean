module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Graded
public import ReasLib.Algebra.Homology.DifferentialGradedModule.MappingCone
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy.Shift
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PontryaginDual.Right

/-!
# Representability by the dual regular module

The enriched Hom complex `Hom_A(M, Aᵛ)` is canonically the Pontryagin dual complex `Mᵛ`.
Combining this comparison with the generic shifted-Hom API identifies ordinary morphisms with
cycles and homotopy-category morphisms with homology.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.PontryaginRepresentable

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

private theorem castLinearMap_add {M N N' : ModuleCat.{v} R} (h : N = N')
    (f g : M →ₗ[R] N) :
    ModuleCat.castLinearMap h (f + g) =
      ModuleCat.castLinearMap h f + ModuleCat.castLinearMap h g := by
  cases h
  rfl

private theorem castLinearMap_smul {M N N' : ModuleCat.{v} R} (h : N = N')
    (r : R) (f : M →ₗ[R] N) :
    ModuleCat.castLinearMap h (r • f) = r • ModuleCat.castLinearMap h f := by
  cases h
  rfl

/-- Evaluate a homogeneous map `M ⟶ Aᵛ` on the unit of `A`. -/
@[stacks 09K4 "unit evaluation from the enriched Hom component"]
def characterOfGradedHom (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (f : GradedHom A M A.dualRegularModule k) : CharacterModule (M.X (-k)) :=
  (AddMonoidHom.eval A.one).comp
    (ModuleCat.castLinearMap
      ((congrArg A.dualRegularModule.X (neg_add_cancel k)).trans rfl)
      (f (-k))).toAddMonoidHom

/-- Unit evaluation is additive in the homogeneous map. -/
theorem characterOfGradedHom_add (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (f g : GradedHom A M A.dualRegularModule k) :
    characterOfGradedHom M k (f + g) =
      characterOfGradedHom M k f + characterOfGradedHom M k g := by
  ext x
  let e : A.dualRegularModule.X (-k + k) =
      ModuleCat.of R (CharacterModule (A.X 0)) :=
    (congrArg A.dualRegularModule.X (neg_add_cancel k)).trans rfl
  change (ModuleCat.castLinearMap e (f (-k) + g (-k)) x) A.one =
    (ModuleCat.castLinearMap e (f (-k)) x) A.one +
      (ModuleCat.castLinearMap e (g (-k)) x) A.one
  rw [castLinearMap_add]
  rfl

/-- Unit evaluation is linear in the homogeneous map. -/
theorem characterOfGradedHom_smul (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (r : R) (f : GradedHom A M A.dualRegularModule k) :
    characterOfGradedHom M k (r • f) = r • characterOfGradedHom M k f := by
  ext x
  let e : A.dualRegularModule.X (-k + k) =
      ModuleCat.of R (CharacterModule (A.X 0)) :=
    (congrArg A.dualRegularModule.X (neg_add_cancel k)).trans rfl
  change (ModuleCat.castLinearMap e (r • f (-k)) x) A.one =
    (ModuleCat.castLinearMap e (f (-k)) (r • x)) A.one
  rw [castLinearMap_smul, (ModuleCat.castLinearMap e (f (-k))).map_smul]
  rfl

/-- Unit evaluation as a linear map from the enriched Hom component to the character module. -/
@[stacks 09K4 "linear unit evaluation into the character module"]
def toCharacter (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    GradedHom A M A.dualRegularModule k →ₗ[R] CharacterModule (M.X (-k)) where
  toFun := characterOfGradedHom M k
  map_add' := characterOfGradedHom_add M k
  map_smul' := characterOfGradedHom_smul M k

/-- A character of `M^{-k}` paired with the right action of `A`. -/
@[stacks 09K4 "right-action pairing of a character with a homogeneous element"]
def pairingValue (M : DifferentialGradedModule.{u, v} A) (k n : ℤ)
    (c : CharacterModule (M.X (-k))) (x : M.X n) :
    CharacterModule (A.X (-(n + k))) :=
  CharacterModule.dual
    (ModuleCat.castLinearMap
      (congrArg M.X
        ((congrArg (fun z : ℤ ↦ n + z) (Int.neg_add (a := n) (b := k))).trans
          (add_neg_cancel_left n (-k))))
      (M.smul n (-(n + k)) x)) c

/-- The action pairing is additive in the module variable. -/
theorem pairingValue_add (M : DifferentialGradedModule.{u, v} A) (k n : ℤ)
    (c : CharacterModule (M.X (-k))) (x y : M.X n) :
    pairingValue M k n c (x + y) = pairingValue M k n c x + pairingValue M k n c y := by
  unfold pairingValue
  rw [map_add, castLinearMap_add]
  ext a
  exact c.map_add _ _

/-- The action pairing is linear in the module variable. -/
theorem pairingValue_smul (M : DifferentialGradedModule.{u, v} A) (k n : ℤ)
    (c : CharacterModule (M.X (-k))) (r : R) (x : M.X n) :
    pairingValue M k n c (r • x) = r • pairingValue M k n c x := by
  let e : M.X (n + -(n + k)) = M.X (-k) :=
    congrArg M.X
      ((congrArg (fun z : ℤ ↦ n + z) (Int.neg_add (a := n) (b := k))).trans
        (add_neg_cancel_left n (-k)))
  let f := ModuleCat.castLinearMap e (M.smul n (-(n + k)) x)
  unfold pairingValue
  rw [map_smul, castLinearMap_smul]
  ext a
  change c (r • f a) = c (f (r • a))
  rw [f.map_smul]

/-- A character of `M^{-k}` induces the degree-`n` component of an `A`-linear homogeneous map
to `Aᵛ`. -/
@[stacks 09K4 "degreewise action pairing as a linear map"]
def pairingHom (M : DifferentialGradedModule.{u, v} A) (k n : ℤ)
    (c : CharacterModule (M.X (-k))) :
    M.X n →ₗ[R] CharacterModule (A.X (-(n + k))) where
  toFun := pairingValue M k n c
  map_add' := pairingValue_add M k n c
  map_smul' := pairingValue_smul M k n c

/-- A character of `M^{-k}` extends along the right `A`-action to a homogeneous `A`-linear map
`M ⟶ Aᵛ` of degree `k`. -/
@[stacks 09K4 "extension of a character to a homogeneous enriched Hom map"]
def gradedHomOfCharacter (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (c : CharacterModule (M.X (-k))) : GradedHom A M A.dualRegularModule k :=
  ⟨fun n ↦ ModuleCat.castLinearMap rfl (pairingHom M k n c),
    sorry⟩

section GoodSub

set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true in
attribute [local reducible] toGraded

private theorem castAction {N : ℤ → ModuleCat.{v} R} {P Q : ModuleCat.{v} R}
    {i j : ℤ} (h : i = j) (f : P →ₗ[R] Q →ₗ[R] N i) (x : P) (a : Q) :
    ModuleCat.castLinearMap
        (congrArg (fun n ↦ ModuleCat.of R (Q →ₗ[R] N n)) h) f x a =
      cast (congrArg (fun n ↦ (N n : Type v)) h) (f x a) := by
  cases h
  rfl

/-- A character gives a graded map into the corresponding shift of the dual regular module.
This is the same action-pairing formula, without imposing closedness. -/
def gradedMapOfCharacter (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (c : CharacterModule (M.X (-k))) :
    Graded.Hom M.toGraded (Aᵛ[k]).toGraded where
  hom n := gradedHomOfCharacter M k c n
  comm_smul p i x a := by
    change gradedHomOfCharacter M k c (p + i) (M.smul p i x a) =
      ModuleCat.castLinearMap
        (congrArg (fun n ↦ ModuleCat.of R (A.X i →ₗ[R] A.dualRegularModule.X n))
          (shift_smul_index p i k)) (A.dualRegularModule.smul (p + k) i) _ a
    rw [castAction (shift_smul_index p i k)]
    exact (gradedHomOfCharacter M k c).property p i x a

/-- Coordinates of the canonical lift of a graded map to the identity cone. -/
def identityConeLiftLinear {M N : DifferentialGradedModule.{u, v} A}
    (f : Graded.Hom M.toGraded N.toGraded) (n : ℤ) :
    M.X n →ₗ[R] (mappingCone (𝟙 N)).X n :=
  (f.hom n).prod (((f.hom (n + 1)).comp (M.d n)) - (N.d n).comp (f.hom n))

/-- The differential defect of a degree-zero graded map is graded `A`-linear of degree one;
together with the original map it respects the diagonal identity-cone action. -/
theorem identityConeLift_comm_smul {M N : DifferentialGradedModule.{u, v} A}
    (f : Graded.Hom M.toGraded N.toGraded) (p i : ℤ) (x : M.X p) (a : A.X i) :
    identityConeLiftLinear f (p + i) (M.smul p i x a) =
      (mappingCone (𝟙 N)).smul p i (identityConeLiftLinear f p x) a := sorry

/-- Lift an arbitrary graded map `h` to the DG map `x ↦ (h x, h (d x) - d (h x))`.
The identity cone is the dual two-generator disk used in the good-sub construction. -/
def identityConeLift {M N : DifferentialGradedModule.{u, v} A}
    (f : Graded.Hom M.toGraded N.toGraded) : M ⟶ mappingCone (𝟙 N) where
  hom := identityConeLiftLinear f
  comm_d n x := by
    apply Prod.ext
    · change f.hom (n + 1) (M.d n x) =
        N.d n (f.hom n x) + (f.hom (n + 1) (M.d n x) - N.d n (f.hom n x))
      abel
    · change f.hom (n + 1 + 1) (M.d (n + 1) (M.d n x)) -
          N.d (n + 1) (f.hom (n + 1) (M.d n x)) =
        0 + -(N.d (n + 1) (f.hom (n + 1) (M.d n x) - N.d n (f.hom n x)))
      rw [zero_add, M.d_sq, map_zero, map_sub, N.d_sq]
      abel
  comm_smul := identityConeLift_comm_smul f

@[simp] theorem identityConeLift_apply {M N : DifferentialGradedModule.{u, v} A}
    (f : Graded.Hom M.toGraded N.toGraded) (n : ℤ) (x : M.X n) :
    (identityConeLift f).hom n x =
      (f.hom n x, f.hom (n + 1) (M.d n x) - N.d n (f.hom n x)) := rfl

end GoodSub

/-- Extension along the action is additive in the character. -/
theorem gradedHomOfCharacter_add (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (c d : CharacterModule (M.X (-k))) :
    gradedHomOfCharacter M k (c + d) =
      gradedHomOfCharacter M k c + gradedHomOfCharacter M k d := by
  apply Subtype.ext
  funext n
  apply LinearMap.ext
  intro x
  change pairingValue M k n (c + d) x =
    pairingValue M k n c x + pairingValue M k n d x
  exact map_add _ _ _

/-- Extension along the action is linear in the character. -/
theorem gradedHomOfCharacter_smul (M : DifferentialGradedModule.{u, v} A) (k : ℤ)
    (r : R) (c : CharacterModule (M.X (-k))) :
    gradedHomOfCharacter M k (r • c) = r • gradedHomOfCharacter M k c := by
  apply Subtype.ext
  funext n
  apply LinearMap.ext
  intro x
  change pairingValue M k n (r • c) x = r • pairingValue M k n c x
  exact map_smul _ _ _

/-- Extension along the action as a linear map into the enriched Hom component. -/
@[stacks 09K4 "linear extension from characters to the enriched Hom component"]
def fromCharacter (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    CharacterModule (M.X (-k)) →ₗ[R] GradedHom A M A.dualRegularModule k where
  toFun := gradedHomOfCharacter M k
  map_add' := gradedHomOfCharacter_add M k
  map_smul' := gradedHomOfCharacter_smul M k

/-- Unit evaluation identifies the degree-`k` enriched Hom component with characters of
`M^{-k}`. -/
@[stacks 09K4 "degreewise enriched Hom-character equivalence"]
def gradedHomEquivCharacter (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    GradedHom A M A.dualRegularModule k ≃ₗ[R] CharacterModule (M.X (-k)) where
  toLinearMap := toCharacter M k
  invFun := fromCharacter M k
  left_inv := sorry
  right_inv := sorry

/-- Evaluation on the unit defines a cochain map `Hom_A(M, Aᵛ) ⟶ Mᵛ`. -/
@[stacks 09K4 "enriched Hom to Pontryagin-dual cochain map"]
def homComplexToDual (M : DifferentialGradedModule.{u, v} A) :
    DifferentialGradedCategory.homComplex M A.dualRegularModule ⟶
      M.pontryaginDual.toCochainComplex where
  f k := ModuleCat.ofHom (gradedHomEquivCharacter M k).toLinearMap
  comm' := sorry

/-- Extension along the right action defines the inverse cochain map `Mᵛ ⟶ Hom_A(M, Aᵛ)`. -/
@[stacks 09K4 "Pontryagin-dual to enriched Hom cochain map"]
def dualToHomComplex (M : DifferentialGradedModule.{u, v} A) :
    M.pontryaginDual.toCochainComplex ⟶
      DifferentialGradedCategory.homComplex M A.dualRegularModule where
  f k := ModuleCat.ofHom (gradedHomEquivCharacter M k).symm.toLinearMap
  comm' := by
    intro i j h
    ext x
    apply (gradedHomEquivCharacter M j).injective
    have hc := congrArg (fun f ↦ f ((gradedHomEquivCharacter M i).symm x))
      ((homComplexToDual M).comm i j)
    change (M.pontryaginDual.toCochainComplex.d i j)
        ((gradedHomEquivCharacter M i) ((gradedHomEquivCharacter M i).symm x)) =
      (gradedHomEquivCharacter M j)
        (((DifferentialGradedCategory.homComplex M A.dualRegularModule).d i j)
          ((gradedHomEquivCharacter M i).symm x)) at hc
    change (gradedHomEquivCharacter M j)
        (((DifferentialGradedCategory.homComplex M A.dualRegularModule).d i j)
          ((gradedHomEquivCharacter M i).symm x)) =
      (gradedHomEquivCharacter M j) ((gradedHomEquivCharacter M j).symm
        ((M.pontryaginDual.toCochainComplex.d i j) x))
    rw [LinearEquiv.apply_symm_apply] at hc
    rw [LinearEquiv.apply_symm_apply]
    exact hc.symm

/-- The forward cochain comparison is degreewise unit evaluation. -/
@[simp, stacks 09K4 "component of the enriched Hom to Pontryagin-dual map"]
theorem homComplexToDual_f (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    (homComplexToDual M).f k =
      ModuleCat.ofHom (gradedHomEquivCharacter M k).toLinearMap := rfl

/-- The inverse cochain comparison is degreewise extension along the right action. -/
@[simp, stacks 09K4 "component of the Pontryagin-dual to enriched Hom map"]
theorem dualToHomComplex_f (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    (dualToHomComplex M).f k =
      ModuleCat.ofHom (gradedHomEquivCharacter M k).symm.toLinearMap := rfl

/-- Lemma 22.19.3 (09K4), enriched core: evaluation on the unit identifies
`Hom_A(M, Aᵛ)` with the Pontryagin dual complex `Mᵛ`. -/
@[stacks 09K4 "internal Hom into the dual regular module"]
def homComplexIsoDual (M : DifferentialGradedModule.{u, v} A) :
    DifferentialGradedCategory.homComplex M A.dualRegularModule ≅
      M.pontryaginDual.toCochainComplex where
  hom := homComplexToDual M
  inv := dualToHomComplex M
  hom_inv_id := by
    ext k x
    exact (gradedHomEquivCharacter M k).symm_apply_apply x
  inv_hom_id := by
    ext k x
    exact (gradedHomEquivCharacter M k).apply_symm_apply x

/-- The Hom-complex comparison induces an isomorphism on degree-`k` cycles. -/
@[stacks 09K4 "cycle-level Hom-complex and Pontryagin-dual isomorphism"]
def cyclesIsoDual (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    (DifferentialGradedCategory.homComplex M A.dualRegularModule).cycles k ≅
      M.pontryaginDual.cycles k :=
  HomologicalComplex.cyclesMapIso (homComplexIsoDual M) k

/-- The Hom-complex comparison induces an isomorphism on degree-`k` homology. -/
@[stacks 09K4 "homology-level Hom-complex and Pontryagin-dual isomorphism"]
def homologyIsoDual (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    (DifferentialGradedCategory.homComplex M A.dualRegularModule).homology k ≅
      M.pontryaginDual.homology k :=
  HomologicalComplex.homologyMapIso (homComplexIsoDual M) k

/-- DG-module morphisms `M ⟶ Aᵛ[k]` are canonically the degree-`k` cycles of the Pontryagin
dual complex `Mᵛ`, linearly over `R`. -/
@[stacks 09K4]
noncomputable def homLinearEquivDualCycles
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    (M ⟶ Aᵛ[k]) ≃ₗ[R] M.pontryaginDual.cycles k :=
  (Homotopy.shiftHomLinearEquivCycles M A.dualRegularModule k).trans
    (cyclesIsoDual M k).toLinearEquiv

/-- Lemma 22.19.3 (1) (09K4), unbundled form: DG-module morphisms `M ⟶ Aᵛ[k]` are
canonically the degree-`k` cycles of `Mᵛ`. -/
@[stacks 09K4]
def homEquivDualCycles (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    (M ⟶ Aᵛ[k]) ≃ M.pontryaginDual.cycles k :=
  (homLinearEquivDualCycles M k).toEquiv

/-- Homotopy-category morphisms `M ⟶ Aᵛ[k]` are canonically the degree-`k` homology of the
Pontryagin dual complex `Mᵛ`, linearly over `R`. -/
@[stacks 09K4]
noncomputable def homotopyLinearEquivDualHomology
    (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    ((toK A).obj M ⟶ (toK A).obj Aᵛ[k]) ≃ₗ[R] M.pontryaginDual.homology k :=
  (Homotopy.shiftHomotopyLinearEquivHomology M A.dualRegularModule k).trans
    (homologyIsoDual M k).toLinearEquiv

/-- Lemma 22.19.3 (2) (09K4), unbundled form: homotopy-category morphisms `M ⟶ Aᵛ[k]`
are canonically the degree-`k` homology of `Mᵛ`. -/
@[stacks 09K4]
def homotopyEquivDualHomology (M : DifferentialGradedModule.{u, v} A) (k : ℤ) :
    ((toK A).obj M ⟶ (toK A).obj Aᵛ[k]) ≃ M.pontryaginDual.homology k :=
  (homotopyLinearEquivDualHomology M k).toEquiv

end DifferentialGradedModule.PontryaginRepresentable
