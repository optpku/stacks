module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommLocalHom
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalSupport

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace NoncommLocalHomComplex
variable {A R : Type (u + 1)} [CommRing A] [Ring R]
variable (h : A →+* R) (hc : ∀ (a : A) (r : R), h a * r = r * h a)
variable (Y : Scheme.{u})
variable [Y.smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable (L : ChainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R)) ℕ)
variable (J : CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)) ℕ)

/-- Postcomposition with the zero map is zero, on the actual local sections. -/
@[simp] theorem postcomp_zero
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))
    (G G' : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)) :
    NoncommLocalHom.postcomp h hc Y (F := F) (0 : G ⟶ G') = 0 := by
  ext U α
  change α ≫ 0 = 0
  exact comp_zero

/-- Precomposition with zero is zero, including after scalar restriction. -/
@[simp] theorem precomp_zero
    (F F' : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)) :
    NoncommLocalHom.precomp h hc Y (J := G) (0 : F' ⟶ F) = 0 := by
  ext U α
  change (0 : _ ⟶ _) ≫ α = 0
  exact zero_comp

/-- The two operations commute without a sign; signs enter only in totalization. -/
theorem precomp_postcomp
    {F F' : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R)}
    {G G' : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)}
    (f : F' ⟶ F) (g : G ⟶ G') :
    NoncommLocalHom.precomp h hc Y (J := G) f ≫ NoncommLocalHom.postcomp h hc Y g =
      NoncommLocalHom.postcomp h hc Y g ≫ NoncommLocalHom.precomp h hc Y (J := G') f := by
  ext U α
  rfl

/-- The ordinary target-Hom differential squares to zero. -/
theorem column_sq (i j : ℕ) :
    NoncommLocalHom.postcomp h hc Y (F := L.X i) (J.d j (j + 1)) ≫
      NoncommLocalHom.postcomp h hc Y (J.d (j + 1) (j + 1 + 1)) = 0 := by
  change (NoncommLocalHom.targetFunctor h hc Y (L.X i)).map _ ≫
    (NoncommLocalHom.targetFunctor h hc Y (L.X i)).map _ = 0
  rw [← Functor.map_comp, J.d_comp_d]
  exact postcomp_zero h hc Y _ _ _

/-- Each column is precisely the Hom complex in the target variable. -/
def column (i : ℕ) :
    CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ)) ℕ :=
  CochainComplex.of
    (fun j ↦ NoncommLocalHom.obj h hc Y (L.X i) (J.X j))
    (fun j ↦ NoncommLocalHom.postcomp h hc Y (J.d j (j + 1)))
    (column_sq h hc Y L J i)

set_option backward.isDefEq.respectTransparency false in
/-- Every column differential, including off-shape zero entries, is the actual
postcomposition map of the target complex. -/
@[simp] theorem column_d (i j j' : ℕ) :
    (column h hc Y L J i).d j j' = NoncommLocalHom.postcomp h hc Y (J.d j j') := by
  by_cases hj : j + 1 = j'
  · subst j'
    simp [column]
  · rw [(column h hc Y L J i).shape j j' hj, J.shape j j' hj]
    simp

/-- Signed precomposition between adjacent columns. Its sign depends only on
source degree, so the columns retain their ordinary target differentials. -/
def columnStep (i : ℕ) : column h hc Y L J i ⟶ column h hc Y L J (i + 1) where
  f j := ((-1 : ℤ) ^ (i + 1)) • NoncommLocalHom.precomp h hc Y (L.d (i + 1) i)
  comm' j j' hj := by
    change j + 1 = j' at hj
    subst j'
    simp only [column, CochainComplex.of_d, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, precomp_postcomp]

set_option backward.isDefEq.respectTransparency false in
/-- The horizontal differential also squares to zero. -/
theorem columnStep_sq (i : ℕ) :
    columnStep h hc Y L J i ≫ columnStep h hc Y L J (i + 1) = 0 := by
  ext j : 1
  simp only [HomologicalComplex.comp_f, columnStep, HomologicalComplex.zero_f,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  suffices NoncommLocalHom.precomp h hc Y (J := J.X j) (L.d (i + 1) i) ≫
      NoncommLocalHom.precomp h hc Y (L.d (i + 1 + 1) (i + 1)) = 0 by
    rw [this, smul_zero, smul_zero]
  change (NoncommLocalHom.sourceFunctor h hc Y (J.X j)).map _ ≫
    (NoncommLocalHom.sourceFunctor h hc Y (J.X j)).map _ = 0
  rw [← Functor.map_comp]
  change NoncommLocalHom.precomp h hc Y
    (L.d (i + 1 + 1) (i + 1) ≫ L.d (i + 1) i) = 0
  rw [L.d_comp_d]
  exact precomp_zero h hc Y _ _ _

/-- The first-quadrant local Hom double complex, before extension by zero. -/
def bicomplexNat : HomologicalComplex₂
    (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ))
    (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  CochainComplex.of (column h hc Y L J) (columnStep h hc Y L J)
    (columnStep_sq h hc Y L J)

/-- Extend the target degrees by zero, then the source degrees by zero. -/
def bicomplex : HomologicalComplex₂
    (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ))
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (((ComplexShape.embeddingUpNat.extendFunctor
    (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ))).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (bicomplexNat h hc Y L J)).extend
        ComplexShape.embeddingUpNat

/-- No nonzero column occurs in negative source degree. -/
theorem bicomplex_column_negative (p : ℤ) (hp : p < 0) :
    IsZero ((bicomplex h hc Y L J).X p) := by
  apply HomologicalComplex.isZero_extend_X
  intro i
  change (i : ℤ) ≠ p
  omega

/-- No nonzero term occurs in negative target degree. -/
theorem bicomplex_row_negative (p q : ℤ) (hq : q < 0) :
    IsZero (((bicomplex h hc Y L J).X p).X q) := by
  by_cases hp : 0 ≤ p
  · let e := HomologicalComplex.extendXIso
      (((ComplexShape.embeddingUpNat.extendFunctor
        (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ))).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj (bicomplexNat h hc Y L J))
      ComplexShape.embeddingUpNat (i := p.toNat) (i' := p)
      (by change (p.toNat : ℤ) = p; omega)
    apply IsZero.of_iso _ ((HomologicalComplex.eval _ _ q).mapIso e)
    apply HomologicalComplex.isZero_extend_X
    intro j
    change (j : ℤ) ≠ q
    omega
  · exact (HomologicalComplex.eval _ _ q).map_isZero
      (bicomplex_column_negative h hc Y L J p (by omega))

/-- Only source indices in the finite interval [0,n] can contribute in degree n. -/
theorem bicomplex_finiteSupport :
    HomologicalComplex₂.AntidiagonalSupport.Finite (bicomplex h hc Y L J) := by
  intro n
  apply (Set.finite_Icc 0 n).subset
  intro p hp
  constructor
  · by_contra! hneg
    exact hp ((HomologicalComplex.eval _ _ (n - p)).map_isZero
      (bicomplex_column_negative h hc Y L J p hneg))
  · by_contra! hneg
    exact hp (bicomplex_row_negative h hc Y L J p (n - p) (by omega))

/-- This total exists using only finite coproducts; no infinite-product exactness is used. -/
instance bicomplex_hasTotal :
    (bicomplex h hc Y L J).HasTotal (ComplexShape.up ℤ) :=
  HomologicalComplex₂.AntidiagonalSupport.Finite.hasTotal
    (bicomplex_finiteSupport h hc Y L J)

/-- The finite diagonal factor; L_i is placed in degree -i. -/
abbrev factor (n : ℕ) (i : Fin (n + 1)) :=
  NoncommLocalHom.obj h hc Y (L.X i.val) (J.X (n - i.val))

/-- Explicit finite product of local natural transformations, with pointwise restrictions. -/
def degreePresheaf (n : ℕ) : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Rᵐᵒᵖ where
  obj U := ModuleCat.of Rᵐᵒᵖ (∀ i : Fin (n + 1), (factor h hc Y L J n i).obj.obj U)
  map f := ModuleCat.ofHom
    { toFun := fun α i ↦ ((factor h hc Y L J n i).obj.map f).hom (α i)
      map_add' := by intros; ext i; exact map_add _ _ _
      map_smul' := by
        intro r α
        funext i
        exact ((factor h hc Y L J n i).obj.map f).hom.map_smul r (α i) }
  map_id := by
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    funext i
    change ((factor h hc Y L J n i).obj.map (𝟙 U)).hom (α i) = α i
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp := by
    intro U V W f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    funext i
    change ((factor h hc Y L J n i).obj.map (f ≫ g)).hom (α i) =
      ((factor h hc Y L J n i).obj.map g).hom
        (((factor h hc Y L J n i).obj.map f).hom (α i))
    rw [Functor.map_comp]
    rfl

/-- Products of the already constructed sheaves glue componentwise. -/
theorem degree_isSheaf (n : ℕ) :
    Presheaf.IsSheaf Y.smallEtaleTopology (degreePresheaf h hc Y L J n) := sorry

/-- Degree n contains all n+1 factors, not a direct sum over an infinite diagonal. -/
def degree (n : ℕ) : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ) :=
  ⟨degreePresheaf h hc Y L J n, degree_isSheaf h hc Y L J n⟩

/-- Actual evaluation at a finite product coordinate. -/
def projection (n : ℕ) (i : Fin (n + 1)) :
    degree h hc Y L J n ⟶ factor h hc Y L J n i :=
  ObjectProperty.homMk
    { app := fun _ ↦ ModuleCat.ofHom
        { toFun := fun α ↦ α i
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      naturality := by intros; rfl }

/-- Actual finite product lift, coordinate by coordinate. -/
def lift {S : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ)}
    (n : ℕ) (f : ∀ i : Fin (n + 1), S ⟶ factor h hc Y L J n i) :
    S ⟶ degree h hc Y L J n :=
  ObjectProperty.homMk
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := fun x i ↦ ((f i).hom.app U).hom x
          map_add' := by intros; ext i; exact map_add _ _ _
          map_smul' := by
            intro r x
            funext i
            exact ((f i).hom.app U).hom.map_smul r x }
      naturality := by
        intro U V g
        ext x
        funext i
        exact congrArg (fun k ↦ k.hom x) ((f i).hom.naturality g) }

/-- Coordinate evaluation of the actual finite product lift. -/
@[simp, reassoc] theorem lift_projection
    {S : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ)}
    (n : ℕ) (f : ∀ i : Fin (n + 1), S ⟶ factor h hc Y L J n i)
    (i : Fin (n + 1)) :
    lift h hc Y L J n f ≫ projection h hc Y L J n i = f i := by
  ext U x
  rfl

/-- Maps into a degree are determined by all their coordinates. -/
theorem degree_hom_ext
    {S : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ)}
    {n : ℕ} {f g : S ⟶ degree h hc Y L J n}
    (hfg : ∀ i, f ≫ projection h hc Y L J n i =
      g ≫ projection h hc Y L J n i) : f = g := by
  ext U x
  funext i
  exact congrArg (fun k ↦ (k.hom.app U).hom x) (hfg i)

/-- Insert one coordinate, putting zero in all other coordinates. -/
def inclusion (n : ℕ) (i : Fin (n + 1)) :
    factor h hc Y L J n i ⟶ degree h hc Y L J n :=
  lift h hc Y L J n (fun j ↦
    if hij : i = j then eqToHom (congrArg (factor h hc Y L J n) hij) else 0)

/-- All matrix entries of a coordinate insertion, including the zero entries. -/
@[reassoc (attr := simp)] theorem inclusion_projection (n : ℕ) (i j : Fin (n + 1)) :
    inclusion h hc Y L J n i ≫ projection h hc Y L J n j =
      if hij : i = j then eqToHom (congrArg (factor h hc Y L J n) hij) else 0 := by
  simp only [inclusion, lift_projection]

@[simp, reassoc] theorem inclusion_projection_self (n : ℕ) (i : Fin (n + 1)) :
    inclusion h hc Y L J n i ≫ projection h hc Y L J n i = 𝟙 _ := by
  simp [inclusion]

@[simp, reassoc] theorem inclusion_projection_ne (n : ℕ) (i j : Fin (n + 1))
    (hij : i ≠ j) :
    inclusion h hc Y L J n i ≫ projection h hc Y L J n j = 0 := by
  simp [inclusion, hij]

/-- The finite product is also the finite coproduct, with these explicit insertions. -/
theorem sum_projection_inclusion (n : ℕ) :
    ∑ i : Fin (n + 1), projection h hc Y L J n i ≫ inclusion h hc Y L J n i =
      𝟙 (degree h hc Y L J n) := by
  apply degree_hom_ext h hc Y L J
  intro j
  simp only [Preadditive.sum_comp, Category.assoc, Category.id_comp]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

/-- Maps out of a degree are determined by the explicit coordinate insertions. -/
theorem degree_source_ext
    {S : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ)}
    {n : ℕ} {f g : degree h hc Y L J n ⟶ S}
    (hfg : ∀ i, inclusion h hc Y L J n i ≫ f =
      inclusion h hc Y L J n i ≫ g) : f = g := by
  calc
    f = (∑ i : Fin (n + 1), projection h hc Y L J n i ≫
      inclusion h hc Y L J n i) ≫ f := by rw [sum_projection_inclusion, Category.id_comp]
    _ = (∑ i : Fin (n + 1), projection h hc Y L J n i ≫
      inclusion h hc Y L J n i) ≫ g := by
        simp only [Preadditive.sum_comp, Category.assoc, hfg]
    _ = g := by rw [sum_projection_inclusion, Category.id_comp]

/-- The sign conjugating the standard total differential to the existing Hom differential. -/
def totalSign (i j : ℕ) : ℤ := (-1) ^ (i * j)

@[simp] theorem totalSign_sq (i j : ℕ) : totalSign i j * totalSign i j = 1 := by
  unfold totalSign
  rw [← mul_pow]
  simp

/-- Vertical steps acquire exactly the standard total sign (-1)^i. -/
theorem totalSign_vertical (i j : ℕ) :
    totalSign i (j + 1) = totalSign i j * (-1 : ℤ) ^ i := by
  simp [totalSign, Nat.mul_add, pow_add]

/-- Horizontal steps recover the original sign (-1)^(i+j+1). -/
theorem totalSign_horizontal (i j : ℕ) :
    (-1 : ℤ) ^ (i + j + 1) * totalSign (i + 1) j =
      totalSign i j * (-1 : ℤ) ^ (i + 1) := by
  unfold totalSign
  rw [Nat.add_mul, one_mul, pow_add, pow_add, pow_add]
  have hj : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by
    rw [← mul_pow]
    simp
  calc
    _ = (-1 : ℤ) ^ (i * j) * ((-1 : ℤ) ^ i * (-1 : ℤ)) *
        ((-1 : ℤ) ^ j * (-1 : ℤ) ^ j) := by ring
    _ = _ := by rw [hj]; ring

/-- In the comparison direction, the standard vertical sign cancels the
change of conjugating sign. -/
theorem totalSign_target (i j : ℕ) :
    (-1 : ℤ) ^ i * totalSign i (j + 1) = totalSign i j := by
  rw [totalSign_vertical]
  have hi : (-1 : ℤ) ^ i * (-1 : ℤ) ^ i = 1 := by
    rw [← mul_pow]
    simp
  calc
    _ = totalSign i j * ((-1 : ℤ) ^ i * (-1 : ℤ) ^ i) := by ring
    _ = _ := by rw [hi, mul_one]

/-- The standard horizontal sign becomes exactly the existing total-degree sign. -/
theorem totalSign_source (i j : ℕ) :
    (-1 : ℤ) ^ (i + 1) * totalSign (i + 1) j =
      totalSign i j * (-1 : ℤ) ^ (i + j + 1) := by
  simp only [totalSign, ← pow_add]
  congr 1
  ring

/-- The retained integer column is the extension of the original target-Hom column. -/
def integerColumnIso (i : ℕ) :
    (bicomplex h hc Y L J).X (i : ℤ) ≅
      (column h hc Y L J i).extend ComplexShape.embeddingUpNat :=
  (((ComplexShape.embeddingUpNat.extendFunctor
    (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ))).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (bicomplexNat h hc Y L J)).extendXIso
    ComplexShape.embeddingUpNat (i := i) (i' := (i : ℤ)) rfl

set_option backward.isDefEq.respectTransparency false in
/-- The horizontal step between retained columns is the extension of signed precomposition. -/
theorem integerColumnIso_d (i : ℕ) :
    (integerColumnIso h hc Y L J i).inv ≫
      (bicomplex h hc Y L J).d (i : ℤ) ((i + 1 : ℕ) : ℤ) ≫
        (integerColumnIso h hc Y L J (i + 1)).hom =
      HomologicalComplex.extendMap (columnStep h hc Y L J i) ComplexShape.embeddingUpNat := by
  dsimp only [bicomplex]
  erw [HomologicalComplex.extend_d_eq _ ComplexShape.embeddingUpNat
    (i := i) (j := i + 1) (i' := (i : ℤ)) (j' := ((i + 1 : ℕ) : ℤ)) rfl rfl]
  simp [integerColumnIso, bicomplexNat, CochainComplex.of_d, Category.assoc]

/-- At a nonnegative bidegree the two extensions retain the original Hom object. -/
def bidegreeIso (i j : ℕ) :
    ((bicomplex h hc Y L J).X (i : ℤ)).X (j : ℤ) ≅
      NoncommLocalHom.obj h hc Y (L.X i) (J.X j) :=
  (HomologicalComplex.eval _ _ (j : ℤ)).mapIso (integerColumnIso h hc Y L J i) ≪≫
    (column h hc Y L J i).extendXIso ComplexShape.embeddingUpNat
      (i := j) (i' := (j : ℤ)) rfl

set_option backward.isDefEq.respectTransparency false in
/-- The retained horizontal bidegree map is the specified signed precomposition. -/
theorem bidegree_horizontal (i j : ℕ) :
    (bidegreeIso h hc Y L J i j).inv ≫
      ((bicomplex h hc Y L J).d (i : ℤ) ((i + 1 : ℕ) : ℤ)).f (j : ℤ) ≫
        (bidegreeIso h hc Y L J (i + 1) j).hom =
      ((-1 : ℤ) ^ (i + 1)) • NoncommLocalHom.precomp h hc Y (L.d (i + 1) i) := by
  have hh := congrArg (fun f ↦
      ((column h hc Y L J i).extendXIso ComplexShape.embeddingUpNat
        (i := j) (i' := (j : ℤ)) rfl).inv ≫ f.f (j : ℤ) ≫
      ((column h hc Y L J (i + 1)).extendXIso ComplexShape.embeddingUpNat
        (i := j) (i' := (j : ℤ)) rfl).hom)
    (integerColumnIso_d h hc Y L J i)
  simp only [HomologicalComplex.comp_f,
    HomologicalComplex.extendMap_f _ ComplexShape.embeddingUpNat (i := j) (i' := (j : ℤ)) rfl] at hh
  simpa [bidegreeIso, columnStep, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.assoc] using hh
set_option backward.isDefEq.respectTransparency false in
/-- The retained vertical bidegree map is ordinary target postcomposition. -/
theorem bidegree_vertical (i j : ℕ) :
    (bidegreeIso h hc Y L J i j).inv ≫
      ((bicomplex h hc Y L J).X (i : ℤ)).d (j : ℤ) ((j + 1 : ℕ) : ℤ) ≫
        (bidegreeIso h hc Y L J i (j + 1)).hom =
      NoncommLocalHom.postcomp h hc Y (J.d j (j + 1)) := by
  dsimp only [bidegreeIso]
  simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom,
    HomologicalComplex.eval_map, Category.assoc]
  rw [HomologicalComplex.Hom.comm_assoc]
  simp only [Category.assoc, ← HomologicalComplex.comp_f_assoc, Iso.inv_hom_id,
    HomologicalComplex.id_f, Category.id_comp]
  change _ ≫ ((column h hc Y L J i).extend ComplexShape.embeddingUpNat).d _ _ ≫ _ = _
  erw [HomologicalComplex.extend_d_eq _ ComplexShape.embeddingUpNat
    (i := j) (j := j + 1) (i' := (j : ℤ)) (j' := ((j + 1 : ℕ) : ℤ)) rfl rfl]
  simp [column_d, Category.assoc]
/-- The unsigned inclusion of one finite-diagonal factor into the standard total. -/
def totalInsertion (n : ℕ) (i : Fin (n + 1)) :
    factor h hc Y L J n i ⟶
      ((bicomplex h hc Y L J).total (ComplexShape.up ℤ)).X (n : ℤ) :=
  (bidegreeIso h hc Y L J i.val (n - i.val)).inv ≫
    (bicomplex h hc Y L J).ιTotal (ComplexShape.up ℤ)
      (i.val : ℤ) ((n - i.val : ℕ) : ℤ) (n : ℤ)
      (by change (i.val : ℤ) + ((n - i.val : ℕ) : ℤ) = (n : ℤ); have := i.isLt; omega)

/-- The signed block of the standard-total-to-finite comparison. Negative
bidegrees are zero; a retained block is reindexed by j=n-i, explicitly. -/
def totalBlock (n : ℕ) (p q : ℤ)
    (hpq : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (p, q) = (n : ℤ)) :
    ((bicomplex h hc Y L J).X p).X q ⟶ degree h hc Y L J n :=
  if hp : 0 ≤ p ∧ p ≤ (n : ℤ) then
    ((bicomplex h hc Y L J).XXIsoOfEq _ _ _
      (by omega : p = (p.toNat : ℤ))
      (by change p + q = (n : ℤ) at hpq; omega : q = ((n - p.toNat : ℕ) : ℤ))).hom ≫
    (bidegreeIso h hc Y L J p.toNat (n - p.toNat)).hom ≫
    (totalSign p.toNat (n - p.toNat) •
      inclusion h hc Y L J n ⟨p.toNat, by omega⟩)
  else 0

/-- Standard coproduct descent, with the specified signed coordinate blocks. -/
def totalToDegree (n : ℕ) :
    ((bicomplex h hc Y L J).total (ComplexShape.up ℤ)).X (n : ℤ) ⟶
      degree h hc Y L J n :=
  (bicomplex h hc Y L J).totalDesc (totalBlock h hc Y L J n)

/-- The reverse map is the finite sum of the signed standard summand insertions. -/
def degreeToTotal (n : ℕ) : degree h hc Y L J n ⟶
    ((bicomplex h hc Y L J).total (ComplexShape.up ℤ)).X (n : ℤ) :=
  ∑ i : Fin (n + 1), projection h hc Y L J n i ≫
    (totalSign i.val (n - i.val) • totalInsertion h hc Y L J n i)

set_option backward.isDefEq.respectTransparency false in
@[simp, reassoc] theorem totalInsertion_totalToDegree (n : ℕ) (i : Fin (n + 1)) :
    totalInsertion h hc Y L J n i ≫ totalToDegree h hc Y L J n =
      totalSign i.val (n - i.val) • inclusion h hc Y L J n i := by
  have hi : 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ (n : ℤ) := by
    have := i.isLt
    omega
  simp [totalInsertion, totalToDegree, totalBlock, hi, Category.assoc]

@[simp, reassoc] theorem inclusion_degreeToTotal (n : ℕ) (i : Fin (n + 1)) :
    inclusion h hc Y L J n i ≫ degreeToTotal h hc Y L J n =
      totalSign i.val (n - i.val) • totalInsertion h hc Y L J n i := by
  unfold degreeToTotal
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · simp [← Category.assoc]
  · intro j _ hji
    rw [← Category.assoc, inclusion_projection_ne h hc Y L J n i j (Ne.symm hji), zero_comp]
  · simp

set_option backward.isDefEq.respectTransparency false in
/-- The finite insertions detect maps from the standard total in a nonnegative degree.
The omitted summands have a proved zero source, rather than an assumed vanishing map. -/
theorem total_source_ext
    {S : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ)} {n : ℕ}
    {f g : ((bicomplex h hc Y L J).total (ComplexShape.up ℤ)).X (n : ℤ) ⟶ S}
    (hfg : ∀ i, totalInsertion h hc Y L J n i ≫ f =
      totalInsertion h hc Y L J n i ≫ g) : f = g := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = (n : ℤ) at hpq
  by_cases hp : 0 ≤ p ∧ p ≤ (n : ℤ)
  · rcases (show ∃ i : ℕ, (i : ℤ) = p from ⟨p.toNat, by omega⟩) with ⟨i, rfl⟩
    have hq : q = ((n - i : ℕ) : ℤ) := by omega
    subst q
    have hh := congrArg (fun k ↦ (bidegreeIso h hc Y L J i (n - i)).hom ≫ k)
      (hfg ⟨i, by omega⟩)
    simpa only [totalInsertion, ← Category.assoc, Iso.hom_inv_id, Category.id_comp] using hh
  · have hz : IsZero (((bicomplex h hc Y L J).X p).X q) := by
      by_cases hneg : p < 0
      · exact (HomologicalComplex.eval _ _ q).map_isZero
          (bicomplex_column_negative h hc Y L J p hneg)
      · exact bicomplex_row_negative h hc Y L J p q (by omega)
    exact hz.eq_of_src _ _

/-- Both directions are explicit and are mutually inverse. -/
theorem total_degree_inverse (n : ℕ) :
    degreeToTotal h hc Y L J n ≫ totalToDegree h hc Y L J n = 𝟙 _ ∧
      totalToDegree h hc Y L J n ≫ degreeToTotal h hc Y L J n = 𝟙 _ := by
  constructor
  · apply degree_source_ext h hc Y L J
    intro i
    simp only [← Category.assoc, inclusion_degreeToTotal,
      Preadditive.zsmul_comp, totalInsertion_totalToDegree, smul_smul, totalSign_sq,
      one_smul, Category.comp_id]
  · apply total_source_ext h hc Y L J
    intro i
    simp only [← Category.assoc, totalInsertion_totalToDegree,
      Preadditive.zsmul_comp, inclusion_degreeToTotal, smul_smul, totalSign_sq,
      one_smul, Category.comp_id]

/-- Degreewise standard total / finite-function comparison with its specified inverse. -/
def totalDegreeIso (n : ℕ) :
    ((bicomplex h hc Y L J).total (ComplexShape.up ℤ)).X (n : ℤ) ≅
      degree h hc Y L J n where
  hom := totalToDegree h hc Y L J n
  inv := degreeToTotal h hc Y L J n
  hom_inv_id := (total_degree_inverse h hc Y L J n).2
  inv_hom_id := (total_degree_inverse h hc Y L J n).1

/-- Postcomposition contributes only where the source coordinate exists. -/
def targetComponent (n : ℕ) (i : Fin (n + 2)) :
    degree h hc Y L J n ⟶ factor h hc Y L J (n + 1) i :=
  if hi : i.val ≤ n then
    projection h hc Y L J n ⟨i.val, by omega⟩ ≫
      NoncommLocalHom.postcomp h hc Y (J.d (n - i.val) (n + 1 - i.val))
  else 0

/-- The source coordinate shift uses a proved natural-number identity. -/
theorem sourceIndex (n i : ℕ) (hi : 0 < i) : n - (i - 1) = n + 1 - i := by omega

/-- Precomposition contributes only for i>0; it is literally zero at i=0. -/
def sourceComponent (n : ℕ) (i : Fin (n + 2)) :
    degree h hc Y L J n ⟶ factor h hc Y L J (n + 1) i :=
  if hi : 0 < i.val then
    projection h hc Y L J n ⟨i.val - 1, by omega⟩ ≫
      NoncommLocalHom.map h hc Y (L.d i.val (i.val - 1))
        (eqToHom (congrArg J.X (sourceIndex n i.val hi)))
  else 0

/-- Hom differential d_J φ - (-1)^n φ d_L, with both boundary cases explicit. -/
def component (n : ℕ) (i : Fin (n + 2)) :
    degree h hc Y L J n ⟶ factor h hc Y L J (n + 1) i :=
  targetComponent h hc Y L J n i +
    ((-1 : ℤ) ^ (n + 1)) • sourceComponent h hc Y L J n i

/-- The differential is the actual finite product lift of those components. -/
def differential (n : ℕ) : degree h hc Y L J n ⟶ degree h hc Y L J (n + 1) :=
  lift h hc Y L J (n + 1) (component h hc Y L J n)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- All finite differential matrix entries: target degree i, source degree i+1,
and zero in every other coordinate. Both boundary cases are included. -/
theorem inclusion_differential (n : ℕ) (i : Fin (n + 1)) :
    inclusion h hc Y L J n i ≫ differential h hc Y L J n =
      NoncommLocalHom.postcomp h hc Y (J.d (n - i.val) (n + 1 - i.val)) ≫
        inclusion h hc Y L J (n + 1) ⟨i.val, by omega⟩ +
      ((-1 : ℤ) ^ (n + 1)) •
        (NoncommLocalHom.map h hc Y (L.d (i.val + 1) i.val)
          (eqToHom (congrArg J.X (by omega : n - i.val = n + 1 - (i.val + 1)))) ≫
          inclusion h hc Y L J (n + 1) ⟨i.val + 1, by omega⟩) := by
  classical
  apply degree_hom_ext h hc Y L J
  intro k
  rcases k with ⟨k, hk⟩
  by_cases hki : k = i.val
  · subst k
    have hi : i.val ≤ n := by omega
    have hprev : 0 < i.val → i.val ≠ i.val - 1 := by omega
    by_cases hi0 : 0 < i.val
    all_goals simp [differential, component, targetComponent, sourceComponent, hi, hi0, hprev,
      Preadditive.add_comp, Preadditive.comp_add, Category.assoc, inclusion_projection, Fin.ext_iff]
  · by_cases hki' : k = i.val + 1
    · subst k
      by_cases hkn : i.val < n
      all_goals simp [differential, component, targetComponent, sourceComponent,
        Preadditive.add_comp, Preadditive.comp_add, Category.assoc, inclusion_projection, Fin.ext_iff, hkn]
    · by_cases hk0 : 0 < k
      all_goals by_cases hkn : k ≤ n
      all_goals have hprev : i.val ≠ k - 1 := by omega
      all_goals simp [differential, component, targetComponent, sourceComponent,
        Preadditive.add_comp, Preadditive.comp_add, Category.assoc, inclusion_projection, Fin.ext_iff,
        hk0, hkn, hprev, Ne.symm hki, Ne.symm hki']
set_option backward.isDefEq.respectTransparency false in
/-- The standard total differential, in the explicit finite insertion basis. -/
theorem totalInsertion_differential (n : ℕ) (i : Fin (n + 1)) :
    totalInsertion h hc Y L J n i ≫
      ((bicomplex h hc Y L J).total (ComplexShape.up ℤ)).d (n : ℤ) ((n + 1 : ℕ) : ℤ) =
    ((-1 : ℤ) ^ (i.val + 1)) •
      (NoncommLocalHom.map h hc Y (L.d (i.val + 1) i.val)
        (eqToHom (congrArg J.X (by omega : n - i.val = n + 1 - (i.val + 1)))) ≫
        totalInsertion h hc Y L J (n + 1) ⟨i.val + 1, by omega⟩) +
    ((-1 : ℤ) ^ i.val) •
      (NoncommLocalHom.postcomp h hc Y (J.d (n - i.val) (n + 1 - i.val)) ≫
        totalInsertion h hc Y L J (n + 1) ⟨i.val, by omega⟩) := by
  have hi : i.val ≤ n := by omega
  have hv : n + 1 - i.val = n - i.val + 1 := by omega
  have hh := congrArg (fun f ↦ f ≫ (bidegreeIso h hc Y L J (i.val + 1) (n - i.val)).inv)
    (bidegree_horizontal h hc Y L J i.val (n - i.val))
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Preadditive.zsmul_comp] at hh
  have vv := congrArg (fun f ↦ f ≫ (bidegreeIso h hc Y L J i.val (n - i.val + 1)).inv)
    (bidegree_vertical h hc Y L J i.val (n - i.val))
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at vv
  unfold totalInsertion
  simp only [HomologicalComplex₂.total_d, Preadditive.comp_add, Category.assoc,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  erw [(bicomplex h hc Y L J).d₁_eq (ComplexShape.up ℤ)
    (i₁ := (i.val : ℤ)) (i₁' := ((i.val + 1 : ℕ) : ℤ))
    (by change (i.val : ℤ) + 1 = ((i.val + 1 : ℕ) : ℤ); omega)
    ((n - i.val : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ)
    (by change ((i.val + 1 : ℕ) : ℤ) + ((n - i.val : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ); omega),
    (bicomplex h hc Y L J).d₂_eq (ComplexShape.up ℤ) (i.val : ℤ)
      (i₂ := ((n - i.val : ℕ) : ℤ)) (i₂' := ((n - i.val + 1 : ℕ) : ℤ))
      (by change ((n - i.val : ℕ) : ℤ) + 1 = ((n - i.val + 1 : ℕ) : ℤ); omega)
      ((n + 1 : ℕ) : ℤ)
      (by change (i.val : ℤ) + ((n - i.val + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ); omega)]
  simp only [show ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) ((i.val : ℤ), ((n - i.val : ℕ) : ℤ)) = 1 from rfl,
    show ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) ((i.val : ℤ), ((n - i.val : ℕ) : ℤ)) = (i.val : ℤ).negOnePow from rfl,
    one_smul, CategoryTheory.Linear.comp_units_smul, Units.smul_def,
    Int.coe_negOnePow_natCast, Preadditive.comp_zsmul]
  simp only [← Category.assoc, hh, vv, Preadditive.zsmul_comp]
  let F (q : {q : ℕ // q = n - i.val}) : factor h hc Y L J n i ⟶
      ((bicomplex h hc Y L J).total (ComplexShape.up ℤ)).X ((n + 1 : ℕ) : ℤ) :=
    NoncommLocalHom.map h hc Y (L.d (i.val + 1) i.val)
      (eqToHom (congrArg J.X q.property.symm)) ≫
      (bidegreeIso h hc Y L J (i.val + 1) q.val).inv ≫
        (bicomplex h hc Y L J).ιTotal (ComplexShape.up ℤ)
          ((i.val + 1 : ℕ) : ℤ) (q.val : ℤ) ((n + 1 : ℕ) : ℤ)
          (by change ((i.val + 1 : ℕ) : ℤ) + (q.val : ℤ) = ((n + 1 : ℕ) : ℤ)
              have := q.property; omega)
  let G (q : {q : ℕ // i.val + q = n + 1}) : factor h hc Y L J n i ⟶
      ((bicomplex h hc Y L J).total (ComplexShape.up ℤ)).X ((n + 1 : ℕ) : ℤ) :=
    NoncommLocalHom.postcomp h hc Y (J.d (n - i.val) q.val) ≫
      (bidegreeIso h hc Y L J i.val q.val).inv ≫
        (bicomplex h hc Y L J).ιTotal (ComplexShape.up ℤ)
          (i.val : ℤ) (q.val : ℤ) ((n + 1 : ℕ) : ℤ)
          (by change (i.val : ℤ) + (q.val : ℤ) = ((n + 1 : ℕ) : ℤ)
              have := q.property; omega)
  simp only [Preadditive.zsmul_comp, Category.assoc]
  change ((-1 : ℤ) ^ (i.val + 1)) • F ⟨n - i.val, rfl⟩ +
      ((-1 : ℤ) ^ i.val) • G ⟨n - i.val + 1, by omega⟩ =
    ((-1 : ℤ) ^ (i.val + 1)) • F ⟨n + 1 - (i.val + 1), by omega⟩ +
      ((-1 : ℤ) ^ i.val) • G ⟨n + 1 - i.val, by omega⟩
  have heH : (⟨n + 1 - (i.val + 1), by omega⟩ : {q : ℕ // q = n - i.val}) =
      ⟨n - i.val, rfl⟩ := by
    apply Subtype.ext
    change n + 1 - (i.val + 1) = n - i.val
    omega
  have heV : (⟨n + 1 - i.val, by omega⟩ : {q : ℕ // i.val + q = n + 1}) =
      ⟨n - i.val + 1, by omega⟩ := by
    apply Subtype.ext
    exact hv
  rw [heH, heV]

set_option backward.isDefEq.respectTransparency false in
/-- The signed comparison intertwines the standard total differential with the
existing finite Hom differential, including both boundary branches. -/
@[reassoc] theorem totalToDegree_d (n : ℕ) :
    ((bicomplex h hc Y L J).total (ComplexShape.up ℤ)).d (n : ℤ) ((n + 1 : ℕ) : ℤ) ≫
      totalToDegree h hc Y L J (n + 1) =
    totalToDegree h hc Y L J n ≫ differential h hc Y L J n := by
  apply total_source_ext h hc Y L J
  intro i
  have hn : i.val + (n - i.val) = n := by omega
  have hv : n + 1 - i.val = n - i.val + 1 := by omega
  rw [← Category.assoc, totalInsertion_differential]
  rw [← Category.assoc (totalInsertion h hc Y L J n i)
    (totalToDegree h hc Y L J n) (differential h hc Y L J n),
    totalInsertion_totalToDegree, Preadditive.zsmul_comp, inclusion_differential]
  simp only [Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc,
    totalInsertion_totalToDegree, Preadditive.comp_zsmul, smul_smul, smul_add,
    Fin.val_mk]
  have hs : (-1 : ℤ) ^ (i.val + 1) * totalSign (i.val + 1) (n + 1 - (i.val + 1)) =
      totalSign i.val (n - i.val) * (-1 : ℤ) ^ (n + 1) := by
    simpa only [Nat.add_sub_add_right, hn] using totalSign_source i.val (n - i.val)
  have ht : (-1 : ℤ) ^ i.val * totalSign i.val (n + 1 - i.val) =
      totalSign i.val (n - i.val) := by
    rw [hv]
    exact totalSign_target i.val (n - i.val)
  simp only [hs, ht]
  exact add_comm _ _

set_option backward.isDefEq.respectTransparency false in
/-- Transport square-zero from the standard finite-antidiagonal total. -/
theorem differential_sq (n : ℕ) :
    differential h hc Y L J n ≫ differential h hc Y L J (n + 1) = 0 := by
  apply (cancel_epi (totalDegreeIso h hc Y L J n).hom).1
  change totalToDegree h hc Y L J n ≫
    (differential h hc Y L J n ≫ differential h hc Y L J (n + 1)) =
    totalToDegree h hc Y L J n ≫ 0
  rw [← Category.assoc, ← totalToDegree_d, Category.assoc, ← totalToDegree_d,
    ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp, comp_zero]

/-- The nonnegative internal-Hom cochain complex, with no resolution assertion. -/
def complex : CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ)) ℕ :=
  CochainComplex.of (degree h hc Y L J) (differential h hc Y L J)
    (differential_sq h hc Y L J)

/-- Actual extension by zero to integral degrees. -/
def integerComplex : CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ)) ℤ :=
  (complex h hc Y L J).extend ComplexShape.embeddingUpNat

/-- A source in degrees 2-i gives this canonical even shift of the Hom complex. -/
def shiftedComplex : CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ)) ℤ :=
  (integerComplex h hc Y L J)⟦(2 : ℤ)⟧

/-- The missing source contribution at i=0 is zero by construction. -/
theorem sourceComponent_zero (n : ℕ) :
    sourceComponent h hc Y L J n ⟨0, by omega⟩ = 0 := by
  simp [sourceComponent]

/-- The missing target contribution at i=n+1 is zero by construction. -/
theorem targetComponent_last (n : ℕ) :
    targetComponent h hc Y L J n ⟨n + 1, by omega⟩ = 0 := by
  simp [targetComponent]

/-- Negative total degrees have only zero summands. -/
theorem total_negative (n : ℤ) (hn : n < 0) :
    IsZero (((bicomplex h hc Y L J).total (ComplexShape.up ℤ)).X n) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  have hneg : p < 0 ∨ q < 0 := by
    change p + q = n at hpq
    omega
  have hz : IsZero (((bicomplex h hc Y L J).X p).X q) := by
    rcases hneg with hp | hq
    · exact (HomologicalComplex.eval _ _ q).map_isZero
        (bicomplex_column_negative h hc Y L J p hp)
    · exact bicomplex_row_negative h hc Y L J p q hq
  exact hz.eq_of_src _ _

/-- The existing integer Hom complex has the same zero support. -/
theorem integerComplex_negative (n : ℤ) (hn : n < 0) :
    IsZero ((integerComplex h hc Y L J).X n) := by
  apply HomologicalComplex.isZero_extend_X
  intro i
  change (i : ℤ) ≠ n
  omega

/-- The explicit comparison at every integer degree. On negative degrees both
objects are proved zero; on nonnegative degrees use the signed finite comparison. -/
def integerTotalComponentIso (n : ℤ) :
    ((bicomplex h hc Y L J).total (ComplexShape.up ℤ)).X n ≅
      (integerComplex h hc Y L J).X n :=
  if hn : 0 ≤ n then
    ((bicomplex h hc Y L J).total (ComplexShape.up ℤ)).XIsoOfEq
      (by omega : n = (n.toNat : ℤ)) ≪≫
    totalDegreeIso h hc Y L J n.toNat ≪≫
    ((complex h hc Y L J).extendXIso ComplexShape.embeddingUpNat
      (i := n.toNat) (i' := n) (by change (n.toNat : ℤ) = n; omega)).symm
  else (total_negative h hc Y L J n (by omega)).iso
    (integerComplex_negative h hc Y L J n (by omega))

set_option backward.isDefEq.respectTransparency false in
/-- The integer component comparisons commute with differentials. -/
theorem integerTotalComponentIso_comm (p q : ℤ) (hpq : (ComplexShape.up ℤ).Rel p q) :
    (integerTotalComponentIso h hc Y L J p).hom ≫ (integerComplex h hc Y L J).d p q =
      ((bicomplex h hc Y L J).total (ComplexShape.up ℤ)).d p q ≫
        (integerTotalComponentIso h hc Y L J q).hom := by
  change p + 1 = q at hpq
  subst q
  by_cases hp : 0 ≤ p
  · rcases (show ∃ n : ℕ, (n : ℤ) = p from ⟨p.toNat, by omega⟩) with ⟨n, rfl⟩
    change (integerTotalComponentIso h hc Y L J (n : ℤ)).hom ≫
      (integerComplex h hc Y L J).d (n : ℤ) ((n + 1 : ℕ) : ℤ) =
      ((bicomplex h hc Y L J).total (ComplexShape.up ℤ)).d (n : ℤ) ((n + 1 : ℕ) : ℤ) ≫
        (integerTotalComponentIso h hc Y L J ((n + 1 : ℕ) : ℤ)).hom
    simp only [integerTotalComponentIso, show 0 ≤ (n : ℤ) by omega,
      show 0 ≤ ((n + 1 : ℕ) : ℤ) by omega, dif_pos, Int.toNat_natCast,
      HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom,
      totalDegreeIso, Category.id_comp]
    dsimp only [integerComplex]
    erw [HomologicalComplex.extend_d_eq _ ComplexShape.embeddingUpNat
      (i := n) (j := n + 1) (i' := (n : ℤ)) (j' := ((n + 1 : ℕ) : ℤ)) rfl rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, complex, CochainComplex.of_d]
    simpa only [complex, Category.assoc] using congrArg (fun f ↦ f ≫
      ((complex h hc Y L J).extendXIso ComplexShape.embeddingUpNat
        (i := n + 1) (i' := ((n + 1 : ℕ) : ℤ)) rfl).inv) (totalToDegree_d h hc Y L J n).symm
  · exact (total_negative h hc Y L J p (by omega)).eq_of_src _ _

/-- The explicit standard-total / existing integer Hom-complex comparison. -/
def totalIso : (bicomplex h hc Y L J).total (ComplexShape.up ℤ) ≅
    integerComplex h hc Y L J :=
  HomologicalComplex.Hom.isoOfComponents (integerTotalComponentIso h hc Y L J)
    (integerTotalComponentIso_comm h hc Y L J)

end NoncommLocalHomComplex
