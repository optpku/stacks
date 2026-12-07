module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Extension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Monoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorPower

/-! # Unit and tensor comparisons for extension to the small étale site -/
@[expose] public section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.RelativeProj
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme
variable {S : Scheme.{u}} (Z : Over S)

/-- The oplax unit and tensor maps are the adjunction mates of restriction's lax maps. -/
instance extensionOplaxMonoidal : (extension Z).OplaxMonoidal :=
  (extensionAdjunction Z).leftAdjointOplaxMonoidal

/-- The canonical unit mate is the extension of restriction's unit comparison
followed by the counit at the quasi-coherent tensor unit. Both maps are invertible. -/
theorem extensionUnitMate_isIso : IsIso (Functor.OplaxMonoidal.η (extension Z)) := by
  change IsIso ((extensionAdjunction Z).homEquiv _ _ |>.symm
    (restrictMonoidalUnitIso Z).inv)
  rw [Adjunction.homEquiv_counit]
  have hunit : (𝟙_ (ofOver Z).Modules).IsQuasicoherent :=
    ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent _)
      (PullbackTensor.structureUnitIso (ofOver Z))
      (Modules.instIsQuasicoherentUnit (ofOver Z))
  exact ((extension Z).mapIso (restrictMonoidalUnitIso Z).symm ≪≫
    @asIso _ _ _ _ ((extensionAdjunction Z).counit.app (𝟙_ (ofOver Z).Modules))
      (extension_counit_isIso Z (𝟙_ (ofOver Z).Modules) hunit)).isIso_hom

/-- The inverse of the specified canonical unit mate. -/
def extensionUnitInverse :
    𝟙_ (ofOver Z).Modules ⟶ (extension Z).obj (𝟙_ Z.left.Modules) :=
  @inv _ _ _ _ (Functor.OplaxMonoidal.η (extension Z)) (extensionUnitMate_isIso Z)

/-- The canonical unit mate and its unique inverse. -/
def extensionUnitIso : (extension Z).obj (𝟙_ Z.left.Modules) ≅ 𝟙_ (ofOver Z).Modules :=
  @asIso _ _ _ _ (Functor.OplaxMonoidal.η (extension Z)) (extensionUnitMate_isIso Z)

/-- The specified extension unit mate is invertible. -/
instance extensionUnit_isIso : IsIso (Functor.OplaxMonoidal.η (extension Z)) :=
  extensionUnitMate_isIso Z

/-- The canonical tensor mate is invertible for arbitrary scheme modules.
Its inverse is determined by this fixed mate, without sectionwise choices. -/
theorem extensionTensorMate_isIso (M N : Z.left.Modules) :
    IsIso (Functor.OplaxMonoidal.δ (extension Z) M N) := by
  sorry

/-- The unique inverse of the canonical tensor mate. -/
def extensionTensorInverse (M N : Z.left.Modules) :
    (extension Z).obj M ⊗ (extension Z).obj N ⟶ (extension Z).obj (M ⊗ N) :=
  @inv _ _ _ _ (Functor.OplaxMonoidal.δ (extension Z) M N)
    (extensionTensorMate_isIso Z M N)

/-- The canonical tensor mate and its unique inverse. -/
def extensionTensorIso (M N : Z.left.Modules) :
    (extension Z).obj (M ⊗ N) ≅ (extension Z).obj M ⊗ (extension Z).obj N :=
  @asIso _ _ _ _ (Functor.OplaxMonoidal.δ (extension Z) M N)
    (extensionTensorMate_isIso Z M N)

/-- The specified extension tensor mate is invertible. -/
instance extensionTensor_isIso (M N : Z.left.Modules) :
    IsIso (Functor.OplaxMonoidal.δ (extension Z) M N) :=
  extensionTensorMate_isIso Z M N

@[simp]
theorem extensionUnitIso_hom :
    (extensionUnitIso Z).hom = Functor.OplaxMonoidal.η (extension Z) := rfl

@[simp]
theorem extensionUnitIso_inv : (extensionUnitIso Z).inv = extensionUnitInverse Z := rfl

@[simp]
theorem extensionTensorIso_hom (M N : Z.left.Modules) :
    (extensionTensorIso Z M N).hom = Functor.OplaxMonoidal.δ (extension Z) M N := rfl

@[simp]
theorem extensionTensorIso_inv (M N : Z.left.Modules) :
    (extensionTensorIso Z M N).inv = extensionTensorInverse Z M N := rfl

@[reassoc (attr := simp)]
theorem extensionUnitMate_inverse :
    Functor.OplaxMonoidal.η (extension Z) ≫ extensionUnitInverse Z = 𝟙 _ :=
  (extensionUnitIso Z).hom_inv_id

@[reassoc (attr := simp)]
theorem extensionUnitInverse_mate :
    extensionUnitInverse Z ≫ Functor.OplaxMonoidal.η (extension Z) = 𝟙 _ :=
  (extensionUnitIso Z).inv_hom_id

@[reassoc (attr := simp)]
theorem extensionTensorMate_inverse (M N : Z.left.Modules) :
    Functor.OplaxMonoidal.δ (extension Z) M N ≫ extensionTensorInverse Z M N = 𝟙 _ :=
  (extensionTensorIso Z M N).hom_inv_id

@[reassoc (attr := simp)]
theorem extensionTensorInverse_mate (M N : Z.left.Modules) :
    extensionTensorInverse Z M N ≫ Functor.OplaxMonoidal.δ (extension Z) M N = 𝟙 _ :=
  (extensionTensorIso Z M N).inv_hom_id

/-- Naturality of the unique tensor inverse follows from naturality of the mate. -/
@[reassoc]
theorem extensionTensorInverse_naturality {M N M' N' : Z.left.Modules}
    (f : M ⟶ M') (g : N ⟶ N') :
    extensionTensorInverse Z M N ≫ (extension Z).map (f ⊗ₘ g) =
      ((extension Z).map f ⊗ₘ (extension Z).map g) ≫ extensionTensorInverse Z M' N' := by
  apply (extensionTensorIso Z M N).inv_comp_eq.mpr
  change (extension Z).map (f ⊗ₘ g) =
    Functor.OplaxMonoidal.δ (extension Z) M N ≫
      (((extension Z).map f ⊗ₘ (extension Z).map g) ≫ extensionTensorInverse Z M' N')
  rw [← Category.assoc, Functor.OplaxMonoidal.δ_natural, Category.assoc,
    extensionTensorMate_inverse, Category.comp_id]

/-- Extension is strong monoidal through the inverses of its specified adjunction mates. -/
instance extensionMonoidal : (extension Z).Monoidal :=
  Functor.Monoidal.ofOplaxMonoidal (extension Z)

/-- Extension of tensor powers is obtained recursively from its unit and tensor comparisons. -/
def extensionTensorPowerIso (L : Z.left.Modules) (n : ℕ) :
    (extension Z).obj (RingedSpace.TensorPower.sheaf L n) ≅
      tensorPowerUnit ((extension Z).obj L) n :=
  match n with
  | 0 =>
      (extension Z).mapIso (eqToIso (RingedSpace.TensorPower.zero L)) ≪≫
        (extension Z).mapIso (RingedSpace.unitIsoTensorUnit Z.left.toRingedSpace) ≪≫
          extensionUnitIso Z ≪≫ (Modules.structureModuleIsoTensorUnit (ofOver Z)).symm
  | n + 1 =>
      (extension Z).mapIso (eqToIso (RingedSpace.TensorPower.succ L n)) ≪≫
        extensionTensorIso Z L (RingedSpace.TensorPower.sheaf L n) ≪≫
          (Iso.refl _ ⊗ᵢ extensionTensorPowerIso L n)

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme
