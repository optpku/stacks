module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactHomologyPairing

@[expose] public section

open CategoryTheory CategoryTheory.Action.ModuleCat

noncomputable section

universe u

namespace CompactRepresentation

variable (Λ G : Type u) [CommRing Λ] [Finite Λ]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The finite coefficient module, with its genuine compact discrete topology. -/
def finiteCompactModule (M : DiscreteModuleCat Λ G) [Finite M.obj.V] : CompactModule Λ where
  toModule := M.obj.V
  topology := ⊥
  compact := by sorry
  t2 := by sorry
  topologicalAdd := by sorry
  scalarContinuous := by sorry

/-- No change of the finite representation or of its scalar action. -/
def finiteCompactAction (M : DiscreteModuleCat Λ G) [Finite M.obj.V] :
    Action (CompactModule Λ) G where
  V := finiteCompactModule Λ G M
  ρ :=
    { toFun := fun g ↦
        { toLinearMap := (M.obj.ρ g).hom
          cont := by sorry }
      map_one' := by sorry
      map_mul' := by sorry }

def finiteCompactification (M : DiscreteModuleCat Λ G) [Finite M.obj.V] : Cat Λ G :=
  ⟨finiteCompactAction Λ G M, by sorry⟩

/-- Inclusion of continuous characters into all characters. It is invertible
HERE because the input is finite discrete, never for arbitrary compact input. -/
def finiteCharacterInclusion (M : DiscreteModuleCat Λ G) [Finite M.obj.V] :
    (continuousDual Λ G (finiteCompactification Λ G M)).obj.V →ₗ[Λ]
      CharacterModule M.obj.V :=
  (CompactModule.characters Λ (finiteCompactModule Λ G M)).subtype

theorem finiteCharacterInclusion_bijective (M : DiscreteModuleCat Λ G) [Finite M.obj.V] :
    Function.Bijective (finiteCharacterInclusion Λ G M) := by
  letI : DiscreteTopology (finiteCompactification Λ G M).obj.V.toModule := ⟨rfl⟩
  exact ⟨Subtype.val_injective, fun χ ↦ ⟨⟨χ, continuous_of_discreteTopology⟩, rfl⟩⟩

def finiteCharacterComparison (M : DiscreteModuleCat Λ G) [Finite M.obj.V] :
    (continuousDual Λ G (finiteCompactification Λ G M)).obj.V ≅
      ModuleCat.of Λ (CharacterModule M.obj.V) :=
  letI : DiscreteTopology (finiteCompactification Λ G M).obj.V.toModule := ⟨rfl⟩
  ({ toLinearMap := finiteCharacterInclusion Λ G M
     invFun := fun χ ↦ ⟨χ, continuous_of_discreteTopology⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl } :
    (continuousDual Λ G (finiteCompactification Λ G M)).obj.V ≃ₗ[Λ]
      CharacterModule M.obj.V).toModuleIso

@[simp]
theorem finiteCharacterComparison_hom_apply (M : DiscreteModuleCat Λ G) [Finite M.obj.V]
    (χ : (continuousDual Λ G (finiteCompactification Λ G M)).obj.V) :
    (finiteCharacterComparison Λ G M).hom χ = χ.val := rfl

@[simp]
theorem finiteCharacterComparison_inv_apply (M : DiscreteModuleCat Λ G) [Finite M.obj.V]
    (χ : CharacterModule M.obj.V) :
    ((finiteCharacterComparison Λ G M).inv χ).val = χ := rfl

/-- Resolve the continuous dual by successive specified injective embeddings and cokernels. -/
def finiteDualResolution (M : DiscreteModuleCat Λ G) [Finite M.obj.V] :
    InjectiveResolution (continuousDual Λ G (finiteCompactification Λ G M)) :=
  HasFunctorialInjectives.resolution
    (continuousDual Λ G (finiteCompactification Λ G M))

/-- The degree-zero term is the specified injective target of the finite input's dual. -/
@[simp]
theorem finiteDualResolution_cocomplex_X_zero
    (M : DiscreteModuleCat Λ G) [Finite M.obj.V] :
    (finiteDualResolution Λ G M).cocomplex.X 0 =
      HasFunctorialInjectives.obj
        (continuousDual Λ G (finiteCompactification Λ G M)) :=
  HasFunctorialInjectives.resolution_X_zero _

/-- The degree-one term embeds the cokernel of the initial inclusion. -/
@[simp]
theorem finiteDualResolution_cocomplex_X_one
    (M : DiscreteModuleCat Λ G) [Finite M.obj.V] :
    (finiteDualResolution Λ G M).cocomplex.X 1 =
      HasFunctorialInjectives.obj (Limits.cokernel (HasFunctorialInjectives.ι.app
        (continuousDual Λ G (finiteCompactification Λ G M)))) :=
  HasFunctorialInjectives.resolution_X_one _

/-- The first coboundary is the cokernel projection followed by the next embedding. -/
@[simp]
theorem finiteDualResolution_cocomplex_d_zero_one
    (M : DiscreteModuleCat Λ G) [Finite M.obj.V] :
    (finiteDualResolution Λ G M).cocomplex.d 0 1 =
      Limits.cokernel.π (HasFunctorialInjectives.ι.app
        (continuousDual Λ G (finiteCompactification Λ G M))) ≫
      HasFunctorialInjectives.ι.app (Limits.cokernel (HasFunctorialInjectives.ι.app
        (continuousDual Λ G (finiteCompactification Λ G M)))) :=
  HasFunctorialInjectives.resolution_d_zero_one _

/-- The degree-zero resolution map is exactly the specified functorial inclusion. -/
@[simp]
theorem finiteDualResolution_ι_f_zero
    (M : DiscreteModuleCat Λ G) [Finite M.obj.V] :
    (finiteDualResolution Λ G M).ι.f 0 = HasFunctorialInjectives.ι.app
      (continuousDual Λ G (finiteCompactification Λ G M)) :=
  HasFunctorialInjectives.resolution_ι_f_zero _

/-- The finite-input evaluation pairs actual compact homology with actual
ambient cohomology of its continuous character dual. -/
def finiteHomologyPairing (M : DiscreteModuleCat Λ G) [Finite M.obj.V] (i : ℕ)
    (x : ((continuousHomology Λ G i).obj (finiteCompactification Λ G M)).toModule)
    (c : (CategoryTheory.Action.ModuleCat.DiscreteModuleCat.derivedCohomologyFunctor Λ G i).obj
      (continuousDual Λ G (finiteCompactification Λ G M))) : AddCircle (1 : ℚ) :=
  compactHomologyPairing Λ G (finiteCompactification Λ G M) (finiteDualResolution Λ G M) i x c

end CompactRepresentation
