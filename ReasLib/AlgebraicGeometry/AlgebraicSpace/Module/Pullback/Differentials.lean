module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Differentials
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage

/-!
# Pullback comparison for relative differentials of algebraic spaces

A commutative square of algebraic spaces makes the composite of `f^♯` with the pushed
universal derivation into a `Y`-derivation.  Universality of `Ω_{X/Y}` and the
pullback–pushforward adjunction of `ringedToposHom f` produce the canonical comparison
`c_f : f^* Ω_{X/Y} ⟶ Ω_{X'/Y'}`.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry ConcreteCategory
open AlgebraicGeometry.AlgebraicSpace
open PresheafOfModules.DifferentialsConstruction
open Sheaf.InternalModule

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

variable {S : Scheme.{u}}

/-- The underlying type-valued map of the universal derivation `d_{X/Y}`. -/
def universalDerivation_typeHom {X Y : AlgebraicSpace S} (h : X ⟶ Y) :
    (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).obj (structureSheaf X) ⟶
      (ToInternal.underlying (structureSheaf X)).obj (relativeDifferentials h) :=
  InducedCategory.homMk
    { app := fun U ↦ ↾fun t ↦ (universalDerivation h).d (cast rfl t)
      naturality := by
        intro U V ρ
        ext t
        exact (universalDerivation h).d_map ρ t }

end AlgebraicGeometry.AlgebraicSpace.Hom

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Differentials

variable {S : Scheme.{u}}

/-- The type-valued composite of `f^♯` with the pushed universal derivation
`f_* d_{X'/Y'}`. -/
def comparisonSectionTypeHom
    {X X' Y' : AlgebraicSpace S} (f : X' ⟶ X) (h' : X' ⟶ Y') :
    (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).obj (structureSheaf X) ⟶
      (ringedToposHom f).toTopos.pushforward.obj
        ((ToInternal.underlying (structureSheaf X')).obj (relativeDifferentials h')) :=
  (sheafCompose (smallEtaleTopology X) (forget RingCat.{u})).map (structureSheafMap f) ≫
    (ringPushforwardForgetIso f).hom.app (structureSheaf X') ≫
      (ringedToposHom f).toTopos.pushforward.map (universalDerivation_typeHom h')

/-- The section map obtained by applying `f^♯` and then `f_* d_{X'/Y'}`. -/
def comparisonSection
    {X X' Y' : AlgebraicSpace S} (f : X' ⟶ X) (h' : X' ⟶ Y')
    {U : (smallEtaleSite X)ᵒᵖ} (t : (commStructureSheaf X).obj.obj U) :
    ((ringedToposHom f).modulePushforward.obj (relativeDifferentials h')).val.obj U :=
  (ToInternal.sectionEquiv (structureSheaf X)
      ((ringedToposHom f).modulePushforward.obj (relativeDifferentials h')) U)
    (((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).inv.app
        (relativeDifferentials h')).hom.app U
      ((comparisonSectionTypeHom f h').hom.app U t))

/-- Additivity of the section map underlying the pullback comparison derivation. -/
theorem comparisonSection_add
    {X X' Y' : AlgebraicSpace S} (f : X' ⟶ X) (h' : X' ⟶ Y')
    {U : (smallEtaleSite X)ᵒᵖ} (a b : (commStructureSheaf X).obj.obj U) :
    comparisonSection f h' (a + b) =
      comparisonSection f h' a + comparisonSection f h' b :=
  sorry

/-- The Leibniz rule for the section map underlying the pullback comparison derivation. -/
theorem comparisonSection_mul
    {X X' Y' : AlgebraicSpace S} (f : X' ⟶ X) (h' : X' ⟶ Y')
    {U : (smallEtaleSite X)ᵒᵖ} (a b : (commStructureSheaf X).obj.obj U) :
    comparisonSection f h' (a * b) =
      a • comparisonSection f h' b + b • comparisonSection f h' a :=
  sorry

/-- A type-valued sheaf morphism into a module sheaf commutes with native
module restrictions.  Keeping the module arbitrary avoids expanding its construction. -/
private theorem sectionMap_naturality
    {X : AlgebraicSpace S} (M : SheafOfModules (structureSheaf X))
    {A : Sheaf (smallEtaleTopology X) (Type u)}
    (τ : A ⟶ (ToInternal.underlying (structureSheaf X)).obj M)
    {U V : (smallEtaleSite X)ᵒᵖ} (ρ : U ⟶ V) (t : A.obj.obj U) :
    ToInternal.sectionEquiv (structureSheaf X) M V (τ.hom.app V (A.obj.map ρ t)) =
      M.val.map ρ (ToInternal.sectionEquiv (structureSheaf X) M U (τ.hom.app U t)) := by
  exact ConcreteCategory.congr_hom (τ.hom.naturality ρ) t

/-- Naturality of the section map underlying the pullback comparison derivation. -/
theorem comparisonSection_naturality
    {X X' Y' : AlgebraicSpace S} (f : X' ⟶ X) (h' : X' ⟶ Y')
    {U V : (smallEtaleSite X)ᵒᵖ} (ρ : U ⟶ V) (t : (commStructureSheaf X).obj.obj U) :
    comparisonSection f h' ((commStructureSheaf X).obj.map ρ t) =
      (((ringedToposHom f).modulePushforward.obj (relativeDifferentials h')).val.map ρ)
        (comparisonSection f h' t) := by
  exact sectionMap_naturality
    ((ringedToposHom f).modulePushforward.obj (relativeDifferentials h'))
    (comparisonSectionTypeHom f h' ≫
      (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).inv.app
        (relativeDifferentials h')) ρ t

/-- Commutativity of the square makes the pulled differential vanish on the inverse image of
`𝒪_Y`. -/
theorem comparisonSection_base
    {X X' Y Y' : AlgebraicSpace S} (f : X' ⟶ X) (g : Y' ⟶ Y) (h : X ⟶ Y) (h' : X' ⟶ Y')
    (sq : f ≫ h = h' ≫ g) {U : (smallEtaleSite X)ᵒᵖ}
    (a : (commInverseImageStructureSheaf h).obj.obj U) :
    comparisonSection f h' ((commInverseImageStructureSheafMap h).hom.app U a) = 0 :=
  sorry

/-- The `Y`-derivation obtained by composing `f^♯` with `f_* d_{X'/Y'}`. -/
def comparisonDerivation
    {X X' Y Y' : AlgebraicSpace S} (f : X' ⟶ X) (g : Y' ⟶ Y) (h : X ⟶ Y) (h' : X' ⟶ Y')
    (sq : f ≫ h = h' ≫ g) :
    (toCommPresheaf
      ((ringedToposHom f).modulePushforward.obj (relativeDifferentials h'))).Derivation'
      (commInverseImageStructureSheafMap h).hom where
  d {_} := AddMonoidHom.mk' (comparisonSection f h') (comparisonSection_add f h')
  d_mul := comparisonSection_mul f h'
  d_map := comparisonSection_naturality f h'
  d_app := comparisonSection_base f g h h' sq

/-- Evaluation formula for the derivation underlying the comparison morphism. -/
theorem comparisonDerivation_d
    {X X' Y Y' : AlgebraicSpace S} (f : X' ⟶ X) (g : Y' ⟶ Y) (h : X ⟶ Y) (h' : X' ⟶ Y')
    (sq : f ≫ h = h' ≫ g) {U : (smallEtaleSite X)ᵒᵖ}
    (t : (commStructureSheaf X).obj.obj U) :
    (comparisonDerivation f g h h' sq).d t = comparisonSection f h' t :=
  rfl

/-- The adjoint morphism `Ω_{X/Y} ⟶ f_* Ω_{X'/Y'}` induced by the comparison derivation. -/
def comparisonAdjoint
    {X X' Y Y' : AlgebraicSpace S} (f : X' ⟶ X) (g : Y' ⟶ Y) (h : X ⟶ Y) (h' : X' ⟶ Y')
    (sq : f ≫ h = h' ≫ g) :
    relativeDifferentials h ⟶
      (ringedToposHom f).modulePushforward.obj (relativeDifferentials h') :=
  SheafOfModules.RingedSite.relativeDifferentialDesc.{u + 1, u, u}
    (commInverseImageStructureSheafMap h) (comparisonDerivation f g h h' sq)

/-- The canonical pullback comparison `c_f : f^* Ω_{X/Y} ⟶ Ω_{X'/Y'}` attached to a
commutative square of algebraic spaces. -/
def comparison
    {X X' Y Y' : AlgebraicSpace S} (f : X' ⟶ X) (g : Y' ⟶ Y) (h : X ⟶ Y) (h' : X' ⟶ Y')
    (sq : f ≫ h = h' ≫ g) :
    (Modules.pullback f).obj (relativeDifferentials h) ⟶ relativeDifferentials h' :=
  ((Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (comparisonAdjoint f g h h' sq)

/-- A morphism is the differential comparison when its adjoint carries each universal
differential to the differential of the pulled section. -/
def IsComparison
    {X X' Y' : AlgebraicSpace S} (f : X' ⟶ X) {Y : AlgebraicSpace S} (h : X ⟶ Y)
    (h' : X' ⟶ Y')
    (tau : (Modules.pullback f).obj (relativeDifferentials h) ⟶ relativeDifferentials h') :
    Prop :=
  ∀ {U : (smallEtaleSite X)ᵒᵖ} (t : (commStructureSheaf X).obj.obj U),
    ((Modules.pullbackPushforwardAdjunction f).homEquiv _ _ tau).val.app U
        ((universalDerivation h).d t) =
      comparisonSection f h' t

set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison satisfies its sectionwise characterization. -/
theorem comparison_isComparison
    {X X' Y Y' : AlgebraicSpace S} (f : X' ⟶ X) (g : Y' ⟶ Y) (h : X ⟶ Y) (h' : X' ⟶ Y')
    (sq : f ≫ h = h' ≫ g) :
    IsComparison f h h' (comparison f g h h' sq) := by
  intro U t
  dsimp only [comparison]
  rw [Equiv.apply_symm_apply]
  dsimp only [comparisonAdjoint, universalDerivation]
  exact PresheafOfModules.Derivation.congr_d
    (SheafOfModules.RingedSite.relativeDifferentialDesc_fac
      (commInverseImageStructureSheafMap h)
      (F := (ringedToposHom f).modulePushforward.obj (relativeDifferentials h'))
      (comparisonDerivation f g h h' sq)) t

/-- The adjoint of the comparison carries the universal differential of `t` to the
differential of its image under `f^♯`. -/
theorem comparison_d
    {X X' Y Y' : AlgebraicSpace S} (f : X' ⟶ X) (g : Y' ⟶ Y) (h : X ⟶ Y) (h' : X' ⟶ Y')
    (sq : f ≫ h = h' ≫ g) {U : (smallEtaleSite X)ᵒᵖ}
    (t : (commStructureSheaf X).obj.obj U) :
    ((Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        (comparison f g h h' sq)).val.app U
        ((universalDerivation h).d t) =
      comparisonSection f h' t :=
  comparison_isComparison f g h h' sq t

/-- A morphism satisfying the sectionwise characterization equals the canonical comparison. -/
theorem eq_comparison
    {X X' Y Y' : AlgebraicSpace S} (f : X' ⟶ X) (g : Y' ⟶ Y) (h : X ⟶ Y) (h' : X' ⟶ Y')
    (sq : f ≫ h = h' ≫ g)
    {tau : (Modules.pullback f).obj (relativeDifferentials h) ⟶ relativeDifferentials h'}
    (h_tau : IsComparison f h h' tau) :
    tau = comparison f g h h' sq := by
  apply ((Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply SheafOfModules.RingedSite.relativeDifferential_postcomp_injective
    (commInverseImageStructureSheafMap h)
  ext U t
  exact (h_tau t).trans (comparison_d f g h h' sq t).symm

/-- A commutative square of algebraic spaces has a unique pullback comparison morphism on
relative differentials. -/
theorem existsUnique_comparison
    {X X' Y Y' : AlgebraicSpace S} (f : X' ⟶ X) (g : Y' ⟶ Y) (h : X ⟶ Y) (h' : X' ⟶ Y')
    (sq : f ≫ h = h' ≫ g) :
    ∃! tau : (Modules.pullback f).obj (relativeDifferentials h) ⟶ relativeDifferentials h',
      IsComparison f h h' tau := by
  exact ⟨comparison f g h h' sq, comparison_isComparison f g h h' sq,
    fun tau h_tau ↦ eq_comparison f g h h' sq h_tau⟩


end AlgebraicGeometry.AlgebraicSpace.Hom.Differentials
