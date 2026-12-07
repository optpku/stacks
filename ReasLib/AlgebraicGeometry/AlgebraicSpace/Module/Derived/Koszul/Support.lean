module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.ToSpec
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.MayerVietoris.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Koszul.PrincipalOpen.Pushforward

/-! # Finite Koszul objects on affine algebraic spaces

The complex is constructed termwise from the actual finite Koszul complex by
scheme tilde and étale realization. The finite family is supplied explicitly;
no perfect object or equivalence inverse is chosen. The complement equation
in the distinguished-square API identifies exactly which closed subset it cuts out.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived
open AlgebraicGeometry.AlgebraicSpace.IsElementaryDistinguishedSquare
open Opposite

noncomputable section
universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived.FiniteKoszul

variable {S : Scheme.{u}} {A : Type u} [CommRing A]
variable (a : Spec (CommRingCat.of A) ⟶ S)

/-- The affine scheme over the specified base. -/
abbrev affineOver : Over S := Over.mk a

/-- Étale realization of the associated module, with its actual chart sections. -/
abbrev associatedModule (M : ModuleCat A) : (ofOver (affineOver a)).Modules :=
  representedModule (affineOver a) ((tilde.functor (CommRingCat.of A)).obj M)
    ((AlgebraicGeometry.tildeEquiv (R := CommRingCat.of A)).functor.obj M).property

/-- Chartwise map induced by a module homomorphism. -/
def associatedMapApp {M N : ModuleCat A} (g : M ⟶ N)
    (W : (smallEtaleSite (ofOver (affineOver a)))ᵒᵖ) :=
  ((Scheme.Modules.pullback (representedChartHom (affineOver a) W.unop)).map
    ((tilde.functor (CommRingCat.of A)).map g)).val.app (op ⊤)

/-- Naturality of the explicitly given chart maps for étale realization. -/
theorem associatedMapApp_naturality {M N : ModuleCat A} (g : M ⟶ N)
    {W Z : (smallEtaleSite (ofOver (affineOver a)))ᵒᵖ} (i : W ⟶ Z) :
    (associatedModule a M).val.map i ≫
        (ModuleCat.restrictScalars _).map (associatedMapApp a g Z) =
      associatedMapApp a g W ≫ (associatedModule a N).val.map i := by
  sorry

/-- Étale realization of a homomorphism, with specified component maps. -/
def associatedMap {M N : ModuleCat A} (g : M ⟶ N) :
    associatedModule a M ⟶ associatedModule a N where
  val := { app := associatedMapApp a g
           naturality := fun {_ _} i ↦ associatedMapApp_naturality a g i }

/-- The termwise associated-module functor on this affine space. -/
def associated : ModuleCat A ⥤ (ofOver (affineOver a)).Modules where
  obj := associatedModule a
  map := associatedMap a
  map_id M := by
    ext W x
    let F := tilde.functor (CommRingCat.of A) ⋙
      Scheme.Modules.pullback (representedChartHom (affineOver a) W.unop)
    exact congrArg (fun k : F.obj M ⟶ F.obj M ↦ (k.val.app (op ⊤)).hom x)
      (F.map_id M)
  map_comp {M N P} g h := by
    ext W x
    let F := tilde.functor (CommRingCat.of A) ⋙
      Scheme.Modules.pullback (representedChartHom (affineOver a) W.unop)
    exact congrArg (fun k : F.obj M ⟶ F.obj P ↦ (k.val.app (op ⊤)).hom x)
      (F.map_comp g h)

instance associated_additive : (associated a).Additive where
  map_add := by
    intro M N g h
    ext W x
    let F := tilde.functor (CommRingCat.of A) ⋙
      Scheme.Modules.pullback (representedChartHom (affineOver a) W.unop)
    letI : F.IsLeftAdjoint :=
      ((tilde.adjunction (R := CommRingCat.of A)).comp
        (Scheme.Modules.pullbackPushforwardAdjunction
          (representedChartHom (affineOver a) W.unop))).isLeftAdjoint
    letI : CategoryTheory.Limits.PreservesBinaryBiproducts F :=
      CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts F
    letI : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
    exact congrArg (fun k : F.obj M ⟶ F.obj N ↦ (k.val.app (op ⊤)).hom x)
      (show F.map (g + h) = F.map g + F.map h from F.map_add)

/-- The actual finite Koszul complex on `s`, realized on the small étale site. -/
def complex {r : ℕ} (s : Fin r → A) :
    CochainComplex (ofOver (affineOver a)).Modules ℤ :=
  ((associated a).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((KoszulComplex.family s).extend ComplexShape.embeddingDownNat)

/-- The derived object represented by the actual finite Koszul complex. -/
def object {r : ℕ} (s : Fin r → A) : ModuleDerived (ofOver (affineOver a)) :=
  DerivedCategory.Q.obj (complex a s)

/-- Unfolding the derived object recovers the displayed finite Koszul complex. -/
@[simp] theorem object_eq {r : ℕ} (s : Fin r → A) :
    object a s = DerivedCategory.Q.obj (complex a s) := rfl

/-- The support locus of the finite family, expressed using the comparison of points. -/
def zeroLocus {r : ℕ} (s : Fin r → A) : Set (Points (ofOver (affineOver a))) :=
  (ofOver.pointsEquiv (affineOver a)).symm ⁻¹'
    (Scheme.PrincipalOpenCech.openSubset s :
      Set (Spec (CommRingCat.of A)))ᶜ

/-- Finite Koszul complexes are perfect, including the empty family. -/
theorem isPerfect {r : ℕ} (s : Fin r → A) : IsPerfect (object a s) := by
  sorry

/-- Every cohomology sheaf is supported on the common zero locus. -/
theorem isSupportedOn {r : ℕ} (s : Fin r → A) :
    IsSupportedOn (object a s) (zeroLocus a s) := by
  sorry

variable {U X : AlgebraicSpace S}

/-- The required `K'` is the actual unbounded derived pushforward. -/
abbrev pushforward {r : ℕ} (s : Fin r → A)
    (f : ofOver (affineOver a) ⟶ X) : ModuleDerived X :=
  (moduleDerivedPushforward f).obj (object a s)

/-- Perfectness of the pushed-forward finite Koszul object. -/
theorem pushforward_isPerfect {r : ℕ} (s : Fin r → A)
    (j : U ⟶ X) (f : ofOver (affineOver a) ⟶ X)
    [IsElementaryDistinguishedSquare j f]
    (hZ : zeroLocus a s = Points.map f ⁻¹' (toOpenSubspace j f).pointsSetᶜ) :
    IsPerfect (pushforward a s f) :=
  (isPerfect a s).pushforwardDerived_of_isSupportedOn j f
    (hZ ▸ isSupportedOn a s)

/-- The derived pushforward is supported on the closed complement. -/
theorem pushforward_isSupportedOn {r : ℕ} (s : Fin r → A)
    (j : U ⟶ X) (f : ofOver (affineOver a) ⟶ X)
    [IsElementaryDistinguishedSquare j f]
    (hZ : zeroLocus a s = Points.map f ⁻¹' (toOpenSubspace j f).pointsSetᶜ) :
    IsSupportedOn (pushforward a s f) (toOpenSubspace j f).pointsSetᶜ := by
  sorry

/-- The pushed-forward Koszul object restricts to zero on the specified open. -/
theorem pushforward_restrict_isZero {r : ℕ} (s : Fin r → A)
    (j : U ⟶ X) [Etale j] (f : ofOver (affineOver a) ⟶ X) [Etale f]
    [IsElementaryDistinguishedSquare j f]
    (hZ : zeroLocus a s = Points.map f ⁻¹' (toOpenSubspace j f).pointsSetᶜ) :
    CategoryTheory.Limits.IsZero ((restrictFunctorDerived j).obj (pushforward a s f)) := by
  sorry

/-- Restriction to the affine chart is the specified pushforward counit. -/
def restrictionIso {r : ℕ} (s : Fin r → A)
    (j : U ⟶ X) [Etale j] (f : ofOver (affineOver a) ⟶ X) [Etale f]
    [IsElementaryDistinguishedSquare j f]
    (hZ : zeroLocus a s = Points.map f ⁻¹' (toOpenSubspace j f).pointsSetᶜ) :
    (restrictFunctorDerived f).obj (pushforward a s f) ≅ object a s :=
  supportedPushforwardRestrictionIso j f (object a s) (hZ ▸ isSupportedOn a s)

/-- The specified comparison `f_!K ≅ K'`. -/
def lowerShriekIso {r : ℕ} (s : Fin r → A)
    (j : U ⟶ X) [Etale j] (f : ofOver (affineOver a) ⟶ X) [Etale f]
    [IsElementaryDistinguishedSquare j f]
    (hZ : zeroLocus a s = Points.map f ⁻¹' (toOpenSubspace j f).pointsSetᶜ) :
    (lowerShriekDerived f).obj (object a s) ≅ pushforward a s f :=
  supportedLowerShriekPushforwardIso j f (object a s) (hZ ▸ isSupportedOn a s)

/-- The restriction isomorphism uses exactly the canonical counit. -/
@[simp] theorem restrictionIso_hom {r : ℕ} (s : Fin r → A)
    (j : U ⟶ X) [Etale j] (f : ofOver (affineOver a) ⟶ X) [Etale f]
    [IsElementaryDistinguishedSquare j f]
    (hZ : zeroLocus a s = Points.map f ⁻¹' (toOpenSubspace j f).pointsSetᶜ) :
    (restrictionIso a s j f hZ).hom =
      (restrictPushforwardDerivedAdjunction f).counit.app (object a s) := rfl

/-- The lower-shriek isomorphism uses exactly the specified comparison. -/
@[simp] theorem lowerShriekIso_hom {r : ℕ} (s : Fin r → A)
    (j : U ⟶ X) [Etale j] (f : ofOver (affineOver a) ⟶ X) [Etale f]
    [IsElementaryDistinguishedSquare j f]
    (hZ : zeroLocus a s = Points.map f ⁻¹' (toOpenSubspace j f).pointsSetᶜ) :
    (lowerShriekIso a s j f hZ).hom =
      supportedLowerShriekPushforwardComparison j f (object a s)
        (hZ ▸ isSupportedOn a s) := rfl

/-- Orthogonality to all integer shifts of `K'` makes the specified open unit invertible.
The finite family must cut out the entire inverse image of the closed complement. -/
theorem openUnit_isIso_of_orthogonal {r : ℕ} (s : Fin r → A)
    (j : U ⟶ X) [Etale j] (f : ofOver (affineOver a) ⟶ X) [Etale f]
    [IsElementaryDistinguishedSquare j f] [QuasiCompact j]
    (hZ : zeroLocus a s = Points.map f ⁻¹' (toOpenSubspace j f).pointsSetᶜ)
    (E : DerivedQCoh X)
    (h : ∀ n : ℤ, Subsingleton ((pushforward a s f)⟦n⟧ ⟶ E.obj)) :
    IsIso ((restrictPushforwardDerivedAdjunction j).unit.app E.obj) := by
  sorry

/-- The isomorphism `E ≅ Rj_*(E|U)` uses the specified adjunction unit. -/
def openUnitIso {r : ℕ} (s : Fin r → A)
    (j : U ⟶ X) [Etale j] (f : ofOver (affineOver a) ⟶ X) [Etale f]
    [IsElementaryDistinguishedSquare j f] [QuasiCompact j]
    (hZ : zeroLocus a s = Points.map f ⁻¹' (toOpenSubspace j f).pointsSetᶜ)
    (E : DerivedQCoh X)
    (h : ∀ n : ℤ, Subsingleton ((pushforward a s f)⟦n⟧ ⟶ E.obj)) :
    E.obj ≅ (moduleDerivedPushforward j).obj ((restrictFunctorDerived j).obj E.obj) := by
  exact @asIso _ _ _ _ ((restrictPushforwardDerivedAdjunction j).unit.app E.obj)
    (openUnit_isIso_of_orthogonal a s j f hZ E h)

/-- The localization isomorphism has the specified open adjunction unit as its forward map. -/
@[simp] theorem openUnitIso_hom {r : ℕ} (s : Fin r → A)
    (j : U ⟶ X) [Etale j] (f : ofOver (affineOver a) ⟶ X) [Etale f]
    [IsElementaryDistinguishedSquare j f] [QuasiCompact j]
    (hZ : zeroLocus a s = Points.map f ⁻¹' (toOpenSubspace j f).pointsSetᶜ)
    (E : DerivedQCoh X)
    (h : ∀ n : ℤ, Subsingleton ((pushforward a s f)⟦n⟧ ⟶ E.obj)) :
    (openUnitIso a s j f hZ E h).hom =
      (restrictPushforwardDerivedAdjunction j).unit.app E.obj := rfl

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived.FiniteKoszul
