module

public import ReasLib.AlgebraicGeometry.Crystalline.Module
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry RelativeDerivation

universe u

namespace CrystallineModuleSheaf

/-- An `S`-derivation on a crystalline object, transported along a crystalline
morphism through the source and target comparison morphisms of a module sheaf. -/
structure SDerivation.{u_1}
    (S : Scheme.{u_1}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (X : Scheme.{u_1}) (x₀ : X ⟶ I.subscheme)
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀) where
  /-- The actual sheaf-level relative derivation on every crystalline object. -/
  component : ∀ T : CRIS S I γ h_compatible X x₀,
    RingedSpace.Hom.derivations T.thickeningToBase.toShHom (F.obj T)
  /-- Components commute with the actual pullback comparison for relative differentials. -/
  natural : ∀ {A B : CRIS S I γ h_compatible X x₀}
      (φ : CrystallineObject.Hom A B),
      (Scheme.Modules.pullback φ.thickening).map
          (RingedSpace.Hom.differentialDesc B.thickeningToBase.toShHom (component B)) ≫
        F.comparison φ =
      RingedSpace.Hom.Differentials.comparison
          (⟨by simpa only [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom,
              Category.comp_id] using
              congrArg (fun f : A.thickening ⟶ S => f.toLRSHom.toShHom) φ.base_comm⟩ :
            CommSq φ.thickening.toShHom A.thickeningToBase.toShHom
              B.thickeningToBase.toShHom (𝟙 S.toRingedSpace)) ≫
        RingedSpace.Hom.differentialDesc A.thickeningToBase.toShHom (component A)
  /-- Divided-power compatibility on every affine section. -/
  dividedPower : ∀ (T : CRIS S I γ h_compatible X x₀) (W : T.thickening.affineOpens)
      (n : ℕ+) {x : Γ(T.thickening, W)}, x ∈ T.ideal.ideal W →
      (component T).d ((T.gamma W).dpow (n : ℕ) x) =
        (T.gamma W).dpow ((n : ℕ) - 1) x • (component T).d x

/-- Construct an `S`-derivation from relative derivations, naturality, and the divided-power relation. -/
def SDerivation.of
    (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (component : ∀ T : CRIS S I γ h_compatible X x₀,
      RingedSpace.Hom.derivations T.thickeningToBase.toShHom (F.obj T))
    (natural : ∀ {A B : CRIS S I γ h_compatible X x₀}
      (φ : CrystallineObject.Hom A B),
      (Scheme.Modules.pullback φ.thickening).map
          (RingedSpace.Hom.differentialDesc B.thickeningToBase.toShHom (component B)) ≫
        F.comparison φ =
      RingedSpace.Hom.Differentials.comparison
          (⟨by simpa only [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom,
              Category.comp_id] using
              congrArg (fun f : A.thickening ⟶ S => f.toLRSHom.toShHom) φ.base_comm⟩ :
            CommSq φ.thickening.toShHom A.thickeningToBase.toShHom
              B.thickeningToBase.toShHom (𝟙 S.toRingedSpace)) ≫
        RingedSpace.Hom.differentialDesc A.thickeningToBase.toShHom (component A))
    (dividedPower : ∀ (T : CRIS S I γ h_compatible X x₀) (W : T.thickening.affineOpens)
      (n : ℕ+) {x : Γ(T.thickening, W)}, x ∈ T.ideal.ideal W →
      (component T).d ((T.gamma W).dpow (n : ℕ) x) =
        (T.gamma W).dpow ((n : ℕ) - 1) x • (component T).d x) :
    SDerivation S I γ h_compatible X x₀ F :=
  { component, natural, dividedPower }

/-- The naturality and divided-power clauses of an `S`-derivation. -/
theorem SDerivation.spec
    (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (D : SDerivation S I γ h_compatible X x₀ F) :
    (∀ {A B : CRIS S I γ h_compatible X x₀}
      (φ : CrystallineObject.Hom A B),
      (Scheme.Modules.pullback φ.thickening).map
          (RingedSpace.Hom.differentialDesc B.thickeningToBase.toShHom (D.component B)) ≫
        F.comparison φ =
      RingedSpace.Hom.Differentials.comparison
          (⟨by simpa only [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom,
              Category.comp_id] using
              congrArg (fun f : A.thickening ⟶ S => f.toLRSHom.toShHom) φ.base_comm⟩ :
            CommSq φ.thickening.toShHom A.thickeningToBase.toShHom
              B.thickeningToBase.toShHom (𝟙 S.toRingedSpace)) ≫
        RingedSpace.Hom.differentialDesc A.thickeningToBase.toShHom (D.component A)) ∧
      (∀ (T : CRIS S I γ h_compatible X x₀) (W : T.thickening.affineOpens)
        (n : ℕ+) {x : Γ(T.thickening, W)}, x ∈ T.ideal.ideal W →
        (D.component T).d ((T.gamma W).dpow (n : ℕ) x) =
          (T.gamma W).dpow ((n : ℕ) - 1) x • (D.component T).d x) := ⟨D.natural, D.dividedPower⟩

/-- Relative sheaf derivations on the small objects of a big module family.
This is its small restriction type: no components on other big objects are stored. -/
structure SmallRestrictionSDerivation
    (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible : ∀ (V : S.affineOpens) (f : Γ(S, V)),
      (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
        (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀) where
  component : ∀ T : AlgebraicGeometry.Scheme.Crystalline.smallCrystallineSite
      S I γ h_compatible X x₀,
    RingedSpace.Hom.derivations T.obj.1.thickeningToBase.toShHom (F.obj T.obj.1)
  natural : ∀ {T U : AlgebraicGeometry.Scheme.Crystalline.smallCrystallineSite
      S I γ h_compatible X x₀} (f : T ⟶ U),
    (Scheme.Modules.pullback f.hom.thickening).map
        (RingedSpace.Hom.differentialDesc U.obj.1.thickeningToBase.toShHom (component U)) ≫
      F.comparison f.hom =
    RingedSpace.Hom.Differentials.comparison
        (⟨by simpa only [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom,
            Category.comp_id] using
            congrArg (fun g : T.obj.1.thickening ⟶ S => g.toLRSHom.toShHom) f.hom.base_comm⟩ :
          CommSq f.hom.thickening.toShHom T.obj.1.thickeningToBase.toShHom
            U.obj.1.thickeningToBase.toShHom (𝟙 S.toRingedSpace)) ≫
      RingedSpace.Hom.differentialDesc T.obj.1.thickeningToBase.toShHom (component T)
  dividedPower : ∀ (T : AlgebraicGeometry.Scheme.Crystalline.smallCrystallineSite
      S I γ h_compatible X x₀) (W : T.obj.1.thickening.affineOpens)
      (n : ℕ+) {x : Γ(T.obj.1.thickening, W)}, x ∈ T.obj.1.ideal.ideal W →
    (component T).d ((T.obj.1.gamma W).dpow (n : ℕ) x) =
      (T.obj.1.gamma W).dpow ((n : ℕ) - 1) x • (component T).d x

variable {S : Scheme.{u}} {I : S.IdealSheafData}
  {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
  {h_compatible : ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
  {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
  {F : CrystallineModuleSheaf S I γ h_compatible X x₀}

/-- Restriction of a big derivation forgets the other components. -/
def SDerivation.smallRestriction
    (D : SDerivation S I γ h_compatible X x₀ F) :
    SmallRestrictionSDerivation S I γ h_compatible X x₀ F where
  component T := D.component T.obj.1
  natural f := D.natural f.hom
  dividedPower T W := D.dividedPower T.obj.1 W

@[ext]
theorem SmallRestrictionSDerivation.ext
    {D E : SmallRestrictionSDerivation S I γ h_compatible X x₀ F}
    (h : ∀ T, D.component T = E.component T) : D = E := by
  cases D
  cases E
  congr
  funext T
  exact h T

end CrystallineModuleSheaf

end
