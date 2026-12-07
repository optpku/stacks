module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ZeroScheme
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import ReasLib.AlgebraicGeometry.ChowGroup.Localization
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveLineFamily.Section
public import ReasLib.AlgebraicGeometry.BivariantClass.FlatPullback
public import ReasLib.AlgebraicGeometry.BivariantClass.ZeroScheme
public import ReasLib.AlgebraicGeometry.ChowCohomology
public import ReasLib.AlgebraicGeometry.BivariantClass.Cospan.ProperPushforward
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.NormalCone
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Projective
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.GysinAtInfinity

/-- The infinity divisor on the relative projective-line family `X ×ₛ ℙ¹ₛ`. -/
noncomputable def ambientInfinityDivisor {S : Scheme.{u}} (X : Over S) :
    (ProjectiveLineFamily.space X).IdealSheafData :=
  (ProjectiveLine.Relative.infinityDivisor S).comap
    (pullback.snd X.hom (ProjectiveSpace.toBase 1 S))

/-- The ambient infinity divisor is the pullback of the standard relative infinity divisor. -/
theorem ambientInfinityDivisor_def {S : Scheme.{u}} (X : Over S) :
    ambientInfinityDivisor X =
      (ProjectiveLine.Relative.infinityDivisor S).comap
        (pullback.snd X.hom (ProjectiveSpace.toBase 1 S)) := sorry

/-- The infinity divisor on a relative projective-line family is effective Cartier. -/
instance ambientInfinityDivisorIsEffectiveCartier {S : Scheme.{u}} (X : Over S) :
    IsEffectiveCartierDivisor (ambientInfinityDivisor X).subschemeι := sorry

/-- The sheaf associated to the ambient infinity divisor is invertible. -/
instance ambientInfinityLineBundleInvertible {S : Scheme.{u}} (X : Over S) :
    Scheme.Modules.Invertible (ambientInfinityDivisor X).associatedSheaf := sorry

/-- The affine-line part of `X ×ₛ ℙ¹ₛ`, obtained by removing the infinity divisor. -/
def affinePart {S : Scheme.{u}} (X : Over S) : (ProjectiveLineFamily.space X).Opens :=
  (ambientInfinityDivisor X).openComplement

/-- The affine part is the open complement of the ambient infinity divisor. -/
theorem affinePart_def {S : Scheme.{u}} (X : Over S) :
    affinePart X = (ambientInfinityDivisor X).openComplement := sorry

/-- The scheme `W`, regarded over `S` through `b : W ⟶ X ×ₛ ℙ¹ₛ`. -/
abbrev compactification {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) : Over S :=
  Over.mk (b ≫ ProjectiveLineFamily.toBase X)

/-- The structure map of the compactification is `b` followed by the projective-line-family
structure map. -/
theorem compactification_hom {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) :
    (compactification X b).hom = b ≫ ProjectiveLineFamily.toBase X := sorry

/-- The first projection after `b` is a morphism from `W` to `X` over `S`. -/
theorem toX_fac {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) :
    (b ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) ≫ X.hom =
      (compactification X b).hom := sorry

/-- The morphism `W ⟶ X` induced by the first projection of `X ×ₛ ℙ¹ₛ`. -/
def toX {S W : Scheme.{u}} (X : Over S) (b : W ⟶ ProjectiveLineFamily.space X) :
    compactification X b ⟶ Over.mk X.hom :=
  Over.homMk (b ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) (toX_fac X b)

/-- The underlying map of `toX X b` is the first projection after `b`. -/
theorem toX_left {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) :
    (toX X b).left = b ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S) := sorry

/-- The line bundle whose pulled-back canonical section cuts out the infinity fibre on `W`. -/
noncomputable def infinityLineBundle {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) : W.Modules :=
  (Scheme.Modules.pullback b).obj (ambientInfinityDivisor X).associatedSheaf

/-- Pullback preserves invertibility of the infinity line bundle. -/
instance infinityLineBundleInvertible {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) :
    Scheme.Modules.Invertible (infinityLineBundle X b) := sorry

/-- The canonical pulled-back section cutting out the infinity fibre on `W`. -/
noncomputable def infinitySection {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) : (infinityLineBundle X b).sections :=
  Scheme.Modules.sectionsPullback b (ambientInfinityDivisor X).associatedSheaf
    (ambientInfinityDivisor X).canonicalSection

/-- The scheme-theoretic inverse image on `W` of the infinity divisor. -/
noncomputable def infinityDivisor {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) : W.IdealSheafData :=
  Scheme.zeroIdealSheaf (infinityLineBundle X b) (infinitySection X b)

/-- The zero-scheme description of the infinity fibre agrees with ideal-sheaf pullback. -/
theorem infinityDivisor_eq_comap {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) :
    infinityDivisor X b = (ambientInfinityDivisor X).comap b := by
  change Scheme.zeroIdealSheaf
    ((Scheme.Modules.pullback b).obj (ambientInfinityDivisor X).associatedSheaf)
    (Scheme.Modules.sectionsPullback b (ambientInfinityDivisor X).associatedSheaf
      (ambientInfinityDivisor X).canonicalSection) = _
  rw [Scheme.zeroIdealSheaf_sectionsPullback,
    Scheme.IdealSheafData.zeroIdealSheaf_associatedSheaf_canonicalSection]

/-- The inverse image `W∞`, bundled with its structure morphism to `S`. -/
abbrev infinityFiber {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) : Over S :=
  Over.mk ((infinityDivisor X b).subschemeι ≫ (compactification X b).hom)

/-- The structure morphism of the infinity fibre factors through `W`. -/
theorem infinityFiber_hom {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) :
    (infinityFiber X b).hom =
      (infinityDivisor X b).subschemeι ≫ (compactification X b).hom := sorry

/-- The canonical closed immersion `i∞ : W∞ ⟶ W`, viewed over `S`. -/
def infinityInclusion {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) :
    infinityFiber X b ⟶ compactification X b :=
  Over.homMk (infinityDivisor X b).subschemeι

/-- The underlying map of the infinity inclusion is the zero-scheme inclusion. -/
theorem infinityInclusion_left {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) :
    (infinityInclusion X b).left = (infinityDivisor X b).subschemeι := sorry

/-- The morphism `W∞ ⟶ X` whose degree-zero bivariant class is constructed below. -/
def infinityToX {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) :
    infinityFiber X b ⟶ Over.mk X.hom :=
  infinityInclusion X b ≫ toX X b

/-- The map from the infinity fibre to `X` is the evident composite through `W`. -/
theorem infinityToX_def {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) :
    infinityToX X b = infinityInclusion X b ≫ toX X b := sorry

/-- A proper compactification is locally of finite type over the base. -/
instance compactificationLocallyOfFiniteType {S W : Scheme.{u}} (X : Over S)
    [LocallyOfFiniteType X.hom] (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b] :
    LocallyOfFiniteType (compactification X b).hom := sorry

/-- The infinity fibre of a proper compactification is locally of finite type over the base. -/
instance infinityFiberLocallyOfFiniteType {S W : Scheme.{u}} (X : Over S)
    [LocallyOfFiniteType X.hom] (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b] :
    LocallyOfFiniteType (infinityFiber X b).hom := sorry

/-- The induced map from a proper compactification to `X` is proper. -/
instance toXIsProper {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b] :
    IsProper (toX X b).left := sorry

/-- The infinity-fibre inclusion is proper. -/
instance infinityInclusionIsProper {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) :
    IsProper (infinityInclusion X b).left := sorry

/-- The zero section lies in the affine complement of the infinity divisor. -/
theorem zeroSection_range_affine {S : Scheme.{u}} (X : Over S) :
    Set.range (ProjectiveLineFamily.zeroSection X).base ⊆
      Set.range (affinePart X).ι.base := sorry

/-- The zero section, factored through the affine part of the projective-line family. -/
noncomputable def zeroToAffine {S : Scheme.{u}} (X : Over S) :
    X.left ⟶ (affinePart X).toScheme :=
  IsOpenImmersion.lift (affinePart X).ι (ProjectiveLineFamily.zeroSection X)
    (zeroSection_range_affine X)

/-- The affine factorization of the zero section recovers the original zero section. -/
theorem zeroToAffine_comp_ι {S : Scheme.{u}} (X : Over S) :
    zeroToAffine X ≫ (affinePart X).ι = ProjectiveLineFamily.zeroSection X :=
  IsOpenImmersion.lift_fac _ _ _

/-- The lift of the zero section to `W`, using the inverse over the affine part. -/
noncomputable def zeroSectionLiftScheme {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) [IsIso (b ∣_ affinePart X)] : X.left ⟶ W :=
  zeroToAffine X ≫ inv (b ∣_ affinePart X) ≫ (b ⁻¹ᵁ affinePart X).ι

/-- The lifted zero section maps under `b` to the projective-line zero section. -/
theorem zeroSectionLiftScheme_comp_b {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) [IsIso (b ∣_ affinePart X)] :
    zeroSectionLiftScheme X b ≫ b = ProjectiveLineFamily.zeroSection X := by
  simp only [zeroSectionLiftScheme, Category.assoc]
  rw [← morphismRestrict_ι b (affinePart X), IsIso.inv_hom_id_assoc]
  exact zeroToAffine_comp_ι X

/-- The lifted zero section is compatible with the structure maps to `S`. -/
theorem zeroSectionLift_fac {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) [IsIso (b ∣_ affinePart X)] :
    zeroSectionLiftScheme X b ≫ (compactification X b).hom = X.hom := by
  change zeroSectionLiftScheme X b ≫ b ≫
    pullback.fst X.hom (ProjectiveSpace.toBase 1 S) ≫ X.hom = X.hom
  rw [← Category.assoc, zeroSectionLiftScheme_comp_b, ← Category.assoc,
    ProjectiveLineFamily.zeroSection_fst, Category.id_comp]

/-- The canonical lift `i₀ : X ⟶ W` of the zero section, viewed over `S`. -/
noncomputable def zeroSectionLift {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) [h_b : IsIso (b ∣_ affinePart X)] :
    Over.mk X.hom ⟶ compactification X b :=
  Over.homMk (@zeroSectionLiftScheme S W X b h_b) (@zeroSectionLift_fac S W X b h_b)

/-- The lifted zero section is a section of `W ⟶ X`. -/
theorem zeroSectionLift_toX {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) [IsIso (b ∣_ affinePart X)] :
    zeroSectionLift X b ≫ toX X b = 𝟙 (Over.mk X.hom) := by
  apply Over.OverMorphism.ext
  change zeroSectionLiftScheme X b ≫
    (b ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) = 𝟙 X.left
  rw [← Category.assoc, zeroSectionLiftScheme_comp_b,
    ProjectiveLineFamily.zeroSection_fst]

/-- The lifted zero section is proper. -/
instance zeroSectionLiftIsProper {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) [IsIso (b ∣_ affinePart X)] :
    IsProper (zeroSectionLift X b).left := sorry

/-- The identity bivariant class, transported to the composite `X ⟶ W ⟶ X`. -/
def zeroIdentity {S W : Scheme.{u}} [UniversallyCatenary S]
    (δ : S → ℤ) [IsDimensionFunction δ] (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b] [IsIso (b ∣_ affinePart X)] :
    BivariantClass δ (zeroSectionLift X b ≫ toX X b) 0 :=
  (zeroSectionLift_toX X b).symm ▸ ChowCohomology.one δ X.hom

/-- `zeroIdentity` is transport of the degree-zero identity class along the section equation. -/
theorem zeroIdentity_def {S W : Scheme.{u}} [UniversallyCatenary S]
    (δ : S → ℤ) [IsDimensionFunction δ] (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b] [IsIso (b ∣_ affinePart X)] :
    zeroIdentity δ X b =
      (zeroSectionLift_toX X b).symm ▸ ChowCohomology.one δ X.hom := sorry

/-- The pullback of `W ⟶ X` along a displayed base-change map. -/
abbrev baseChange {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) {Y' : Over S} (g : Y' ⟶ Over.mk X.hom) :
    Over S :=
  pullback (toX X b) g

/-- The base-changed compactification has the canonical pullback structure map. -/
theorem baseChange_hom {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) {Y' : Over S} (g : Y' ⟶ Over.mk X.hom) :
    (baseChange X b g).hom = (pullback (toX X b) g).hom := sorry

/-- The outer cartesian square determines a map into the pullback compactification. -/
theorem baseChangeLift_fac {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) {X' Y' : Over S}
    (i : X' ⟶ infinityFiber X b) (f' : X' ⟶ Y') (g : Y' ⟶ Over.mk X.hom)
    (square : IsPullback i.left f'.left (infinityToX X b).left g.left) :
    (i ≫ infinityInclusion X b) ≫ toX X b = f' ≫ g := by
  apply Over.OverMorphism.ext
  simpa only [Over.comp_left, infinityToX, Category.assoc] using square.w

/-- The canonical map from the pulled-back infinity fibre to the pulled-back compactification. -/
noncomputable def baseChangeLift {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) {X' Y' : Over S}
    (i : X' ⟶ infinityFiber X b) (f' : X' ⟶ Y') (g : Y' ⟶ Over.mk X.hom)
    (square : IsPullback i.left f'.left (infinityToX X b).left g.left) :
    X' ⟶ baseChange X b g :=
  pullback.lift (i ≫ infinityInclusion X b) f' (baseChangeLift_fac X b i f' g square)

/-- The infinity-fibre square inside the base-changed compactification is cartesian. -/
theorem baseChangeInfinitySquare {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) {X' Y' : Over S}
    (i : X' ⟶ infinityFiber X b) (f' : X' ⟶ Y') (g : Y' ⟶ Over.mk X.hom)
    (square : IsPullback i.left f'.left (infinityToX X b).left g.left) :
    IsPullback i.left (baseChangeLift X b i f' g square).left
      (infinityInclusion X b).left (pullback.fst (toX X b) g).left := by
  have ht := (Over.forget S).map_isPullback (IsPullback.of_hasPullback (toX X b) g)
  have hfst : (baseChangeLift X b i f' g square).left ≫
      (pullback.fst (toX X b) g).left = i.left ≫ (infinityInclusion X b).left := by
    change ((baseChangeLift X b i f' g square) ≫ pullback.fst (toX X b) g).left = _
    simp only [baseChangeLift, pullback.lift_fst, Over.comp_left]
  have hsnd : (baseChangeLift X b i f' g square).left ≫
      (pullback.snd (toX X b) g).left = f'.left := by
    change ((baseChangeLift X b i f' g square) ≫ pullback.snd (toX X b) g).left = _
    simp only [baseChangeLift, pullback.lift_snd]
  exact (show IsPullback i.left
    ((baseChangeLift X b i f' g square).left ≫ (pullback.snd (toX X b) g).left)
    ((infinityInclusion X b).left ≫ (toX X b).left) g.left from
      hsnd.symm ▸ square).of_bot hfst.symm ht

/-- The affine open of a base-changed compactification. -/
def baseChangeOpen {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) {Y' : Over S} (g : Y' ⟶ Over.mk X.hom) :
    (baseChange X b g).left.Opens :=
  ((pullback.fst (toX X b) g).left ≫ b) ⁻¹ᵁ affinePart X

/-- The base-changed affine open is the inverse image of `affinePart X`. -/
theorem baseChangeOpen_def {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) {Y' : Over S} (g : Y' ⟶ Over.mk X.hom) :
    baseChangeOpen X b g =
      ((pullback.fst (toX X b) g).left ≫ b) ⁻¹ᵁ affinePart X := sorry

/-- The base-changed affine open, bundled over `S`. -/
abbrev baseChangeAffine {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) {Y' : Over S} (g : Y' ⟶ Over.mk X.hom) :
    Over S :=
  Over.mk ((baseChangeOpen X b g).ι ≫ (baseChange X b g).hom)

/-- The affine-open projection to the base-change scheme respects structure maps. -/
theorem baseChangeAffineProjection_fac {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) {Y' : Over S} (g : Y' ⟶ Over.mk X.hom) :
    ((baseChangeOpen X b g).ι ≫ (pullback.snd (toX X b) g).left) ≫ Y'.hom =
      (baseChangeAffine X b g).hom := sorry

/-- The projection from the affine open of the base-changed compactification to `Y'`. -/
def baseChangeAffineProjection {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) {Y' : Over S} (g : Y' ⟶ Over.mk X.hom) :
    baseChangeAffine X b g ⟶ Y' :=
  Over.homMk ((baseChangeOpen X b g).ι ≫ (pullback.snd (toX X b) g).left)
    (baseChangeAffineProjection_fac X b g)

/-- Base change of a proper compactification remains locally of finite type over `S`. -/
instance baseChangeLocallyOfFiniteType {S W : Scheme.{u}} (X : Over S)
    [LocallyOfFiniteType X.hom] (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b]
    {Y' : Over S} [LocallyOfFiniteType Y'.hom] (g : Y' ⟶ Over.mk X.hom) :
    LocallyOfFiniteType (baseChange X b g).hom := sorry

/-- The affine open of a base-changed compactification is locally of finite type over `S`. -/
instance baseChangeAffineLocallyOfFiniteType {S W : Scheme.{u}} (X : Over S)
    [LocallyOfFiniteType X.hom] (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b]
    {Y' : Over S} [LocallyOfFiniteType Y'.hom] (g : Y' ⟶ Over.mk X.hom) :
    LocallyOfFiniteType (baseChangeAffine X b g).hom := sorry

/-- Over the affine part, the base-changed compactification projection is flat. -/
instance baseChangeAffineProjectionFlat {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) [IsIso (b ∣_ affinePart X)]
    {Y' : Over S} (g : Y' ⟶ Over.mk X.hom) :
    Flat (baseChangeAffineProjection X b g).left := sorry

/-- Over the affine part, the base-changed compactification has relative dimension one. -/
theorem baseChangeAffineProjectionRelativeDimension {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) [IsIso (b ∣_ affinePart X)]
    {Y' : Over S} (g : Y' ⟶ Over.mk X.hom) :
    Scheme.Hom.RelativeDimension (baseChangeAffineProjection X b g).left 1 := sorry

/-- The first projection in the base-change square is locally of finite type when the
base-change map is locally of finite type. -/
instance baseChangeFstLocallyOfFiniteType {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) {Y' : Over S} (g : Y' ⟶ Over.mk X.hom)
    [LocallyOfFiniteType g.left] :
    LocallyOfFiniteType (pullback.fst (toX X b) g).left := sorry

/-- The grading identity for flat pullback followed by the infinity Gysin map. -/
theorem gysinDegree (k : ℤ) : (k + 1) - 1 = k := sorry

/-- Gysin pullback from a base-changed compactification to its displayed infinity fibre. -/
noncomputable def baseChangeGysin
    {S W : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b]
    {X' Y' : Over S} [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (i : X' ⟶ infinityFiber X b) (f' : X' ⟶ Y') (g : Y' ⟶ Over.mk X.hom)
    [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left (infinityToX X b).left g.left) (k : ℤ) :
    RelativeChow δ (baseChange X b g) (k + 1) →+ RelativeChow δ X' k :=
  (RelativeChow.castDegree δ (gysinDegree k)).comp
    (gysinCap δ (compactification X b) (infinityLineBundle X b) (infinitySection X b)
      i (baseChangeLift X b i f' g square) (pullback.fst (toX X b) g)
      (baseChangeInfinitySquare X b i f' g square) (k + 1))

/-- Infinity Gysin kills the closed-complement term in the localization complex. -/
theorem baseChangeGysin_vanishes
    {S W : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b]
    {X' Y' : Over S} [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (i : X' ⟶ infinityFiber X b) (f' : X' ⟶ Y') (g : Y' ⟶ Over.mk X.hom)
    [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left (infinityToX X b).left g.left) (k : ℤ) :
    (ChowGroup.Localization.complex (baseChange X b g).hom δ
      (baseChangeOpen X b g) (k + 1)).f ≫
        AddCommGrpCat.ofHom (baseChangeGysin δ X b i f' g square k) = 0 := sorry

/-- The canonical map descended from infinity Gysin through Chow localization. -/
noncomputable def descent
    {S W : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b]
    {X' Y' : Over S} [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (i : X' ⟶ infinityFiber X b) (f' : X' ⟶ Y') (g : Y' ⟶ Over.mk X.hom)
    [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left (infinityToX X b).left g.left) (k : ℤ) :
    RelativeChow δ (baseChangeAffine X b g) (k + 1) →+ RelativeChow δ X' k :=
  ChowGroup.Localization.desc (baseChange X b g).hom δ
    (baseChangeOpen X b g) (k + 1) (baseChangeGysin δ X b i f' g square k)
    (fun γ ↦ ConcreteCategory.congr_hom
      (baseChangeGysin_vanishes δ X b i f' g square k) γ)

/-- The descended map recovers infinity Gysin after open restriction. -/
theorem openPullback_comp_descent
    {S W : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b]
    {X' Y' : Over S} [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (i : X' ⟶ infinityFiber X b) (f' : X' ⟶ Y') (g : Y' ⟶ Over.mk X.hom)
    [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left (infinityToX X b).left g.left) (k : ℤ) :
    (descent δ X b i f' g square k).comp
        (ChowGroup.Localization.openPullback (baseChange X b g).hom δ
          (baseChangeOpen X b g) (k + 1)) = baseChangeGysin δ X b i f' g square k := sorry

/-- The degree-zero cap family obtained by affine-line pullback and localization descent. -/
noncomputable def cap
    {S W : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b] [IsIso (b ∣_ affinePart X)] :
    CapFamily δ (infinityToX X b) 0 :=
  fun {_ Y'} _ _ i f' g _ square k ↦
    (RelativeChow.castDegree δ (Int.sub_zero k).symm).comp
      ((descent δ X b i f' g square k).comp
        (@ChowGroup.flatPullback S _ δ _ (baseChangeAffine X b g) Y' _ _
          (baseChangeAffineProjection X b g) 1 _
          (baseChangeAffineProjectionRelativeDimension X b g) k))

/-- Evaluation of `cap` is affine-line flat pullback followed by localization descent. -/
theorem cap_apply
    {S W : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b] [IsIso (b ∣_ affinePart X)]
    {X' Y' : Over S} [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (i : X' ⟶ infinityFiber X b) (f' : X' ⟶ Y') (g : Y' ⟶ Over.mk X.hom)
    [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left (infinityToX X b).left g.left) (k : ℤ) :
    cap δ X b i f' g square k =
      (RelativeChow.castDegree δ (Int.sub_zero k).symm).comp
        ((descent δ X b i f' g square k).comp
          (@ChowGroup.flatPullback S _ δ _ (baseChangeAffine X b g) Y' _ _
            (baseChangeAffineProjection X b g) 1 _
            (baseChangeAffineProjectionRelativeDimension X b g) k)) := rfl

/-- The Gysin-at-infinity cap family commutes with proper pushforward. -/
theorem cap_mapProper
    {S W : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b] [IsIso (b ∣_ affinePart X)] :
    CompatibleWithProperPushforward δ (cap δ X b) := sorry

/-- The Gysin-at-infinity cap family commutes with flat pullback. -/
theorem cap_pullbackFlat
    {S W : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b] [IsIso (b ∣_ affinePart X)] :
    CompatibleWithFlatPullback δ (cap δ X b) := sorry

/-- The Gysin-at-infinity cap family commutes with effective-Cartier Gysin pullback. -/
theorem cap_gysinCartier
    {S W : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b] [IsIso (b ∣_ affinePart X)] :
    CompatibleWithCartierGysin δ (cap δ X b) := sorry

end AlgebraicGeometry.BivariantClass.GysinAtInfinity

namespace AlgebraicGeometry.BivariantClass

/-- The canonical degree-zero bivariant class produced by Gysin pullback at infinity. -/
noncomputable def gysinAtInfinity
    {S W : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b]
    [IsIso (b ∣_ GysinAtInfinity.affinePart X)] :
    BivariantClass δ (GysinAtInfinity.infinityToX X b) 0 where
  cap := fun {_ _} _ _ i f' g _ square k ↦
    GysinAtInfinity.cap δ X b i f' g square k
  map_proper := GysinAtInfinity.cap_mapProper δ X b
  pullback_flat := GysinAtInfinity.cap_pullbackFlat δ X b
  gysin_cartier := GysinAtInfinity.cap_gysinCartier δ X b

/-- Evaluation of `gysinAtInfinity` uses the localization-descended cap family. -/
theorem gysinAtInfinity_cap
    {S W : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b]
    [IsIso (b ∣_ GysinAtInfinity.affinePart X)]
    {X' Y' : Over S} [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType Y'.hom]
    (i : X' ⟶ GysinAtInfinity.infinityFiber X b) (f' : X' ⟶ Y')
    (g : Y' ⟶ Over.mk X.hom) [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left
      (GysinAtInfinity.infinityToX X b).left g.left) (k : ℤ) :
    (gysinAtInfinity δ X b).cap i f' g square k =
      GysinAtInfinity.cap δ X b i f' g square k := sorry

namespace GysinAtInfinity

/-- The cap family obtained by applying proper pushforward to the Gysin-at-infinity
class along the infinity-fibre inclusion. -/
noncomputable def infinityPushforwardCap
    {S W : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b]
    [IsIso (b ∣_ affinePart X)] :
    CapFamily δ (toX X b) 0 :=
  fun {W' X'} hW' hX' i f' g hg square k ↦
    let baseChangeSquare :
        IsPullback (pullback.fst (infinityInclusion X b) i).left
          (pullback.snd (infinityInclusion X b) i).left
          (infinityInclusion X b).left i.left :=
      (IsPullback.of_hasPullback (infinityInclusion X b) i).map (Over.forget S)
    let h_i : LocallyOfFiniteType i.left :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback square.flip hg
    let h_fst : LocallyOfFiniteType
        (pullback.fst (infinityInclusion X b) i).left :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback baseChangeSquare.flip h_i
    let h_pullback : LocallyOfFiniteType
        (pullback (infinityInclusion X b) i).hom :=
      (pullback.snd (infinityInclusion X b) i).w ▸
        @locallyOfFiniteType_comp _ _ _
          (pullback.snd (infinityInclusion X b) i).left W'.hom
          (MorphismProperty.IsStableUnderBaseChange.of_isPullback baseChangeSquare
            (inferInstance : IsProper (infinityInclusion X b).left)).toLocallyOfFiniteType
          hW'
    (@Cospan.properPushforwardCap S _ δ _
      (compactification X b) (infinityFiber X b) _ _
      (infinityInclusion X b) _
      W' W' (pullback (infinityInclusion X b) i)
      hW' hW' h_pullback i h_i i (𝟙 W') IsPullback.of_id_snd
      (pullback.fst (infinityInclusion X b) i) h_fst
      (pullback.snd (infinityInclusion X b) i) baseChangeSquare k).comp
        ((RelativeChow.castDegree δ (Int.sub_zero k)).comp
          (@(gysinAtInfinity δ X b).cap
            (pullback (infinityInclusion X b) i) X' h_pullback hX'
            (pullback.fst (infinityInclusion X b) i)
            (pullback.snd (infinityInclusion X b) i ≫ f') g hg
            (baseChangeSquare.paste_vert square) k))

/-- Evaluation of the infinity-side pushed cap family is Gysin-at-infinity followed by
the canonical cospan proper pushforward. -/
theorem infinityPushforwardCap_apply
    {S W : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b]
    [IsIso (b ∣_ affinePart X)]
    {W' X' : Over S} [LocallyOfFiniteType W'.hom] [LocallyOfFiniteType X'.hom]
    (i : W' ⟶ compactification X b) [LocallyOfFiniteType i.left]
    (f' : W' ⟶ X') (g : X' ⟶ Over.mk X.hom) [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left (toX X b).left g.left)
    [LocallyOfFiniteType (pullback (infinityInclusion X b) i).hom]
    [LocallyOfFiniteType (pullback.fst (infinityInclusion X b) i).left]
    (baseChangeSquare :
      IsPullback (pullback.fst (infinityInclusion X b) i).left
        (pullback.snd (infinityInclusion X b) i).left
        (infinityInclusion X b).left i.left)
    (k : ℤ) (α : RelativeChow δ X' k) :
    infinityPushforwardCap δ X b i f' g square k α =
      Cospan.properPushforwardCap δ (infinityInclusion X b)
        i i (𝟙 W') IsPullback.of_id_snd
        (pullback.fst (infinityInclusion X b) i)
        (pullback.snd (infinityInclusion X b) i) baseChangeSquare k
        (RelativeChow.castDegree δ (Int.sub_zero k)
          ((gysinAtInfinity δ X b).cap
            (pullback.fst (infinityInclusion X b) i)
            (pullback.snd (infinityInclusion X b) i ≫ f') g
            (baseChangeSquare.paste_vert square) k α)) := sorry

/-- The cap family obtained by applying proper pushforward to the transported identity
class along the lifted zero section. -/
noncomputable def zeroPushforwardCap
    {S W : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b]
    [IsIso (b ∣_ affinePart X)] :
    CapFamily δ (toX X b) 0 :=
  fun {W' X'} hW' hX' i f' g hg square k ↦
    let baseChangeSquare :
        IsPullback (pullback.fst (zeroSectionLift X b) i).left
          (pullback.snd (zeroSectionLift X b) i).left
          (zeroSectionLift X b).left i.left :=
      (IsPullback.of_hasPullback (zeroSectionLift X b) i).map (Over.forget S)
    let h_i : LocallyOfFiniteType i.left :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback square.flip hg
    let h_fst : LocallyOfFiniteType
        (pullback.fst (zeroSectionLift X b) i).left :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback baseChangeSquare.flip h_i
    let h_pullback : LocallyOfFiniteType (pullback (zeroSectionLift X b) i).hom :=
      (pullback.snd (zeroSectionLift X b) i).w ▸
        @locallyOfFiniteType_comp _ _ _
          (pullback.snd (zeroSectionLift X b) i).left W'.hom
          (MorphismProperty.IsStableUnderBaseChange.of_isPullback baseChangeSquare
            (inferInstance : IsProper (zeroSectionLift X b).left)).toLocallyOfFiniteType
          hW'
    (@Cospan.properPushforwardCap S _ δ _
      (compactification X b) (Over.mk X.hom) _ _
      (zeroSectionLift X b) _
      W' W' (pullback (zeroSectionLift X b) i)
      hW' hW' h_pullback i h_i i (𝟙 W') IsPullback.of_id_snd
      (pullback.fst (zeroSectionLift X b) i) h_fst
      (pullback.snd (zeroSectionLift X b) i) baseChangeSquare k).comp
        ((RelativeChow.castDegree δ (Int.sub_zero k)).comp
          (@(zeroIdentity δ X b).cap
            (pullback (zeroSectionLift X b) i) X' h_pullback hX'
            (pullback.fst (zeroSectionLift X b) i)
            (pullback.snd (zeroSectionLift X b) i ≫ f') g hg
            (baseChangeSquare.paste_vert square) k))

/-- Evaluation of the zero-side pushed cap family is the transported identity action
followed by the canonical cospan proper pushforward. -/
theorem zeroPushforwardCap_apply
    {S W : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b]
    [IsIso (b ∣_ affinePart X)]
    {W' X' : Over S} [LocallyOfFiniteType W'.hom] [LocallyOfFiniteType X'.hom]
    (i : W' ⟶ compactification X b) [LocallyOfFiniteType i.left]
    (f' : W' ⟶ X') (g : X' ⟶ Over.mk X.hom) [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left (toX X b).left g.left)
    [LocallyOfFiniteType (pullback (zeroSectionLift X b) i).hom]
    [LocallyOfFiniteType (pullback.fst (zeroSectionLift X b) i).left]
    (baseChangeSquare :
      IsPullback (pullback.fst (zeroSectionLift X b) i).left
        (pullback.snd (zeroSectionLift X b) i).left
        (zeroSectionLift X b).left i.left)
    (k : ℤ) (α : RelativeChow δ X' k) :
    zeroPushforwardCap δ X b i f' g square k α =
      Cospan.properPushforwardCap δ (zeroSectionLift X b)
        i i (𝟙 W') IsPullback.of_id_snd
        (pullback.fst (zeroSectionLift X b) i)
        (pullback.snd (zeroSectionLift X b) i) baseChangeSquare k
        (RelativeChow.castDegree δ (Int.sub_zero k)
          ((zeroIdentity δ X b).cap
            (pullback.fst (zeroSectionLift X b) i)
            (pullback.snd (zeroSectionLift X b) i ≫ f') g
            (baseChangeSquare.paste_vert square) k α)) := sorry

/-! ## Canonical comparison with the pullback fibre and the Rees deformation -/

section InfinityFiberComparison

set_option backward.isDefEq.respectTransparency false

/- The integral coordinate divisor is reduced. Compute the image of its section on
`D₊(T₁)`, identify its vanishing ideal with the section kernel, then use the actual
base-change square of the family section. -/

variable (R : Type u) [CommRing R]

private abbrev chartSpecIso : (ProjectiveLine.chartY R).toScheme ≅
    Spec (.of (MvPolynomial (ULift.{u} (Fin 1)) R)) :=
  ProjectiveLine.chartYIso R ≪≫ AffineSpace.SpecIso _ (.of R)

private theorem chartSpecIso_hom : (chartSpecIso R).hom =
    (Proj.basicOpenIsoSpec (ProjectiveLine.grading R) (ProjectiveLine.y R)
      (MvPolynomial.isHomogeneous_X R (1 : Fin 2)) Nat.zero_lt_one).hom ≫
      Spec.map (CommRingCat.ofHom
        (ProjectiveSpace.affineChartHom (R := R) 1 1 Equiv.ulift.symm)) := by
  simp only [chartSpecIso, ProjectiveLine.chartYIso, ProjectiveSpace.CoordinateChart.iso,
    ProjectiveSpace.CoordinateChart.isoWith, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Functor.mapIso_inv,
    Iso.op_inv, Scheme.Spec_map]
  erw [Iso.inv_hom_id]
  rfl

private theorem chartSpecIso_variable_mem (q : (ProjectiveLine.chartY R).toScheme) :
    MvPolynomial.X (ULift.up (0 : Fin 1)) ∈ ((chartSpecIso R).hom q).asIdeal ↔
      ProjectiveLine.x R ∈ q.1.asHomogeneousIdeal := by
  let t : HomogeneousLocalization.NumDenSameDeg (ProjectiveLine.grading R)
      (Submonoid.powers (ProjectiveLine.y R)) :=
    ⟨1, ⟨ProjectiveLine.x R, MvPolynomial.isHomogeneous_X R (0 : Fin 2)⟩,
      ⟨ProjectiveLine.y R, MvPolynomial.isHomogeneous_X R (1 : Fin 2)⟩, ⟨1, by simp⟩⟩
  have hratio : HomogeneousLocalization.mk t =
      ProjectiveSpace.affineChartHom (R := R) 1 1 Equiv.ulift.symm
        (MvPolynomial.X (ULift.up (0 : Fin 1))) := by
    simp only [ProjectiveSpace.affineChartHom_X]
    apply HomogeneousLocalization.val_injective (Submonoid.powers (ProjectiveLine.y R))
    simp [t, ProjectiveSpace.coordinateRatio, HomogeneousLocalization.Away.isLocalizationElem,
      HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]
  rw [chartSpecIso_hom]
  change ProjectiveSpace.affineChartHom (R := R) 1 1 Equiv.ulift.symm
    (MvPolynomial.X (ULift.up (0 : Fin 1))) ∈
      (((Proj.basicOpenIsoSpec (ProjectiveLine.grading R) (ProjectiveLine.y R)
        (MvPolynomial.isHomogeneous_X R (1 : Fin 2)) Nat.zero_lt_one).hom) q).asIdeal ↔ _
  rw [← hratio]
  exact ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply (ProjectiveLine.grading R) q t

private abbrev evalZero : MvPolynomial (ULift.{u} (Fin 1)) R →+* R :=
  MvPolynomial.eval₂Hom (RingHom.id R) (fun _ => 0)

private theorem mem_range_evalZero (p : PrimeSpectrum (MvPolynomial (ULift.{u} (Fin 1)) R)) :
    p ∈ Set.range (PrimeSpectrum.comap (evalZero R)) ↔
      MvPolynomial.X (ULift.up (0 : Fin 1)) ∈ p.asIdeal := by
  constructor
  · rintro ⟨q, rfl⟩
    change evalZero R (MvPolynomial.X (ULift.up (0 : Fin 1))) ∈ q.asIdeal
    simp [evalZero]
  · intro hp
    refine ⟨PrimeSpectrum.comap MvPolynomial.C p, ?_⟩
    have hm : (Ideal.Quotient.mk p.asIdeal).comp (MvPolynomial.C.comp (evalZero R)) =
        Ideal.Quotient.mk p.asIdeal := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [evalZero]
      · intro j
        have hj : MvPolynomial.X j ∈ p.asIdeal := by
          simpa only [Subsingleton.elim j (ULift.up (0 : Fin 1))] using hp
        simp [evalZero, Ideal.Quotient.eq_zero_iff_mem.mpr hj]
    apply PrimeSpectrum.ext
    ext f
    change MvPolynomial.C (evalZero R f) ∈ p.asIdeal ↔ f ∈ p.asIdeal
    simpa only [← Ideal.Quotient.eq_zero_iff_mem, RingHom.comp_apply] using
      (congrArg (fun z => z = 0) (RingHom.congr_fun hm f)).to_iff

private theorem affineLineZero_spec :
    ProjectiveLine.affineLineZero R ≫ (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of R)).hom =
      Spec.map (CommRingCat.ofHom (evalZero R)) := by
  apply (cancel_mono (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of R)).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply AffineSpace.hom_ext
  · simp only [ProjectiveLine.affineLineZero, AffineSpace.homOfVector_over,
      Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
    symm
    rw [Spec.map_eq_id]
    ext r : 2
    simp [evalZero]
  · intro j
    rw [ProjectiveLine.affineLineZero, AffineSpace.homOfVector_appTop_coord,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    change 0 = (Scheme.ΓSpecIso (CommRingCat.of R)).inv (evalZero R (MvPolynomial.X j))
    simp [evalZero]

private theorem affineLineZero_chartSpec :
    (ProjectiveLine.affineLineZero R ≫ (ProjectiveLine.chartYIso R).inv) ≫
      (chartSpecIso R).hom = Spec.map (CommRingCat.ofHom (evalZero R)) := by
  simpa only [chartSpecIso, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc] using
    affineLineZero_spec R

private theorem range_infinitySection : Set.range (ProjectiveLine.infinitySection R) =
    ProjectiveSpectrum.zeroLocus (ProjectiveLine.grading R) {ProjectiveLine.x R} := by
  ext p
  change p ∈ Set.range (ProjectiveLine.infinitySection R) ↔
    ({ProjectiveLine.x R} : Set _) ⊆ p.asHomogeneousIdeal
  rw [Set.singleton_subset_iff]
  constructor
  · rintro ⟨z, rfl⟩
    let q : (ProjectiveLine.chartY R).toScheme :=
      (ProjectiveLine.affineLineZero R ≫ (ProjectiveLine.chartYIso R).inv) z
    change ProjectiveLine.x R ∈ q.1.asHomogeneousIdeal
    apply (chartSpecIso_variable_mem R q).mp
    change MvPolynomial.X (ULift.up (0 : Fin 1)) ∈
      (((ProjectiveLine.affineLineZero R ≫ (ProjectiveLine.chartYIso R).inv) ≫
        (chartSpecIso R).hom) z).asIdeal
    rw [affineLineZero_chartSpec]
    change evalZero R (MvPolynomial.X (ULift.up (0 : Fin 1))) ∈ z.asIdeal
    simp [evalZero]
  · intro hp
    have hcover : ProjectiveLine.chartX R ⊔ ProjectiveLine.chartY R = ⊤ := by
      apply top_unique
      rw [← ProjectiveSpace.iSup_coordinateBasicOpen_eq_top (R := R) 1]
      apply iSup_le
      intro j
      by_cases hj : j = 0
      · subst j
        exact le_sup_left
      · have hj1 : j = 1 := by
          apply Fin.ext
          change j.val = 1
          have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
          have hjlt : j.val < 2 := j.isLt
          omega
        subst j
        exact le_sup_right
    have hpcover : p ∈ ProjectiveLine.chartX R ∨ p ∈ ProjectiveLine.chartY R := by
      change p ∈ ProjectiveLine.chartX R ⊔ ProjectiveLine.chartY R
      rw [hcover]
      trivial
    have hpY : p ∈ ProjectiveLine.chartY R := by
      rcases hpcover with h | h
      · exact False.elim (h hp)
      · exact h
    let q : (ProjectiveLine.chartY R).toScheme := ⟨p, hpY⟩
    obtain ⟨z, hz⟩ := (mem_range_evalZero R ((chartSpecIso R).hom q)).mpr
      ((chartSpecIso_variable_mem R q).mpr hp)
    have hq : (ProjectiveLine.affineLineZero R ≫ (ProjectiveLine.chartYIso R).inv) z = q := by
      apply (chartSpecIso R).hom.homeomorph.injective
      change (((ProjectiveLine.affineLineZero R ≫ (ProjectiveLine.chartYIso R).inv) ≫
        (chartSpecIso R).hom) z) = _
      rw [affineLineZero_chartSpec]
      exact hz
    exact ⟨z, congrArg Subtype.val hq⟩

private theorem integralInfinityDivisor_eq_ker :
    Scheme.IdealSheafData.vanishingIdeal (ProjectiveLine.Relative.infinityCoordinateLocus.{u}) =
      (ProjectiveLine.infinitySection (ULift.{u} ℤ)).ker := by
  let i := ProjectiveLine.infinitySection (ULift.{u} ℤ)
  haveI : _root_.IsReduced (ULift.{u} ℤ) :=
    isReduced_of_injective ULift.ringEquiv ULift.ringEquiv.injective
  haveI : IsSeparated (ProjectiveLine.toSpec (ULift.{u} ℤ)) :=
    ProjectiveLine.toSpec_isSeparated (ULift.{u} ℤ)
  haveI : IsClosedImmersion (i ≫ ProjectiveLine.toSpec (ULift.{u} ℤ)) := by
    change IsClosedImmersion (ProjectiveLine.infinitySection (ULift.{u} ℤ) ≫ _)
    rw [ProjectiveLine.infinitySection_toSpec]
    infer_instance
  haveI : IsClosedImmersion i := IsClosedImmersion.of_comp i (ProjectiveLine.toSpec (ULift.{u} ℤ))
  have hs : i.ker.support = ProjectiveLine.Relative.infinityCoordinateLocus := by
    apply TopologicalSpace.Closeds.ext
    rw [Scheme.Hom.support_ker, range_infinitySection]
    exact (ProjectiveSpectrum.isClosed_zeroLocus _ _).closure_eq
  have hr : i.ker.radical = i.ker := by
    ext U : 2
    rw [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply]
    exact Ideal.radical_eq_iff.mpr (Ideal.isRadical_bot.comap _)
  rw [← hs, Scheme.IdealSheafData.vanishingIdeal_support, hr]

variable {S : Scheme.{u}} (X : Over S)

private abbrev integralProjection : ProjectiveLineFamily.space X ⟶ ProjectiveLine.scheme (ULift.{u} ℤ) :=
  pullback.snd X.hom (ProjectiveSpace.toBase 1 S) ≫ ProjectiveLine.Relative.toIntegerModel S

private theorem infinitySection_integral_comm :
    ProjectiveLineFamily.infinitySection X ≫ integralProjection X =
      specULiftZIsTerminal.from X.left ≫ ProjectiveLine.infinitySection (ULift.{u} ℤ) := by
  rw [integralProjection, ← Category.assoc, ProjectiveLineFamily.infinitySection_snd]
  change (X.hom ≫ ProjectiveLine.Relative.infinitySection S) ≫
    pullback.snd (terminal.from S) (terminal.from (ProjectiveLine.scheme (ULift.{u} ℤ))) = _
  simp only [ProjectiveLine.Relative.infinitySection, Category.assoc, pullback.lift_snd]
  rw [← Category.assoc, show X.hom ≫ specULiftZIsTerminal.from S =
      specULiftZIsTerminal.from X.left from specULiftZIsTerminal.hom_ext _ _]

private theorem infinitySection_integral_isPullback :
    IsPullback (ProjectiveLineFamily.infinitySection X) (specULiftZIsTerminal.from X.left)
      (integralProjection X) (ProjectiveLine.infinitySection (ULift.{u} ℤ)) := by
  apply IsPullback.of_isLimit' ⟨infinitySection_integral_comm X⟩
  refine PullbackCone.IsLimit.mk (infinitySection_integral_comm X)
    (fun c => c.fst ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) ?_ ?_ ?_
  · intro c
    apply pullback.hom_ext
    · simp only [Category.assoc, ProjectiveLineFamily.infinitySection_fst, Category.comp_id]
    · apply pullback.hom_ext
      · simp only [Category.assoc, ProjectiveLineFamily.infinitySection,
          ProjectiveLine.Relative.infinitySection, pullback.lift_snd_assoc,
          pullback.lift_fst, Category.comp_id]
        exact congrArg (fun f => c.fst ≫ f) (pullback.condition (f := X.hom)
          (g := ProjectiveSpace.toBase 1 S))
      · change ((c.fst ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) ≫
          ProjectiveLineFamily.infinitySection X) ≫ integralProjection X =
            c.fst ≫ integralProjection X
        rw [Category.assoc, infinitySection_integral_comm, ← Category.assoc,
          show (c.fst ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) ≫
            specULiftZIsTerminal.from X.left = c.snd from specULiftZIsTerminal.hom_ext _ _]
        exact c.condition.symm
  · intro c
    exact specULiftZIsTerminal.hom_ext _ _
  · intro c m hm hn
    have he := congrArg (fun f => f ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) hm
    simpa only [Category.assoc, ProjectiveLineFamily.infinitySection_fst, Category.comp_id] using he

/-- The divisor at infinity is cut out by the canonical infinity section, scheme-theoretically.
This identification concerns the ambient family, so it needs no properness or finiteness. -/
theorem ambientInfinityDivisor_eq_ker {S : Scheme.{u}} (X : Over S) :
    ambientInfinityDivisor X = (ProjectiveLineFamily.infinitySection X).ker := by
  let i := ProjectiveLine.infinitySection (ULift.{u} ℤ)
  haveI : IsSeparated (ProjectiveLine.toSpec (ULift.{u} ℤ)) :=
    ProjectiveLine.toSpec_isSeparated (ULift.{u} ℤ)
  haveI : IsClosedImmersion (i ≫ ProjectiveLine.toSpec (ULift.{u} ℤ)) := by
    change IsClosedImmersion (ProjectiveLine.infinitySection (ULift.{u} ℤ) ≫ _)
    rw [ProjectiveLine.infinitySection_toSpec]
    infer_instance
  haveI : IsClosedImmersion i := IsClosedImmersion.of_comp i (ProjectiveLine.toSpec (ULift.{u} ℤ))
  have hpb := infinitySection_integral_isPullback X
  calc
    ambientInfinityDivisor X =
        i.ker.comap (integralProjection X) := by
      unfold ambientInfinityDivisor
        ProjectiveLine.Relative.infinityDivisor
      rw [← Scheme.IdealSheafData.comap_comp, integralInfinityDivisor_eq_ker]
    _ = (pullback.fst (integralProjection X) i).ker :=
      (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion i (integralProjection X)).symm
    _ = (hpb.isoPullback.hom ≫ pullback.fst (integralProjection X) i).ker :=
      (Scheme.Hom.ker_comp_of_isIso _ _).symm
    _ = (ProjectiveLineFamily.infinitySection X).ker := by
      rw [hpb.isoPullback_hom_fst]

/-- The zero-scheme ideal on `W` is the kernel of the actual pullback-fibre inclusion. -/
theorem infinityDivisor_eq_pullback_ker {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) :
    infinityDivisor X b =
      (pullback.fst b (ProjectiveLineFamily.infinitySection X)).ker := by
  rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← ambientInfinityDivisor_eq_ker, infinityDivisor_eq_comap]

/-- The specified forward comparison from the pullback fibre to the zero-scheme fibre.
It is the unique lift of the pullback projection through the closed zero-scheme inclusion. -/
def infinityFiberComparisonHom {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) :
    pullback b (ProjectiveLineFamily.infinitySection X) ⟶ (infinityFiber X b).left :=
  IsClosedImmersion.lift (infinityDivisor X b).subschemeι
    (pullback.fst b (ProjectiveLineFamily.infinitySection X)) (by
      rw [Scheme.IdealSheafData.ker_subschemeι, infinityDivisor_eq_pullback_ker])

/-- The reverse comparison is also a specified closed-subscheme lift. -/
def infinityFiberComparisonInv {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) :
    (infinityFiber X b).left ⟶ pullback b (ProjectiveLineFamily.infinitySection X) :=
  IsClosedImmersion.lift (pullback.fst b (ProjectiveLineFamily.infinitySection X))
    (infinityDivisor X b).subschemeι (by
      rw [Scheme.IdealSheafData.ker_subschemeι, infinityDivisor_eq_pullback_ker])

@[reassoc] theorem infinityFiberComparisonHom_inclusion {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) :
    infinityFiberComparisonHom X b ≫ (infinityInclusion X b).left =
      pullback.fst b (ProjectiveLineFamily.infinitySection X) :=
  IsClosedImmersion.lift_fac _ _ _

@[reassoc] theorem infinityFiberComparisonInv_inclusion {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) :
    infinityFiberComparisonInv X b ≫ pullback.fst b (ProjectiveLineFamily.infinitySection X) =
      (infinityInclusion X b).left :=
  IsClosedImmersion.lift_fac _ _ _

/-- The two explicitly specified lifts are inverse, by monicity of their inclusions. -/
def infinityFiberComparison {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) :
    pullback b (ProjectiveLineFamily.infinitySection X) ≅ (infinityFiber X b).left where
  hom := infinityFiberComparisonHom X b
  inv := infinityFiberComparisonInv X b
  hom_inv_id := by
    apply (cancel_mono (pullback.fst b (ProjectiveLineFamily.infinitySection X))).1
    rw [Category.assoc, infinityFiberComparisonInv_inclusion,
      infinityFiberComparisonHom_inclusion, Category.id_comp]
  inv_hom_id := by
    letI : Mono (infinityInclusion X b).left := by
      change Mono (infinityDivisor X b).subschemeι
      infer_instance
    apply (cancel_mono (infinityInclusion X b).left).1
    rw [Category.assoc, infinityFiberComparisonHom_inclusion,
      infinityFiberComparisonInv_inclusion, Category.id_comp]

/-- A named certificate for the fixed forward comparison; its inverse was constructed above. -/
theorem infinityFiberComparisonHom_isIso {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) : IsIso (infinityFiberComparisonHom X b) :=
  (infinityFiberComparison X b).isIso_hom

/-- The comparison commutes with projection to the original scheme. -/
@[reassoc] theorem infinityFiberComparisonHom_toX {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X) :
    infinityFiberComparisonHom X b ≫ (infinityToX X b).left =
      pullback.snd b (ProjectiveLineFamily.infinitySection X) := by
  change infinityFiberComparisonHom X b ≫
    ((infinityInclusion X b).left ≫ b ≫
      pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) = _
  rw [infinityFiberComparisonHom_inclusion_assoc, ← Category.assoc, pullback.condition,
    Category.assoc, ProjectiveLineFamily.infinitySection_fst, Category.comp_id]

/-- The forward comparison is uniquely characterized by its fibre inclusion. -/
theorem infinityFiberComparisonHom_unique {S W : Scheme.{u}} (X : Over S)
    (b : W ⟶ ProjectiveLineFamily.space X)
    (f : pullback b (ProjectiveLineFamily.infinitySection X) ⟶ (infinityFiber X b).left)
    (hf : f ≫ (infinityInclusion X b).left =
      pullback.fst b (ProjectiveLineFamily.infinitySection X)) :
    f = infinityFiberComparisonHom X b := by
  apply (cancel_mono (infinityDivisor X b).subschemeι).1
  exact hf.trans (infinityFiberComparisonHom_inclusion X b).symm

end InfinityFiberComparison

section ReesDeformation

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} (X : Over S) {Z : Scheme.{u}}

/-- Properness of the actual Rees blowup, under the finite-type centre hypothesis.
No chosen blowup presentation or external deformation object is required. -/
theorem reesDeformation_isProper (i : Z ⟶ X.left)
    (hI : (Blowup.AtInfinity.center X i).IsFiniteType) :
    IsProper (Blowup.AtInfinity.π X i) :=
  (Blowup.projective_of_isBlowup (Blowup.AtInfinity.π X i)
    (Blowup.AtInfinity.isBlowup X i) hI).isProper

/-- The actual Rees deformation is trivial on the affine-line part of the family. -/
theorem reesDeformation_isIso_affinePart (i : Z ⟶ X.left) :
    IsIso (Blowup.AtInfinity.π X i ∣_ affinePart X) := by
  let I := Blowup.AtInfinity.center X i
  let U := I.openComplement
  have hle : affinePart X ≤ U := by
    intro x hx hxI
    apply hx
    apply Scheme.IdealSheafData.support_antitone
      (show ambientInfinityDivisor X ≤ I by
        rw [ambientInfinityDivisor_eq_ker]
        exact Scheme.Hom.le_ker_comp i (ProjectiveLineFamily.infinitySection X)) hxI
  letI : IsBlowup (Blowup.AtInfinity.π X i) I := Blowup.AtInfinity.isBlowup X i
  letI : IsIso (Blowup.AtInfinity.π X i ∣_ U) :=
    IsBlowup.isIso_restrict_compl_support
  have he : U.ι ''ᵁ (U.ι ⁻¹ᵁ affinePart X) = affinePart X := by
    simpa [Scheme.Hom.image_preimage_eq_opensRange_inf] using inf_eq_right.mpr hle
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict (Blowup.AtInfinity.π X i) U (U.ι ⁻¹ᵁ affinePart X) ≪≫
      morphismRestrictEq (Blowup.AtInfinity.π X i) he)).mp
        (inferInstance : IsIso (Blowup.AtInfinity.π X i ∣_ U ∣_ (U.ι ⁻¹ᵁ affinePart X)))

/-- Transport the existing normal-cone map to the zero-scheme model used by Gysin. -/
def normalConeToReesInfinity (i : Z ⟶ X.left) [IsClosedImmersion i] :
    Scheme.canonicalNormalCone i ⟶ (infinityFiber X (Blowup.AtInfinity.π X i)).left :=
  Blowup.AtInfinity.normalConeToInfinity X i ≫
    infinityFiberComparisonHom X (Blowup.AtInfinity.π X i)

@[reassoc] theorem normalConeToReesInfinity_inclusion (i : Z ⟶ X.left)
    [IsClosedImmersion i] :
    normalConeToReesInfinity X i ≫ (infinityInclusion X (Blowup.AtInfinity.π X i)).left =
      Blowup.AtInfinity.normalConeToSpace X i := by
  rw [normalConeToReesInfinity, Category.assoc, infinityFiberComparisonHom_inclusion]
  exact Blowup.AtInfinity.normalConeToInfinity_inclusion X i

@[reassoc] theorem normalConeToReesInfinity_toX (i : Z ⟶ X.left)
    [IsClosedImmersion i] :
    normalConeToReesInfinity X i ≫ (infinityToX X (Blowup.AtInfinity.π X i)).left =
      Scheme.canonicalNormalConeπ i ≫ i := by
  rw [normalConeToReesInfinity, Category.assoc, infinityFiberComparisonHom_toX]
  exact Blowup.AtInfinity.normalConeToInfinity_toX X i

/-- The transported normal-cone map remains an open immersion. -/
theorem normalConeToReesInfinity_isOpenImmersion (i : Z ⟶ X.left)
    [IsClosedImmersion i] : IsOpenImmersion (normalConeToReesInfinity X i) := by
  letI := Blowup.AtInfinity.normalConeToInfinity_isOpenImmersion X i
  letI := infinityFiberComparisonHom_isIso X (Blowup.AtInfinity.π X i)
  dsimp [normalConeToReesInfinity]
  infer_instance

/-- Restrict the transported cone to any centre open, in particular to a rank open. -/
def normalConeOverOpenToReesInfinity (i : Z ⟶ X.left) [IsClosedImmersion i] (V : Z.Opens) :
    Blowup.AtInfinity.normalConeOverOpen X i V ⟶
      (infinityFiber X (Blowup.AtInfinity.π X i)).left :=
  pullback.fst (Scheme.canonicalNormalConeπ i) V.ι ≫ normalConeToReesInfinity X i

/-- The restricted cone comparison preserves the specified inclusion in the Rees space. -/
@[reassoc] theorem normalConeOverOpenToReesInfinity_inclusion (i : Z ⟶ X.left)
    [IsClosedImmersion i] (V : Z.Opens) :
    normalConeOverOpenToReesInfinity X i V ≫
        (infinityInclusion X (Blowup.AtInfinity.π X i)).left =
      pullback.fst (Scheme.canonicalNormalConeπ i) V.ι ≫
        Blowup.AtInfinity.normalConeToSpace X i := by
  rw [normalConeOverOpenToReesInfinity, Category.assoc, normalConeToReesInfinity_inclusion]

/-- This is the same rank-restriction formula used by the closed Gysin construction. -/
@[reassoc] theorem normalConeOverOpenToReesInfinity_toX (i : Z ⟶ X.left)
    [IsClosedImmersion i] (V : Z.Opens) :
    normalConeOverOpenToReesInfinity X i V ≫
        (infinityToX X (Blowup.AtInfinity.π X i)).left =
      pullback.snd (Scheme.canonicalNormalConeπ i) V.ι ≫ V.ι ≫ i := by
  rw [normalConeOverOpenToReesInfinity, Category.assoc, normalConeToReesInfinity_toX,
    ← Category.assoc, pullback.condition, Category.assoc]

/-- Rank-open restriction preserves the transported open embedding. -/
theorem normalConeOverOpenToReesInfinity_isOpenImmersion (i : Z ⟶ X.left)
    [IsClosedImmersion i] (V : Z.Opens) :
    IsOpenImmersion (normalConeOverOpenToReesInfinity X i V) := by
  letI := normalConeToReesInfinity_isOpenImmersion X i
  dsimp [normalConeOverOpenToReesInfinity]
  infer_instance

end ReesDeformation

end GysinAtInfinity

/-- Proper pushforward of the Gysin-at-infinity cap family along the infinity fibre
equals proper pushforward of the identity cap family along the lifted zero section. -/
theorem gysinAtInfinity_pushforward
    {S W : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b]
    [IsIso (b ∣_ GysinAtInfinity.affinePart X)] :
    (GysinAtInfinity.infinityPushforwardCap δ X b :
        CapFamily δ (GysinAtInfinity.toX X b) 0) =
      (GysinAtInfinity.zeroPushforwardCap δ X b :
        CapFamily δ (GysinAtInfinity.toX X b) 0) := sorry

/-- The proper-pushforward identity for Gysin at infinity, evaluated after any
locally finite-type base change and on any relative Chow class. -/
theorem gysinAtInfinity_pushforward_apply
    {S W : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (b : W ⟶ ProjectiveLineFamily.space X) [IsProper b]
    [IsIso (b ∣_ GysinAtInfinity.affinePart X)]
    {W' X' : Over S} [LocallyOfFiniteType W'.hom] [LocallyOfFiniteType X'.hom]
    (i : W' ⟶ GysinAtInfinity.compactification X b) (f' : W' ⟶ X')
    (g : X' ⟶ Over.mk X.hom) [LocallyOfFiniteType g.left]
    (square : IsPullback i.left f'.left (GysinAtInfinity.toX X b).left g.left)
    (k : ℤ) (α : RelativeChow δ X' k) :
    GysinAtInfinity.infinityPushforwardCap δ X b i f' g square k α =
      GysinAtInfinity.zeroPushforwardCap δ X b i f' g square k α := sorry

end AlgebraicGeometry.BivariantClass
