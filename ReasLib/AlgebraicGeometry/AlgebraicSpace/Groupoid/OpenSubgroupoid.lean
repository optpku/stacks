module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Splitting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.LocallyOfFinitePresentation

/-!
# Open wide subgroupoids in algebraic spaces

An open arrow subspace closed under identities, inversion, and composition defines
a groupoid on the original object space and a canonical wide inclusion.
-/

@[expose] public section

set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Limits AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- An open subspace `P ⊂ R` of arrows of a groupoid in algebraic spaces, together
with restricted identity, inverse, and composition maps through `P`, forming a
wide subgroupoid on the same object space. -/
structure OpenSubgroupoid {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) where
  /-- The open subspace `P ⊂ R` of arrows. -/
  P : OpenSubspace G.R.left
  /-- The restricted identity-arrow map through `P`. -/
  e' : G.U ⟶ openOver G P
  /-- The restricted inverse-arrow map on `P`. -/
  i' : openOver G P ⟶ openOver G P
  /-- The restricted composition map on `P ×_{s, U, t} P`. -/
  c' : Limits.pullback (restrictSource G P)
      (restrictTarget G P) ⟶ openOver G P
  /-- The restricted identity factors the original identity through `P ⊂ R`. -/
  identity_factor : e' ≫ openInclusion G P = G.e
  /-- The restricted inverse factors the original inverse through `P ⊂ R`. -/
  inverse_factor :
    i' ≫ openInclusion G P = openInclusion G P ≫ G.i
  /-- The restricted composition factors the original composition through `P ⊂ R`. -/
  composition_factor :
    c' ≫ openInclusion G P =
      restrictComposable G P ≫ G.c

namespace OpenSubgroupoid

/-- Build an open subgroupoid from an open subspace of arrows, restricted
structure maps, and the three factorization identities. -/
def of {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (P : OpenSubspace G.R.left) (e' : G.U ⟶ openOver G P)
    (i' : openOver G P ⟶ openOver G P)
    (c' : Limits.pullback (restrictSource G P) (restrictTarget G P) ⟶ openOver G P)
    (identity_factor : e' ≫ openInclusion G P = G.e)
    (inverse_factor : i' ≫ openInclusion G P = openInclusion G P ≫ G.i)
    (composition_factor : c' ≫ openInclusion G P = restrictComposable G P ≫ G.c) :
    OpenSubgroupoid G where
  P := P
  e' := e'
  i' := i'
  c' := c'
  identity_factor := identity_factor
  inverse_factor := inverse_factor
  composition_factor := composition_factor

/-- The open subspace of arrows of `OpenSubgroupoid.of` is the given `P`. -/
theorem of_P {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (P : OpenSubspace G.R.left) (e' : G.U ⟶ openOver G P)
    (i' : openOver G P ⟶ openOver G P)
    (c' : Limits.pullback (restrictSource G P) (restrictTarget G P) ⟶ openOver G P)
    (identity_factor : e' ≫ openInclusion G P = G.e)
    (inverse_factor : i' ≫ openInclusion G P = openInclusion G P ≫ G.i)
    (composition_factor : c' ≫ openInclusion G P = restrictComposable G P ≫ G.c) :
    (of P e' i' c' identity_factor inverse_factor composition_factor).P = P := by
  rfl

/-- The open arrow inclusion is a monomorphism, so laws can be checked in `G`. -/
private theorem inclusion_mono {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) :
    Mono (openInclusion G H.P) := by
  letI := H.P.isOpenImmersion
  exact (Over.forget B).mono_of_mono_map (inferInstance : Mono H.P.ι)

/-- Composition of restricted arrows agrees with their ambient composition. -/
@[reassoc]
private theorem lift_comp_inclusion {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G)
    {T : Over B} (a b : T ⟶ openOver G H.P)
    (h : a ≫ restrictSource G H.P = b ≫ restrictTarget G H.P) :
    pullback.lift a b h ≫ H.c' ≫ openInclusion G H.P =
      pullback.lift (a ≫ openInclusion G H.P) (b ≫ openInclusion G H.P)
        (by simpa only [restrictSource, restrictTarget, Category.assoc] using h) ≫ G.c := by
  rw [H.composition_factor, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;>
    simp only [Category.assoc, restrictComposable, pullback.map,
      pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc]

/-- The source of a composite is the source of its earlier arrow. -/
private theorem restrictedCompSource {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) :
    H.c' ≫ restrictSource G H.P =
      pullback.snd (restrictSource G H.P) (restrictTarget G H.P) ≫ restrictSource G H.P := by
  change H.c' ≫ (openInclusion G H.P ≫ G.s) =
    pullback.snd (restrictSource G H.P) (restrictTarget G H.P) ≫
      (openInclusion G H.P ≫ G.s)
  rw [← Category.assoc, H.composition_factor, Category.assoc, G.comp_source,
    ← Category.assoc]
  rw [show restrictComposable G H.P ≫ pullback.snd G.s G.t =
    pullback.snd (restrictSource G H.P) (restrictTarget G H.P) ≫
      openInclusion G H.P from pullback.lift_snd _ _ _]
  exact Category.assoc _ _ _

/-- The target of a composite is the target of its later arrow. -/
private theorem restrictedCompTarget {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) :
    H.c' ≫ restrictTarget G H.P =
      pullback.fst (restrictSource G H.P) (restrictTarget G H.P) ≫ restrictTarget G H.P := by
  change H.c' ≫ (openInclusion G H.P ≫ G.t) =
    pullback.fst (restrictSource G H.P) (restrictTarget G H.P) ≫
      (openInclusion G H.P ≫ G.t)
  rw [← Category.assoc, H.composition_factor, Category.assoc, G.comp_target,
    ← Category.assoc]
  rw [restrictComposable_fst]
  exact Category.assoc _ _ _

/-- Identity arrows have the specified source. -/
private theorem restrictedIdentitySource {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) :
    H.e' ≫ (restrictSource G H.P) = 𝟙 G.U := by
  dsimp only [restrictSource]
  rw [← Category.assoc, H.identity_factor, G.identity_source]

/-- Identity arrows have the specified target. -/
private theorem restrictedIdentityTarget {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) :
    H.e' ≫ (restrictTarget G H.P) = 𝟙 G.U := by
  dsimp only [restrictTarget]
  rw [← Category.assoc, H.identity_factor, G.identity_target]

/-- Inversion exchanges source with target. -/
private theorem restrictedInverseSource {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) :
    H.i' ≫ (restrictSource G H.P) = (restrictTarget G H.P) := by
  dsimp only [restrictSource, restrictTarget]
  rw [← Category.assoc, H.inverse_factor, Category.assoc, G.inverse_source]

/-- Inversion exchanges target with source. -/
private theorem restrictedInverseTarget {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) :
    H.i' ≫ (restrictTarget G H.P) = (restrictSource G H.P) := by
  dsimp only [restrictSource, restrictTarget]
  rw [← Category.assoc, H.inverse_factor, Category.assoc, G.inverse_target]

/-- Composition is associative on every object of points over `B`. -/
private theorem restrictedAssociativity {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) :
    ∀ {T : Over B} (a b d : T ⟶ openOver G H.P)
      (h_ab : a ≫ restrictSource G H.P = b ≫ restrictTarget G H.P)
      (h_bd : b ≫ restrictSource G H.P = d ≫ restrictTarget G H.P)
      (h_ab_d : (pullback.lift a b h_ab ≫ H.c') ≫ (restrictSource G H.P) = d ≫ (restrictTarget G H.P))
      (h_a_bd : a ≫ (restrictSource G H.P) = (pullback.lift b d h_bd ≫ H.c') ≫ (restrictTarget G H.P)),
      pullback.lift (pullback.lift a b h_ab ≫ H.c') d h_ab_d ≫ H.c' =
          pullback.lift a (pullback.lift b d h_bd ≫ H.c') h_a_bd ≫ H.c' := by
  intro T a b d h_ab h_bd h_ab_d h_a_bd
  letI := inclusion_mono H
  apply (cancel_mono (openInclusion G H.P)).1
  simp only [Category.assoc, lift_comp_inclusion]
  exact G.associativity (a ≫ openInclusion G H.P) (b ≫ openInclusion G H.P)
    (d ≫ openInclusion G H.P)
    (by simpa only [restrictSource, restrictTarget, Category.assoc] using h_ab)
    (by simpa only [restrictSource, restrictTarget, Category.assoc] using h_bd)
    (by simpa only [Category.assoc, G.comp_source, pullback.lift_snd_assoc] using
      (show (b ≫ openInclusion G H.P) ≫ G.s = (d ≫ openInclusion G H.P) ≫ G.t by
        simpa only [restrictSource, restrictTarget, Category.assoc] using h_bd))
    (by simpa only [Category.assoc, G.comp_target, pullback.lift_fst_assoc] using
      (show (a ≫ openInclusion G H.P) ≫ G.s = (b ≫ openInclusion G H.P) ≫ G.t by
        simpa only [restrictSource, restrictTarget, Category.assoc] using h_ab))

/-- Composing an arrow with the identity at its source does not change it. -/
private theorem restrictedRightIdentity {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) :
    ∀ {T : Over B} (a : T ⟶ openOver G H.P)
      (h : a ≫ (restrictSource G H.P) = ((a ≫ (restrictSource G H.P)) ≫ H.e') ≫ (restrictTarget G H.P)),
      pullback.lift a ((a ≫ (restrictSource G H.P)) ≫ H.e') h ≫ H.c' = a := by
  intro T a h
  letI := inclusion_mono H
  apply (cancel_mono (openInclusion G H.P)).1
  rw [Category.assoc, lift_comp_inclusion]
  simpa only [Category.assoc, H.identity_factor,
    H.inverse_factor, reassoc_of% H.identity_factor, reassoc_of% H.inverse_factor,
    restrictSource, restrictTarget] using
    G.right_identity (a ≫ openInclusion G H.P)
      (by simp only [Category.assoc, G.identity_target, Category.comp_id])

/-- Composing the identity at the target of an arrow with that arrow does not change it. -/
private theorem restrictedLeftIdentity {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) :
    ∀ {T : Over B} (a : T ⟶ openOver G H.P)
      (h : ((a ≫ (restrictTarget G H.P)) ≫ H.e') ≫ (restrictSource G H.P) = a ≫ (restrictTarget G H.P)),
      pullback.lift ((a ≫ (restrictTarget G H.P)) ≫ H.e') a h ≫ H.c' = a := by
  intro T a h
  letI := inclusion_mono H
  apply (cancel_mono (openInclusion G H.P)).1
  rw [Category.assoc, lift_comp_inclusion]
  simpa only [Category.assoc, H.identity_factor,
    H.inverse_factor, reassoc_of% H.identity_factor, reassoc_of% H.inverse_factor,
    restrictSource, restrictTarget] using
    G.left_identity (a ≫ openInclusion G H.P)
      (by simp only [Category.assoc, G.identity_source, Category.comp_id])

/-- Composing an arrow after its inverse gives the identity at its target. -/
private theorem restrictedInverseComp {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) :
    ∀ {T : Over B} (a : T ⟶ openOver G H.P)
      (h : a ≫ (restrictSource G H.P) = (a ≫ H.i') ≫ (restrictTarget G H.P)),
      pullback.lift a (a ≫ H.i') h ≫ H.c' = (a ≫ (restrictTarget G H.P)) ≫ H.e' := by
  intro T a h
  letI := inclusion_mono H
  apply (cancel_mono (openInclusion G H.P)).1
  rw [Category.assoc, lift_comp_inclusion]
  simpa only [Category.assoc, H.identity_factor,
    H.inverse_factor, reassoc_of% H.identity_factor, reassoc_of% H.inverse_factor,
    restrictSource, restrictTarget] using
    G.inverse_comp (a ≫ openInclusion G H.P)
      (by simp only [Category.assoc, G.inverse_target])

/-- Composing the inverse of an arrow after it gives the identity at its source. -/
private theorem restrictedCompInverse {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) :
    ∀ {T : Over B} (a : T ⟶ openOver G H.P)
      (h : (a ≫ H.i') ≫ (restrictSource G H.P) = a ≫ (restrictTarget G H.P)),
      pullback.lift (a ≫ H.i') a h ≫ H.c' = (a ≫ (restrictSource G H.P)) ≫ H.e' := by
  intro T a h
  letI := inclusion_mono H
  apply (cancel_mono (openInclusion G H.P)).1
  rw [Category.assoc, lift_comp_inclusion]
  simpa only [Category.assoc, H.identity_factor,
    H.inverse_factor, reassoc_of% H.identity_factor, reassoc_of% H.inverse_factor,
    restrictSource, restrictTarget] using
    G.comp_inverse (a ≫ openInclusion G H.P)
      (by simp only [Category.assoc, G.inverse_source])

/-- The groupoid in algebraic spaces `(U, P, s|_P, t|_P, c)` on
`P ×_{s, U, t} P`. -/
def toGroupoid {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) : GroupoidAlgebraicSpace B where
  U := G.U
  R := openOver G H.P
  s := restrictSource G H.P
  t := restrictTarget G H.P
  c := H.c'
  e := H.e'
  i := H.i'
  comp_source := restrictedCompSource H
  comp_target := restrictedCompTarget H
  identity_source := restrictedIdentitySource H
  identity_target := restrictedIdentityTarget H
  inverse_source := restrictedInverseSource H
  inverse_target := restrictedInverseTarget H
  associativity := restrictedAssociativity H
  right_identity := restrictedRightIdentity H
  left_identity := restrictedLeftIdentity H
  inverse_comp := restrictedInverseComp H
  comp_inverse := restrictedCompInverse H

/-- The object space of the restricted groupoid is the original object space. -/
theorem toGroupoid_U {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) : H.toGroupoid.U = G.U := by
  rfl

/-- The arrow space of the restricted groupoid is `openOver G H.P`. -/
theorem toGroupoid_R {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) : H.toGroupoid.R = openOver G H.P := by
  rfl

/-- The open arrow inclusion commutes with the source maps. -/
private theorem inclusionMapSource {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) :
    H.toGroupoid.s ≫ 𝟙 G.U = openInclusion G H.P ≫ G.s := by
  exact Category.comp_id _

/-- The open arrow inclusion commutes with the target maps. -/
private theorem inclusionMapTarget {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) :
    H.toGroupoid.t ≫ 𝟙 G.U = openInclusion G H.P ≫ G.t := by
  exact Category.comp_id _

/-- The open arrow inclusion commutes with composition. -/
private theorem inclusionMapComposition {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) :
    H.toGroupoid.c ≫ openInclusion G H.P =
      composableMap (G := H.toGroupoid) (H := G) (𝟙 G.U) (openInclusion G H.P)
        (inclusionMapSource H) (inclusionMapTarget H) ≫ G.c := by
  exact H.composition_factor

/-- The wide inclusion of an open subgroupoid into the ambient groupoid. -/
def hom {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) : Hom H.toGroupoid G where
  obj := 𝟙 G.U
  arrow := openInclusion G H.P
  map_s := inclusionMapSource H
  map_t := inclusionMapTarget H
  map_c := inclusionMapComposition H

/-- The object component of the wide inclusion is the identity on `U`. -/
theorem hom_obj {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) : H.hom.obj = 𝟙 G.U := by
  rfl

/-- The arrow component of the wide inclusion is the open immersion `P ⊂ R`. -/
theorem hom_arrow {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) : H.hom.arrow = openInclusion G H.P := by
  rfl

/-- An open subgroupoid is an open immersion of arrows together with identity,
inverse, and composition factorizations through `P ⊂ R`. -/
theorem spec {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) :
    AlgebraicSpace.IsOpenImmersion H.P.ι ∧
      H.e' ≫ openInclusion G H.P = G.e ∧
      H.i' ≫ openInclusion G H.P = openInclusion G H.P ≫ G.i ∧
      H.c' ≫ openInclusion G H.P = restrictComposable G H.P ≫ G.c := by
  exact ⟨H.P.isOpenImmersion, H.identity_factor, H.inverse_factor, H.composition_factor⟩

/-- An étale chart of the open arrow space is an étale chart of the ambient arrows. -/
private theorem etale_chart_inclusion {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G)
    {T : Over S} (a : yoneda.obj T ⟶ H.P.X.functorOfPoints)
    (ha : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf a) :
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf (a ≫ H.P.ι) := by
  letI : (MorphismProperty.over (@AlgebraicGeometry.Etale) :
      MorphismProperty (Over S)).IsStableUnderComposition :=
    inferInstanceAs (MorphismProperty.IsStableUnderComposition
      (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u})
        (Over.forget S)))
  apply MorphismProperty.comp_mem _ _ _ ha
  apply MorphismProperty.relative_monotone (P := MorphismProperty.over
    (@AlgebraicGeometry.IsOpenImmersion)) (P' := MorphismProperty.over
    (@AlgebraicGeometry.Etale)) ?_ _ H.P.isOpenImmersion.presheaf
  intro U V f hf
  letI : AlgebraicGeometry.IsOpenImmersion f.left := hf
  change AlgebraicGeometry.Etale f.left
  infer_instance

/-- If `s, t` are flat, then so are the restrictions `s|_P` and `t|_P`. -/
theorem flat_toGroupoid {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G) (h_flat : Flat G) :
    Flat H.toGroupoid := by
  change AlgebraicSpace.Flat (H.P.ι ≫ G.s.left)
  constructor
  intro U V a b h ha hb w
  exact h_flat.of_etale (a ≫ H.P.ι) b h (etale_chart_inclusion H a ha) hb
    (by
      ext T x
      exact congrArg (fun k ↦ k.app T x) w)

/-- If `s, t` are locally of finite presentation, then so are the restrictions
`s|_P` and `t|_P`. -/
theorem locallyOfFinitePresentation_toGroupoid {S : Scheme.{u}}
    {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B} (H : OpenSubgroupoid G)
    (h_lfp : LocallyOfFinitePresentation G) : LocallyOfFinitePresentation H.toGroupoid := by
  change AlgebraicSpace.LocallyOfFinitePresentation (H.P.ι ≫ G.s.left)
  constructor
  intro U V a b h ha hb w
  exact h_lfp.of_etale (a ≫ H.P.ι) b h (etale_chart_inclusion H a ha) hb
    (by
      ext T x
      exact congrArg (fun k ↦ k.app T x) w)

end OpenSubgroupoid

end AlgebraicGeometry.GroupoidAlgebraicSpace
