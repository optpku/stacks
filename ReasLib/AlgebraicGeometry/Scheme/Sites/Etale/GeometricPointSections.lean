module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseImageStalk
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Sites.LocalSite

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u v

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

/-- Global sections on the small étale site are evaluation at the identity étale object. -/
def etaleSectionsFunctor (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology (Type u) ⥤ Type u :=
  (sheafSections X.smallEtaleTopology (Type u)).obj
    (op (MorphismProperty.Over.mk _ (𝟙 X) inferInstance : X.Etale))

/-- Global sections send a sheaf morphism to its component at the identity étale object. -/
theorem etaleSectionsFunctor_map (X : Scheme.{u})
    {F G : Sheaf X.smallEtaleTopology (Type u)} (morphism : F ⟶ G) :
    (etaleSectionsFunctor X).map morphism =
      morphism.hom.app (op (MorphismProperty.Over.mk _ (𝟙 X) inferInstance : X.Etale)) := rfl

/-- The identity morphism is terminal in the small étale site. -/
def etaleIdentity_isTerminal (X : Scheme.{u}) :
    IsTerminal (MorphismProperty.Over.mk _ (𝟙 X) inferInstance : X.Etale) :=
  IsTerminal.ofUniqueHom
    (fun object ↦ MorphismProperty.Over.homMk object.hom (Category.comp_id _))
    (fun object morphism ↦ by
      apply MorphismProperty.Over.Hom.ext
      exact (Category.comp_id morphism.left).symm.trans
        (MorphismProperty.Over.w morphism))

/-- Every covering sieve of the terminal étale object over an algebraically closed
field contains its identity: a pointed member has a section from the base. -/
private abbrev etaleTopology_isLocal (K : Type u) [Field K] [IsAlgClosed K] :
    (Spec (.of K)).smallEtaleTopology.IsLocalSite := by
  letI : HasTerminal (Spec (.of K)).Etale := (etaleIdentity_isTerminal _).hasTerminal
  refine { eq_top_of_mem := ?_ }
  intro R hR
  let p := (GeometricPoint.of K (𝟙 (Spec (.of K)))).toSmallEtalePoint
  let e := terminalIsoIsTerminal (etaleIdentity_isTerminal (Spec (.of K)))
  let a : p.fiber.obj (⊤_ (Spec (.of K)).Etale) :=
    Over.homMk e.inv.left (MorphismProperty.Over.w e.inv)
  obtain ⟨U, g, hg, b, _⟩ := p.jointly_surjective R hR a
  let j : (MorphismProperty.Over.mk _ (𝟙 (Spec (.of K))) inferInstance :
      (Spec (.of K)).Etale) ⟶ U :=
    MorphismProperty.Over.homMk b.left (Over.w b)
  have hj : j ≫ g = e.inv := terminal.hom_ext (C := (Spec (.of K)).Etale) _ _
  have hm := R.downward_closed hg j
  have hm' : R.arrows e.inv := Eq.mp (congrArg (fun k => R.arrows k) hj) hm
  have hid : R.arrows (e.hom ≫ e.inv) := R.downward_closed hm' e.hom
  have hid' : R (𝟙 (⊤_ (Spec (.of K)).Etale)) :=
    Eq.mp (congrArg (fun k : (⊤_ (Spec (.of K)).Etale) ⟶
      (⊤_ (Spec (.of K)).Etale) => R k) e.hom_inv_id) hid
  exact Sieve.id_mem_iff_eq_top.mp hid'

/-- The constant sheaf functor is left adjoint to global sections on the small étale site. -/
def etaleConstantSheafAdj (X : Scheme.{u})
    [HasWeakSheafify X.smallEtaleTopology (Type u)] :
    constantSheaf X.smallEtaleTopology (Type u) ⊣ etaleSectionsFunctor X :=
  constantSheafAdj X.smallEtaleTopology (Type u) (etaleIdentity_isTerminal X)

/-- Evaluation at the identity object, with a coefficient category independent
of the universe of schemes. -/
def etaleSectionsFunctorWithCoefficients (X : Scheme.{u})
    (A : Type v) [Category A] : Sheaf X.smallEtaleTopology A ⥤ A :=
  (sheafSections X.smallEtaleTopology A).obj
    (op (MorphismProperty.Over.mk _ (𝟙 X) inferInstance : X.Etale))

/-- The usual constant-sheaf adjunction with independent coefficients. -/
def etaleConstantSheafAdjWithCoefficients (X : Scheme.{u})
    (A : Type v) [Category A] [HasWeakSheafify X.smallEtaleTopology A] :
    constantSheaf X.smallEtaleTopology A ⊣ etaleSectionsFunctorWithCoefficients X A :=
  constantSheafAdj X.smallEtaleTopology A (etaleIdentity_isTerminal X)

/-- The unit is invertible on the algebraically closed field spectrum for any
coefficient category with the colimits and products used by a site point. -/
instance etaleConstantSheafWithCoefficients_unit_isIso
    (K : Type u) [Field K] [IsAlgClosed K]
    (A : Type v) [Category A] [HasColimitsOfSize.{u, u} A] [HasProducts.{u} A]
    [HasWeakSheafify (Spec (.of K)).smallEtaleTopology A] (a : A) :
    IsIso ((etaleConstantSheafAdjWithCoefficients (Spec (.of K)) A).unit.app a) := by
  letI := etaleTopology_isLocal K
  letI : LocallySmall.{u} (Spec (.of K)).Etale := locallySmall_self _
  letI : (constantSheaf (Spec (.of K)).smallEtaleTopology A).Full :=
    GrothendieckTopology.IsLocalSite.full_constantSheaf.{u} _ _
  letI : (constantSheaf (Spec (.of K)).smallEtaleTopology A).Faithful :=
    GrothendieckTopology.IsLocalSite.faithful_constantSheaf.{u} _ _
  infer_instance

/-- The specified sections from the algebraically closed base spectrum cover
every object of its small étale site. -/
private theorem etaleIdentitySectionsCover (K : Type u) [Field K] [IsAlgClosed K]
    (U : (Spec (.of K)).Etale) :
    let T : (Spec (.of K)).Etale := MorphismProperty.Over.mk _ (𝟙 _) inferInstance
    Sieve.ofArrows (fun _ : T ⟶ U => T) (fun i => i) ∈
      (Spec (.of K)).smallEtaleTopology U := by
  dsimp only
  let T : (Spec (.of K)).Etale := MorphismProperty.Over.mk _ (𝟙 _) inferInstance
  change Sieve.ofArrows (fun _ : T ⟶ U => T) (fun i => i) ∈
    (Spec (.of K)).smallEtaleTopology U
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff (fun i : T ⟶ U => i)).mpr
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  letI : Subsingleton (↥(Spec (.of K))) := by
    change Subsingleton (PrimeSpectrum K)
    exact Ring.KrullDimLE.subsingleton_primeSpectrum K
  letI : Etale U.hom := U.prop
  obtain ⟨l, hl, hx⟩ := Scheme.exists_fac_of_etale_of_isSepClosed U.hom
    (𝟙 (Spec (.of K))) x (by
      change U.hom x = (default : Spec (.of K))
      exact @Subsingleton.elim (↥(Spec (.of K)))
        (Ring.KrullDimLE.subsingleton_primeSpectrum K) _ _)
  refine ⟨MorphismProperty.Over.homMk l hl, IsLocalRing.closedPoint K, ?_⟩
  change l (IsLocalRing.closedPoint K) = x
  exact (congrArg l (Subsingleton.elim
    (IsLocalRing.closedPoint K : ↥(Spec (.of K)))
    (default : ↥(Spec (.of K))))).trans hx

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On an algebraically closed field spectrum, bijectivity at the identity
object implies that a sheaf morphism is an isomorphism. The proof uses the
actual covering by sections, and works for large sets as coefficients. -/
theorem etaleSheafHom_isIso_of_identity_bijective
    (K : Type u) [Field K] [IsAlgClosed K]
    {F G : Sheaf (Spec (.of K)).smallEtaleTopology (Type (max u v))}
    (α : F ⟶ G)
    (hα : Function.Bijective (α.hom.app
      (op (MorphismProperty.Over.mk _ (𝟙 (Spec (.of K))) inferInstance :
        (Spec (.of K)).Etale)))) : IsIso α := by
  let T : (Spec (.of K)).Etale := MorphismProperty.Over.mk _ (𝟙 _) inferInstance
  have hinj (U : (Spec (.of K)).Etale) :
      Function.Injective (α.hom.app (op U)) := by
    intro s t hst
    have heq : ((↾fun _ : PUnit.{max u v + 1} => s) :
        PUnit.{max u v + 1} ⟶ F.obj.obj (op U)) = (↾fun _ => t) := by
      apply F.property.hom_ext_ofArrows (fun i : T ⟶ U => i)
        (etaleIdentitySectionsCover K U)
      intro i
      ext x
      apply hα.1
      change α.hom.app (op T) (F.obj.map i.op s) =
        α.hom.app (op T) (F.obj.map i.op t)
      rw [α.hom.naturality_apply, α.hom.naturality_apply, hst]
    exact congrArg (fun k => k PUnit.unit) heq
  have hsurj (U : (Spec (.of K)).Etale) :
      Function.Surjective (α.hom.app (op U)) := by
    intro z
    choose s hs using (fun i : T ⟶ U => hα.2 (G.obj.map i.op z))
    let values (i : T ⟶ U) : PUnit.{max u v + 1} ⟶ F.obj.obj (op T) :=
      ↾fun _ => s i
    have compatible {W : (Spec (.of K)).Etale} {i j : T ⟶ U}
        (a : W ⟶ T) (b : W ⟶ T) (hab : a ≫ i = b ≫ j) :
        values i ≫ F.obj.map a.op = values j ≫ F.obj.map b.op := by
      ext x
      apply hinj W
      change α.hom.app (op W) (F.obj.map a.op (s i)) =
        α.hom.app (op W) (F.obj.map b.op (s j))
      rw [α.hom.naturality_apply, α.hom.naturality_apply, hs i, hs j,
        ← Functor.map_comp_apply, ← Functor.map_comp_apply]
      exact congrArg (fun k : W ⟶ U => G.obj.map k.op z) hab
    obtain ⟨t, ht, _⟩ := F.property.existsUnique_amalgamation_ofArrows
      (fun i : T ⟶ U => i) (etaleIdentitySectionsCover K U) values
      (fun {W i j} a b hab => compatible a b hab)
    refine ⟨t PUnit.unit, ?_⟩
    have heq : t ≫ α.hom.app (op U) = (↾fun _ => z) := by
      apply G.property.hom_ext_ofArrows (fun i : T ⟶ U => i)
        (etaleIdentitySectionsCover K U)
      intro i
      rw [Category.assoc, ← α.hom.naturality i.op, ← Category.assoc, ht i]
      ext x
      exact hs i
    exact congrArg (fun k => k PUnit.unit) heq
  letI : ∀ U : (Spec (.of K)).Etaleᵒᵖ, IsIso (α.hom.app U) :=
    fun U => (isIso_iff_bijective _).mpr ⟨hinj U.unop, hsurj U.unop⟩
  letI : IsIso ((sheafToPresheaf (Spec (.of K)).smallEtaleTopology
      (Type (max u v))).map α) := NatIso.isIso_of_isIso_app α.hom
  exact isIso_of_reflects_iso α
    (sheafToPresheaf (Spec (.of K)).smallEtaleTopology (Type (max u v)))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified counit is invertible for set coefficients in any universe
containing the universe of the scheme. -/
instance etaleConstantSheafWithCoefficients_counit_isIso
    (K : Type u) [Field K] [IsAlgClosed K]
    [HasWeakSheafify (Spec (.of K)).smallEtaleTopology (Type (max u v))]
    (F : Sheaf (Spec (.of K)).smallEtaleTopology (Type (max u v))) :
    IsIso ((etaleConstantSheafAdjWithCoefficients (Spec (.of K))
      (Type (max u v))).counit.app F) := by
  let adj := etaleConstantSheafAdjWithCoefficients (Spec (.of K)) (Type (max u v))
  let ε := adj.counit.app F
  have htri : adj.unit.app
      ((etaleSectionsFunctorWithCoefficients (Spec (.of K)) (Type (max u v))).obj F) ≫
      (etaleSectionsFunctorWithCoefficients (Spec (.of K)) (Type (max u v))).map ε =
        𝟙 _ := adj.right_triangle_components F
  letI : IsIso (adj.unit.app
      ((etaleSectionsFunctorWithCoefficients (Spec (.of K)) (Type (max u v))).obj F)) :=
    etaleConstantSheafWithCoefficients_unit_isIso K _ _
  haveI : IsIso
      ((etaleSectionsFunctorWithCoefficients (Spec (.of K)) (Type (max u v))).map ε) :=
    isIso_of_hom_comp_eq_id _ htri
  exact etaleSheafHom_isIso_of_identity_bijective K ε
    ((isIso_iff_bijective _).mp (show IsIso
      ((etaleSectionsFunctorWithCoefficients (Spec (.of K)) (Type (max u v))).map ε)
        from inferInstance))

/-- The field-spectrum equivalence also admits large set coefficients. Its
inverse functor is the usual constant-sheaf functor. -/
def etaleSheavesEquivTypeLarge (K : Type u) [Field K] [IsAlgClosed K]
    [HasWeakSheafify (Spec (.of K)).smallEtaleTopology (Type (max u v))] :
    Sheaf (Spec (.of K)).smallEtaleTopology (Type (max u v)) ≌ Type (max u v) :=
  (etaleConstantSheafAdjWithCoefficients (Spec (.of K))
    (Type (max u v))).toEquivalence.symm

/-- Over an algebraically closed field, the constant-sheaf adjunction unit is an isomorphism. -/
instance etaleConstantSheaf_unit_isIso (K : Type u) [Field K] [IsAlgClosed K]
    [HasWeakSheafify (Spec (.of K)).smallEtaleTopology (Type u)] (set : Type u) :
    IsIso ((etaleConstantSheafAdj (Spec (.of K))).unit.app set) := by
  exact etaleConstantSheafWithCoefficients_unit_isIso K (Type u) set

variable {S : Scheme.{u}}

/-- The stalk functor at a geometric point is the associated site-point sheaf fibre. -/
def stalkFunctor (s : GeometricPoint S) : Sheaf S.smallEtaleTopology (Type u) ⥤ Type u :=
  (GeometricPoint.toSmallEtalePoint s).sheafFiber

/-- The stalk functor evaluates to the site-point sheaf fibre. -/
theorem stalkFunctor_obj (s : GeometricPoint S) (F : Sheaf S.smallEtaleTopology (Type u)) :
    (stalkFunctor s).obj F = (GeometricPoint.toSmallEtalePoint s).sheafFiber.obj F := rfl

/-- The stalk functor agrees with the presheaf fibre of the underlying presheaf. -/
theorem stalkFunctor_eq_presheafFiber (s : GeometricPoint S)
    (F : Sheaf S.smallEtaleTopology (Type u)) :
    (stalkFunctor s).obj F = stalk s F.obj := rfl

/-- The source field of a geometric point gives an identity geometric point on its spectrum. -/
def idGeometricPoint (s : GeometricPoint S) : GeometricPoint (Spec (.of s.K)) :=
  @GeometricPoint.of (Spec (.of s.K)) s.K inferInstance s.isAlgClosed (𝟙 _)

/-- The identity lift defines the canonical germ from global sections to the identity stalk. -/
def identityStalkGerm (K : Type u) [Field K] [IsAlgClosed K] :
    etaleSectionsFunctor (Spec (.of K)) ⟶ stalkFunctor (GeometricPoint.of K (𝟙 _)) :=
  Functor.whiskerLeft (sheafToPresheaf (Spec (.of K)).smallEtaleTopology (Type u))
    ((GeometricPoint.toSmallEtalePoint (GeometricPoint.of K (𝟙 _))).toPresheafFiberNatTrans
      (MorphismProperty.Over.mk _ (𝟙 (Spec (.of K))) inferInstance)
      (Over.homMk (𝟙 (Spec (.of K))) (Category.comp_id _)))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The identity germ is bijective: its inverse restricts each pointed étale neighborhood
along its specified section from the geometric spectrum. -/
theorem identityStalkGerm_bijective (K : Type u) [Field K] [IsAlgClosed K]
    (F : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)) :
    Function.Bijective ((identityStalkGerm K).app F) := by
  let s : GeometricPoint (Spec (.of K)) := GeometricPoint.of K (𝟙 _)
  let terminal : (Spec (.of K)).Etale := MorphismProperty.Over.mk _ (𝟙 _) inferInstance
  let point : s.toSmallEtalePoint.fiber.obj terminal :=
    Over.homMk (𝟙 _) (Category.comp_id _)
  let liftToNeighborhood (U : (Spec (.of K)).Etale) (p : s.toSmallEtalePoint.fiber.obj U) :
      terminal ⟶ U := MorphismProperty.Over.homMk p.left (Over.w p)
  have compatible {U V : (Spec (.of K)).Etale} (morphism : U ⟶ V)
      (p : s.toSmallEtalePoint.fiber.obj U) :
      F.obj.map morphism.op ≫ F.obj.map (liftToNeighborhood U p).op =
        F.obj.map (liftToNeighborhood V (s.toSmallEtalePoint.fiber.map morphism p)).op := by
    rw [← F.obj.map_comp]
    rfl
  let inverse : s.toSmallEtalePoint.sheafFiber.obj F ⟶ F.obj.obj (op terminal) :=
    s.toSmallEtalePoint.presheafFiberDesc
      (fun U p ↦ F.obj.map (liftToNeighborhood U p).op)
      (fun _ _ morphism p ↦ compatible morphism p)
  apply (isIso_iff_bijective _).mp
  refine ⟨⟨inverse, ?_, ?_⟩⟩
  · change s.toSmallEtalePoint.toPresheafFiber terminal point F.obj ≫
      s.toSmallEtalePoint.presheafFiberDesc _ _ = 𝟙 _
    rw [s.toSmallEtalePoint.toPresheafFiber_presheafFiberDesc
      (fun U p ↦ F.obj.map (liftToNeighborhood U p).op)
      (fun _ _ morphism p ↦ compatible morphism p)]
    exact F.obj.map_id _
  · apply s.toSmallEtalePoint.presheafFiber_hom_ext
    intro U p
    change s.toSmallEtalePoint.toPresheafFiber U p F.obj ≫
      (s.toSmallEtalePoint.presheafFiberDesc _ _ ≫
        s.toSmallEtalePoint.toPresheafFiber terminal point F.obj) =
      s.toSmallEtalePoint.toPresheafFiber U p F.obj ≫ 𝟙 _
    rw [← Category.assoc,
      s.toSmallEtalePoint.toPresheafFiber_presheafFiberDesc
        (fun U p ↦ F.obj.map (liftToNeighborhood U p).op)
        (fun _ _ morphism p ↦ compatible morphism p), Category.comp_id]
    have hpoint : s.toSmallEtalePoint.fiber.map (liftToNeighborhood U p) point = p := by
      apply Over.OverMorphism.ext
      exact Category.id_comp _
    simpa only [hpoint] using
      (s.toSmallEtalePoint.toPresheafFiber_w (liftToNeighborhood U p) point F.obj)

/-- Every component of the identity germ is an isomorphism. -/
instance identityStalkGerm_app_isIso (K : Type u) [Field K] [IsAlgClosed K]
    (F : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)) :
    IsIso ((identityStalkGerm K).app F) :=
  (isIso_iff_bijective _).mpr (identityStalkGerm_bijective K F)

/-- The identity germ is a natural isomorphism. -/
instance identityStalkGerm_isIso (K : Type u) [Field K] [IsAlgClosed K] :
    IsIso (identityStalkGerm K) := NatIso.isIso_of_isIso_app _

/-- The identity stalk on an algebraically closed field spectrum is naturally global sections. -/
def identityStalkSectionsIso (K : Type u) [Field K] [IsAlgClosed K] :
    stalkFunctor (GeometricPoint.of K (𝟙 _)) ≅ etaleSectionsFunctor (Spec (.of K)) :=
  (asIso (identityStalkGerm K)).symm

/-- The identity lift defines the canonical germ from global sections to the identity stalk. -/
def identityStalkGermLarge (K : Type u) [Field K] [IsAlgClosed K] :
    etaleSectionsFunctorWithCoefficients (Spec (.of K)) (Type (max u v)) ⟶ (GeometricPoint.toSmallEtalePoint (GeometricPoint.of K (𝟙 _))).sheafFiber :=
  Functor.whiskerLeft (sheafToPresheaf (Spec (.of K)).smallEtaleTopology (Type (max u v)))
    ((GeometricPoint.toSmallEtalePoint (GeometricPoint.of K (𝟙 _))).toPresheafFiberNatTrans
      (MorphismProperty.Over.mk _ (𝟙 (Spec (.of K))) inferInstance)
      (Over.homMk (𝟙 (Spec (.of K))) (Category.comp_id _)))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The identity germ is bijective: its inverse restricts each pointed étale neighborhood
along its specified section from the geometric spectrum. -/
theorem identityStalkGermLarge_bijective (K : Type u) [Field K] [IsAlgClosed K]
    (F : Sheaf (Spec (.of K)).smallEtaleTopology (Type (max u v))) :
    Function.Bijective ((identityStalkGermLarge K).app F) := by
  let s : GeometricPoint (Spec (.of K)) := GeometricPoint.of K (𝟙 _)
  let terminal : (Spec (.of K)).Etale := MorphismProperty.Over.mk _ (𝟙 _) inferInstance
  let point : s.toSmallEtalePoint.fiber.obj terminal :=
    Over.homMk (𝟙 _) (Category.comp_id _)
  let liftToNeighborhood (U : (Spec (.of K)).Etale) (p : s.toSmallEtalePoint.fiber.obj U) :
      terminal ⟶ U := MorphismProperty.Over.homMk p.left (Over.w p)
  have compatible {U V : (Spec (.of K)).Etale} (morphism : U ⟶ V)
      (p : s.toSmallEtalePoint.fiber.obj U) :
      F.obj.map morphism.op ≫ F.obj.map (liftToNeighborhood U p).op =
        F.obj.map (liftToNeighborhood V (s.toSmallEtalePoint.fiber.map morphism p)).op := by
    rw [← F.obj.map_comp]
    rfl
  let inverse : s.toSmallEtalePoint.sheafFiber.obj F ⟶ F.obj.obj (op terminal) :=
    s.toSmallEtalePoint.presheafFiberDesc
      (fun U p ↦ F.obj.map (liftToNeighborhood U p).op)
      (fun _ _ morphism p ↦ compatible morphism p)
  apply (isIso_iff_bijective _).mp
  refine ⟨⟨inverse, ?_, ?_⟩⟩
  · change s.toSmallEtalePoint.toPresheafFiber terminal point F.obj ≫
      s.toSmallEtalePoint.presheafFiberDesc _ _ = 𝟙 _
    rw [s.toSmallEtalePoint.toPresheafFiber_presheafFiberDesc
      (fun U p ↦ F.obj.map (liftToNeighborhood U p).op)
      (fun _ _ morphism p ↦ compatible morphism p)]
    exact F.obj.map_id _
  · apply s.toSmallEtalePoint.presheafFiber_hom_ext
    intro U p
    change s.toSmallEtalePoint.toPresheafFiber U p F.obj ≫
      (s.toSmallEtalePoint.presheafFiberDesc _ _ ≫
        s.toSmallEtalePoint.toPresheafFiber terminal point F.obj) =
      s.toSmallEtalePoint.toPresheafFiber U p F.obj ≫ 𝟙 _
    rw [← Category.assoc,
      s.toSmallEtalePoint.toPresheafFiber_presheafFiberDesc
        (fun U p ↦ F.obj.map (liftToNeighborhood U p).op)
        (fun _ _ morphism p ↦ compatible morphism p), Category.comp_id]
    have hpoint : s.toSmallEtalePoint.fiber.map (liftToNeighborhood U p) point = p := by
      apply Over.OverMorphism.ext
      exact Category.id_comp _
    simpa only [hpoint] using
      (s.toSmallEtalePoint.toPresheafFiber_w (liftToNeighborhood U p) point F.obj)

/-- Every component of the identity germ is an isomorphism. -/
instance identityStalkGermLarge_app_isIso (K : Type u) [Field K] [IsAlgClosed K]
    (F : Sheaf (Spec (.of K)).smallEtaleTopology (Type (max u v))) :
    IsIso ((identityStalkGermLarge K).app F) :=
  (isIso_iff_bijective _).mpr (identityStalkGermLarge_bijective K F)

/-- Over an algebraically closed field, the constant-sheaf adjunction counit is an isomorphism. -/
instance etaleConstantSheaf_counit_isIso (K : Type u) [Field K] [IsAlgClosed K]
    [HasWeakSheafify (Spec (.of K)).smallEtaleTopology (Type u)]
    (F : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)) :
    IsIso ((etaleConstantSheafAdj (Spec (.of K))).counit.app F) := by
  exact etaleConstantSheafWithCoefficients_counit_isIso.{u, u} K F

/-- Étale sheaves on the spectrum of an algebraically closed field are equivalent to sets
by global sections, with inverse given by constant sheaves. -/
def etaleSheavesEquivType (K : Type u) [Field K] [IsAlgClosed K]
    [HasWeakSheafify (Spec (.of K)).smallEtaleTopology (Type u)] :
    Sheaf (Spec (.of K)).smallEtaleTopology (Type u) ≌ Type u :=
  (etaleConstantSheafAdj (Spec (.of K))).toEquivalence.symm

/-- The sections equivalence evaluates a sheaf at the identity étale object. -/
theorem etaleSheavesEquivType_functor_obj (K : Type u) [Field K] [IsAlgClosed K]
    [HasWeakSheafify (Spec (.of K)).smallEtaleTopology (Type u)]
    (F : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)) :
    (etaleSheavesEquivType K).functor.obj F =
      F.obj.obj (op (MorphismProperty.Over.mk _ (𝟙 (Spec (.of K))) inferInstance :
        (Spec (.of K)).Etale)) := rfl

/-- The image of the identity geometric point along its original morphism is the original point. -/
theorem imagePoint_idGeometricPoint (s : GeometricPoint S) :
    smallEtaleInverseImage_imagePoint s.hom (idGeometricPoint s) = s := by
  change (⟨FieldValuedPoint.of s.K (𝟙 _ ≫ s.hom), s.isAlgClosed⟩ : GeometricPoint S) = s
  rw [Category.id_comp]
  rfl

/-- Stalks at the image of the identity point are transported to stalks at the original point. -/
def stalkFunctor_imagePointIso (s : GeometricPoint S)
    (F : Sheaf S.smallEtaleTopology (Type u)) :
    (GeometricPoint.toSmallEtalePoint
        (smallEtaleInverseImage_imagePoint s.hom (idGeometricPoint s))).sheafFiber.obj F ≅
      (stalkFunctor s).obj F :=
  eqToIso (congrArg (fun point ↦ (stalkFunctor point).obj F)
    (imagePoint_idGeometricPoint s))

variable (s : GeometricPoint S)
variable [HasWeakSheafify (Spec (.of s.K)).smallEtaleTopology (Type u)]
variable [∀ P : S.Etaleᵒᵖ ⥤ Type u, (smallEtalePullback s.hom).op.HasLeftKanExtension P]

/-- Inverse image along a geometric point followed by global sections on its source spectrum. -/
def pullbackThenSections : Sheaf S.smallEtaleTopology (Type u) ⥤ Type u :=
  (smallEtalePullback s.hom).sheafPullback (Type u)
      S.smallEtaleTopology (Spec (.of s.K)).smallEtaleTopology ⋙
    etaleSectionsFunctor (Spec (.of s.K))

/-- Inverse image followed by sections evaluates the inverse-image sheaf at the identity object. -/
theorem pullbackThenSections_obj (F : Sheaf S.smallEtaleTopology (Type u)) :
    (pullbackThenSections s).obj F =
      (((smallEtalePullback s.hom).sheafPullback (Type u)
        S.smallEtaleTopology (Spec (.of s.K)).smallEtaleTopology).obj F).obj.obj
          (op (MorphismProperty.Over.mk _ (𝟙 (Spec (.of s.K))) inferInstance :
            (Spec (.of s.K)).Etale)) := rfl

/-- Germs, the inverse-image stalk comparison, and point transport are natural in sheaves. -/
theorem pullbackSectionsToStalk_naturality
    {F G : Sheaf S.smallEtaleTopology (Type u)} (morphism : F ⟶ G) :
    (pullbackThenSections s).map morphism ≫
        ((@identityStalkGerm s.K inferInstance s.isAlgClosed).app
          (((smallEtalePullback s.hom).sheafPullback (Type u)
            S.smallEtaleTopology (Spec (.of s.K)).smallEtaleTopology).obj G) ≫
          (smallEtaleInverseImage_stalkIso s.hom (idGeometricPoint s) G).hom ≫
          (stalkFunctor_imagePointIso s G).hom) =
      ((@identityStalkGerm s.K inferInstance s.isAlgClosed).app
          (((smallEtalePullback s.hom).sheafPullback (Type u)
            S.smallEtaleTopology (Spec (.of s.K)).smallEtaleTopology).obj F) ≫
          (smallEtaleInverseImage_stalkIso s.hom (idGeometricPoint s) F).hom ≫
          (stalkFunctor_imagePointIso s F).hom) ≫ (stalkFunctor s).map morphism := by
  let p := (idGeometricPoint s).toSmallEtalePoint
  let L := (smallEtalePullback s.hom).sheafPullback (Type u)
    S.smallEtaleTopology (Spec (.of s.K)).smallEtaleTopology
  let C := p.sheafFiberComapIsoOfMorphismOfSites
    (J := S.smallEtaleTopology)
    (K := (Spec (.of s.K)).smallEtaleTopology)
    (h_small := smallEtalePullback_fiber_initiallySmall s.hom s.K (idGeometricPoint s).hom)
    (smallEtalePullback s.hom) (Type u)
  let E := GrothendieckTopology.Point.Hom.sheafFiber (A := Type u)
    ⟨smallEtaleInverseImage_comapFiberHom s.hom (idGeometricPoint s)⟩
  let transport : stalkFunctor (smallEtaleInverseImage_imagePoint s.hom (idGeometricPoint s)) ⟶
      stalkFunctor s := eqToHom (congrArg stalkFunctor (imagePoint_idGeometricPoint s))
  have hE (F : Sheaf S.smallEtaleTopology (Type u)) :
      E.app F = (smallEtaleInverseImage_comapStalkIso s.hom (idGeometricPoint s) F).hom := rfl
  have htransport (F : Sheaf S.smallEtaleTopology (Type u)) :
      transport.app F = (stalkFunctor_imagePointIso s F).hom := by
    rfl
  let n : pullbackThenSections s ⟶ stalkFunctor s :=
    Functor.whiskerLeft L (@identityStalkGerm s.K inferInstance s.isAlgClosed) ≫
      C.inv ≫ E ≫ transport
  rw [smallEtaleInverseImage_stalkIso_hom, smallEtaleInverseImage_stalkIso_hom]
  convert n.naturality morphism using 1 <;>
    simp only [n, L, C, NatTrans.comp_app, Functor.whiskerLeft_app,
      transport, hE, htransport, Category.assoc]
  all_goals cat_disch

/-- Sections of inverse image map canonically to the original geometric stalk. -/
def pullbackSectionsToStalk : pullbackThenSections s ⟶ stalkFunctor s where
  app F :=
    (@identityStalkGerm s.K inferInstance s.isAlgClosed).app
        (((smallEtalePullback s.hom).sheafPullback (Type u)
          S.smallEtaleTopology (Spec (.of s.K)).smallEtaleTopology).obj F) ≫
      (smallEtaleInverseImage_stalkIso s.hom (idGeometricPoint s) F).hom ≫
      (stalkFunctor_imagePointIso s F).hom
  naturality _ _ morphism := pullbackSectionsToStalk_naturality s morphism

/-- The canonical comparison from inverse-image sections to a geometric stalk is an isomorphism. -/
instance pullbackSectionsToStalk_app_isIso (F : Sheaf S.smallEtaleTopology (Type u)) :
    IsIso ((pullbackSectionsToStalk s).app F) := by
  change IsIso ((@identityStalkGerm s.K inferInstance s.isAlgClosed).app _ ≫
    (smallEtaleInverseImage_stalkIso s.hom (idGeometricPoint s) F).hom ≫
    (stalkFunctor_imagePointIso s F).hom)
  letI : IsAlgClosed s.K := s.isAlgClosed
  infer_instance

/-- The sections-to-stalk comparison is a natural isomorphism. -/
instance pullbackSectionsToStalk_isIso :
    IsIso (pullbackSectionsToStalk s) := NatIso.isIso_of_isIso_app _

/-- The geometric stalk functor is naturally inverse image followed by global sections. -/
def stalkFunctorIsoPullback : stalkFunctor s ≅ pullbackThenSections s :=
  (asIso (pullbackSectionsToStalk s)).symm

/-- Each stalk-to-sections component is the inverse of the canonical sections-to-stalk map. -/
theorem stalkFunctorIsoPullback_app (F : Sheaf S.smallEtaleTopology (Type u)) :
    (stalkFunctorIsoPullback s).app F = (asIso ((pullbackSectionsToStalk s).app F)).symm := by
  apply Iso.ext
  exact NatIso.isIso_inv_app (pullbackSectionsToStalk s) F

end AlgebraicGeometry.Scheme.Etale
