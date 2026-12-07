module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.FiniteGaloisEquivalence
public import ReasLib.CategoryTheory.Action.Discrete.Orbits
public import ReasLib.AlgebraicGeometry.Scheme.FieldValuedPoint.Coproduct

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.DiscreteContAction.OrbitDecomposition
open scoped FintypeCatDiscrete

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.Etale.GaloisRealization

variable (K Ksep : Type u) [Field K] [Field Ksep] [Algebra K Ksep]
  [IsSepClosure K Ksep]

/-- Realize one finite Galois orbit by the finite étale classification. -/
def orbitScheme (S : DiscreteContAction TopCat.{u} Gal(Ksep/K)) (ω : OrbitIndex S) :
    Scheme.FiniteEtale (Spec (.of K)) :=
  (finiteEtaleGaloisEquivalence K Ksep).inverse.obj (finiteOrbit S ω)

/-- The disjoint union of the finite étale schemes realizing the actual orbits. -/
def object (S : DiscreteContAction TopCat.{u} Gal(Ksep/K)) :
    Scheme.Etale (Spec (.of K)) :=
  MorphismProperty.Over.mk _ (Sigma.desc (fun ω ↦ (orbitScheme K Ksep S ω).hom))
    (IsZariskiLocalAtSource.sigmaDesc (P := @Etale)
      (fun ω ↦ (orbitScheme K Ksep S ω).prop.2))

/-- Inclusion of one realized orbit into the disjoint union. -/
def inclusion (S : DiscreteContAction TopCat.{u} Gal(Ksep/K)) (ω : OrbitIndex S) :
    (Scheme.FiniteEtale.toEtale (Spec (.of K))).obj (orbitScheme K Ksep S ω) ⟶
      object K Ksep S :=
  MorphismProperty.Over.homMk
    (Sigma.ι (fun ω ↦ (orbitScheme K Ksep S ω).left) ω) (by
      change Sigma.ι _ ω ≫ Sigma.desc _ = _
      exact Sigma.ι_desc _ ω)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- An equivariant map is realized orbit by orbit and descended through the scheme coproduct. -/
def map {S T : DiscreteContAction TopCat.{u} Gal(Ksep/K)} (f : S ⟶ T) :
    object K Ksep S ⟶ object K Ksep T :=
  MorphismProperty.Over.homMk
    (Sigma.desc (fun ω ↦
      ((finiteEtaleGaloisEquivalence K Ksep).inverse.map (orbitMap f ω)).left ≫
        (inclusion K Ksep T (orbitIndexMap f ω)).left)) (by
      change Limits.Sigma.desc _ ≫ Limits.Sigma.desc _ = Limits.Sigma.desc _
      apply Sigma.hom_ext
      intro ω
      rw [← Category.assoc, Sigma.ι_desc, Sigma.ι_desc]
      rw [Category.assoc]
      change _ ≫ (Sigma.ι (fun ω ↦ (orbitScheme K Ksep T ω).left)
        (orbitIndexMap f ω) ≫
          Limits.Sigma.desc (fun ω ↦ (orbitScheme K Ksep T ω).hom)) = _
      rw [Sigma.ι_desc]
      exact ((finiteEtaleGaloisEquivalence K Ksep).inverse.map (orbitMap f ω)).w)

omit [IsSepClosure K Ksep] in
lemma orbitIndexMap_id (S : DiscreteContAction TopCat.{u} Gal(Ksep/K))
    (ω : OrbitIndex S) : orbitIndexMap (𝟙 S) ω = ω := by
  induction ω using Quotient.inductionOn' with
  | h x => rfl

omit [IsSepClosure K Ksep] in
lemma orbitIndexMap_comp {S T U : DiscreteContAction TopCat.{u} Gal(Ksep/K)}
    (f : S ⟶ T) (g : T ⟶ U) (ω : OrbitIndex S) :
    orbitIndexMap (f ≫ g) ω = orbitIndexMap g (orbitIndexMap f ω) := by
  induction ω using Quotient.inductionOn' with
  | h x => rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Realization preserves identity maps. -/
theorem map_id (S : DiscreteContAction TopCat.{u} Gal(Ksep/K)) :
    map K Ksep (𝟙 S) = 𝟙 (object K Ksep S) := by
  apply MorphismProperty.Over.Hom.ext
  apply Sigma.hom_ext
  intro ω
  induction ω using Quotient.inductionOn' with
  | h x =>
    have hmap : orbitMap (𝟙 S) (indexOf S x) = 𝟙 (finiteOrbit S (indexOf S x)) := by
      apply ObjectProperty.hom_ext
      apply ObjectProperty.hom_ext
      apply Action.hom_injective
      apply FintypeCat.hom_ext
      intro y
      apply Subtype.ext
      rfl
    change Sigma.ι _ _ ≫ Sigma.desc _ = Sigma.ι _ _ ≫ 𝟙 _
    rw [Sigma.ι_desc, Category.comp_id, hmap, CategoryTheory.Functor.map_id]
    exact Category.id_comp _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Realization preserves composition of equivariant maps. -/
theorem map_comp {S T U : DiscreteContAction TopCat.{u} Gal(Ksep/K)}
    (f : S ⟶ T) (g : T ⟶ U) :
    map K Ksep (f ≫ g) = map K Ksep f ≫ map K Ksep g := by
  apply MorphismProperty.Over.Hom.ext
  apply Sigma.hom_ext
  intro ω
  induction ω using Quotient.inductionOn' with
  | h x =>
    have hmap : orbitMap (f ≫ g) (indexOf S x) =
        orbitMap f (indexOf S x) ≫ orbitMap g (orbitIndexMap f (indexOf S x)) := by
      apply ObjectProperty.hom_ext
      apply ObjectProperty.hom_ext
      apply Action.hom_injective
      apply FintypeCat.hom_ext
      intro y
      apply Subtype.ext
      rfl
    change Sigma.ι _ _ ≫ Sigma.desc _ = Sigma.ι _ _ ≫ (Sigma.desc _ ≫ Sigma.desc _)
    rw [Sigma.ι_desc, ← Category.assoc, Sigma.ι_desc, hmap, CategoryTheory.Functor.map_comp]
    let a := ((finiteEtaleGaloisEquivalence K Ksep).inverse.map
      (orbitMap f (indexOf S x))).left
    let b := ((finiteEtaleGaloisEquivalence K Ksep).inverse.map
      (orbitMap g (orbitIndexMap f (indexOf S x)))).left
    change (a ≫ b) ≫ Limits.Sigma.ι (fun ω ↦ (orbitScheme K Ksep U ω).left)
        (orbitIndexMap g (orbitIndexMap f (indexOf S x))) =
      (a ≫ Limits.Sigma.ι (fun ω ↦ (orbitScheme K Ksep T ω).left)
        (orbitIndexMap f (indexOf S x))) ≫
        Limits.Sigma.desc (fun ω ↦
          ((finiteEtaleGaloisEquivalence K Ksep).inverse.map (orbitMap g ω)).left ≫
            (inclusion K Ksep U (orbitIndexMap g ω)).left)
    rw [Category.assoc, Category.assoc, Limits.Sigma.ι_desc]
    rfl


/-- Realization of a discrete continuous Galois set as an étale scheme over the field. -/
def functor :
    DiscreteContAction TopCat.{u} Gal(Ksep/K) ⥤ Scheme.Etale (Spec (.of K)) where
  obj := object K Ksep
  map := map K Ksep
  map_id := map_id K Ksep
  map_comp := map_comp K Ksep

/-- A point of the realized scheme is read in its actual orbit summand, then evaluated
by the finite classification counit. -/
def counitForward (S : DiscreteContAction TopCat.{u} Gal(Ksep/K))
    (x : ((galoisFiber K Ksep).obj (object K Ksep S)).obj.obj.V) : Carrier S :=
  let z := (Scheme.FieldValuedPoint.sigmaFibreEquiv
    (fun ω ↦ (orbitScheme K Ksep S ω).left)
    (fun ω ↦ (orbitScheme K Ksep S ω).hom)
    (Spec.map (CommRingCat.ofHom (algebraMap K Ksep)))).symm x
  (((finiteEtaleGaloisEquivalence K Ksep).counitIso.hom.app
    (finiteOrbit S z.1)).hom.hom.hom z.2).val

/-- A Galois-set element determines its own orbit and the corresponding point of the
finite realization, followed by the actual coproduct inclusion. -/
def counitInverse (S : DiscreteContAction TopCat.{u} Gal(Ksep/K)) (x : Carrier S) :
    ((galoisFiber K Ksep).obj (object K Ksep S)).obj.obj.V :=
  let z := orbitDecomposition S x
  Scheme.FieldValuedPoint.sigmaFibreEquiv
    (fun ω ↦ (orbitScheme K Ksep S ω).left)
    (fun ω ↦ (orbitScheme K Ksep S ω).hom)
    (Spec.map (CommRingCat.ofHom (algebraMap K Ksep)))
    ⟨z.1, ((finiteEtaleGaloisEquivalence K Ksep).counitIso.inv.app
      (finiteOrbit S z.1)).hom.hom.hom z.2⟩

/-- Evaluating a point inserted in one orbit summand uses the finite counit on that orbit. -/
theorem counitForward_sigma (S : DiscreteContAction TopCat.{u} Gal(Ksep/K))
    (ω : OrbitIndex S) (y : finiteEtaleSepFiber K Ksep (orbitScheme K Ksep S ω)) :
    counitForward K Ksep S
      (Scheme.FieldValuedPoint.sigmaFibreEquiv
        (fun ω ↦ (orbitScheme K Ksep S ω).left)
        (fun ω ↦ (orbitScheme K Ksep S ω).hom)
        (Spec.map (CommRingCat.ofHom (algebraMap K Ksep))) ⟨ω, y⟩) =
      (((finiteEtaleGaloisEquivalence K Ksep).counitIso.hom.app
        (finiteOrbit S ω)).hom.hom.hom y).val := by
  unfold counitForward
  rw [Equiv.symm_apply_apply]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the realized map commutes with the original equivariant map. -/
theorem counitForward_naturality {S T : DiscreteContAction TopCat.{u} Gal(Ksep/K)}
    (f : S ⟶ T) (x : Carrier ((galoisFiber K Ksep).obj (object K Ksep S))) :
    counitForward K Ksep T
      (((galoisFiber K Ksep).map (map K Ksep f)).hom.hom.hom x) =
      f.hom.hom.hom (counitForward K Ksep S x) := by
  let ES := Scheme.FieldValuedPoint.sigmaFibreEquiv
    (fun ω ↦ (orbitScheme K Ksep S ω).left)
    (fun ω ↦ (orbitScheme K Ksep S ω).hom)
    (Spec.map (CommRingCat.ofHom (algebraMap K Ksep)))
  let ET := Scheme.FieldValuedPoint.sigmaFibreEquiv
    (fun ω ↦ (orbitScheme K Ksep T ω).left)
    (fun ω ↦ (orbitScheme K Ksep T ω).hom)
    (Spec.map (CommRingCat.ofHom (algebraMap K Ksep)))
  obtain ⟨⟨ω, y⟩, rfl⟩ := ES.surjective x
  have hf : (((galoisFiber K Ksep).map (map K Ksep f)).hom.hom.hom (ES ⟨ω, y⟩)) =
      ET ⟨orbitIndexMap f ω,
        ((finiteEtaleGaloisFiber K Ksep).map
          ((finiteEtaleGaloisEquivalence K Ksep).inverse.map (orbitMap f ω))).hom.hom.hom y⟩ := by
    apply Over.OverMorphism.ext
    change (y.left ≫ Limits.Sigma.ι (fun ω ↦ (orbitScheme K Ksep S ω).left) ω) ≫
        Limits.Sigma.desc (fun ω ↦
          ((finiteEtaleGaloisEquivalence K Ksep).inverse.map (orbitMap f ω)).left ≫
            (inclusion K Ksep T (orbitIndexMap f ω)).left) =
      (y.left ≫ ((finiteEtaleGaloisEquivalence K Ksep).inverse.map (orbitMap f ω)).left) ≫
        Limits.Sigma.ι (fun ω ↦ (orbitScheme K Ksep T ω).left) (orbitIndexMap f ω)
    rw [Category.assoc, Limits.Sigma.ι_desc, ← Category.assoc]
    rfl
  rw [hf, counitForward_sigma, counitForward_sigma]
  exact congrArg Subtype.val (congrFun (congrArg
    (fun h ↦ (h.hom.hom.hom : _ → _))
    ((finiteEtaleGaloisEquivalence K Ksep).counitIso.hom.naturality (orbitMap f ω))) y)

/-- A map into an orbit intertwines the supplied actions after forgetting the orbit subtype. -/
theorem orbitAction_hom_apply_rho (S : DiscreteContAction TopCat.{u} Gal(Ksep/K))
    (ω : OrbitIndex S) {A : Action FintypeCat.{u} Gal(Ksep/K)}
    (f : A ⟶ orbitAction S ω) (σ : Gal(Ksep/K)) (x : A.V) :
    (f.hom (ConcreteCategory.hom (A.ρ σ) x)).val =
      ConcreteCategory.hom (S.obj.obj.ρ σ) (f.hom x).val := by
  exact congrArg Subtype.val (ConcreteCategory.congr_hom (f.comm σ) x)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The realized counit respects the supplied Galois action. -/
theorem counitForward_equivariant (S : DiscreteContAction TopCat.{u} Gal(Ksep/K))
    (σ : Gal(Ksep/K)) (x : Carrier ((galoisFiber K Ksep).obj (object K Ksep S))) :
    counitForward K Ksep S (galoisPointAction K Ksep (object K Ksep S) σ x) =
      ConcreteCategory.hom (S.obj.obj.ρ σ) (counitForward K Ksep S x) := by
  let E := Scheme.FieldValuedPoint.sigmaFibreEquiv
    (fun ω ↦ (orbitScheme K Ksep S ω).left)
    (fun ω ↦ (orbitScheme K Ksep S ω).hom)
    (Spec.map (CommRingCat.ofHom (algebraMap K Ksep)))
  obtain ⟨⟨ω, y⟩, rfl⟩ := E.surjective x
  have hσ : galoisPointAction K Ksep (object K Ksep S) σ (E ⟨ω, y⟩) =
      E ⟨ω, ConcreteCategory.hom
        (((finiteEtaleGaloisEquivalence K Ksep).functor.obj
          (orbitScheme K Ksep S ω)).obj.obj.ρ σ) y⟩ := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        (y.left ≫ Limits.Sigma.ι (fun ω ↦ (orbitScheme K Ksep S ω).left) ω) =
      (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ y.left) ≫
        Limits.Sigma.ι (fun ω ↦ (orbitScheme K Ksep S ω).left) ω
    exact (Category.assoc _ _ _).symm
  rw [hσ, counitForward_sigma, counitForward_sigma]
  exact orbitAction_hom_apply_rho K Ksep S ω
    (((finiteEtaleGaloisEquivalence K Ksep).counitIso.hom.app
      (finiteOrbit S ω)).hom.hom) σ y

/-- The realized scheme has exactly the original discrete continuous Galois set of points. -/
def counitIso : functor K Ksep ⋙ galoisFiber K Ksep ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun S ↦ ObjectProperty.isoMk _ <| ObjectProperty.isoMk _ <|
      Action.mkIso
        { hom := @TopCat.ofHom _ _ ⊥ S.obj.obj.V.str
            (@ContinuousMap.mk _ _ ⊥ S.obj.obj.V.str (counitForward K Ksep S) continuous_bot)
          inv := @TopCat.ofHom _ _ S.obj.obj.V.str ⊥
            (@ContinuousMap.mk _ _ S.obj.obj.V.str ⊥ (counitInverse K Ksep S) (by
              change @Continuous _ _ S.obj.obj.V.str ⊥ (counitInverse K Ksep S)
              rw [@DiscreteTopology.eq_bot (Carrier S) S.obj.obj.V.str (carrierDiscrete S)]
              exact continuous_bot))
          hom_inv_id := by
            apply TopCat.ext
            intro x
            let e (ω : OrbitIndex S) :
                finiteEtaleSepFiber K Ksep (orbitScheme K Ksep S ω) ≃ ω.orbit :=
              { toFun := ((finiteEtaleGaloisEquivalence K Ksep).counitIso.hom.app
                  (finiteOrbit S ω)).hom.hom.hom
                invFun := ((finiteEtaleGaloisEquivalence K Ksep).counitIso.inv.app
                  (finiteOrbit S ω)).hom.hom.hom
                left_inv := fun z ↦ congrFun
                  (congrArg (fun f ↦ (f.hom.hom.hom : _ → _))
                    (((finiteEtaleGaloisEquivalence K Ksep).counitIso.app
                      (finiteOrbit S ω)).hom_inv_id)) z
                right_inv := fun z ↦ congrFun
                  (congrArg (fun f ↦ (f.hom.hom.hom : _ → _))
                    (((finiteEtaleGaloisEquivalence K Ksep).counitIso.app
                      (finiteOrbit S ω)).inv_hom_id)) z }
            let E := (Scheme.FieldValuedPoint.sigmaFibreEquiv
              (fun ω ↦ (orbitScheme K Ksep S ω).left)
              (fun ω ↦ (orbitScheme K Ksep S ω).hom)
              (Spec.map (CommRingCat.ofHom (algebraMap K Ksep)))).symm.trans
                ((Equiv.sigmaCongrRight e).trans (orbitDecomposition S).symm)
            change E.symm (E x) = x
            exact E.symm_apply_apply x
          inv_hom_id := by
            apply TopCat.ext
            intro x
            let e (ω : OrbitIndex S) :
                finiteEtaleSepFiber K Ksep (orbitScheme K Ksep S ω) ≃ ω.orbit :=
              { toFun := ((finiteEtaleGaloisEquivalence K Ksep).counitIso.hom.app
                  (finiteOrbit S ω)).hom.hom.hom
                invFun := ((finiteEtaleGaloisEquivalence K Ksep).counitIso.inv.app
                  (finiteOrbit S ω)).hom.hom.hom
                left_inv := fun z ↦ congrFun
                  (congrArg (fun f ↦ (f.hom.hom.hom : _ → _))
                    (((finiteEtaleGaloisEquivalence K Ksep).counitIso.app
                      (finiteOrbit S ω)).hom_inv_id)) z
                right_inv := fun z ↦ congrFun
                  (congrArg (fun f ↦ (f.hom.hom.hom : _ → _))
                    (((finiteEtaleGaloisEquivalence K Ksep).counitIso.app
                      (finiteOrbit S ω)).inv_hom_id)) z }
            let E := (Scheme.FieldValuedPoint.sigmaFibreEquiv
              (fun ω ↦ (orbitScheme K Ksep S ω).left)
              (fun ω ↦ (orbitScheme K Ksep S ω).hom)
              (Spec.map (CommRingCat.ofHom (algebraMap K Ksep)))).symm.trans
                ((Equiv.sigmaCongrRight e).trans (orbitDecomposition S).symm)
            change E (E.symm x) = x
            exact E.apply_symm_apply x }
        (fun σ ↦ by
          apply TopCat.ext
          intro x
          exact counitForward_equivariant K Ksep S σ x))
    (by
      intro S T f
      apply ObjectProperty.hom_ext
      apply ObjectProperty.hom_ext
      apply Action.hom_injective
      apply TopCat.ext
      intro x
      exact counitForward_naturality K Ksep f x)

end AlgebraicGeometry.Scheme.Etale.GaloisRealization

end
