module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.StalkGaloisAction
public import ReasLib.AlgebraicGeometry.Scheme.Etale.GaloisFiber
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.ResidueGalois
public import Mathlib.CategoryTheory.Action.Continuous
public import ReasLib.CategoryTheory.Action.Continuous
public import Mathlib.FieldTheory.Galois.Profinite

open CategoryTheory Opposite
open AlgebraicGeometry

@[expose] public section

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

/-- The residue field of the image of a geometric point of a field spectrum. -/
abbrev residueFieldOf (K : Type u) [Field K] (s : GeometricPoint (Spec (.of K))) :
    Type u :=
  (Spec (.of K)).residueField s.toFieldValuedPoint.image

/-- The point of a field spectrum defined by the embedded separable closure of its residue field. -/
def geometricPointHom (K : Type u) [Field K] (s : GeometricPoint (Spec (.of K))) :
    Spec (.of s.separableClosure) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap (residueFieldOf K s) s.separableClosure)) ≫
    (Spec (.of K)).fromSpecResidueField s.toFieldValuedPoint.image

/-- The spectrum map of a residue-field Galois automorphism preserves the separable point. -/
theorem geometricPointGaloisIso_hom_comm (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K))) (σ : s.absoluteGaloisGroup) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ geometricPointHom K s =
      geometricPointHom K s := by
  have h : CommRingCat.ofHom (algebraMap (residueFieldOf K s) s.separableClosure) ≫
      CommRingCat.ofHom σ.toRingHom =
        CommRingCat.ofHom (algebraMap (residueFieldOf K s) s.separableClosure) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun x ↦ σ.commutes x)
  simp only [geometricPointHom, ← Spec.map_comp_assoc, h]

/-- The spectrum map of the inverse Galois automorphism preserves the separable point. -/
theorem geometricPointGaloisIso_inv_comm (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K))) (σ : s.absoluteGaloisGroup) :
    Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫ geometricPointHom K s =
      geometricPointHom K s := by
  exact geometricPointGaloisIso_hom_comm K s σ.symm

/-- The spectrum maps of a Galois automorphism and its inverse compose to the identity. -/
theorem geometricPointGaloisIso_hom_inv_id (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K))) (σ : s.absoluteGaloisGroup) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom σ.symm.toRingHom) =
        𝟙 (Spec (.of s.separableClosure)) := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun x ↦ σ.apply_symm_apply x)

/-- The spectrum maps of an inverse Galois automorphism and the automorphism compose to the identity. -/
theorem geometricPointGaloisIso_inv_hom_id (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K))) (σ : s.absoluteGaloisGroup) :
    Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom σ.toRingHom) =
        𝟙 (Spec (.of s.separableClosure)) := by
  exact geometricPointGaloisIso_hom_inv_id K s σ.symm

/-- A Galois automorphism induces an automorphism of the separable point over the field spectrum. -/
def geometricPointGaloisIso (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K))) (σ : s.absoluteGaloisGroup) :
    Over.mk (geometricPointHom K s) ≅ Over.mk (geometricPointHom K s) where
  hom := Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom))
    (geometricPointGaloisIso_hom_comm K s σ)
  inv := Over.homMk (Spec.map (CommRingCat.ofHom σ.symm.toRingHom))
    (geometricPointGaloisIso_inv_comm K s σ)
  hom_inv_id := Over.OverMorphism.ext (geometricPointGaloisIso_hom_inv_id K s σ)
  inv_hom_id := Over.OverMorphism.ext (geometricPointGaloisIso_inv_hom_id K s σ)

/-- The small-étale site point defined by the embedded separable closure of the residue field. -/
def etalePoint (K : Type u) [Field K] (s : GeometricPoint (Spec (.of K))) :
    ((Spec (.of K)).smallEtaleTopology).Point :=
  Scheme.pointSmallEtale (geometricPointHom K s)

/-- The identity Galois automorphism acts identically on the discrete stalk. -/
theorem stalkGaloisSetAction_one (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K)))
    (F : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)) :
    TopCat.discrete.map (TypeCat.ofHom (stalkGaloisAction (geometricPointHom K s)
      (geometricPointGaloisIso K s 1) F.1)) =
        𝟙 (TopCat.discrete.obj ((etalePoint K s).presheafFiber.obj F.1)) := by
  have hσ : (geometricPointGaloisIso K s 1).hom = 𝟙 _ := by
    apply Over.OverMorphism.ext
    change Spec.map (𝟙 (CommRingCat.of s.separableClosure)) = 𝟙 _
    exact Spec.map_id _
  have hpoint : (⟨geometricPointFiberMap (geometricPointHom K s)
      (geometricPointGaloisIso K s 1)⟩ : etalePoint K s ⟶ etalePoint K s) =
      𝟙 (etalePoint K s) := by
    apply GrothendieckTopology.Point.hom_ext
    simp [geometricPointFiberMap, hσ, etalePoint]
    rfl
  unfold stalkGaloisAction
  dsimp only [etalePoint] at hpoint ⊢
  rw [hpoint, GrothendieckTopology.Point.Hom.presheafFiber_id]
  exact TopCat.discrete.map_id _

/-- Multiplication of Galois automorphisms gives composition of their left actions on stalks. -/
theorem stalkGaloisSetAction_mul (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K)))
    (F : Sheaf (Spec (.of K)).smallEtaleTopology (Type u))
    (σ τ : s.absoluteGaloisGroup) :
    TopCat.discrete.map (TypeCat.ofHom (stalkGaloisAction (geometricPointHom K s)
      (geometricPointGaloisIso K s (σ * τ)) F.1)) =
        TopCat.discrete.map (TypeCat.ofHom (stalkGaloisAction (geometricPointHom K s)
          (geometricPointGaloisIso K s τ) F.1)) ≫
        TopCat.discrete.map (TypeCat.ofHom (stalkGaloisAction (geometricPointHom K s)
          (geometricPointGaloisIso K s σ) F.1)) := by
  have hστ : (geometricPointGaloisIso K s (σ * τ)).hom =
      (geometricPointGaloisIso K s σ).hom ≫ (geometricPointGaloisIso K s τ).hom := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (σ * τ).toRingHom) =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom)
    rw [← Spec.map_comp]
    congr 1
  have hpoint : (⟨geometricPointFiberMap (geometricPointHom K s)
      (geometricPointGaloisIso K s (σ * τ))⟩ : etalePoint K s ⟶ etalePoint K s) =
      CategoryStruct.comp (obj := (Spec (.of K)).smallEtaleTopology.Point)
        (⟨geometricPointFiberMap (geometricPointHom K s)
          (geometricPointGaloisIso K s σ)⟩ : etalePoint K s ⟶ etalePoint K s)
        (⟨geometricPointFiberMap (geometricPointHom K s)
          (geometricPointGaloisIso K s τ)⟩ : etalePoint K s ⟶ etalePoint K s) := by
    apply GrothendieckTopology.Point.hom_ext
    simp only [GrothendieckTopology.Point.comp_hom, geometricPointFiberMap, hστ,
      op_comp, Functor.map_comp, Functor.whiskerLeft_comp]
    rfl
  unfold stalkGaloisAction
  dsimp only [etalePoint] at hpoint ⊢
  rw [hpoint, GrothendieckTopology.Point.Hom.presheafFiber_comp]
  exact TopCat.discrete.map_comp _ _

/-- The residue-field Galois group acts by precomposition on the discrete separable-point stalk. -/
def stalkGaloisSetAction (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K)))
    (F : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)) :
    Action TopCat s.absoluteGaloisGroup where
  V := TopCat.discrete.obj ((etalePoint K s).presheafFiber.obj F.1)
  ρ :=
    { toFun := fun σ ↦ TopCat.discrete.map
        (TypeCat.ofHom
          (stalkGaloisAction (geometricPointHom K s) (geometricPointGaloisIso K s σ) F.1))
      map_one' := stalkGaloisSetAction_one K s F
      map_mul' := stalkGaloisSetAction_mul K s F }

open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
/-- The Galois action on a discrete étale stalk is continuous for the Krull topology. -/
theorem stalkGaloisSetAction_continuous (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K)))
    (F : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)) :
    (stalkGaloisSetAction K s F).IsContinuous := by
  letI : DiscreteTopology
      ((forget₂ (Action TopCat s.absoluteGaloisGroup) TopCat).obj
        (stalkGaloisSetAction K s F)) := ⟨rfl⟩
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro x
  obtain ⟨U, lift, sectionValue, rfl⟩ :=
    (etalePoint K s).toPresheafFiber_jointly_surjective (P := F.1) x
  let R := residueFieldOf K s
  let r := (Spec (.of K)).fromSpecResidueField s.toFieldValuedPoint.image
  let q := Spec.map (CommRingCat.ofHom (algebraMap R s.separableClosure))
  letI : Etale U.hom := U.prop
  let V : (Spec (.of R)).Etale :=
    MorphismProperty.Over.mk _ (pullback.snd U.hom r) inferInstance
  let v : (Scheme.pointSmallEtale q).fiber.obj V :=
    Over.homMk (pullback.lift lift.left q (Over.w lift))
      (pullback.lift_snd _ _ _)
  have hv : v.left ≫ pullback.fst U.hom r = lift.left := pullback.lift_fst _ _ _
  have hopen := geometricPoint_stabilizer_isOpen R s.separableClosure V v
  have hone : (1 : s.absoluteGaloisGroup) ∈
      {σ : s.absoluteGaloisGroup |
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ v.left = v.left} := by
    change Spec.map (𝟙 (CommRingCat.of s.separableClosure)) ≫ v.left = v.left
    rw [Spec.map_id, Category.id_comp]
  apply Subgroup.isOpen_of_mem_nhds
  apply Filter.mem_of_superset (hopen.mem_nhds hone)
  intro σ hσ
  have hleft : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ lift.left = lift.left := by
    simpa only [Category.assoc, hv] using
      congrArg (fun f ↦ f ≫ pullback.fst U.hom r) hσ
  have hfix : (geometricPointFiberMap (geometricPointHom K s)
      (geometricPointGaloisIso K s σ)).app U lift = lift := by
    apply Over.OverMorphism.ext
    exact hleft
  change stalkGaloisAction (geometricPointHom K s) (geometricPointGaloisIso K s σ) F.1
    ((etalePoint K s).toPresheafFiber U lift F.1 sectionValue) = _
  have hgen :
      stalkGaloisAction (geometricPointHom K s) (geometricPointGaloisIso K s σ) F.1
        ((etalePoint K s).toPresheafFiber U lift F.1 sectionValue) =
      (etalePoint K s).toPresheafFiber U
        ((geometricPointFiberMap (geometricPointHom K s)
          (geometricPointGaloisIso K s σ)).app U lift) F.1 sectionValue := by
    exact ConcreteCategory.congr_hom
      (GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc
        (etalePoint K s) (P := F.1) _ _ U lift) sectionValue
  rw [hgen, hfix]

/-- The étale stalk with its discrete topology and continuous residue-field Galois action. -/
def stalkGaloisSetObj (K : Type u) [Field K] (s : GeometricPoint (Spec (.of K)))
    (F : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)) :
    DiscreteContAction TopCat s.absoluteGaloisGroup :=
  ⟨⟨stalkGaloisSetAction K s F, stalkGaloisSetAction_continuous K s F⟩,
    inferInstanceAs
      (DiscreteTopology (TopCat.discrete.obj ((etalePoint K s).presheafFiber.obj F.1)))⟩

/-- A morphism of étale sheaves induces a Galois-equivariant map of discrete stalks. -/
theorem stalkGaloisSetMap_comm (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K)))
    {F G : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)} (f : F ⟶ G)
    (σ : s.absoluteGaloisGroup) :
    (stalkGaloisSetAction K s F).ρ σ ≫
      TopCat.discrete.map ((etalePoint K s).presheafFiber.map f.1) =
        TopCat.discrete.map ((etalePoint K s).presheafFiber.map f.1) ≫
          (stalkGaloisSetAction K s G).ρ σ := by
  exact congrArg (fun h ↦ TopCat.discrete.map h)
    ((GrothendieckTopology.Point.Hom.presheafFiber
      (⟨geometricPointFiberMap (geometricPointHom K s)
        (geometricPointGaloisIso K s σ)⟩ : etalePoint K s ⟶ etalePoint K s)
      (A := Type u)).naturality f.1).symm

/-- The morphism of discrete continuous Galois sets induced by a morphism of étale sheaves. -/
def stalkGaloisSetMap (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K)))
    {F G : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)} (f : F ⟶ G) :
    stalkGaloisSetObj K s F ⟶ stalkGaloisSetObj K s G :=
  ObjectProperty.homMk <| ObjectProperty.homMk
    { hom := TopCat.discrete.map ((etalePoint K s).presheafFiber.map f.1)
      comm := stalkGaloisSetMap_comm K s f }

/-- The stalk map of the identity sheaf morphism is the identity Galois-set morphism. -/
theorem stalkGaloisSetMap_id (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K)))
    (F : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)) :
    stalkGaloisSetMap K s (𝟙 F) = 𝟙 (stalkGaloisSetObj K s F) := by
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  apply Action.hom_ext
  change TopCat.discrete.map ((etalePoint K s).presheafFiber.map (𝟙 F.1)) = 𝟙 _
  rw [(etalePoint K s).presheafFiber.map_id]
  exact TopCat.discrete.map_id _

/-- Taking stalk maps preserves composition of sheaf morphisms. -/
theorem stalkGaloisSetMap_comp (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K)))
    {F G H : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)}
    (f : F ⟶ G) (g : G ⟶ H) :
    stalkGaloisSetMap K s (f ≫ g) = stalkGaloisSetMap K s f ≫ stalkGaloisSetMap K s g := by
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  apply Action.hom_ext
  change TopCat.discrete.map ((etalePoint K s).presheafFiber.map (f.1 ≫ g.1)) =
    TopCat.discrete.map ((etalePoint K s).presheafFiber.map f.1) ≫
      TopCat.discrete.map ((etalePoint K s).presheafFiber.map g.1)
  rw [Functor.map_comp, Functor.map_comp]

/-- Taking étale stalks defines a functor to discrete continuous residue-field Galois sets. -/
def stalkGaloisSet (K : Type u) [Field K] (s : GeometricPoint (Spec (.of K))) :
    Sheaf (Spec (.of K)).smallEtaleTopology (Type u) ⥤
      DiscreteContAction TopCat s.absoluteGaloisGroup where
  obj := stalkGaloisSetObj K s
  map := stalkGaloisSetMap K s
  map_id := stalkGaloisSetMap_id K s
  map_comp := stalkGaloisSetMap_comp K s

/-- The underlying discrete space of the stalk functor is the separable-point presheaf fiber. -/
theorem stalkGaloisSet_obj_carrier (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K)))
    (F : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)) :
    ((stalkGaloisSet K s).obj F).obj.obj.V =
      TopCat.discrete.obj ((etalePoint K s).presheafFiber.obj F.1) := rfl

/-- The bundled stalk action evaluates as precomposition by the geometric-point automorphism. -/
theorem stalkGaloisSet_smul_apply (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K)))
    (F : Sheaf (Spec (.of K)).smallEtaleTopology (Type u))
    (σ : s.absoluteGaloisGroup) (x : (etalePoint K s).presheafFiber.obj F.1) :
    ConcreteCategory.hom (((stalkGaloisSet K s).obj F).obj.obj.ρ σ) x =
      stalkGaloisAction (geometricPointHom K s) (geometricPointGaloisIso K s σ) F.1 x := rfl

/-- The bundled map on stalks evaluates as the map of presheaf fibers. -/
theorem stalkGaloisSet_map_apply (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K)))
    {F G : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)} (f : F ⟶ G)
    (x : (etalePoint K s).presheafFiber.obj F.1) :
    ConcreteCategory.hom (((stalkGaloisSet K s).map f).hom.hom.hom) x =
      (etalePoint K s).presheafFiber.map f.1 x := rfl

/-- The inclusion of the embedded separable closure factors the original geometric-point morphism. -/
theorem geometricPointInclusion_comp (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K))) :
    Spec.map (CommRingCat.ofHom s.separableClosure.val.toRingHom) ≫
      geometricPointHom K s = s.hom := by
  have h : CommRingCat.ofHom (algebraMap (residueFieldOf K s) s.separableClosure) ≫
      CommRingCat.ofHom s.separableClosure.val.toRingHom =
        s.toFieldValuedPoint.residueFieldHom := by
    ext x
    rfl
  simp only [geometricPointHom, ← Spec.map_comp_assoc, h]
  exact s.toFieldValuedPoint.toResiduePoint_comp

/-- The natural map from the separable-point stalk to the original geometric-point stalk,
induced by the inclusion of the separable closure into the algebraically closed source field. -/
def separableStalkToGeometricStalk (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K))) :
    (etalePoint K s).sheafFiber (A := Type u) ⟶
      (@Scheme.pointSmallEtale _ s.K s.field
        (@IsSepClosed.of_isAlgClosed s.K s.field s.isAlgClosed) s.hom).sheafFiber :=
  GrothendieckTopology.Point.Hom.sheafFiber
    (⟨Functor.whiskerLeft (Etale.forget (Spec (.of K)))
      (coyoneda.map (Over.homMk
        (Spec.map (CommRingCat.ofHom s.separableClosure.val.toRingHom))
        (geometricPointInclusion_comp K s)).op)⟩ :
      @Scheme.pointSmallEtale _ s.K s.field
        (@IsSepClosed.of_isAlgClosed s.K s.field s.isAlgClosed) s.hom ⟶ etalePoint K s)

/-- The stalk comparison sends a germ to the germ whose lift is composed with the field inclusion. -/
theorem separableStalkToGeometricStalk_on_generator (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K)))
    (F : Sheaf (Spec (.of K)).smallEtaleTopology (Type u))
    (U : (Spec (.of K)).Etale) (lift : (etalePoint K s).fiber.obj U)
    (sectionValue : F.1.obj (op U)) :
    (separableStalkToGeometricStalk K s).app F
      ((etalePoint K s).toPresheafFiber U lift F.1 sectionValue) =
        (@Scheme.pointSmallEtale _ s.K s.field
          (@IsSepClosed.of_isAlgClosed s.K s.field s.isAlgClosed) s.hom).toPresheafFiber U
          (Over.homMk (U := Over.mk s.hom) (V := Over.mk (geometricPointHom K s))
            (Spec.map (CommRingCat.ofHom s.separableClosure.val.toRingHom))
            (geometricPointInclusion_comp K s) ≫ lift) F.1 sectionValue := by
  exact ConcreteCategory.congr_hom
    (GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc
      (etalePoint K s) (P := F.1) _ _ U lift) sectionValue

open CategoryTheory.Limits in
set_option backward.isDefEq.respectTransparency false in
/-- A lift to an étale scheme descends along any extension of a separably closed field. -/
theorem separablyClosed_etale_lift {S : Scheme.{u}} {Ω Ω' : Type u}
    [Field Ω] [IsSepClosed Ω] [Field Ω']
    (s : Spec (.of Ω) ⟶ S) (i : Ω →+* Ω') (U : S.Etale)
    (x : Spec (.of Ω') ⟶ U.left)
    (hx : x ≫ U.hom = Spec.map (CommRingCat.ofHom i) ≫ s) :
    ∃ y : Spec (.of Ω) ⟶ U.left,
      y ≫ U.hom = s ∧ Spec.map (CommRingCat.ofHom i) ≫ y = x := by
  let a := Spec.map (CommRingCat.ofHom i)
  letI : Etale U.hom := U.prop
  let V : (Spec (.of Ω)).Etale :=
    MorphismProperty.Over.mk _ (pullback.snd U.hom s) inferInstance
  let p : Spec (.of Ω') ⟶ V.left := pullback.lift x a hx
  let z := p (default : Spec (.of Ω'))
  let L := V.left.residueField z
  let j := V.left.fromSpecResidueField z
  let c := OverField.componentMap V z
  letI : Algebra Ω L := (Spec.preimage c).hom.toAlgebra
  have hc : Spec.map (CommRingCat.ofHom (algebraMap Ω L)) = c :=
    Spec.map_preimage c
  have hSpec : Etale (Spec.map (CommRingCat.ofHom (algebraMap Ω L))) := by
    rw [hc]
    exact OverField.componentMap_etale V z
  letI : Algebra.Etale Ω L := (RingHom.etale_algebraMap).mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hSpec)
  letI : Algebra.IsSeparable Ω L := Algebra.FormallyUnramified.isSeparable Ω L
  letI : IsIso (CommRingCat.ofHom (algebraMap Ω L)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (IsSepClosed.algebraMap_bijective Ω L)
  haveI : IsIso c := by rw [← hc]; infer_instance
  letI : IsOpenImmersion j := OverField.component_isOpenImmersion V z
  have hrange : Set.range p ⊆ Set.range j := by
    rintro _ ⟨w, rfl⟩
    refine ⟨default, ?_⟩
    exact (Scheme.fromSpecResidueField_apply (X := V.left) z _).trans
      (congrArg p (Subsingleton.elim (default : Spec (.of Ω')) w))
  let l := IsOpenImmersion.lift j p hrange
  have hl : l ≫ j = p := IsOpenImmersion.lift_fac _ _ _
  have hlc : l ≫ c = a := by
    change l ≫ (j ≫ V.hom) = a
    rw [← Category.assoc, hl]
    exact pullback.lift_snd _ _ _
  have hal : a ≫ inv c = l := by
    apply (cancel_mono c).mp
    simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using hlc.symm
  refine ⟨inv c ≫ j ≫ pullback.fst U.hom s, ?_, ?_⟩
  · simp only [Category.assoc, pullback.condition]
    change inv c ≫ (j ≫ V.hom) ≫ s = s
    rw [← Category.assoc]
    change (inv c ≫ c) ≫ s = s
    simp
  · calc
      a ≫ inv c ≫ j ≫ pullback.fst U.hom s = l ≫ j ≫ pullback.fst U.hom s := by
        rw [← Category.assoc a (inv c), hal]
      _ = p ≫ pullback.fst U.hom s := by rw [← Category.assoc, hl]
      _ = x := pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Extension of a separably closed source field induces a bijection on étale lifts. -/
theorem separablyClosed_etale_precomp_bijective {S : Scheme.{u}} {Ω Ω' : Type u}
    [Field Ω] [IsSepClosed Ω] [Field Ω']
    (s : Spec (.of Ω) ⟶ S) (i : Ω →+* Ω')
    (t : Spec (.of Ω') ⟶ S) (h : Spec.map (CommRingCat.ofHom i) ≫ s = t)
    (U : S.Etale) :
    Function.Bijective (fun y : Over.mk s ⟶ (Etale.forget S).obj U ↦
      Over.homMk (U := Over.mk t) (V := Over.mk s)
        (Spec.map (CommRingCat.ofHom i)) h ≫ y) := by
  let a := Spec.map (CommRingCat.ofHom i)
  letI : Flat a := by
    rw [Flat.SpecMap_iff]
    letI : Algebra Ω Ω' := i.toAlgebra
    exact inferInstanceAs (Module.Flat Ω Ω')
  letI : Surjective a := ⟨fun x ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  letI : Epi a := Flat.epi_of_flat_of_surjective a
  constructor
  · intro y z h
    apply Over.OverMorphism.ext
    apply (cancel_epi a).mp
    exact congrArg Over.Hom.left h
  · intro x
    obtain ⟨y, hy, hxy⟩ := separablyClosed_etale_lift s i U x.left
      ((Over.w x).trans h.symm)
    exact ⟨Over.homMk y hy, Over.OverMorphism.ext hxy⟩

/-- Every component of the comparison between separable and geometric stalks is bijective. -/
theorem separableStalkToGeometricStalk_bijective (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K)))
    (F : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)) :
    Function.Bijective ((separableStalkToGeometricStalk K s).app F) := by
  let Ψ := @Scheme.pointSmallEtale _ s.K s.field
    (@IsSepClosed.of_isAlgClosed s.K s.field s.isAlgClosed) s.hom
  let f : Ψ ⟶ etalePoint K s :=
    ⟨Functor.whiskerLeft (Etale.forget (Spec (.of K)))
      (coyoneda.map (Over.homMk
        (Spec.map (CommRingCat.ofHom s.separableClosure.val.toRingHom))
        (geometricPointInclusion_comp K s)).op)⟩
  haveI (U : (Spec (.of K)).Etale) : IsIso (f.hom.app U) := by
    apply (isIso_iff_bijective _).2
    exact separablyClosed_etale_precomp_bijective
      (geometricPointHom K s) s.separableClosure.val.toRingHom s.hom
      (geometricPointInclusion_comp K s) U
  haveI : IsIso f.hom := NatIso.isIso_of_isIso_app f.hom
  let g : etalePoint K s ⟶ Ψ := ⟨inv f.hom⟩
  have hfg : f ≫ g = 𝟙 Ψ := by
    apply GrothendieckTopology.Point.hom_ext
    exact IsIso.inv_hom_id f.hom
  have hgf : g ≫ f = 𝟙 (etalePoint K s) := by
    apply GrothendieckTopology.Point.hom_ext
    exact IsIso.hom_inv_id f.hom
  haveI : IsIso (f.presheafFiber.app F.1) := by
    refine ⟨⟨g.presheafFiber.app F.1, ?_, ?_⟩⟩
    · rw [← NatTrans.comp_app, ← GrothendieckTopology.Point.Hom.presheafFiber_comp,
        hgf, GrothendieckTopology.Point.Hom.presheafFiber_id]
      rfl
    · rw [← NatTrans.comp_app, ← GrothendieckTopology.Point.Hom.presheafFiber_comp,
        hfg, GrothendieckTopology.Point.Hom.presheafFiber_id]
      rfl
  change Function.Bijective (f.presheafFiber.app F.1)
  exact (isIso_iff_bijective _).1 inferInstance

/-- Taking the étale stalk at any geometric point of a field spectrum is an equivalence
between sheaves of sets and discrete continuous residue-field Galois sets. -/
theorem stalkGaloisSet_isEquivalence (K : Type u) [Field K]
    (s : GeometricPoint (Spec (.of K))) :
    (stalkGaloisSet K s).IsEquivalence := sorry

end AlgebraicGeometry.Scheme.Etale
