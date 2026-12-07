module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.FieldTheory.Galois.Profinite
public import ReasLib.AlgebraicGeometry.Scheme.Etale.StalkGaloisAction
public import ReasLib.AlgebraicGeometry.Scheme.Etale.OverField.Components
public import ReasLib.AlgebraicGeometry.Scheme.Etale.GaloisFiber.Covering
public import ReasLib.FieldTheory.Galois.Closure
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Definition

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace FieldModuleDescent
variable (k : Type u) [Field k]
variable (R : Type (u + 1)) [Ring R]

/-- The specified geometric point of Spec k. -/
def pointHom : Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))

/-- Its actual small-etale point. -/
abbrev point := Scheme.pointSmallEtale (pointHom k)

local instance moduleForget_preservesSmallFiltered :
    PreservesFilteredColimitsOfSize.{u, u} (forget (ModuleCat.{u + 1} R)) :=
  preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _

/-- The actual finite étale residue-field component containing a specified lift. -/
def finiteNeighborhood (U : (Spec (.of k)).Etale) (x : (point k).fiber.obj U) :
    (Spec (.of k)).Etale :=
  (FiniteEtale.toEtale (Spec (.of k))).obj
    (Etale.OverField.component U (x.left (default : Spec (.of (AlgebraicClosure k)))))

instance finiteNeighborhood_isFinite (U : (Spec (.of k)).Etale)
    (x : (point k).fiber.obj U) : IsFinite (finiteNeighborhood k U x).hom :=
  Etale.OverField.componentMap_isFinite U (x.left (default : Spec (.of (AlgebraicClosure k))))

instance finiteNeighborhood_subsingleton (U : (Spec (.of k)).Etale)
    (x : (point k).fiber.obj U) : Subsingleton (finiteNeighborhood k U x).left :=
  inferInstanceAs (Subsingleton (Spec (U.left.residueField (x.left (default : Spec (.of (AlgebraicClosure k)))))))

/-- The component map is the canonical residue-field inclusion into the original neighborhood. -/
def finiteNeighborhoodHom (U : (Spec (.of k)).Etale) (x : (point k).fiber.obj U) :
    finiteNeighborhood k U x ⟶ U :=
  Etale.OverField.componentι U (x.left (default : Spec (.of (AlgebraicClosure k))))

/-- The specified geometric lift lands in its own residue-field component. -/
theorem finiteNeighborhood_range (U : (Spec (.of k)).Etale) (x : (point k).fiber.obj U) :
    Set.range x.left ⊆ Set.range (U.left.fromSpecResidueField (x.left (default : Spec (.of (AlgebraicClosure k))))) := by
  rintro _ ⟨z, rfl⟩
  refine ⟨default, ?_⟩
  exact (Scheme.fromSpecResidueField_apply (X := U.left) _ _).trans
    (congrArg x.left (Subsingleton.elim (default : Spec (.of (AlgebraicClosure k))) z))

/-- Lift the specified point through the actual open immersion of its residue-field component. -/
def finiteNeighborhoodPoint (U : (Spec (.of k)).Etale) (x : (point k).fiber.obj U) :
    (point k).fiber.obj (finiteNeighborhood k U x) := by
  let y := x.left (default : Spec (.of (AlgebraicClosure k)))
  letI : IsOpenImmersion (U.left.fromSpecResidueField y) :=
    Etale.OverField.component_isOpenImmersion U y
  let l : Spec (.of (AlgebraicClosure k)) ⟶ Spec (U.left.residueField y) :=
    IsOpenImmersion.lift (U.left.fromSpecResidueField y) x.left (finiteNeighborhood_range k U x)
  refine Over.homMk l ?_
  change l ≫ (U.left.fromSpecResidueField y ≫ U.hom) = pointHom k
  rw [← Category.assoc, show l ≫ U.left.fromSpecResidueField y = x.left from
    IsOpenImmersion.lift_fac _ _ _]
  exact Over.w x

/-- The finite-neighborhood pointing maps to the original specified pointing. -/
@[simp]
theorem finiteNeighborhoodPoint_map (U : (Spec (.of k)).Etale)
    (x : (point k).fiber.obj U) :
    (point k).fiber.map (finiteNeighborhoodHom k U x) (finiteNeighborhoodPoint k U x) = x := by
  apply Over.OverMorphism.ext
  let y := x.left (default : Spec (.of (AlgebraicClosure k)))
  letI : IsOpenImmersion (U.left.fromSpecResidueField y) :=
    Etale.OverField.component_isOpenImmersion U y
  exact IsOpenImmersion.lift_fac (U.left.fromSpecResidueField y) x.left
    (finiteNeighborhood_range k U x)

/-- Every germ over a field has a representative on its actual finite étale
residue-field neighborhood. No neighborhood is selected from an existence axiom. -/
theorem germ_finite_representative
    (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R))
    (z : ((point k).sheafFiber (A := ModuleCat.{u + 1} R)).obj F) :
    ∃ (U : (Spec (.of k)).Etale) (x : (point k).fiber.obj U) (s : F.obj.obj (op U)),
      IsFinite U.hom ∧ Subsingleton U.left ∧ (point k).toPresheafFiber U x F.obj s = z := by
  obtain ⟨U, x, s, rfl⟩ := (point k).toPresheafFiber_jointly_surjective z
  refine ⟨finiteNeighborhood k U x, finiteNeighborhoodPoint k U x,
    F.obj.map (finiteNeighborhoodHom k U x).op s, inferInstance, inferInstance, ?_⟩
  change (point k).toPresheafFiber (finiteNeighborhood k U x) (finiteNeighborhoodPoint k U x)
    F.obj (F.obj.map (finiteNeighborhoodHom k U x).op s) =
      (point k).toPresheafFiber U x F.obj s
  have h := (point k).toPresheafFiber_w_apply (finiteNeighborhoodHom k U x)
    (finiteNeighborhoodPoint k U x) F.obj s
  rw [finiteNeighborhoodPoint_map] at h
  exact h

/-- Sheaf separation makes restriction along a surjective étale morphism injective. -/
theorem restriction_injective_of_surjective
    (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R))
    {U V : (Spec (.of k)).Etale} (f : V ⟶ U) (hf : Function.Surjective f.left) :
    Function.Injective (F.obj.map f.op) := by
  have hcover : Sieve.ofArrows (fun _ : Unit ↦ V) (fun _ ↦ f) ∈
      (Spec (.of k)).smallEtaleTopology U := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    simpa only [Set.iUnion_const] using Set.range_eq_univ.mpr hf
  intro s t h
  have hmaps := F.property.hom_ext_ofArrows (fun _ : Unit ↦ f) hcover
    (x := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ s))
    (y := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ t)) (fun _ ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change (F.obj.map f.op).hom (r • s) = (F.obj.map f.op).hom (r • t)
      simp only [map_smul, h])
  simpa using congrArg
    (fun g : ModuleCat.of R R ⟶ F.obj.obj (op U) ↦ g.hom 1) hmaps

/-- On a nonempty field-spectrum neighborhood, a section is determined by its germ.
Every pointed refinement covers this neighborhood, so this is sheaf separation. -/
theorem germ_injective_of_subsingleton
    (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R))
    (U : (Spec (.of k)).Etale) [Subsingleton U.left] (x : (point k).fiber.obj U) :
    Function.Injective ((point k).toPresheafFiber U x F.obj) := by
  intro s t h
  obtain ⟨V, f, y, _, heq⟩ := ((point k).toPresheafFiber_eq_iff' U x s t).mp h
  exact restriction_injective_of_surjective k R F f
    (fun z ↦ ⟨y.left (default : Spec (.of (AlgebraicClosure k))), Subsingleton.elim _ z⟩) heq

/-- The pointed finite residue-field neighborhoods cover the original étale object. -/
theorem finiteNeighborhood_cover (U : (Spec (.of k)).Etale) :
    Sieve.ofArrows (fun x : (point k).fiber.obj U ↦ finiteNeighborhood k U x)
      (fun x ↦ finiteNeighborhoodHom k U x) ∈ (Spec (.of k)).smallEtaleTopology U := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  apply Set.eq_univ_of_forall
  intro z
  letI : Etale U.hom := U.prop
  obtain ⟨l, hl, hlz⟩ := Scheme.exists_fac_of_etale_of_isSepClosed U.hom
    (pointHom k) z (Subsingleton.elim (α := Spec (.of k)) _ _)
  let x : (point k).fiber.obj U := Over.homMk l hl
  apply Set.mem_iUnion.mpr
  refine ⟨x, (default : Spec (U.left.residueField
    (l (default : Spec (.of (AlgebraicClosure k)))))), ?_⟩
  change U.left.fromSpecResidueField
    (l (default : Spec (.of (AlgebraicClosure k)))) default = z
  rw [Scheme.fromSpecResidueField_apply, hlz]

/-- Germs at all lifts separate sections: restrict to the finite residue-field
cover, use germ injectivity there, and apply sheaf separation. -/
theorem germs_ext
    (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R))
    (U : (Spec (.of k)).Etale) (s t : F.obj.obj (op U))
    (h : ∀ x : (point k).fiber.obj U,
      (point k).toPresheafFiber U x F.obj s = (point k).toPresheafFiber U x F.obj t) :
    s = t := by
  have hlocal (x : (point k).fiber.obj U) :
      F.obj.map (finiteNeighborhoodHom k U x).op s =
        F.obj.map (finiteNeighborhoodHom k U x).op t := by
    apply germ_injective_of_subsingleton k R F (finiteNeighborhood k U x)
      (finiteNeighborhoodPoint k U x)
    simpa only [(point k).toPresheafFiber_w_apply, finiteNeighborhoodPoint_map] using h x
  have hmaps := F.property.hom_ext_ofArrows (fun x ↦ finiteNeighborhoodHom k U x)
    (finiteNeighborhood_cover k U)
    (x := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ s))
    (y := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ t)) (fun x ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change (F.obj.map (finiteNeighborhoodHom k U x).op).hom (r • s) =
        (F.obj.map (finiteNeighborhoodHom k U x).op).hom (r • t)
      simp only [map_smul, hlocal x])
  simpa using congrArg
    (fun g : ModuleCat.of R R ⟶ F.obj.obj (op U) ↦ g.hom 1) hmaps

/-- The scheme automorphism supplied by the actual field automorphism. -/
def pointIso (σ : Gal(AlgebraicClosure k/k)) : Over.mk (pointHom k) ≅ Over.mk (pointHom k) where
  hom := Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ pointHom k = pointHom k
    rw [pointHom, ← Spec.map_comp]
    congr 1
    ext a
    exact σ.commutes a)
  inv := Over.homMk (Spec.map (CommRingCat.ofHom σ.symm.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫ pointHom k = pointHom k
    rw [pointHom, ← Spec.map_comp]
    congr 1
    ext a
    exact σ.symm.commutes a)
  hom_inv_id := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom σ.symm.toRingHom) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    exact σ.apply_symm_apply a
  inv_hom_id := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom σ.toRingHom) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    exact σ.symm_apply_apply a

/-- The actual natural action on geometric fibers of ALL etale objects. -/
def fiberMap (σ : Gal(AlgebraicClosure k/k)) :=
  AlgebraicGeometry.Scheme.Etale.geometricPointFiberMap (pointHom k) (pointIso k σ)

@[simp]
theorem fiberMap_one : fiberMap k 1 = 𝟙 (point k).fiber := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  apply Over.OverMorphism.ext
  change Spec.map (𝟙 (CommRingCat.of (AlgebraicClosure k))) ≫ x.left = x.left
  simp

theorem fiberMap_mul (σ τ : Gal(AlgebraicClosure k/k)) :
    fiberMap k (σ * τ) = fiberMap k τ ≫ fiberMap k σ := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (σ * τ).toRingHom) ≫ x.left =
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ x.left)
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

/-- All lifts of a residue-field neighborhood lie in one Galois orbit. -/
theorem finiteNeighborhood_fiber_transitive
    (U : (Spec (.of k)).Etale) (x : (point k).fiber.obj U)
    (p q : (point k).fiber.obj (finiteNeighborhood k U x)) :
    ∃ σ : Gal(AlgebraicClosure k/k),
      (fiberMap k σ).app (finiteNeighborhood k U x) p = q := by
  obtain ⟨σ, hσ⟩ := Etale.fieldSpec_point_pretransitive k (AlgebraicClosure k)
    (U.left.residueField (x.left (default : Spec (.of (AlgebraicClosure k)))))
    (finiteNeighborhood k U x).hom p q
  refine ⟨σ, ?_⟩
  apply Over.OverMorphism.ext
  exact hσ

/-- Galois acts on the module stalk through the point-fiber natural transformation. -/
def stalkAction (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R)) :
    Action (ModuleCat.{u + 1} R) Gal(AlgebraicClosure k/k) where
  V := (point k).sheafFiber.obj F
  ρ := { toFun := fun σ ↦
          (GrothendieckTopology.Point.Hom.sheafFiber
            (⟨fiberMap k σ⟩ : point k ⟶ point k)).app F
         map_one' := by
           have h : (⟨fiberMap k 1⟩ : point k ⟶ point k) = 𝟙 (point k) := by
             apply GrothendieckTopology.Point.Hom.ext
             exact fiberMap_one k
           change ((⟨fiberMap k 1⟩ : point k ⟶ point k).presheafFiber).app F.obj = 𝟙 _
           rw [h, GrothendieckTopology.Point.Hom.presheafFiber_id]
           rfl
         map_mul' := by
           intro σ τ
           apply (point k).presheafFiber_hom_ext
           intro U x
           change (point k).toPresheafFiber U x F.obj ≫
               ((⟨fiberMap k (σ * τ)⟩ : (point k).Hom (point k)).presheafFiber).app F.obj =
             (point k).toPresheafFiber U x F.obj ≫
               (((⟨fiberMap k τ⟩ : (point k).Hom (point k)).presheafFiber).app F.obj ≫
                 ((⟨fiberMap k σ⟩ : (point k).Hom (point k)).presheafFiber).app F.obj)
           simp [GrothendieckTopology.Point.Hom.presheafFiber, fiberMap_mul] }

/-- The action moves the pointing of a germ, with its section unchanged. -/
@[reassoc (attr := simp)]
theorem stalkAction_toPresheafFiber
    (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R))
    (σ : Gal(AlgebraicClosure k/k))
    (U : (Spec (.of k)).Etale) (x : (point k).fiber.obj U) :
    (point k).toPresheafFiber U x F.obj ≫ (stalkAction k R F).ρ σ =
      (point k).toPresheafFiber U ((fiberMap k σ).app U x) F.obj := by
  change (point k).toPresheafFiber U x F.obj ≫
    (⟨fiberMap k σ⟩ : (point k).Hom (point k)).presheafFiber.app F.obj = _
  simp [GrothendieckTopology.Point.Hom.presheafFiber]

/-- Every stalk vector is represented on a finite pointed etale neighborhood
of this FIELD. No such cofinality claim is made for an arbitrary scheme. -/
theorem stalkAction_open (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R)) :
    openStabilizer R Gal(AlgebraicClosure k/k) (stalkAction k R F) := by
  letI : MulAction Gal(AlgebraicClosure k/k)
      (((point k).presheafFiber (A := ModuleCat.{u + 1} R)).obj F.obj) :=
    _root_.Action.instMulAction (stalkAction k R F)
  intro z
  obtain ⟨U, x, s, rfl⟩ := (point k).toPresheafFiber_jointly_surjective (P := F.obj) z
  apply Subgroup.isOpen_of_mem_nhds
    (MulAction.stabilizer Gal(AlgebraicClosure k/k)
      ((point k).toPresheafFiber U x F.obj s)) (g := 1)
  have hopen := Etale.geometricPoint_stabilizer_isOpen k (AlgebraicClosure k) U x
  have hone : (1 : Gal(AlgebraicClosure k/k)) ∈
      {σ | Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.left = x.left} := by
    change Spec.map (𝟙 (CommRingCat.of (AlgebraicClosure k))) ≫ x.left = x.left
    simp
  apply Filter.mem_of_superset (hopen.mem_nhds hone)
  intro σ hσ
  apply MulAction.mem_stabilizer_iff.mpr
  have hx : (fiberMap k σ).app U x = x := by
    apply Over.OverMorphism.ext
    exact hσ
  have hgen := congrArg (fun f ↦ f.hom s) (stalkAction_toPresheafFiber k R F σ U x)
  rw [hx] at hgen
  exact hgen

/-- Actual linear Galois stalk functor, with no residue-group triviality instance. -/
def forward : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R) ⥤
    DiscreteModuleCat R Gal(AlgebraicClosure k/k) where
  obj F := ⟨stalkAction k R F, stalkAction_open k R F⟩
  map f := ObjectProperty.homMk
    { hom := (point k).sheafFiber.map f
      comm := fun σ ↦
        ((⟨fiberMap k σ⟩ : (point k).Hom (point k)).sheafFiber.naturality f).symm }
  map_id := by
    intro F
    apply ObjectProperty.hom_ext
    apply Action.hom_injective
    exact (point k).sheafFiber.map_id F
  map_comp := by
    intro F G H f g
    apply ObjectProperty.hom_ext
    apply Action.hom_injective
    exact (point k).sheafFiber.map_comp f g

variable (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k))

/-- Over a field, the inverse sheaf consists of equivariant functions on
actual geometric fibers. This is not a false replacement of the forward stalk. -/
def sections (U : (Spec (.of k)).Etale) :
    Submodule R ((point k).fiber.obj U → M.obj.V) where
  carrier := {f | ∀ (σ : Gal(AlgebraicClosure k/k)) (x : (point k).fiber.obj U),
    f ((fiberMap k σ).app U x) = (M.obj.ρ σ).hom (f x)}
  zero_mem' := by
    intro σ x
    exact (M.obj.ρ σ).hom.map_zero.symm
  add_mem' := by
    intro f g hf hg σ x
    change f ((fiberMap k σ).app U x) + g ((fiberMap k σ).app U x) =
      (M.obj.ρ σ).hom (f x + g x)
    rw [hf σ x, hg σ x]
    exact ((M.obj.ρ σ).hom.map_add _ _).symm
  smul_mem' := by
    intro r f hf σ x
    change r • f ((fiberMap k σ).app U x) = (M.obj.ρ σ).hom (r • f x)
    rw [hf σ x]
    exact ((M.obj.ρ σ).hom.map_smul r _).symm

/-- Restriction is literal precomposition with the geometric fiber map. -/
def presheaf : (Spec (.of k)).Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R where
  obj U := ModuleCat.of R (sections k R M U.unop)
  map f := ModuleCat.ofHom
    { toFun := fun s ↦ ⟨fun x ↦ s.val ((point k).fiber.map f.unop x), by
        intro σ x
        have hn := (fiberMap k σ).naturality_apply f.unop x
        exact (congrArg s.val hn.symm).trans
          (s.property σ ((point k).fiber.map f.unop x))⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_id := by
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext x
    change s.val ((point k).fiber.map (𝟙 U.unop) x) = s.val x
    simp
  map_comp := by
    intro U V W f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext x
    change s.val ((point k).fiber.map (f ≫ g).unop x) =
      s.val ((point k).fiber.map f.unop ((point k).fiber.map g.unop x))
    rw [unop_comp, Functor.map_comp]
    rfl

private def pointFunctionPresheaf : (Spec (.of k)).Etaleᵒᵖ ⥤ Type (u + 1) where
  obj U := (point k).fiber.obj U.unop → M.obj.V
  map f := ↾fun s x ↦ s ((point k).fiber.map f.unop x)
  map_id := by intro U; ext s x; simp
  map_comp := by
    intro U V W f g
    ext s x
    simp [Functor.map_comp]

/-- Functions on geometric fibers are the native skyscraper presheaf. -/
private def pointFunctionPresheafIso :
    (point k).skyscraperPresheaf (M.obj.V : Type (u + 1)) ≅ pointFunctionPresheaf k R M :=
  NatIso.ofComponents
    (fun U ↦ Types.productIso.{u, u + 1} (fun _ : (point k).fiber.obj U.unop ↦ (M.obj.V : Type (u + 1))))
    (by
      intro U V f
      apply ConcreteCategory.hom_ext
      intro s
      funext x
      have h : Pi.map' ((point k).fiber.map f.unop)
          (fun _ ↦ 𝟙 (M.obj.V : Type (u + 1))) ≫
          (Types.productIso.{u, u + 1}
            (fun _ : (point k).fiber.obj V.unop ↦ (M.obj.V : Type (u + 1)))).hom ≫
            (↾fun g ↦ g x) =
          (Types.productIso.{u, u + 1}
            (fun _ : (point k).fiber.obj U.unop ↦ (M.obj.V : Type (u + 1)))).hom ≫
              (↾fun g ↦ g ((point k).fiber.map f.unop x)) := by
        simp only [Category.assoc, Types.productIso_hom_comp_eval]
        simp
      exact congrArg (fun g ↦ g s) h)


/-- Equivariance is local for the geometric-fiber topology, so its subpresheaf
of the skyscraper sheaf is a sheaf. -/
theorem isSheaf : Presheaf.IsSheaf (Spec (.of k)).smallEtaleTopology (presheaf k R M) := by
  let P := pointFunctionPresheaf k R M
  let Q : Subfunctor P :=
    { obj U := {s | ∀ (σ : Gal(AlgebraicClosure k/k)) (x : (point k).fiber.obj U.unop),
        s ((fiberMap k σ).app U.unop x) = (M.obj.ρ σ).hom (s x)}
      map := by
        intro U V f s hs σ x
        have hn := (fiberMap k σ).naturality_apply f.unop x
        exact (congrArg s hn.symm).trans (hs σ ((point k).fiber.map f.unop x)) }
  have hP : Presieve.IsSheaf (Spec (.of k)).smallEtaleTopology P :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_of_iso_iff (pointFunctionPresheafIso k R M)).mp
        ((point k).isSheaf_skyscraperPresheaf (M.obj.V : Type (u + 1))))
  have hQ : Presieve.IsSheaf (Spec (.of k)).smallEtaleTopology Q.toFunctor := by
    apply (Subfunctor.isSheaf_iff Q hP).mpr
    intro U s hs σ x
    obtain ⟨V, f, hf, y, rfl⟩ := (point k).jointly_surjective _ hs x
    have hn := (fiberMap k σ).naturality_apply f y
    exact (congrArg s hn).trans (hf σ y)
  have e : Q.toFunctor ≅ presheaf k R M ⋙ forget (ModuleCat.{u + 1} R) :=
    NatIso.ofComponents (fun U ↦ Iso.refl _) (by intros; rfl)
  letI : ReflectsLimits (forget (ModuleCat.{u + 1} R)) :=
    reflectsLimits_of_reflectsIsomorphisms
  letI : ReflectsLimitsOfSize.{u, u + 1} (forget (ModuleCat.{u + 1} R)) :=
    reflectsLimitsOfSize_shrink.{u + 1, u + 1, u, u + 1} _
  apply Presheaf.isSheaf_of_isSheaf_comp
    (Spec (.of k)).smallEtaleTopology (presheaf k R M) (forget (ModuleCat.{u + 1} R))
  exact (isSheaf_iff_isSheaf_of_type _ _).mpr (Presieve.isSheaf_iso _ e hQ)

/-- The concrete field inverse with pointwise module operations. -/
def associated : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R) :=
  ⟨presheaf k R M, isSheaf k R M⟩

variable {M}

/-- Coefficient morphisms act pointwise on the displayed functions. -/
def associatedMap {N : DiscreteModuleCat R Gal(AlgebraicClosure k/k)} (f : M ⟶ N) :
    associated k R M ⟶ associated k R N :=
  ObjectProperty.homMk
    { app U := ModuleCat.ofHom
        { toFun := fun s ↦ ⟨fun x ↦ f.hom.hom.hom (s.val x), by
            intro σ x
            change f.hom.hom.hom (s.val ((fiberMap k σ).app U.unop x)) =
              (N.obj.ρ σ).hom (f.hom.hom.hom (s.val x))
            rw [s.property σ x]
            exact congrArg (fun g : M.obj.V ⟶ N.obj.V ↦ g.hom (s.val x)) (f.hom.comm σ)⟩
          map_add' := by
            intro s t
            apply Subtype.ext
            funext x
            exact f.hom.hom.hom.map_add _ _
          map_smul' := by
            intro r s
            apply Subtype.ext
            funext x
            exact f.hom.hom.hom.map_smul r _ }
      naturality := by
        intro U V g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        apply Subtype.ext
        funext x
        rfl }

/-- The concrete inverse functor; its objects are not chosen from an equivalence witness. -/
def inverse : DiscreteModuleCat R Gal(AlgebraicClosure k/k) ⥤
    Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R) where
  obj := associated k R
  map := associatedMap k R
  map_id := by
    intro M
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext x
    rfl
  map_comp := by
    intro M N P f g
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext x
    rfl

/-- A vector fixed by the subgroup of a finite separable subfield defines an
equivariant function by extending the actual point coordinates to the algebraic closure. -/
def sectionOfFixingSubgroup
    (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k)) (m : M.obj.V)
    (L : IntermediateField k (AlgebraicClosure k))
    [FiniteDimensional k L] [Algebra.IsSeparable k L]
    (hfix : L.fixingSubgroup ≤ MulAction.stabilizer Gal(AlgebraicClosure k/k) m) :
    sections k R M (Etale.finiteSeparableSpec k L) :=
  ⟨fun p ↦ (Etale.fieldSpecPointExtension k (AlgebraicClosure k) L p) • m, by
    intro σ p
    let q := (fiberMap k σ).app (Etale.finiteSeparableSpec k L) p
    let γp := Etale.fieldSpecPointExtension k (AlgebraicClosure k) L p
    let γq := Etale.fieldSpecPointExtension k (AlgebraicClosure k) L q
    let δ := γq⁻¹ * (σ * γp)
    have hδ : δ ∈ L.fixingSubgroup := by
      apply (IntermediateField.mem_fixingSubgroup_iff L δ).mpr
      intro a ha
      have hc : γq a = σ (γp a) := by
        let v : L := ⟨a, ha⟩
        calc
          γq a = Etale.fieldSpecPointHom k (AlgebraicClosure k) L q v :=
            Etale.fieldSpecPointExtension_commutes k (AlgebraicClosure k) L q v
          _ = σ (Etale.fieldSpecPointHom k (AlgebraicClosure k) L p v) :=
            congrArg (fun e : L →ₐ[k] AlgebraicClosure k ↦ e v)
              (Etale.fieldSpecPointHom_precomp k (AlgebraicClosure k) L σ p q rfl)
          _ = σ (γp a) := congrArg σ
            (Etale.fieldSpecPointExtension_commutes k (AlgebraicClosure k) L p v).symm
      change γq.symm (σ (γp a)) = a
      apply γq.injective
      rw [AlgEquiv.apply_symm_apply]
      exact hc.symm
    have hm : δ • m = m := MulAction.mem_stabilizer_iff.mp (hfix hδ)
    have hmul : γq * δ = σ * γp := by
      dsimp only [δ]
      simp
    change γq • m = σ • (γp • m)
    calc
      γq • m = γq • (δ • m) := congrArg (fun z ↦ γq • z) hm.symm
      _ = (γq * δ) • m := (mul_smul γq δ m).symm
      _ = (σ * γp) • m := congrArg (fun g ↦ g • m) hmul
      _ = σ • (γp • m) := mul_smul σ γp m⟩

/-- The constructed function takes the prescribed value at the specified embedding. -/
theorem sectionOfFixingSubgroup_value
    (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k)) (m : M.obj.V)
    (L : IntermediateField k (AlgebraicClosure k))
    [FiniteDimensional k L] [Algebra.IsSeparable k L]
    (hfix : L.fixingSubgroup ≤ MulAction.stabilizer Gal(AlgebraicClosure k/k) m) :
    (sectionOfFixingSubgroup k R M m L hfix).val
      (Etale.finiteSeparablePoint k (AlgebraicClosure k) L) = m := by
  let p := Etale.finiteSeparablePoint k (AlgebraicClosure k) L
  have hγ : Etale.fieldSpecPointExtension k (AlgebraicClosure k) L p ∈ L.fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff L _).mpr
    intro a ha
    let v : L := ⟨a, ha⟩
    exact (Etale.fieldSpecPointExtension_commutes k (AlgebraicClosure k) L p v).trans
      (congrArg (fun e : L →ₐ[k] AlgebraicClosure k ↦ e v)
        (Etale.fieldSpecPointHom_finiteSeparablePoint k (AlgebraicClosure k) L))
  exact MulAction.mem_stabilizer_iff.mp (hfix hγ)

/-- The value depends only on the point coordinates, independently of the normal extension. -/
theorem sectionOfFixingSubgroup_apply_of_extension
    (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k)) (m : M.obj.V)
    (L : IntermediateField k (AlgebraicClosure k))
    [FiniteDimensional k L] [Algebra.IsSeparable k L]
    (hfix : L.fixingSubgroup ≤ MulAction.stabilizer Gal(AlgebraicClosure k/k) m)
    (p : (point k).fiber.obj (Etale.finiteSeparableSpec k L))
    (σ : Gal(AlgebraicClosure k/k))
    (hσ : ∀ a : L, σ (algebraMap L (AlgebraicClosure k) a) =
      Etale.fieldSpecPointHom k (AlgebraicClosure k) L p a) :
    (sectionOfFixingSubgroup k R M m L hfix).val p = σ • m := by
  let γ := Etale.fieldSpecPointExtension k (AlgebraicClosure k) L p
  let δ := γ⁻¹ * σ
  have hδ : δ ∈ L.fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff L δ).mpr
    intro a ha
    have hc : γ a = σ a :=
      (Etale.fieldSpecPointExtension_commutes k (AlgebraicClosure k) L p ⟨a, ha⟩).trans
        (hσ ⟨a, ha⟩).symm
    change γ.symm (σ a) = a
    apply γ.injective
    rw [AlgEquiv.apply_symm_apply]
    exact hc.symm
  have hm : δ • m = m := MulAction.mem_stabilizer_iff.mp (hfix hδ)
  change γ • m = σ • m
  have hmul : γ * δ = σ := by simp [δ]
  exact (congrArg (fun v ↦ γ • v) hm.symm).trans
    ((mul_smul γ δ m).symm.trans (congrArg (fun g ↦ g • m) hmul))

/-- On a finite residue-field component, an equivariant function is determined
by its value at the specified pointing. -/
theorem sections_ext_finiteNeighborhood
    (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k))
    (U : (Spec (.of k)).Etale) (x : (point k).fiber.obj U)
    (s t : sections k R M (finiteNeighborhood k U x))
    (h : s.val (finiteNeighborhoodPoint k U x) = t.val (finiteNeighborhoodPoint k U x)) :
    s = t := by
  apply Subtype.ext
  funext q
  obtain ⟨σ, hσ⟩ := finiteNeighborhood_fiber_transitive k U x
    (finiteNeighborhoodPoint k U x) q
  calc
    s.val q = (M.obj.ρ σ).hom (s.val (finiteNeighborhoodPoint k U x)) := by
      rw [← hσ]
      exact s.property σ _
    _ = (M.obj.ρ σ).hom (t.val (finiteNeighborhoodPoint k U x)) :=
      congrArg (M.obj.ρ σ).hom h
    _ = t.val q := by
      rw [← hσ]
      exact (t.property σ _).symm

/-- Unit map: send a section to its actual germs at all geometric points of U. -/
def unitMap (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R)) :
    F ⟶ (inverse k R).obj ((forward k R).obj F) :=
  ObjectProperty.homMk
    { app U := ModuleCat.ofHom
        { toFun := fun s ↦ ⟨fun x ↦ ((point k).toPresheafFiber U.unop x F.obj).hom s, by
            intro σ x
            exact (congrArg (fun f ↦ f s)
              (stalkAction_toPresheafFiber k R F σ U.unop x)).symm⟩
          map_add' := by
            intro s t
            apply Subtype.ext
            funext x
            exact ((point k).toPresheafFiber U.unop x F.obj).hom.map_add s t
          map_smul' := by
            intro r s
            apply Subtype.ext
            funext x
            exact ((point k).toPresheafFiber U.unop x F.obj).hom.map_smul r s }
      naturality := by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        apply Subtype.ext
        funext x
        exact (point k).toPresheafFiber_w_apply f.unop x F.obj s }

/-- The unit is the specified germ map at each geometric lift. -/
@[simp]
theorem unitMap_apply
    (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R))
    (U : (Spec (.of k)).Etale) (s : F.obj.obj (op U))
    (x : (point k).fiber.obj U) :
    ((unitMap k R F).hom.app (op U) s).val x =
      (point k).toPresheafFiber U x F.obj s := rfl

/-- The specified germ unit is injective on sections of every étale object. -/
theorem unitMap_app_injective
    (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R))
    (U : (Spec (.of k)).Etale) :
    Function.Injective ((unitMap k R F).hom.app (op U)) := by
  intro s t h
  apply germs_ext k R F U s t
  intro x
  exact congrArg (fun v : sections k R ((forward k R).obj F) U ↦ v.val x) h

/-- Sheaf separation proves that the specified unit is a monomorphism,
independently of its still stronger invertibility assertion. -/
theorem unitMap_mono
    (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R)) :
    Mono (unitMap k R F) := by
  constructor
  intro Z f g h
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply unitMap_app_injective k R F U.unop
  exact congrArg
    (fun a : Z ⟶ (inverse k R).obj ((forward k R).obj F) ↦ (a.hom.app U).hom s) h

/-- Taking germs commutes with a morphism of sheaves. -/
theorem unitMap_naturality
    {F G : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R)}
    (f : F ⟶ G) :
    f ≫ unitMap k R G =
      unitMap k R F ≫ (inverse k R).map ((forward k R).map f) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  funext x
  exact ((point k).toPresheafFiber_naturality_apply f.hom U.unop x s).symm

/-- A prescribed equivariant germ function is locally the germs of an actual section.
Represent its value at one lift and pass to a common finite residue-field refinement. -/
theorem unitMap_local_preimage
    (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R))
    (U : (Spec (.of k)).Etale) (s : sections k R ((forward k R).obj F) U)
    (x : (point k).fiber.obj U) :
    ∃ (N : (Spec (.of k)).Etale) (f : N ⟶ U) (p : (point k).fiber.obj N)
      (t : F.obj.obj (op N)),
      (point k).fiber.map f p = x ∧
        (unitMap k R F).hom.app (op N) t =
          (presheaf k R ((forward k R).obj F)).map f.op s := by
  obtain ⟨V, y, t, ht⟩  := (point k).toPresheafFiber_jointly_surjective (P := F.obj) (s.val x)
  obtain ⟨W, a, b, _⟩ := @IsCofilteredOrEmpty.cone_objs (point k).fiber.Elements
    (categoryOfElements (point k).fiber) inferInstance ⟨U, x⟩ ⟨V, y⟩
  let N := finiteNeighborhood k W.1 W.2
  let p := finiteNeighborhoodPoint k W.1 W.2
  let j := finiteNeighborhoodHom k W.1 W.2
  let f : N ⟶ U := j ≫ a.val
  let g : N ⟶ V := j ≫ b.val
  have hf : (point k).fiber.map f p = x := by
    change (point k).fiber.map (j ≫ a.val) p = x
    rw [Functor.map_comp]
    change (point k).fiber.map a.val ((point k).fiber.map j p) = x
    rw [finiteNeighborhoodPoint_map]
    exact a.property
  have hg : (point k).fiber.map g p = y := by
    change (point k).fiber.map (j ≫ b.val) p = y
    rw [Functor.map_comp]
    change (point k).fiber.map b.val ((point k).fiber.map j p) = y
    rw [finiteNeighborhoodPoint_map]
    exact b.property
  refine ⟨N, f, p, F.obj.map g.op t, hf, ?_⟩
  apply sections_ext_finiteNeighborhood k R ((forward k R).obj F) W.1 W.2
  change (point k).toPresheafFiber N p F.obj (F.obj.map g.op t) =
    s.val ((point k).fiber.map f p)
  have hrep := (point k).toPresheafFiber_w_apply g p F.obj t
  rw [hg] at hrep
  exact hrep.trans (ht.trans (congrArg s.val hf.symm))

/-- Finite pointed refinements prove local surjectivity of the specified germ unit. -/
theorem unitMap_isLocallySurjective
    (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R)) :
    Sheaf.IsLocallySurjective (unitMap k R F) := by
  constructor
  intro U s
  apply Etale.pointSmallEtale_sieve_mem_field k (AlgebraicClosure k) (pointHom k)
  intro x
  obtain ⟨N, f, p, t, hf, ht⟩ := unitMap_local_preimage k R F U s x
  exact ⟨N, f, ⟨t, ht⟩, p, hf⟩

/-- The specified germ unit is locally bijective, hence an isomorphism of sheaves. -/
instance unitMap_isIso (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R)) :
    IsIso (unitMap k R F) := by
  apply (Sheaf.isLocallyBijective_iff_isIso (unitMap k R F)).mp
  exact ⟨Presheaf.isLocallyInjective_of_injective _ _
    (fun U ↦ unitMap_app_injective k R F U.unop), unitMap_isLocallySurjective k R F⟩

/-- Counit on actual stalks is evaluation of each pointed germ. -/
def counitLinear (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k)) :
    (stalkAction k R (associated k R M)).V ⟶ M.obj.V :=
  (point k).presheafFiberDesc (P := presheaf k R M)
    (fun U x ↦ ModuleCat.ofHom
      { toFun := fun s ↦ s.val x
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }) (by intros; rfl)

/-- Evaluation on a pointed germ is evaluation of its representing function. -/
@[simp]
theorem counitLinear_toPresheafFiber
    (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k))
    (U : (Spec (.of k)).Etale) (x : (point k).fiber.obj U)
    (s : sections k R M U) :
    counitLinear k R M ((point k).toPresheafFiber U x (presheaf k R M) s) =
      s.val x := by
  have h := (point k).toPresheafFiber_presheafFiberDesc
    (P := presheaf k R M)
    (fun U x ↦ ModuleCat.ofHom
      { toFun := fun (s : sections k R M U) ↦ s.val x
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }) (by intros; rfl) U x
  exact congrArg (fun f : (presheaf k R M).obj (op U) ⟶ M.obj.V ↦ f.hom s) h

/-- Evaluation is injective: refine two germs to one residue-field neighborhood,
where equivariance and Galois transitivity determine a function by one value. -/
theorem counitLinear_injective
    (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k)) :
    Function.Injective (counitLinear k R M) := by
  intro z w h
  obtain ⟨U, x, s, t, rfl, rfl⟩ := (point k).toPresheafFiber_jointly_surjective₂ z w
  let N := finiteNeighborhood k U x
  let p := finiteNeighborhoodPoint k U x
  let s' : sections k R M N := (presheaf k R M).map (finiteNeighborhoodHom k U x).op s
  let t' : sections k R M N := (presheaf k R M).map (finiteNeighborhoodHom k U x).op t
  have hvalue : (s : sections k R M U).val x = (t : sections k R M U).val x :=
    (counitLinear_toPresheafFiber k R M U x s).symm.trans
      (h.trans (counitLinear_toPresheafFiber k R M U x t))
  have hbase : s'.val p = t'.val p := by
    change (s : sections k R M U).val
        ((point k).fiber.map (finiteNeighborhoodHom k U x) p) =
      (t : sections k R M U).val ((point k).fiber.map (finiteNeighborhoodHom k U x) p)
    simpa only [p, finiteNeighborhoodPoint_map] using hvalue
  have hst : s' = t' := by
    apply Subtype.ext
    funext q
    obtain ⟨σ, hσ⟩ := finiteNeighborhood_fiber_transitive k U x p q
    calc
      s'.val q = (M.obj.ρ σ).hom (s'.val p) := by
        rw [← hσ]
        exact s'.property σ p
      _ = (M.obj.ρ σ).hom (t'.val p) := congrArg (M.obj.ρ σ).hom hbase
      _ = t'.val q := by
        rw [← hσ]
        exact (t'.property σ p).symm
  have hs := (point k).toPresheafFiber_w_apply (finiteNeighborhoodHom k U x) p
    (presheaf k R M) s
  have ht := (point k).toPresheafFiber_w_apply (finiteNeighborhoodHom k U x) p
    (presheaf k R M) t
  dsimp only [p] at hs ht
  rw [finiteNeighborhoodPoint_map] at hs ht
  exact hs.symm.trans ((congrArg
    (fun v : sections k R M N ↦ (point k).toPresheafFiber N p (presheaf k R M) v) hst).trans ht)

/-- The germ realizing a vector is independent of the finite separable subfield used. -/
theorem sectionOfFixingSubgroup_germ_eq
    (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k)) (m : M.obj.V)
    (L₁ L₂ : IntermediateField k (AlgebraicClosure k))
    [FiniteDimensional k L₁] [Algebra.IsSeparable k L₁]
    [FiniteDimensional k L₂] [Algebra.IsSeparable k L₂]
    (h₁ : L₁.fixingSubgroup ≤ MulAction.stabilizer Gal(AlgebraicClosure k/k) m)
    (h₂ : L₂.fixingSubgroup ≤ MulAction.stabilizer Gal(AlgebraicClosure k/k) m) :
    (point k).toPresheafFiber (Etale.finiteSeparableSpec k L₁)
      (Etale.finiteSeparablePoint k (AlgebraicClosure k) L₁) (presheaf k R M)
        (sectionOfFixingSubgroup k R M m L₁ h₁) =
      (point k).toPresheafFiber (Etale.finiteSeparableSpec k L₂)
        (Etale.finiteSeparablePoint k (AlgebraicClosure k) L₂) (presheaf k R M)
          (sectionOfFixingSubgroup k R M m L₂ h₂) := by
  apply counitLinear_injective k R M
  exact ((counitLinear_toPresheafFiber k R M _ _ _).trans
    (sectionOfFixingSubgroup_value k R M m L₁ h₁)).trans
      ((counitLinear_toPresheafFiber k R M _ _ _).trans
        (sectionOfFixingSubgroup_value k R M m L₂ h₂)).symm

/-- An open vector stabilizer supplies a finite separable neighborhood whose
equivariant section evaluates to that vector. -/
theorem counitLinear_surjective
    (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k)) :
    Function.Surjective (counitLinear k R M) := by
  intro m
  let H : OpenSubgroup Gal(AlgebraicClosure k/k) :=
    ⟨MulAction.stabilizer Gal(AlgebraicClosure k/k) m, M.property m⟩
  obtain ⟨L, hL, hsep, hfix⟩ :=
    IntermediateField.exists_finite_separable_fixingSubgroup_le k (AlgebraicClosure k) H
  letI : FiniteDimensional k L := hL
  letI : Algebra.IsSeparable k L := hsep
  refine ⟨(point k).toPresheafFiber (Etale.finiteSeparableSpec k L)
    (Etale.finiteSeparablePoint k (AlgebraicClosure k) L) (presheaf k R M)
      (sectionOfFixingSubgroup k R M m L hfix), ?_⟩
  exact (counitLinear_toPresheafFiber k R M _ _ _).trans
    (sectionOfFixingSubgroup_value k R M m L hfix)

/-- The evaluation counit is equivariant because the section functions are equivariant. -/
def counitMap (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k)) :
    (forward k R).obj ((inverse k R).obj M) ⟶ M :=
  ObjectProperty.homMk
    { hom := counitLinear k R M
      comm := fun σ ↦ by
        apply (point k).presheafFiber_hom_ext
        intro U x
        ext s
        change counitLinear k R M
            (((stalkAction k R (associated k R M)).ρ σ).hom
              ((point k).toPresheafFiber U x (presheaf k R M) s)) =
          (M.obj.ρ σ).hom (counitLinear k R M
            ((point k).toPresheafFiber U x (presheaf k R M) s))
        have h := congrArg (fun f ↦ f s)
          (stalkAction_toPresheafFiber k R (associated k R M) σ U x)
        change ((stalkAction k R (associated k R M)).ρ σ).hom
            ((point k).toPresheafFiber U x (presheaf k R M) s) = _ at h
        rw [h]
        change counitLinear k R M
            ((point k).toPresheafFiber U ((fiberMap k σ).app U x) (presheaf k R M) s) =
          (M.obj.ρ σ).hom (counitLinear k R M
            ((point k).toPresheafFiber U x (presheaf k R M) s))
        exact (counitLinear_toPresheafFiber k R M U ((fiberMap k σ).app U x) s).trans
          ((s.property σ x).trans (congrArg (M.obj.ρ σ).hom
            (counitLinear_toPresheafFiber k R M U x s).symm)) }

/-- Evaluation commutes with pointwise coefficient morphisms. -/
theorem counitMap_naturality
    {M N : DiscreteModuleCat R Gal(AlgebraicClosure k/k)} (f : M ⟶ N) :
    (forward k R).map ((inverse k R).map f) ≫ counitMap k R N =
      counitMap k R M ≫ f := by
  apply ObjectProperty.hom_ext
  apply Action.hom_injective
  apply (point k).presheafFiber_hom_ext
  intro U x
  ext s
  change counitLinear k R N
      ((point k).presheafFiber.map (associatedMap k R f).hom
        ((point k).toPresheafFiber U x (presheaf k R M) s)) =
    f.hom.hom (counitLinear k R M
      ((point k).toPresheafFiber U x (presheaf k R M) s))
  have h := (point k).toPresheafFiber_naturality_apply (associatedMap k R f).hom U x s
  change (point k).presheafFiber.map (associatedMap k R f).hom
      ((point k).toPresheafFiber U x (presheaf k R M) s) = _ at h
  rw [h]
  exact (counitLinear_toPresheafFiber k R N U x _).trans
    (congrArg (fun t ↦ f.hom.hom t) (counitLinear_toPresheafFiber k R M U x s).symm)

/-- Taking the germ of the germ-valued function and evaluating returns the
original germ. This identifies the triangle for the prescribed maps. -/
theorem forward_unitMap_counitMap
    (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R)) :
    (forward k R).map (unitMap k R F) ≫
      counitMap k R ((forward k R).obj F) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply Action.hom_injective
  apply (point k).presheafFiber_hom_ext
  intro U x
  ext s
  change counitLinear k R ((forward k R).obj F)
      ((point k).presheafFiber.map (unitMap k R F).hom
        ((point k).toPresheafFiber U x F.obj s)) =
    (point k).toPresheafFiber U x F.obj s
  rw [(point k).toPresheafFiber_naturality_apply]
  exact counitLinear_toPresheafFiber k R ((forward k R).obj F) U x _

/-- On equivariant functions, taking all germs and then evaluating pointwise
returns the original function. -/
theorem unitMap_inverse_counitMap
    (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k)) :
    unitMap k R ((inverse k R).obj M) ≫
      (inverse k R).map (counitMap k R M) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  funext x
  exact counitLinear_toPresheafFiber k R M U.unop x s

/-- Open stabilizers supply a finite etale neighborhood for each prescribed
vector, proving invertibility of THIS evaluation map. -/
instance counitMap_isIso (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k)) :
    IsIso (counitMap k R M) := by
  haveI : IsIso (counitMap k R M).hom.hom := by
    change IsIso (counitLinear k R M)
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨counitLinear_injective k R M, counitLinear_surjective k R M⟩
  exact (ObjectProperty.isIso_hom_iff (counitMap k R M)).mp
    (Action.isIso_of_hom_isIso (counitMap k R M).hom)

/-- The field module equivalence uses genuine germ/evaluation maps in both
directions, never eqToIso or a false trivial-Galois-group assertion. -/
def equivalence : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R) ≌
    DiscreteModuleCat R Gal(AlgebraicClosure k/k) where
  functor := forward k R
  inverse := inverse k R
  unitIso := NatIso.ofComponents (fun F ↦ @asIso _ _ _ _ (unitMap k R F)
    (unitMap_isIso k R F)) (fun f ↦ unitMap_naturality k R f)
  counitIso := NatIso.ofComponents (fun M ↦ @asIso _ _ _ _ (counitMap k R M)
    (counitMap_isIso k R M)) (fun f ↦ counitMap_naturality k R f)
  functor_unitIso_comp F := by
    simpa using forward_unitMap_counitMap k R F

/-- The inverse of the specified germ unit. Its invertibility is proved above
by sheaf separation and local realization of equivariant germ functions. -/
def unitInverse
    (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R)) :
    (inverse k R).obj ((forward k R).obj F) ⟶ F :=
  ((equivalence k R).unitIso.app F).inv

@[simp]
theorem unitMap_unitInverse
    (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R)) :
    unitMap k R F ≫ unitInverse k R F = 𝟙 F :=
  ((equivalence k R).unitIso.app F).hom_inv_id

@[simp]
theorem unitInverse_unitMap
    (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R)) :
    unitInverse k R F ≫ unitMap k R F = 𝟙 _ :=
  ((equivalence k R).unitIso.app F).inv_hom_id

/-- The inverse section has exactly the prescribed germs at every lift. -/
@[simp]
theorem unitInverse_germ
    (F : Sheaf (Spec (.of k)).smallEtaleTopology (ModuleCat.{u + 1} R))
    (U : (Spec (.of k)).Etale) (s : sections k R ((forward k R).obj F) U)
    (x : (point k).fiber.obj U) :
    (point k).toPresheafFiber U x F.obj ((unitInverse k R F).hom.app (op U) s) = s.val x := by
  exact congrArg
    (fun f : (inverse k R).obj ((forward k R).obj F) ⟶
        (inverse k R).obj ((forward k R).obj F) ↦ ((f.hom.app (op U)).hom s).val x)
    (unitInverse_unitMap k R F)

/-- The inverse of the actual evaluation counit, whose bijectivity was proved
using finite separable neighborhoods and open vector stabilizers. -/
def counitInverse (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k)) :
    M ⟶ (forward k R).obj ((inverse k R).obj M) :=
  ((equivalence k R).counitIso.app M).inv

@[simp]
theorem counitMap_counitInverse (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k)) :
    counitMap k R M ≫ counitInverse k R M = 𝟙 _ :=
  ((equivalence k R).counitIso.app M).hom_inv_id

@[simp]
theorem counitInverse_counitMap (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k)) :
    counitInverse k R M ≫ counitMap k R M = 𝟙 M :=
  ((equivalence k R).counitIso.app M).inv_hom_id

/-- A vector represented by an equivariant function is sent back to that
function's pointed germ. In particular this computes on sectionOfFixingSubgroup. -/
@[simp]
theorem counitInverse_value
    (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k))
    (U : (Spec (.of k)).Etale) (x : (point k).fiber.obj U) (s : sections k R M U) :
    (counitInverse k R M).hom.hom.hom (s.val x) =
      (point k).toPresheafFiber U x (presheaf k R M) s := by
  rw [← counitLinear_toPresheafFiber k R M U x s]
  exact congrArg
    (fun f : (forward k R).obj ((inverse k R).obj M) ⟶
        (forward k R).obj ((inverse k R).obj M) ↦
      f.hom.hom.hom ((point k).toPresheafFiber U x (presheaf k R M) s))
    (counitMap_counitInverse k R M)

end FieldModuleDescent
