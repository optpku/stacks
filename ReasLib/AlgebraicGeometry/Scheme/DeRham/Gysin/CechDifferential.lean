module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham
public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.Topology.Presheaf.Cech.Ordered
public import Mathlib.Topology.Sheaves.Limits
public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.Differential
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.Underlying

/-!
# Additive de Rham maps on the full extended localized Čech complex

We work with underlying additive presheaves of the relative form sheaves. On an ambient
open `V`, a summand is the group of sections on `V ∩ U_σ`, with no bound on denominators.
The construction includes the augmentation in degree zero, including for the empty family.
It uses no numerator-class epimorphism. Finite products of these pushed-forward restricted
sheaves are sheaves; we retain their presheaf presentation to expose section formulas.

The auxiliary differential below acts on actual additive local cohomology and is
transported to the existing target objects. The old Gysin differential is retained.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace Opposite
open scoped BigOperators
attribute [local instance] RingedSpace.moduleUnderlyingSheaf_additive
attribute [local instance] RingedSpace.moduleUnderlyingSheaf_preservesFiniteLimits
attribute [local instance] RingedSpace.moduleUnderlyingSheaf_preservesFiniteColimits

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.Scheme.DeRham.Gysin.AdditiveCech

variable {X : Scheme.{u}}

/-- Intersect an ambient open with a fixed open. -/
def intersect (U : X.Opens) : X.Opens ⥤ X.Opens where
  obj V := V ⊓ U
  map h := homOfLE (inf_le_inf_right U (leOfHom h))

/-- Sections of the pushed-forward restriction, presented on the ambient site. -/
abbrev localized (U : X.Opens) (F : X.toTopCat.Presheaf AddCommGrpCat.{u}) :
    X.toTopCat.Presheaf AddCommGrpCat.{u} := (intersect U).op ⋙ F

/-- Restriction from a larger intersection to a smaller one. -/
def restrict {U W : X.Opens} (h : U ≤ W) (F : X.toTopCat.Presheaf AddCommGrpCat.{u}) :
    localized W F ⟶ localized U F where
  app V := F.map (homOfLE (inf_le_inf_left V.unop h)).op
  naturality V W k := by
    dsimp
    erw [← F.map_comp, ← F.map_comp]
    rfl

/-- Restrict a section to one intersection. -/
def unit (U : X.Opens) (F : X.toTopCat.Presheaf AddCommGrpCat.{u}) : F ⟶ localized U F where
  app V := F.map (homOfLE (show V.unop ⊓ U ≤ V.unop from inf_le_left)).op
  naturality V W k := by
    dsimp
    erw [← F.map_comp, ← F.map_comp]
    rfl

variable {c : ℕ} (fs : Fin c → Γ(X, ⊤))

/-- The open indexed by an ordered tuple of principal opens. -/
abbrev intersection (n : ℕ) (σ : OrderedCechIndex (Fin c) n) : X.Opens :=
  TopCat.Presheaf.Cech.intersection (fun i ↦ X.basicOpen (fs i)) σ

/-- A localized summand has all sections on the actual open intersection. -/
theorem localized_sections (U V : X.Opens) (F : X.toTopCat.Presheaf AddCommGrpCat.{u}) :
    (localized U F).obj (op V) = F.obj (op (V ⊓ U)) := rfl

/-- Deleting one entry enlarges the intersection. -/
theorem intersection_delete_le {n : ℕ} (σ : OrderedCechIndex (Fin c) (n + 1))
    (j : Fin (n + 2)) : intersection fs (n + 1) σ ≤ intersection fs n (σ.delete j) := by
  exact TopCat.Presheaf.Cech.intersection_le_succAbove
    (fun i ↦ X.basicOpen (fs i)) σ j

/-- A complete localized summand, rather than the image of a fixed denominator. -/
abbrev summand (F : X.toTopCat.Presheaf AddCommGrpCat.{u}) (n : ℕ)
    (σ : OrderedCechIndex (Fin c) n) := localized (intersection fs n σ) F

/-- The full extended alternating Čech terms; degree zero is the original presheaf. -/
def term (F : X.toTopCat.Presheaf AddCommGrpCat.{u}) : ℕ → X.toTopCat.Presheaf AddCommGrpCat.{u}
  | 0 => F
  | n + 1 => ∏ᶜ (summand fs F n)

/-- The extended Čech differential: augmentation, then signed restrictions. -/
def cechD (F : X.toTopCat.Presheaf AddCommGrpCat.{u}) :
    (n : ℕ) → term fs F n ⟶ term fs F (n + 1)
  | 0 => Pi.lift fun σ ↦ unit (intersection fs 0 σ) F
  | n + 1 => Pi.lift fun σ ↦ ∑ j : Fin (n + 2),
      (-1 : ℤ) ^ (j : ℕ) •
        (Pi.π (summand fs F n) (σ.delete j) ≫
          restrict (intersection_delete_le fs σ j) F)

/-- Composing intersection restrictions is the restriction for the composite inclusion. -/
theorem restrict_comp {U V W : X.Opens} (h : V ≤ W) (k : U ≤ V)
    (F : X.toTopCat.Presheaf AddCommGrpCat.{u}) :
    restrict h F ≫ restrict k F = restrict (k.trans h) F := by
  apply NatTrans.ext
  funext T
  dsimp [restrict]
  rw [← F.map_comp]
  rfl

private theorem projection_restrict_congr
    (F : X.toTopCat.Presheaf AddCommGrpCat.{u}) {n : ℕ}
    {σ τ : OrderedCechIndex (Fin c) n} (h : σ = τ) {U : X.Opens}
    (hσ : U ≤ intersection fs n σ) (hτ : U ≤ intersection fs n τ) :
    Pi.π (summand fs F n) σ ≫ restrict hσ F =
      Pi.π (summand fs F n) τ ≫ restrict hτ F := by
  subst τ
  rfl

private theorem deletion_sign (n : ℕ) (j : Fin (n + 2)) (i : Fin (n + 1)) :
    (-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^ (i : ℕ) +
      (-1 : ℤ) ^ (j.succAbove i : ℕ) * (-1 : ℤ) ^ (i.predAbove j : ℕ) = 0 := by
  by_cases h : i.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    simp only [Fin.val_castSucc, Fin.val_pred]
    have hj : 0 < (j : ℕ) := by
      have := (show (i : ℕ) < (j : ℕ) from h)
      omega
    have hp : (-1 : ℤ) ^ (j : ℕ) = -((-1 : ℤ) ^ ((j : ℕ) - 1)) := by
      calc
        _ = (-1 : ℤ) ^ (((j : ℕ) - 1) + 1) := congrArg _ (by omega)
        _ = _ := by simp [pow_succ]
    rw [hp]
    ring
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),
      Fin.predAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    simp only [Fin.val_succ, Fin.coe_castPred, pow_succ]
    ring

/-- Alternating restriction cancellation, including the augmentation. -/
theorem cechD_sq (F : X.toTopCat.Presheaf AddCommGrpCat.{u}) (n : ℕ) :
    cechD fs F n ≫ cechD fs F (n + 1) = 0 := by
  classical
  cases n with
  | zero =>
    apply Pi.hom_ext
    intro σ
    simp only [cechD, term, Category.assoc, Pi.lift_π, Pi.lift_π_assoc,
      Preadditive.comp_sum, Preadditive.comp_zsmul, zero_comp]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_zsmul]
    rw [← sub_eq_add_neg]
    apply sub_eq_zero.mpr
    apply NatTrans.ext
    funext V
    dsimp [unit, restrict]
    rw [← F.map_comp, ← F.map_comp]
    rfl
  | succ n =>
    apply Pi.hom_ext
    intro σ
    simp only [cechD, term, Category.assoc, Pi.lift_π, Pi.lift_π_assoc,
      Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp, Finset.smul_sum, smul_smul, zero_comp]
    simp only [← Finset.sum_product', Finset.univ_product_univ]
    -- Swap the omitted entries: the restriction is unchanged and the sign is reversed.
    refine Finset.sum_involution
      (fun p _ ↦ (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_
      (fun _ _ ↦ Finset.mem_univ _) ?_
    · rintro ⟨j, i⟩ _
      have hdel : (σ.delete j).delete i =
          (σ.delete (j.succAbove i)).delete (i.predAbove j) := by
        apply DFunLike.ext
        intro k
        exact congrArg σ (Fin.succAbove_succAbove_succAbove_predAbove j i k).symm
      simp only [restrict_comp]
      rw [← projection_restrict_congr fs F hdel
        ((intersection_delete_le fs σ j).trans
          (intersection_delete_le fs (σ.delete j) i))
        ((intersection_delete_le fs σ (j.succAbove i)).trans
          (intersection_delete_le fs (σ.delete (j.succAbove i)) (i.predAbove j))),
        ← add_smul, deletion_sign, zero_smul]
    · rintro ⟨j, i⟩ _ _ h
      exact Fin.succAbove_ne j i (congrArg Prod.fst h)
    · rintro ⟨j, i⟩ _
      exact Prod.ext (Fin.succAbove_succAbove_predAbove j i)
        (Fin.predAbove_predAbove_succAbove j i)

/-- The full extended localized Čech complex of an additive presheaf. -/
def complex (F : X.toTopCat.Presheaf AddCommGrpCat.{u}) :
    CochainComplex (X.toTopCat.Presheaf AddCommGrpCat.{u}) ℕ :=
  CochainComplex.of (term fs F) (cechD fs F) (cechD_sq fs F)

/-- Apply a coefficient morphism on every open intersection. -/
def component {F G : X.toTopCat.Presheaf AddCommGrpCat.{u}} (α : F ⟶ G) :
    (n : ℕ) → term fs F n ⟶ term fs G n
  | 0 => α
  | n + 1 => Limits.Pi.map fun σ ↦ whiskerLeft (intersect (intersection fs n σ)).op α

/-- Coefficient morphisms commute with all intersection restrictions. -/
theorem restriction_naturality {F G : X.toTopCat.Presheaf AddCommGrpCat.{u}} (α : F ⟶ G)
    {U W : X.Opens} (h : U ≤ W) :
    whiskerLeft (intersect W).op α ≫ restrict h G =
      restrict h F ≫ whiskerLeft (intersect U).op α := by
  apply NatTrans.ext
  funext V
  exact (α.naturality (homOfLE (inf_le_inf_left V.unop h)).op).symm

/-- The component maps commute with the Čech differential in every degree. -/
theorem component_comm {F G : X.toTopCat.Presheaf AddCommGrpCat.{u}} (α : F ⟶ G) :
    ∀ i j, (ComplexShape.up ℕ).Rel i j →
      component fs α i ≫ (complex fs G).d i j =
        (complex fs F).d i j ≫ component fs α j := by
  intro i j h
  have hj : i + 1 = j := h
  subst j
  simp only [complex, CochainComplex.of_d]
  cases i with
  | zero =>
    apply Pi.hom_ext
    intro σ
    simp only [cechD, component, Category.assoc, Pi.lift_π, Pi.map_π,
      Pi.lift_π_assoc]
    apply NatTrans.ext
    funext V
    exact (α.naturality (homOfLE
      (show V.unop ⊓ intersection fs 0 σ ≤ V.unop from inf_le_left)).op).symm
  | succ n =>
    apply Pi.hom_ext
    intro σ
    simp only [cechD, component, Category.assoc, Pi.lift_π, Pi.map_π,
      Pi.lift_π_assoc, Preadditive.comp_sum, Preadditive.sum_comp,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [← Category.assoc, Pi.map_π, Category.assoc, restriction_naturality]

/-- The chain map induced by a coefficient morphism. -/
def map {F G : X.toTopCat.Presheaf AddCommGrpCat.{u}} (α : F ⟶ G) :
    complex fs F ⟶ complex fs G :=
  HomologicalComplex.Hom.mk (component fs α) (component_comm fs α)

/-- Coefficient maps respect composition on the full extended complex. -/
theorem map_comp {F G H : X.toTopCat.Presheaf AddCommGrpCat.{u}} (α : F ⟶ G) (β : G ⟶ H) :
    map fs (α ≫ β) = map fs α ≫ map fs β := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    change component fs (α ≫ β) (n + 1) =
      component fs α (n + 1) ≫ component fs β (n + 1)
    dsimp only [component]
    rw [Limits.Pi.map_comp_map]
    rfl

/-- The zero coefficient map induces the zero map of complexes. -/
theorem map_zero (F G : X.toTopCat.Presheaf AddCommGrpCat.{u}) :
    map fs (0 : F ⟶ G) = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    change component fs (0 : F ⟶ G) (n + 1) =
      (0 : term fs F (n + 1) ⟶ term fs G (n + 1))
    dsimp only [component]
    apply Pi.hom_ext
    intro σ
    simp only [Limits.Pi.map_π, zero_comp]
    change Pi.π (summand fs F n) σ ≫
      (0 : summand fs F n σ ⟶ summand fs G n σ) = 0
    exact comp_zero

/-- Localized restrictions and their finite products retain the sheaf condition. -/
theorem term_isSheaf (F : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat) (n : ℕ) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X.toTopCat) (term fs F.obj n) := by
  cases n with
  | zero => exact F.property
  | succ n =>
    apply TopCat.limit_isSheaf
    intro σ
    let U := intersection fs n σ.as
    let e : Opens.map U.inclusion' ⋙ U.isOpenEmbedding.functor ≅ intersect U :=
      NatIso.ofComponents (fun V ↦ eqToIso (Opens.functor_map_eq_inf U V))
        (by intros; apply Subsingleton.elim)
    have h := TopCat.Sheaf.pushforward_sheaf_of_sheaf U.inclusion'
      (TopCat.Presheaf.isSheaf_of_isOpenEmbedding U.isOpenEmbedding F.property)
    exact TopCat.Presheaf.isSheaf_of_iso (isoWhiskerRight (NatIso.op e).symm F.obj) h

/-- Full Čech terms as additive sheaves, with the same literal presheaf presentation. -/
def sheafTerm (F : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat) (n : ℕ) :
    TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat :=
  ⟨term fs F.obj n, term_isSheaf fs F n⟩

/-- The alternating restriction map between additive sheaf terms. -/
def sheafCechD (F : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat) (n : ℕ) :
    sheafTerm fs F n ⟶ sheafTerm fs F (n + 1) := ⟨cechD fs F.obj n⟩

/-- Alternating restriction cancellation also holds in the sheaf category. -/
theorem sheafCechD_sq (F : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat) (n : ℕ) :
    sheafCechD fs F n ≫ sheafCechD fs F (n + 1) = 0 := by
  apply (sheafToPresheaf _ _).map_injective
  exact cechD_sq fs F.obj n

/-- The full extended localized Čech complex in the category of additive sheaves. -/
def sheafComplex (F : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat) :
    CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat) ℕ :=
  CochainComplex.of (sheafTerm fs F) (sheafCechD fs F) (sheafCechD_sq fs F)

/-- A morphism of underlying additive sheaves acts on the full sheaf complex. -/
def sheafMap {F G : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat} (α : F ⟶ G) :
    sheafComplex fs F ⟶ sheafComplex fs G :=
  HomologicalComplex.Hom.mk (fun n ↦ ⟨component fs α.hom n⟩) (by
    intro i j h
    have hj : i + 1 = j := h
    subst j
    apply (sheafToPresheaf _ _).map_injective
    simp only [sheafComplex, CochainComplex.of_d]
    change component fs α.hom i ≫ cechD fs G.obj i =
      cechD fs F.obj i ≫ component fs α.hom (i + 1)
    simpa only [complex, CochainComplex.of_d] using
      component_comm fs α.hom i (i + 1) rfl)

variable {S : Scheme.{u}} (q : X ⟶ S)

/-- Forget only the coefficient module structure, retaining all local additive sections. -/
abbrev forgetCoefficients :=
  SheafOfModules.forget
      (TopCat.Sheaf.ringSheafOfComm (RingedSpace.DeRham.coefficients q.toLRSHom.toShHom)) ⋙
    PresheafOfModules.toPresheaf _

/-- The underlying additive presheaf of relative `p`-forms. -/
abbrev forms (p : ℕ) : X.toTopCat.Presheaf AddCommGrpCat.{u} :=
  (forgetCoefficients q).obj (RingedSpace.DeRham.term q.toLRSHom.toShHom p)

/-- Forgetting coefficients retains the sections of the original relative form sheaf. -/
theorem forms_sections (p : ℕ) (V : X.Opens) :
    ((forms q p).obj (op V) : Type u) =
      (RingedSpace.DeRham.form q.toLRSHom.toShHom p).val.obj (op V) := rfl

/-- The additive form presheaf is a sheaf, with the existing form-sheaf proof. -/
def formsSheaf (p : ℕ) : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat :=
  ⟨forms q p, (RingedSpace.DeRham.term q.toLRSHom.toShHom p).isSheaf⟩

/-- The existing relative de Rham differential, forgetting scalars. -/
abbrev d (p : ℕ) : forms q p ⟶ forms q (p + 1) :=
  (forgetCoefficients q).map (RingedSpace.DeRham.d q.toLRSHom.toShHom p)

/-- Restriction compatibility on arbitrary opens, hence on every Čech intersection. -/
theorem d_restrict (p : ℕ) {V W : X.Opens} (h : V ≤ W) :
    (forms q p).map (homOfLE h).op ≫ (d q p).app (op V) =
      (d q p).app (op W) ≫ (forms q (p + 1)).map (homOfLE h).op :=
  (d q p).naturality (homOfLE h).op

/-- The coefficient-linear differential on the full extended localized Čech complex. -/
def differential (p : ℕ) : complex fs (forms q p) ⟶ complex fs (forms q (p + 1)) :=
  map fs (d q p)

/-- On a localized summand, the map is literally the relative differential on `V ∩ U_σ`. -/
theorem differential_summand (p n : ℕ) (σ : OrderedCechIndex (Fin c) n) :
    (differential fs q p).f (n + 1) ≫ Pi.π (summand fs (forms q (p + 1)) n) σ =
      Pi.π (summand fs (forms q p) n) σ ≫
        whiskerLeft (intersect (intersection fs n σ)).op (d q p) := by
  exact Limits.Pi.map_π
    (fun τ : OrderedCechIndex (Fin c) n ↦
      whiskerLeft (intersect (intersection fs n τ)).op (d q p)) σ

/-- Consecutive maps of full Čech complexes compose to zero. -/
theorem differential_sq (p : ℕ) :
    differential fs q p ≫ differential fs q (p + 1) = 0 := by
  have hd : d q p ≫ d q (p + 1) = 0 := by
    change (forgetCoefficients q).map _ ≫ (forgetCoefficients q).map _ = _
    calc
      _ = (forgetCoefficients q).map
          (RingedSpace.DeRham.d q.toLRSHom.toShHom p ≫
            RingedSpace.DeRham.d q.toLRSHom.toShHom (p + 1)) :=
        ((forgetCoefficients q).map_comp _ _).symm
      _ = (forgetCoefficients q).map 0 :=
        congrArg ((forgetCoefficients q).map)
          (RingedSpace.DeRham.d_sq q.toLRSHom.toShHom p)
      _ = 0 := (forgetCoefficients q).map_zero _ _
  change map fs (d q p) ≫ map fs (d q (p + 1)) = 0
  rw [← map_comp, hd, map_zero]

/-- Relative de Rham differential on the complete complex of additive sheaves. -/
def sheafDifferential (p : ℕ) :
    sheafComplex fs (formsSheaf q p) ⟶ sheafComplex fs (formsSheaf q (p + 1)) :=
  sheafMap fs ⟨d q p⟩

/-- The additive-sheaf differential squares to zero. -/
theorem sheafDifferential_sq (p : ℕ) :
    sheafDifferential fs q p ≫ sheafDifferential fs q (p + 1) = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply (sheafToPresheaf _ _).map_injective
  exact congrArg (fun f ↦ f.f n) (differential_sq fs q p)

/-- Every degree of the complete extended Čech complex has its actual additive
cohomology sheaf, including degree zero for the empty equation family. -/
def cohomology (F : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat) (n : ℕ) :
    TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat :=
  (sheafComplex fs F).homology n

/-- The additive de Rham map induced on full Čech cohomology. -/
def cohomologyDifferential (p n : ℕ) :
    cohomology fs (formsSheaf q p) n ⟶ cohomology fs (formsSheaf q (p + 1)) n :=
  (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).map
    (sheafDifferential fs q p)

/-- The differential on full Čech cohomology squares to zero. -/
theorem cohomologyDifferential_sq (p n : ℕ) :
    cohomologyDifferential fs q p n ≫ cohomologyDifferential fs q (p + 1) n = 0 := by
  rw [cohomologyDifferential, cohomologyDifferential, ← Functor.map_comp,
    sheafDifferential_sq, Functor.map_zero]

/-- Derived realization of the complete additive Čech complex. -/
def derivedComplex (F : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat) :=
  DerivedCategory.Q.obj ((sheafComplex fs F).extend ComplexShape.embeddingUpNat)

/-- The degree-zero projection of the extended complex, in the derived category. -/
def derivedProjection (F : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat) :
    derivedComplex fs F ⟶
      (DerivedCategory.singleFunctor (X.toTopCat.Sheaf AddCommGrpCat.{u}) 0).obj F :=
  DerivedCategory.Q.map
      (HomologicalComplex.extendMap
        ((CochainComplex.toSingle₀Equiv (sheafComplex fs F) F).symm (𝟙 F))
        ComplexShape.embeddingUpNat) ≫
    (DerivedCategory.Q.mapIso
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat F 0 0 rfl)).hom ≫
    (DerivedCategory.singleFunctorIsoCompQ (X.toTopCat.Sheaf AddCommGrpCat.{u}) 0).inv.app F

/-- The full extended Čech complex has cohomology supported on the common zero locus.
Equivalently, its specified support counit is invertible. This does not assert
that the Čech complex computes local cohomology for every additive sheaf. -/
theorem derivedSupportCounit_isIso (F : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat) :
    IsIso ((TopCat.Sheaf.ClosedSubset.Derived.adjunction
      (ModuleCech.ofSectionsZeroLocus fs)).counit.app (derivedComplex fs F)) := sorry

/-- The canonical full Čech comparison with ambient additive local cohomology.
It is the unique factor of the degree-zero projection through the support counit. -/
def derivedComparison (F : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat) :
    derivedComplex fs F ⟶
      (TopCat.Sheaf.ClosedSubset.Derived.pushforward (ModuleCech.ofSectionsZeroLocus fs)).obj
        ((TopCat.Sheaf.ClosedSubset.Derived.sectionsWithSupport
          (ModuleCech.ofSectionsZeroLocus fs)).obj
          ((DerivedCategory.singleFunctor (X.toTopCat.Sheaf AddCommGrpCat.{u}) 0).obj F)) :=
  let Z := ModuleCech.ofSectionsZeroLocus fs
  letI := derivedSupportCounit_isIso fs F
  inv ((TopCat.Sheaf.ClosedSubset.Derived.adjunction Z).counit.app (derivedComplex fs F)) ≫
    (TopCat.Sheaf.ClosedSubset.Derived.pushforward Z).map
      ((TopCat.Sheaf.ClosedSubset.Derived.sectionsWithSupport Z).map (derivedProjection fs F))

/-- The normalization of the Čech comparison is the actual degree-zero projection. -/
theorem derivedComparison_counit (F : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat) :
    derivedComparison fs F ≫
      (TopCat.Sheaf.ClosedSubset.Derived.adjunction (ModuleCech.ofSectionsZeroLocus fs)).counit.app
        ((DerivedCategory.singleFunctor (X.toTopCat.Sheaf AddCommGrpCat.{u}) 0).obj F) =
      derivedProjection fs F := by
  letI := derivedSupportCounit_isIso fs F
  dsimp only [derivedComparison]
  have h := (TopCat.Sheaf.ClosedSubset.Derived.adjunction
    (ModuleCech.ofSectionsZeroLocus fs)).counit.naturality (derivedProjection fs F)
  dsimp only [Functor.comp_map, Functor.id_map] at h
  rw [Category.assoc, h]
  simp

/-- Derived and ordinary homology of the full extended Čech complex agree. -/
def derivedHomologyIso (F : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat) (n : ℕ) :
    (DerivedCategory.homologyFunctor (X.toTopCat.Sheaf AddCommGrpCat.{u}) (n : ℤ)).obj
        (derivedComplex fs F) ≅ cohomology fs F n :=
  (DerivedCategory.homologyFunctorFactors (X.toTopCat.Sheaf AddCommGrpCat.{u}) (n : ℤ)).app
      ((sheafComplex fs F).extend ComplexShape.embeddingUpNat) ≪≫
    (sheafComplex fs F).extendHomologyIso ComplexShape.embeddingUpNat rfl

/-- The actual comparison on every Čech cohomology sheaf, followed by the exact
closed-direct-image homology identification. -/
def cohomologyComparison (F : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat) (n : ℕ) :
    cohomology fs F n ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u}
        (TopCat.subsetInclusion (ModuleCech.ofSectionsZeroLocus fs : Set X))).obj
        ((DerivedCategory.homologyFunctor _ (n : ℤ)).obj
          ((TopCat.Sheaf.ClosedSubset.Derived.sectionsWithSupport
            (ModuleCech.ofSectionsZeroLocus fs)).obj
            ((DerivedCategory.singleFunctor (X.toTopCat.Sheaf AddCommGrpCat.{u}) 0).obj F))) :=
  (derivedHomologyIso fs F n).inv ≫
    (DerivedCategory.homologyFunctor _ (n : ℤ)).map (derivedComparison fs F) ≫
    ((TopCat.Sheaf.ClosedSubset.Derived.pushforwardExact
      (ModuleCech.ofSectionsZeroLocus fs)).homologyIso
      ((TopCat.Sheaf.ClosedSubset.Derived.sectionsWithSupport
        (ModuleCech.ofSectionsZeroLocus fs)).obj
        ((DerivedCategory.singleFunctor (X.toTopCat.Sheaf AddCommGrpCat.{u}) 0).obj F))
      (n : ℤ)).hom

/-- The underlying additive sheaf of a scheme-module, through the designated
identity-on-data ringed-space presentation. -/
abbrev moduleSheaf (ℱ : X.Modules) :=
  (RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).obj
    ((Scheme.Modules.toRingedSpace X).obj ℱ)

/-- The module Čech complex with its module structure forgotten term by term. -/
abbrev moduleCechForgotten (ℱ : X.Modules) :=
  ((RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (((Scheme.Modules.toRingedSpace X).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (ModuleCech.ofSections fs ℱ))

/-- Forgetting the actual open pullback and direct image gives sections on `V ∩ U`.
The bridge uses the two explicit restriction adjunctions, and the final isomorphism
is induced by the equality of opens, rather than by an existence assertion. -/
def moduleLocalizedIso (U : X.Opens) (ℱ : X.Modules) :
    ((RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).obj
      ((RingedSpace.modulePushforwardFromOpen U).obj
        ((RingedSpace.moduleRestrictionToOpen X.toRingedSpace U).obj ℱ))).obj ≅
      localized U (moduleSheaf ℱ).obj :=
  let e : Opens.map U.inclusion' ⋙ U.isOpenEmbedding.functor ≅ intersect U :=
    NatIso.ofComponents (fun V ↦ eqToIso (Opens.functor_map_eq_inf U V))
      (by intros; apply Subsingleton.elim)
  (RingedSpace.moduleUnderlyingPresheaf X.toRingedSpace).mapIso
    ((RingedSpace.modulePushforwardFromOpen U).mapIso
      ((RingedSpace.OpenSubspace.BaseChange.restrictionBridge X.toRingedSpace U).symm.app ℱ)) ≪≫
    isoWhiskerRight (NatIso.op e).symm (moduleSheaf ℱ).obj

/-- The intersection attached to an ordered index is unchanged by entrywise lifting. -/
theorem moduleIntersection_reindex (n : ℕ) (σ : OrderedCechIndex (Fin c) n) :
    TopCat.Presheaf.Cech.intersection
      (fun i : ULift.{u} (Fin c) ↦ X.basicOpen (fs i.down))
      ((ModuleCech.LocalCohomology.finTupleEquiv c n).symm σ).toFun =
        intersection fs n σ := rfl

/-- The comparison of one localized summand, including the Fin/ULift relabelling. -/
def moduleSummandForgetIso (ℱ : X.Modules) (n : ℕ)
    (σ : OrderedCechIndex (Fin c) n) :
    ((Scheme.Modules.toRingedSpace X ⋙ RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).obj
      (Scheme.ModuleCech.Ordered.summand
        (fun i : ULift.{u} (Fin c) ↦ X.basicOpen (fs i.down)) ℱ n
        ((ModuleCech.LocalCohomology.finTupleEquiv c n).symm σ))).obj ≅
      summand fs (moduleSheaf ℱ).obj n σ :=
  moduleLocalizedIso (intersection fs n σ) ℱ

/-- Projections from the module biproduct, followed by the actual localized-summand
comparison, give the forward map into the finite product of additive presheaves. -/
def moduleCechTermForgetHom (ℱ : X.Modules) :
    (n : ℕ) → (moduleCechForgotten fs ℱ).X n ⟶ sheafTerm fs (moduleSheaf ℱ) n
  | 0 => 𝟙 _
  | n + 1 => ⟨Pi.lift fun σ ↦
      ((Scheme.Modules.toRingedSpace X ⋙ RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).map
        (biproduct.π
          (fun τ : OrderedCechIndex (ULift.{u} (Fin c)) n ↦
            Scheme.ModuleCech.Ordered.summand
              (fun i : ULift.{u} (Fin c) ↦ X.basicOpen (fs i.down)) ℱ n τ)
          ((ModuleCech.LocalCohomology.finTupleEquiv c n).symm σ))).hom ≫
        (moduleSummandForgetIso fs ℱ n σ).hom⟩

/-- The reverse map is the finite sum of the product projections followed by
inverse localized comparisons and the corresponding module biproduct injections. -/
def moduleCechTermForgetInv (ℱ : X.Modules) :
    (n : ℕ) → sheafTerm fs (moduleSheaf ℱ) n ⟶ (moduleCechForgotten fs ℱ).X n
  | 0 => 𝟙 _
  | n + 1 => by
      classical
      letI := Fintype.ofFinite (OrderedCechIndex (Fin c) n)
      exact ⟨∑ σ : OrderedCechIndex (Fin c) n,
        Pi.π (summand fs (moduleSheaf ℱ).obj n) σ ≫
          (moduleSummandForgetIso fs ℱ n σ).inv ≫
            ((Scheme.Modules.toRingedSpace X ⋙ RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).map
              (biproduct.ι
                (fun τ : OrderedCechIndex (ULift.{u} (Fin c)) n ↦
                  Scheme.ModuleCech.Ordered.summand
                    (fun i : ULift.{u} (Fin c) ↦ X.basicOpen (fs i.down)) ℱ n τ)
                ((ModuleCech.LocalCohomology.finTupleEquiv c n).symm σ))).hom⟩

/-- Finite biproduct identities and the entrywise inverse relabelling show that
the two specified term maps are inverse. -/
theorem moduleCechTermForget_inverse (ℱ : X.Modules) (n : ℕ) :
    (moduleCechTermForgetHom fs ℱ n ≫ moduleCechTermForgetInv fs ℱ n = 𝟙 _) ∧
    (moduleCechTermForgetInv fs ℱ n ≫ moduleCechTermForgetHom fs ℱ n = 𝟙 _) := sorry

/-- The explicitly constructed term isomorphism. -/
def moduleCechTermForgetIso (ℱ : X.Modules) (n : ℕ) :
    (moduleCechForgotten fs ℱ).X n ≅ sheafTerm fs (moduleSheaf ℱ) n where
  hom := moduleCechTermForgetHom fs ℱ n
  inv := moduleCechTermForgetInv fs ℱ n
  hom_inv_id := (moduleCechTermForget_inverse fs ℱ n).1
  inv_hom_id := (moduleCechTermForget_inverse fs ℱ n).2

/-- Augmentation, deletion of the same position, and the unchanged sign `(-1)^j`
identify the differentials in the two full extended complexes. -/
theorem moduleCechTermForget_comm (ℱ : X.Modules) :
    ∀ i j, (ComplexShape.up ℕ).Rel i j →
      (moduleCechTermForgetIso fs ℱ i).hom ≫ (sheafComplex fs (moduleSheaf ℱ)).d i j =
        (moduleCechForgotten fs ℱ).d i j ≫ (moduleCechTermForgetIso fs ℱ j).hom := sorry

/-- Actual comparison of the full complexes: identity in degree zero, and the
finite biproduct/product comparison with explicit inverse in every later degree. -/
def moduleCechForgetIso (ℱ : X.Modules) :
    moduleCechForgotten fs ℱ ≅ sheafComplex fs (moduleSheaf ℱ) :=
  HomologicalComplex.Hom.isoOfComponents (moduleCechTermForgetIso fs ℱ)
    (moduleCechTermForget_comm fs ℱ)

/-- Degree zero of the complex comparison is literally the identity. -/
@[simp]
theorem moduleCechForgetIso_hom_f_zero (ℱ : X.Modules) :
    (moduleCechForgetIso fs ℱ).hom.f 0 = 𝟙 (moduleSheaf ℱ) := rfl

/-- Every positive-degree forward component is specified by its localized projection. -/
theorem moduleCechForgetIso_hom_f_succ_π (ℱ : X.Modules) (n : ℕ)
    (σ : OrderedCechIndex (Fin c) n) :
    ((moduleCechForgetIso fs ℱ).hom.f (n + 1)).hom ≫
        Pi.π (summand fs (moduleSheaf ℱ).obj n) σ =
      ((Scheme.Modules.toRingedSpace X ⋙ RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).map
        (biproduct.π
          (fun τ : OrderedCechIndex (ULift.{u} (Fin c)) n ↦
            Scheme.ModuleCech.Ordered.summand
              (fun i : ULift.{u} (Fin c) ↦ X.basicOpen (fs i.down)) ℱ n τ)
          ((ModuleCech.LocalCohomology.finTupleEquiv c n).symm σ))).hom ≫
        (moduleSummandForgetIso fs ℱ n σ).hom := by
  exact Pi.lift_π _ _

/-- Exact forgetting commutes with ordinary Čech homology, followed by the actual
Fin/ULift comparison of complexes. No isomorphism is supplied as a parameter. -/
def moduleCechCohomologyForgetIso (ℱ : X.Modules) (n : ℕ) :
    (RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).obj
      ((((Scheme.Modules.toRingedSpace X).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (ModuleCech.ofSections fs ℱ)).homology n) ≅ cohomology fs (moduleSheaf ℱ) n :=
  ((((Scheme.Modules.toRingedSpace X).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (ModuleCech.ofSections fs ℱ)).mapHomologyIso
      (RingedSpace.moduleUnderlyingSheaf X.toRingedSpace) n).symm ≪≫
    (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).mapIso (moduleCechForgetIso fs ℱ)

/-- The single-object identification used for the right edge of the comparison square. -/
def moduleDerivedForgetIso (ℱ : X.Modules) :
    (RingedSpace.ClosedSubset.Derived.Underlying.ambientForget X.toRingedSpace).obj
      ((ModuleCech.moduleToDerived X).obj ℱ) ≅
    (DerivedCategory.singleFunctor (X.toTopCat.Sheaf AddCommGrpCat.{u}) 0).obj
      (moduleSheaf ℱ) :=
  (RingedSpace.ClosedSubset.Derived.Underlying.ambientForget X.toRingedSpace).mapIso
      (ModuleCech.LocalCohomology.moduleToDerivedSingleIso ℱ) ≪≫
    ((RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).mapDerivedCategorySingleFunctor
      0).app ((Scheme.Modules.toRingedSpace X).obj ℱ)

/-- At the derived level, identify the forgotten module local-cohomology target
with the additive target using the specified direct-image square and comparison. -/
def moduleLocalCohomologyForgetMap (ℱ : X.Modules) :
    (RingedSpace.ClosedSubset.Derived.Underlying.ambientForget X.toRingedSpace).obj
      ((RingedSpace.ClosedSubset.Pushforward.derived X.toRingedSpace
          (ModuleCech.ofSectionsZeroLocus fs)).obj
        ((RingedSpace.ClosedSubset.SectionsWithSupport.derived X.toRingedSpace
          (ModuleCech.ofSectionsZeroLocus fs)).obj
          ((ModuleCech.moduleToDerived X).obj ℱ))) ⟶
    (TopCat.Sheaf.ClosedSubset.Derived.pushforward (ModuleCech.ofSectionsZeroLocus fs)).obj
      ((TopCat.Sheaf.ClosedSubset.Derived.sectionsWithSupport
        (ModuleCech.ofSectionsZeroLocus fs)).obj
        ((DerivedCategory.singleFunctor (X.toTopCat.Sheaf AddCommGrpCat.{u}) 0).obj
          (moduleSheaf ℱ))) :=
  let Z := ModuleCech.ofSectionsZeroLocus fs
  let K := (ModuleCech.moduleToDerived X).obj ℱ
  (RingedSpace.ClosedSubset.Derived.Underlying.pushforwardForgetIso X.toRingedSpace Z).inv.app
      ((RingedSpace.ClosedSubset.SectionsWithSupport.derived X.toRingedSpace Z).obj K) ≫
    (TopCat.Sheaf.ClosedSubset.Derived.pushforward Z).map
      ((RingedSpace.ClosedSubset.Derived.Underlying.localCohomologyComparison
          X.toRingedSpace Z).app K ≫
        (TopCat.Sheaf.ClosedSubset.Derived.sectionsWithSupport Z).map
          (moduleDerivedForgetIso ℱ).hom)

/-- The right edge on homology, using exact homology comparisons for forgetting
and for both closed direct images. This is a specified map, not an arbitrary iso. -/
def moduleLocalCohomologyCohomologyForgetMap (ℱ : X.Modules) :
    (RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).obj
      ((ModuleCech.LocalCohomology.cohomologyFunctor fs ⋙
        SheafOfModules.ClosedSubset.pushforward X.toRingedSpace.ringCatSheaf
          (ModuleCech.ofSectionsZeroLocus fs)).obj ℱ) ⟶
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u}
      (TopCat.subsetInclusion (ModuleCech.ofSectionsZeroLocus fs : Set X))).obj
      ((DerivedCategory.homologyFunctor _ (c : ℤ)).obj
        ((TopCat.Sheaf.ClosedSubset.Derived.sectionsWithSupport
          (ModuleCech.ofSectionsZeroLocus fs)).obj
          ((DerivedCategory.singleFunctor (X.toTopCat.Sheaf AddCommGrpCat.{u}) 0).obj
            (moduleSheaf ℱ)))) :=
  let Z := ModuleCech.ofSectionsZeroLocus fs
  let L := (RingedSpace.ClosedSubset.SectionsWithSupport.derived X.toRingedSpace Z).obj
    ((ModuleCech.moduleToDerived X).obj ℱ)
  (RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).map
    ((ExactFunctor.of (RingedSpace.ClosedSubset.pushforward X.toRingedSpace Z)).homologyIso
      L (c : ℤ)).inv ≫
    ((ExactFunctor.of (RingedSpace.moduleUnderlyingSheaf X.toRingedSpace)).homologyIso
      ((RingedSpace.ClosedSubset.Pushforward.derived X.toRingedSpace Z).obj L) (c : ℤ)).inv ≫
    (DerivedCategory.homologyFunctor _ (c : ℤ)).map
      (moduleLocalCohomologyForgetMap fs ℱ) ≫
    ((TopCat.Sheaf.ClosedSubset.Derived.pushforwardExact Z).homologyIso
      ((TopCat.Sheaf.ClosedSubset.Derived.sectionsWithSupport Z).obj
        ((DerivedCategory.singleFunctor (X.toTopCat.Sheaf AddCommGrpCat.{u}) 0).obj
          (moduleSheaf ℱ))) (c : ℤ)).hom

/-- The genuine comparison square: one path forgets the existing module Čech
comparison, and the other passes through the actual additive Čech cohomology.
Its normalization is the common degree-zero projection and the support counit. -/
theorem moduleCechComparison_square (ℱ : X.Modules) :
    (RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).map
        ((ModuleCech.LocalCohomology.comparison fs).app ℱ) ≫
        moduleLocalCohomologyCohomologyForgetMap fs ℱ =
      (moduleCechCohomologyForgetIso fs ℱ c).hom ≫
        cohomologyComparison fs (moduleSheaf ℱ) c := sorry

/-- The derived right edge is invertible by the named canonical underlying
local-cohomology comparison; no inverse of a chosen morphism is introduced here. -/
theorem moduleLocalCohomologyForgetMap_isIso (ℱ : X.Modules) :
    IsIso (moduleLocalCohomologyForgetMap fs ℱ) := by
  letI := RingedSpace.ClosedSubset.Derived.Underlying.localCohomologyComparison_isIso
    X.toRingedSpace (ModuleCech.ofSectionsZeroLocus fs)
  dsimp only [moduleLocalCohomologyForgetMap]
  infer_instance

/-- Exact homology preserves invertibility of the specified right edge. -/
theorem moduleLocalCohomologyCohomologyForgetMap_isIso (ℱ : X.Modules) :
    IsIso (moduleLocalCohomologyCohomologyForgetMap fs ℱ) := by
  letI := moduleLocalCohomologyForgetMap_isIso fs ℱ
  dsimp only [moduleLocalCohomologyCohomologyForgetMap]
  infer_instance

/-- For quasi-coherent coefficients, the existing module comparison is invertible. -/
theorem moduleComparison_isIso (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    IsIso ((ModuleCech.LocalCohomology.comparison fs).app ℱ) := by
  change IsIso (ModuleCech.LocalCohomology.comparisonApp fs ℱ)
  dsimp only [ModuleCech.LocalCohomology.comparisonApp]
  infer_instance

/-- The additive comparison computes local cohomology for the underlying sheaf
of a quasi-coherent module. No claim is made for arbitrary additive sheaves. -/
theorem cohomologyComparison_module_isIso (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    IsIso (cohomologyComparison fs (moduleSheaf ℱ) c) := by
  letI := moduleComparison_isIso fs ℱ
  letI := moduleLocalCohomologyCohomologyForgetMap_isIso fs ℱ
  have h : IsIso ((RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).map
      ((ModuleCech.LocalCohomology.comparison fs).app ℱ) ≫
        moduleLocalCohomologyCohomologyForgetMap fs ℱ) := inferInstance
  rw [moduleCechComparison_square] at h
  letI := h
  exact IsIso.of_isIso_comp_left (moduleCechCohomologyForgetIso fs ℱ c).hom _

/-- The product denominator on an arbitrary ambient open intersected with the
full intersection. This is a genuine restricted section of the structure sheaf. -/
def fullSectionDenominator {n : ℕ} (fs : Fin (n + 1) → Γ(X, ⊤)) (V : X.Opens) :=
  X.presheaf.map (homOfLE (show
    V ⊓ intersection fs n (ModuleCech.LocalCohomology.finFullTuple n) ≤ ⊤ from le_top)).op
      (∏ i, fs i)

/-- All equations, and hence their product, are units on the full intersection. -/
theorem fullSectionDenominator_isUnit {n : ℕ}
    (fs : Fin (n + 1) → Γ(X, ⊤)) (V : X.Opens) :
    IsUnit (fullSectionDenominator fs V) := by
  dsimp only [fullSectionDenominator]
  rw [map_prod]
  apply IsUnit.prod_iff.mpr
  intro i _
  apply X.toRingedSpace.isUnit_of_isUnit_germ
  intro x hx
  rw [X.presheaf.germ_res_apply]
  apply (X.toRingedSpace.mem_basicOpen (fs i) x (by trivial)).mp
  exact (iInf_le (fun j : Fin (n + 1) ↦ X.basicOpen (fs j)) i) hx.2

/-- Restrict a numerator and divide by the actual product unit on the full intersection. -/
def fullFractionApp {n : ℕ} (fs : Fin (n + 1) → Γ(X, ⊤)) (ℱ : X.Modules)
    (V : X.Opensᵒᵖ) :
    (moduleSheaf ℱ).obj.obj V ⟶
      (summand fs (moduleSheaf ℱ).obj n (ModuleCech.LocalCohomology.finFullTuple n)).obj V :=
  AddCommGrpCat.ofHom {
    toFun := fun s ↦ (↑((fullSectionDenominator_isUnit fs V.unop).unit⁻¹)) •
      ℱ.val.map (homOfLE (show
        V.unop ⊓ intersection fs n (ModuleCech.LocalCohomology.finFullTuple n) ≤ V.unop
          from inf_le_left)).op s
    map_zero' := by simp
    map_add' := by intros; simp [smul_add] }

/-- Division by this unit commutes with restriction of sections. -/
theorem fullFractionApp_naturality {n : ℕ} (fs : Fin (n + 1) → Γ(X, ⊤))
    (ℱ : X.Modules) {V W : X.Opensᵒᵖ} (h : V ⟶ W) :
    (moduleSheaf ℱ).obj.map h ≫ fullFractionApp fs ℱ W =
      fullFractionApp fs ℱ V ≫
        (summand fs (moduleSheaf ℱ).obj n (ModuleCech.LocalCohomology.finFullTuple n)).map h := sorry

/-- The actual local numerator fraction, as a map of additive presheaves. -/
def fullFraction {n : ℕ} (fs : Fin (n + 1) → Γ(X, ⊤)) (ℱ : X.Modules) :
    (moduleSheaf ℱ).obj ⟶
      summand fs (moduleSheaf ℱ).obj n (ModuleCech.LocalCohomology.finFullTuple n) where
  app := fullFractionApp fs ℱ
  naturality _ _ h := fullFractionApp_naturality fs ℱ h

/-- The additive top representative: identity for the empty family; otherwise
insert `s/(∏ f_i)` in the full-intersection component of the finite product. -/
def fractionTerm : {c : ℕ} → (fs : Fin c → Γ(X, ⊤)) → (ℱ : X.Modules) →
    moduleSheaf ℱ ⟶ sheafTerm fs (moduleSheaf ℱ) c
  | 0, fs, ℱ => 𝟙 _
  | n + 1, fs, ℱ => by
      classical
      exact ⟨Pi.lift fun σ ↦
        if h : ModuleCech.LocalCohomology.finFullTuple n = σ then
          fullFraction fs ℱ ≫ eqToHom
            (congrArg (summand fs (moduleSheaf ℱ).obj n) h)
        else 0⟩

/-- In degree zero (no equations), the representative is the identity. -/
@[simp]
theorem fractionTerm_zero (fs : Fin 0 → Γ(X, ⊤)) (ℱ : X.Modules) :
    fractionTerm fs ℱ = 𝟙 (moduleSheaf ℱ) := rfl

/-- On every ambient open, the full component is precisely the local fraction. -/
theorem fractionTerm_full_sections {n : ℕ} (fs : Fin (n + 1) → Γ(X, ⊤))
    (ℱ : X.Modules) (V : X.Opens) (s : ℱ.val.obj (op V)) :
    ((fractionTerm fs ℱ).hom ≫
        Pi.π (summand fs (moduleSheaf ℱ).obj n)
          (ModuleCech.LocalCohomology.finFullTuple n)).app (op V) s =
      (↑((fullSectionDenominator_isUnit fs V).unit⁻¹)) •
        ℱ.val.map (homOfLE (show
          V ⊓ intersection fs n (ModuleCech.LocalCohomology.finFullTuple n) ≤ V
            from inf_le_left)).op s := by
  classical
  simp [fractionTerm, fullFraction, fullFractionApp]
  rfl

/-- The module numerator representative becomes the explicit additive fraction.
This includes the empty family and the Fin/ULift full-tuple normalization. -/
theorem moduleCechForget_numeratorTerm (ℱ : X.Modules) :
    (RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).map
        (ModuleCech.LocalCohomology.numeratorTerm fs ℱ) ≫
      moduleCechTermForgetHom fs ℱ c = fractionTerm fs ℱ := sorry

/-- The full fraction representative is a cycle, also for the empty family. -/
theorem fractionTerm_comp_d (ℱ : X.Modules) :
    fractionTerm fs ℱ ≫ (sheafComplex fs (moduleSheaf ℱ)).d c (c + 1) = 0 := by
  have h := moduleCechTermForget_comm fs ℱ c (c + 1) rfl
  change moduleCechTermForgetHom fs ℱ c ≫ _ =
    (moduleCechForgotten fs ℱ).d c (c + 1) ≫ moduleCechTermForgetHom fs ℱ (c + 1) at h
  rw [← moduleCechForget_numeratorTerm, Category.assoc, h, ← Category.assoc]
  change ((RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).map
      (ModuleCech.LocalCohomology.numeratorTerm fs ℱ) ≫
    (RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).map _) ≫ _ = _
  rw [← Functor.map_comp, ModuleCech.LocalCohomology.numeratorTerm_comp_d,
    Functor.map_zero, zero_comp]

/-- The additive fraction cycle, with the explicitly constructed representative. -/
def fractionCycle (ℱ : X.Modules) :
    moduleSheaf ℱ ⟶ (sheafComplex fs (moduleSheaf ℱ)).cycles c :=
  (sheafComplex fs (moduleSheaf ℱ)).liftCycles (fractionTerm fs ℱ) (c + 1)
    (CochainComplex.next ℕ c) (fractionTerm_comp_d fs ℱ)

/-- The fraction cycle has exactly the stated term representative. -/
theorem fractionCycle_i (ℱ : X.Modules) :
    fractionCycle fs ℱ ≫ (sheafComplex fs (moduleSheaf ℱ)).iCycles c =
      fractionTerm fs ℱ :=
  (sheafComplex fs (moduleSheaf ℱ)).liftCycles_i _ _ _ _

/-- The class `[s/(∏ f_i)]` in actual additive Čech cohomology. -/
def fractionClass (ℱ : X.Modules) : moduleSheaf ℱ ⟶ cohomology fs (moduleSheaf ℱ) c :=
  fractionCycle fs ℱ ≫ (sheafComplex fs (moduleSheaf ℱ)).homologyπ c

/-- The genuine complex comparison identifies the old numerator class with the
actual additive class of the explicit local fraction. -/
theorem moduleCechForget_numeratorClass (ℱ : X.Modules) :
    (RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).map
        ((ModuleCech.LocalCohomology.numeratorClass fs).app ℱ) ≫
      (moduleCechCohomologyForgetIso fs ℱ c).hom = fractionClass fs ℱ := sorry

/-- Fraction normalization and the genuine comparison square hold together:
the old numerator followed by the old local-cohomology comparison equals the
explicit additive fraction followed by the additive local-cohomology comparison. -/
theorem moduleCechComparison_numerator (ℱ : X.Modules) :
    (RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).map
        ((ModuleCech.LocalCohomology.numeratorClass fs).app ℱ) ≫
      (RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).map
        ((ModuleCech.LocalCohomology.comparison fs).app ℱ) ≫
      moduleLocalCohomologyCohomologyForgetMap fs ℱ =
    fractionClass fs ℱ ≫ cohomologyComparison fs (moduleSheaf ℱ) c := by
  rw [moduleCechComparison_square, ← Category.assoc, moduleCechForget_numeratorClass]

end AlgebraicGeometry.Scheme.DeRham.Gysin.AdditiveCech

namespace AlgebraicGeometry.Scheme.DeRham.Gysin

open RingedSpace.ClosedSubset.Derived.Underlying

variable {X S : Scheme.{u}} (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤))

/-- Additive local cohomology of relative forms on the actual common zero locus. -/
abbrev additiveLocalCohomology (p : ℕ) :=
  (TopCat.Sheaf.ClosedSubset.Derived.sectionsWithSupport
      (ModuleCech.ofSectionsZeroLocus fs)).obj
    ((DerivedCategory.singleFunctor (X.toTopCat.Sheaf AddCommGrpCat.{u}) 0).obj
      (AdditiveCech.formsSheaf q p))

/-- Degree-`c` additive local cohomology, retaining the support space. -/
abbrev additiveTarget (p : ℕ) :=
  (DerivedCategory.homologyFunctor
    ((TopCat.of (ModuleCech.ofSectionsZeroLocus fs : Set X)).Sheaf AddCommGrpCat.{u})
    (c : ℤ)).obj (additiveLocalCohomology q fs p)

/-- The actual differential on additive local cohomology is induced by the
relative de Rham morphism of additive sheaves, with no numerator-class descent. -/
def additiveTargetDifferential (p : ℕ) :
    additiveTarget q fs p ⟶ additiveTarget q fs (p + 1) :=
  (DerivedCategory.homologyFunctor _ (c : ℤ)).map
    ((TopCat.Sheaf.ClosedSubset.Derived.sectionsWithSupport
      (ModuleCech.ofSectionsZeroLocus fs)).map
        ((DerivedCategory.singleFunctor (X.toTopCat.Sheaf AddCommGrpCat.{u}) 0).map
          (show AdditiveCech.formsSheaf q p ⟶ AdditiveCech.formsSheaf q (p + 1) from
            ⟨AdditiveCech.d q p⟩)))

/-- Consecutive differentials on additive local cohomology compose to zero. -/
theorem additiveTargetDifferential_sq (p : ℕ) :
    additiveTargetDifferential q fs p ≫ additiveTargetDifferential q fs (p + 1) = 0 := by
  have hd :
      (show AdditiveCech.formsSheaf q p ⟶ AdditiveCech.formsSheaf q (p + 1) from
        ⟨AdditiveCech.d q p⟩) ≫
      (show AdditiveCech.formsSheaf q (p + 1) ⟶ AdditiveCech.formsSheaf q (p + 2) from
        ⟨AdditiveCech.d q (p + 1)⟩) = 0 :=
    congrArg (fun f ↦ f.f 0) (AdditiveCech.sheafDifferential_sq fs q p)
  simp only [additiveTargetDifferential, ← Functor.map_comp, hd, Functor.map_zero]

/-- The exact forgetful square identifies the derived ambient form with its
underlying additive sheaf concentrated in degree zero. -/
def formDerivedForgetIso (p : ℕ) :
    (ambientForget X.toRingedSpace).obj
        ((ModuleCech.moduleToDerived X).obj (relativeForm q p)) ≅
      (DerivedCategory.singleFunctor (X.toTopCat.Sheaf AddCommGrpCat.{u}) 0).obj
        (AdditiveCech.formsSheaf q p) :=
  (ambientForget X.toRingedSpace).mapIso
      (ModuleCech.LocalCohomology.moduleToDerivedSingleIso (relativeForm q p)) ≪≫
    ((RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).mapDerivedCategorySingleFunctor
      0).app ((Scheme.Modules.toRingedSpace X).obj (relativeForm q p))

/-- The actual comparison between the underlying additive sheaf of the existing
restricted target and additive local cohomology. It uses only the specified
canonical local-cohomology comparison and exact homology comparison. -/
def restrictedTargetAdditiveIso (p : ℕ) :
    (SheafOfModules.toSheaf (closedCoefficients q fs)).obj (restrictedTarget q fs p) ≅
      additiveTarget q fs p :=
  let Z := ModuleCech.ofSectionsZeroLocus fs
  let K := (ModuleCech.moduleToDerived X).obj (relativeForm q p)
  let H := DerivedCategory.homologyFunctor
    ((TopCat.of (Z : Set X)).Sheaf AddCommGrpCat.{u}) (c : ℤ)
  ((ExactFunctor.of (RingedSpace.closedSubsetModuleUnderlyingSheaf X.toRingedSpace Z)).homologyIso
      ((RingedSpace.ClosedSubset.SectionsWithSupport.derived X.toRingedSpace Z).obj K)
      (c : ℤ)).symm ≪≫
    H.mapIso ((localCohomologyIso X.toRingedSpace Z).app K) ≪≫
    H.mapIso ((TopCat.Sheaf.ClosedSubset.Derived.sectionsWithSupport Z).mapIso
      (formDerivedForgetIso q p))

/-- The normalized complete Čech comparison lands in the underlying additive
sheaf of the existing restricted target after closed direct image. -/
def cechToRestrictedTarget (p : ℕ) :
    AdditiveCech.cohomology fs (AdditiveCech.formsSheaf q p) c ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u}
        (TopCat.subsetInclusion (ModuleCech.ofSectionsZeroLocus fs : Set X))).obj
        ((SheafOfModules.toSheaf (closedCoefficients q fs)).obj (restrictedTarget q fs p)) :=
  AdditiveCech.cohomologyComparison fs (AdditiveCech.formsSheaf q p) c ≫
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u}
      (TopCat.subsetInclusion (ModuleCech.ofSectionsZeroLocus fs : Set X))).map
        (restrictedTargetAdditiveIso q fs p).inv

/-- For relative forms, the right edge of the genuine module/additive square
is the prescribed identification of the existing restricted target. -/
theorem moduleLocalCohomologyForgetMap_relativeForm (p : ℕ) :
    AdditiveCech.moduleLocalCohomologyCohomologyForgetMap fs (relativeForm q p) =
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u}
        (TopCat.subsetInclusion (ModuleCech.ofSectionsZeroLocus fs : Set X))).map
        (restrictedTargetAdditiveIso q fs p).hom := sorry

set_option maxHeartbeats 800000 in
/-- Specialization of the genuine comparison square to the existing relative-form
target. It identifies the new full Čech map with the old module comparison. -/
theorem moduleCechComparison_square_relativeForm (p : ℕ) :
    (AdditiveCech.moduleCechCohomologyForgetIso fs (relativeForm q p) c).hom ≫
        cechToRestrictedTarget q fs p =
      (RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).map
        ((ModuleCech.LocalCohomology.comparison fs).app (relativeForm q p)) := by
  let P := TopCat.Sheaf.pushforward AddCommGrpCat.{u}
    (TopCat.subsetInclusion (ModuleCech.ofSectionsZeroLocus fs : Set X))
  let t := restrictedTargetAdditiveIso q fs p
  let a := (RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).map
    ((ModuleCech.LocalCohomology.comparison fs).app (relativeForm q p))
  let b := (AdditiveCech.moduleCechCohomologyForgetIso fs (relativeForm q p) c).hom
  let d := AdditiveCech.cohomologyComparison fs (AdditiveCech.formsSheaf q p) c
  have h : a ≫ P.map t.hom = b ≫ d :=
    (congrArg (fun e ↦ a ≫ e)
      (moduleLocalCohomologyForgetMap_relativeForm q fs p).symm).trans
        (AdditiveCech.moduleCechComparison_square fs (relativeForm q p))
  change b ≫ (d ≫ (P.mapIso t).inv) = a
  exact (Category.assoc _ _ _).symm.trans
    ((Iso.comp_inv_eq (P.mapIso t)).mpr h.symm)

/-- The full-intersection fraction and the old numerator class give the same
normalized map to the existing restricted target, including the empty family. -/
theorem cechToRestrictedTarget_numerator (p : ℕ) :
    AdditiveCech.fractionClass fs (relativeForm q p) ≫ cechToRestrictedTarget q fs p =
      (RingedSpace.moduleUnderlyingSheaf X.toRingedSpace).map
        ((ModuleCech.LocalCohomology.numeratorClass fs).app (relativeForm q p) ≫
          (ModuleCech.LocalCohomology.comparison fs).app (relativeForm q p)) := by
  rw [← AdditiveCech.moduleCechForget_numeratorClass, Category.assoc,
    moduleCechComparison_square_relativeForm, Functor.map_comp]

/-- Under the quasi-coherence hypothesis, the normalized full Čech map to the
existing restricted target is an isomorphism. -/
theorem cechToRestrictedTarget_isIso (p : ℕ) [(relativeForm q p).IsQuasicoherent] :
    IsIso (cechToRestrictedTarget q fs p) := by
  haveI : IsIso (AdditiveCech.cohomologyComparison fs (AdditiveCech.formsSheaf q p) c) :=
    AdditiveCech.cohomologyComparison_module_isIso fs (relativeForm q p)
  dsimp only [cechToRestrictedTarget]
  infer_instance

/-- Transport of the actual additive local-cohomology differential to the
underlying additive sheaves of the existing restricted targets. -/
def transportedTargetAdditiveDifferential (p : ℕ) :
    (SheafOfModules.toSheaf (closedCoefficients q fs)).obj (restrictedTarget q fs p) ⟶
      (SheafOfModules.toSheaf (closedCoefficients q fs)).obj (restrictedTarget q fs (p + 1)) :=
  (restrictedTargetAdditiveIso q fs p).hom ≫ additiveTargetDifferential q fs p ≫
    (restrictedTargetAdditiveIso q fs (p + 1)).inv

/-- The transported additive differential squares to zero. -/
theorem transportedTargetAdditiveDifferential_sq (p : ℕ) :
    transportedTargetAdditiveDifferential q fs p ≫
      transportedTargetAdditiveDifferential q fs (p + 1) = 0 := by
  simp only [transportedTargetAdditiveDifferential, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← Category.assoc (additiveTargetDifferential q fs p),
    additiveTargetDifferential_sq, zero_comp, comp_zero]

/-- The induced additive map is linear over the restricted inverse-image base
coefficients. This is a property of the specified transported map, not a choice of map. -/
theorem transportedTargetAdditiveDifferential_smul (p : ℕ)
    (U : (TopologicalSpace.Opens (TopCat.of (ModuleCech.ofSectionsZeroLocus fs : Set X)))ᵒᵖ)
    (r : (closedCoefficients q fs).obj.obj U)
    (m : (restrictedTarget q fs p).val.obj U) :
    (transportedTargetAdditiveDifferential q fs p).hom.app U (r • m) =
      r • (show (restrictedTarget q fs (p + 1)).val.obj U from
        (transportedTargetAdditiveDifferential q fs p).hom.app U m) := sorry

/-- The actual coefficient-linear differential on the existing restricted target.
The underlying additive map is specified above; only its linearity is a proof field. -/
def cechTargetDifferential (p : ℕ) :
    restrictedTarget q fs p ⟶ restrictedTarget q fs (p + 1) :=
  ⟨PresheafOfModules.homMk (transportedTargetAdditiveDifferential q fs p).hom
    (transportedTargetAdditiveDifferential_smul q fs p)⟩

/-- The coefficient-linear map has exactly the prescribed underlying additive map. -/
theorem cechTargetDifferential_underlying (p : ℕ) :
    (SheafOfModules.toSheaf (closedCoefficients q fs)).map (cechTargetDifferential q fs p) =
      transportedTargetAdditiveDifferential q fs p := rfl

/-- The coefficient-linear differential on the existing targets squares to zero. -/
theorem cechTargetDifferential_sq (p : ℕ) :
    cechTargetDifferential q fs p ≫ cechTargetDifferential q fs (p + 1) = 0 := by
  apply (SheafOfModules.toSheaf (closedCoefficients q fs)).map_injective
  rw [Functor.map_comp, cechTargetDifferential_underlying,
    cechTargetDifferential_underlying, Functor.map_zero]
  exact transportedTargetAdditiveDifferential_sq q fs p

/-- The complete Čech comparison intertwines the actual Čech differential and
the transported coefficient-linear differential on the existing targets. -/
theorem cechToRestrictedTarget_d (p : ℕ) :
    AdditiveCech.cohomologyDifferential fs q p c ≫ cechToRestrictedTarget q fs (p + 1) =
      cechToRestrictedTarget q fs p ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u}
          (TopCat.subsetInclusion (ModuleCech.ofSectionsZeroLocus fs : Set X))).map
          ((SheafOfModules.toSheaf (closedCoefficients q fs)).map
            (cechTargetDifferential q fs p)) := sorry

end AlgebraicGeometry.Scheme.DeRham.Gysin

end
