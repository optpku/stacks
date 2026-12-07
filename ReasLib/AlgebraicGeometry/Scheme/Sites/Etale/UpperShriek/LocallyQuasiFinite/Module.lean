module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.Module
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.UpperShriek.LocallyQuasiFinite

/-!
# Module-valued non-derived upper shriek

The scalar action on the underlying abelian sheaf is transported through the
explicit abelian upper shriek. Transposing the lower-shriek coefficient comparison
gives the module adjunction, and the upper forgetful comparison is its specified mate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u v w uD vD

namespace AlgebraicGeometry.Scheme.Etale.UpperShriekModuleConstruction
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (Λ : Type w) [Ring Λ]
variable [J.HasSheafCompose (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]

/-- The standard coefficient forgetful functor on sheaves. -/
abbrev forgetSheaf := sheafCompose J (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})

/-- A module sheaf determines a ring action on its underlying abelian sheaf. -/
def action (G : Sheaf J (ModuleCat.{w} Λ)) :
    Λ →+* End ((forgetSheaf J Λ).obj G) where
  toFun r := (sheafCompose_map J (ModuleCat.smulNatTrans Λ r)).app G
  map_one' := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    exact (ModuleCat.smul (G.obj.obj V)).map_one
  map_zero' := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    exact (ModuleCat.smul (G.obj.obj V)).map_zero
  map_mul' r s := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    exact (ModuleCat.smul (G.obj.obj V)).map_mul r s
  map_add' r s := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    exact (ModuleCat.smul (G.obj.obj V)).map_add r s

/-- Module morphisms commute with the scalar action. -/
theorem action_naturality {G H : Sheaf J (ModuleCat.{w} Λ)} (a : G ⟶ H) (r : Λ) :
    (forgetSheaf J Λ).map a ≫ action J Λ H r =
      action J Λ G r ≫ (forgetSheaf J Λ).map a := by
  ext V x
  exact ((a.hom.app V).hom.map_smul r x).symm

/-- Evaluate a ring action on an abelian sheaf at a site object. -/
def actionAt (G : Sheaf J AddCommGrpCat.{w}) (ρ : Λ →+* End G) (V : Cᵒᵖ) :
    Λ →+* End (G.obj.obj V) where
  toFun r := (ρ r).hom.app V
  map_one' := congrArg (fun a : End G ↦ a.hom.app V) ρ.map_one
  map_zero' := congrArg (fun a : End G ↦ a.hom.app V) ρ.map_zero
  map_mul' r s := congrArg (fun a : End G ↦ a.hom.app V) (ρ.map_mul r s)
  map_add' r s := congrArg (fun a : End G ↦ a.hom.app V) (ρ.map_add r s)

/-- The presheaf of modules specified by an abelian sheaf and its ring action. -/
def actionPresheaf (G : Sheaf J AddCommGrpCat.{w}) (ρ : Λ →+* End G) :
    Cᵒᵖ ⥤ ModuleCat.{w} Λ where
  obj V := ModuleCat.mkOfSMul (actionAt J Λ G ρ V)
  map g := ModuleCat.homMk (G.obj.map g) (fun r ↦ (ρ r).hom.naturality g)
  map_id V := by
    apply (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}).map_injective
    exact G.obj.map_id V
  map_comp g h := by
    apply (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}).map_injective
    exact G.obj.map_comp g h

/-- Reconstruct a module sheaf; the sheaf condition is reflected by forgetting coefficients. -/
def ofAction (G : Sheaf J AddCommGrpCat.{w}) (ρ : Λ →+* End G) :
    Sheaf J (ModuleCat.{w} Λ) :=
  ⟨actionPresheaf J Λ G ρ,
    Presheaf.isSheaf_of_isSheaf_comp J _
      (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}) G.property⟩

/-- Reconstructing the action preserves the underlying abelian sheaf definitionally. -/
theorem forget_ofAction (G : Sheaf J AddCommGrpCat.{w}) (ρ : Λ →+* End G) :
    (forgetSheaf J Λ).obj (ofAction J Λ G ρ) = G := rfl

/-- The reconstructed scalar action is the specified ring action. -/
theorem action_ofAction (G : Sheaf J AddCommGrpCat.{w}) (ρ : Λ →+* End G) (r : Λ) :
    action J Λ (ofAction J Λ G ρ) r = ρ r := rfl

/-- Lift an abelian sheaf map that commutes with every scalar to a module sheaf map. -/
def homMk {G H : Sheaf J (ModuleCat.{w} Λ)}
    (a : (forgetSheaf J Λ).obj G ⟶ (forgetSheaf J Λ).obj H)
    (ha : ∀ r, a ≫ action J Λ H r = action J Λ G r ≫ a) : G ⟶ H where
  hom :=
    { app V := ModuleCat.homMk (a.hom.app V)
        (fun r ↦ congrArg (fun k ↦ k.hom.app V) (ha r))
      naturality {V W} g := by
        apply (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}).map_injective
        exact a.hom.naturality g }

/-- Forgetting the lift returns its specified abelian sheaf map. -/
theorem forget_homMk {G H : Sheaf J (ModuleCat.{w} Λ)}
    (a : (forgetSheaf J Λ).obj G ⟶ (forgetSheaf J Λ).obj H)
    (ha : ∀ r, a ≫ action J Λ H r = action J Λ G r ≫ a) :
    (forgetSheaf J Λ).map (homMk J Λ a ha) = a := rfl

variable {D : Type uD} [Category.{vD} D] (K : GrothendieckTopology D)
variable (R : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w}) [R.Additive]
variable [K.HasSheafCompose (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]

/-- Transport the scalar endomorphisms through an additive functor. -/
def mappedAction (G : Sheaf J (ModuleCat.{w} Λ)) :
    Λ →+* End (R.obj ((forgetSheaf J Λ).obj G)) where
  toFun r := R.map (action J Λ G r)
  map_one' := by rw [map_one]; exact R.map_id _
  map_zero' := by rw [map_zero]; exact R.map_zero _ _
  map_mul' r s := by rw [map_mul]; exact R.map_comp _ _
  map_add' r s := by rw [(action J Λ G).map_add]; exact R.map_add

/-- Lift an additive functor on abelian sheaves by transporting ring actions. -/
def liftedFunctor : Sheaf J (ModuleCat.{w} Λ) ⥤ Sheaf K (ModuleCat.{w} Λ) where
  obj G := ofAction K Λ (R.obj ((forgetSheaf J Λ).obj G)) (mappedAction J Λ K R G)
  map {G H} a := homMk K Λ (R.map ((forgetSheaf J Λ).map a)) (fun r ↦ by
    change R.map ((forgetSheaf J Λ).map a) ≫ R.map (action J Λ H r) =
      R.map (action J Λ G r) ≫ R.map ((forgetSheaf J Λ).map a)
    rw [← R.map_comp, ← R.map_comp, action_naturality])
  map_id G := by
    apply (forgetSheaf K Λ).map_injective
    change R.map ((forgetSheaf J Λ).map (𝟙 G)) = 𝟙 _
    rw [(forgetSheaf J Λ).map_id, R.map_id]
  map_comp a b := by
    apply (forgetSheaf K Λ).map_injective
    change R.map ((forgetSheaf J Λ).map (a ≫ b)) =
      R.map ((forgetSheaf J Λ).map a) ≫ R.map ((forgetSheaf J Λ).map b)
    rw [(forgetSheaf J Λ).map_comp, R.map_comp]

/-- Both maps of the forgetful comparison are the identity on the specified underlying sheaf. -/
def liftedForgetIso : liftedFunctor J Λ K R ⋙ forgetSheaf K Λ ≅
    forgetSheaf J Λ ⋙ R := Iso.refl _

variable (L : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf J AddCommGrpCat.{w})
variable (LM : Sheaf K (ModuleCat.{w} Λ) ⥤ Sheaf J (ModuleCat.{w} Λ))
variable (adj : L ⊣ R)
variable (e : LM ⋙ forgetSheaf J Λ ≅ forgetSheaf K Λ ⋙ L)
variable (hscalar : ∀ (F : Sheaf K (ModuleCat.{w} Λ)) (r : Λ),
  (e.app F).inv ≫ action J Λ (LM.obj F) r =
    L.map (action K Λ F r) ≫ (e.app F).inv)

include hscalar in
/-- The inverse scalar compatibility also determines the forward compatibility. -/
theorem scalar_hom (F : Sheaf K (ModuleCat.{w} Λ)) (r : Λ) :
    action J Λ (LM.obj F) r ≫ (e.app F).hom =
      (e.app F).hom ≫ L.map (action K Λ F r) := by
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
    Category.comp_id] using congrArg
      (fun k ↦ (e.app F).hom ≫ k ≫ (e.app F).hom) (hscalar F r)

/-- Transpose a module map using the abelian adjunction and the specified lower comparison. -/
def homForward (F : Sheaf K (ModuleCat.{w} Λ))
    (G : Sheaf J (ModuleCat.{w} Λ)) (a : LM.obj F ⟶ G) :
    F ⟶ (liftedFunctor J Λ K R).obj G :=
  homMk K Λ ((adj.homEquiv _ _) ((e.app F).inv ≫ (forgetSheaf J Λ).map a)) (fun r ↦ by
    apply (adj.homEquiv _ _).symm.injective
    change (adj.homEquiv _ _).symm
        ((adj.homEquiv _ _) ((e.app F).inv ≫ (forgetSheaf J Λ).map a) ≫
          R.map (action J Λ G r)) =
      (adj.homEquiv _ _).symm (action K Λ F r ≫
        (adj.homEquiv _ _) ((e.app F).inv ≫ (forgetSheaf J Λ).map a))
    rw [adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply]
    rw [Category.assoc, action_naturality, ← Category.assoc, hscalar, Category.assoc])

/-- The inverse transpose, with its scalar compatibility derived from the same comparison. -/
def homBackward (F : Sheaf K (ModuleCat.{w} Λ))
    (G : Sheaf J (ModuleCat.{w} Λ)) (a : F ⟶ (liftedFunctor J Λ K R).obj G) :
    LM.obj F ⟶ G :=
  homMk J Λ ((e.app F).hom ≫ (adj.homEquiv _ _).symm ((forgetSheaf K Λ).map a)) (fun r ↦ by
    have h := congrArg ((adj.homEquiv _ _).symm)
      (action_naturality K Λ a r)
    change (adj.homEquiv _ _).symm
        ((forgetSheaf K Λ).map a ≫ R.map (action J Λ G r)) =
      (adj.homEquiv _ _).symm (action K Λ F r ≫ (forgetSheaf K Λ).map a) at h
    rw [adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_left_symm] at h
    rw [Category.assoc, h, ← Category.assoc,
      ← scalar_hom J Λ K L LM e hscalar, Category.assoc])

/-- Restrict the abelian Hom correspondence to scalar-compatible morphisms. -/
def liftedHomEquiv (F : Sheaf K (ModuleCat.{w} Λ))
    (G : Sheaf J (ModuleCat.{w} Λ)) :
    (LM.obj F ⟶ G) ≃ (F ⟶ (liftedFunctor J Λ K R).obj G) where
  toFun := homForward J Λ K R L LM adj e hscalar F G
  invFun := homBackward J Λ K R L LM adj e hscalar F G
  left_inv a := by
    apply (forgetSheaf J Λ).map_injective
    change (e.app F).hom ≫ (adj.homEquiv _ _).symm
        ((adj.homEquiv _ _) ((e.app F).inv ≫ (forgetSheaf J Λ).map a)) =
      (forgetSheaf J Λ).map a
    simp
  right_inv a := by
    apply (forgetSheaf K Λ).map_injective
    change (adj.homEquiv _ _)
        ((e.app F).inv ≫ (e.app F).hom ≫
          (adj.homEquiv _ _).symm ((forgetSheaf K Λ).map a)) =
      (forgetSheaf K Λ).map a
    simp

/-- The adjunction on module sheaves, built from the explicit bidirectional Hom correspondence. -/
def liftedAdjunction : LM ⊣ liftedFunctor J Λ K R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := liftedHomEquiv J Λ K R L LM adj e hscalar
      homEquiv_naturality_left_symm := by
        intro F' F G a b
        apply (forgetSheaf J Λ).map_injective
        change (e.app F').hom ≫ (adj.homEquiv _ _).symm
            ((forgetSheaf K Λ).map (a ≫ b)) =
          (forgetSheaf J Λ).map (LM.map a) ≫ (e.app F).hom ≫
            (adj.homEquiv _ _).symm ((forgetSheaf K Λ).map b)
        rw [(forgetSheaf K Λ).map_comp, adj.homEquiv_naturality_left_symm]
        have hn := e.hom.naturality a
        change (forgetSheaf J Λ).map (LM.map a) ≫ (e.app F).hom =
          (e.app F').hom ≫ L.map ((forgetSheaf K Λ).map a) at hn
        rw [← Category.assoc, ← hn, Category.assoc]
      homEquiv_naturality_right := by
        intro F G G' a b
        apply (forgetSheaf K Λ).map_injective
        change (adj.homEquiv _ _)
            ((e.app F).inv ≫ (forgetSheaf J Λ).map (a ≫ b)) =
          (adj.homEquiv _ _) ((e.app F).inv ≫ (forgetSheaf J Λ).map a) ≫
            R.map ((forgetSheaf J Λ).map b)
        rw [(forgetSheaf J Λ).map_comp, ← Category.assoc,
          adj.homEquiv_naturality_right] }

/-- The underlying counit is the lower comparison followed by the abelian counit. -/
theorem lifted_counit_forget (G : Sheaf J (ModuleCat.{w} Λ)) :
    (forgetSheaf J Λ).map
        ((liftedAdjunction J Λ K R L LM adj e hscalar).counit.app G) =
      (e.app ((liftedFunctor J Λ K R).obj G)).hom ≫
        adj.counit.app ((forgetSheaf J Λ).obj G) := by
  change (e.app _).hom ≫ (adj.homEquiv _ _).symm
      ((forgetSheaf K Λ).map (𝟙 ((liftedFunctor J Λ K R).obj G))) = _
  rw [(forgetSheaf K Λ).map_id]
  change (e.app ((liftedFunctor J Λ K R).obj G)).hom ≫
    (adj.homEquiv (R.obj ((forgetSheaf J Λ).obj G))
      ((forgetSheaf J Λ).obj G)).symm (𝟙 _) = _
  rw [adj.homEquiv_symm_id]

/-- The mate of the lower comparison is exactly the explicit upper forgetful comparison. -/
theorem lifted_mate_eq :
    (mateEquiv (liftedAdjunction J Λ K R L LM adj e hscalar) adj e.inv).natTrans =
      (liftedForgetIso J Λ K R).hom := by
  apply NatTrans.ext
  funext G
  change (mateEquiv (liftedAdjunction J Λ K R L LM adj e hscalar) adj e.inv).app G = 𝟙 _
  apply (adj.homEquiv _ _).symm.injective
  calc
    (adj.homEquiv _ _).symm
        ((mateEquiv (liftedAdjunction J Λ K R L LM adj e hscalar) adj e.inv).app G) =
        (e.app ((liftedFunctor J Λ K R).obj G)).inv ≫
          (forgetSheaf J Λ).map
            ((liftedAdjunction J Λ K R L LM adj e hscalar).counit.app G) := by
      rw [adj.homEquiv_counit]
      exact mateEquiv_counit (liftedAdjunction J Λ K R L LM adj e hscalar) adj e.inv G
    _ = adj.counit.app ((forgetSheaf J Λ).obj G) := by
      rw [lifted_counit_forget, Iso.inv_hom_id_assoc]
    _ = (adj.homEquiv _ _).symm (𝟙 _) := (adj.homEquiv_symm_id _).symm


end AlgebraicGeometry.Scheme.Etale.UpperShriekModuleConstruction

namespace AlgebraicGeometry.Scheme.Etale.UpperShriekModuleConstruction
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (Λ : Type w) [Ring Λ]
variable [J.HasSheafCompose (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]
variable [HasSheafify J (ModuleCat.{w} Λ)] [HasSheafify J AddCommGrpCat.{w}]
variable [J.PreservesSheafification (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]

/-- The standard comparison between forgetting coefficients and sheafification. -/
def coefficientIso := sheafComposeNatIso J
  (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})
  (sheafificationAdjunction J (ModuleCat.{w} Λ))
  (sheafificationAdjunction J AddCommGrpCat.{w})

/-- The sheafification comparison preserves each scalar endomorphism. -/
theorem coefficient_scalar (P : Cᵒᵖ ⥤ ModuleCat.{w} Λ) (r : Λ) :
    (presheafToSheaf J AddCommGrpCat.{w}).map
        (whiskerLeft P (ModuleCat.smulNatTrans Λ r)) ≫
      (coefficientIso J Λ).hom.app P =
    (coefficientIso J Λ).hom.app P ≫
      action J Λ ((presheafToSheaf J (ModuleCat.{w} Λ)).obj P) r := by
  let adjM := sheafificationAdjunction J (ModuleCat.{w} Λ)
  let adjA := sheafificationAdjunction J AddCommGrpCat.{w}
  let U := forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}
  let σ := whiskerLeft P (ModuleCat.smulNatTrans Λ r)
  have fac : adjA.unit.app (P ⋙ U) ≫
      (sheafToPresheaf J AddCommGrpCat.{w}).map ((coefficientIso J Λ).hom.app P) =
        whiskerRight (adjM.unit.app P) U :=
    sheafComposeNatTrans_fac J U adjM adjA P
  apply (adjA.homEquiv _ _).injective
  rw [adjA.homEquiv_unit, adjA.homEquiv_unit]
  rw [(sheafToPresheaf J AddCommGrpCat.{w}).map_comp,
    (sheafToPresheaf J AddCommGrpCat.{w}).map_comp]
  have hn := adjA.unit.naturality σ
  change σ ≫ adjA.unit.app (P ⋙ U) = adjA.unit.app (P ⋙ U) ≫
    (sheafToPresheaf J AddCommGrpCat.{w}).map
      ((presheafToSheaf J AddCommGrpCat.{w}).map σ) at hn
  rw [← Category.assoc, ← hn, Category.assoc, fac, ← Category.assoc, fac]
  apply NatTrans.ext
  funext V
  exact (ModuleCat.smul_naturality ((adjM.unit.app P).app V) r).symm

/-- Scalar compatibility for the specified inverse sheafification comparison. -/
theorem coefficient_inv_scalar (P : Cᵒᵖ ⥤ ModuleCat.{w} Λ) (r : Λ) :
    action J Λ ((presheafToSheaf J (ModuleCat.{w} Λ)).obj P) r ≫
        (coefficientIso J Λ).inv.app P =
      (coefficientIso J Λ).inv.app P ≫
        (presheafToSheaf J AddCommGrpCat.{w}).map
          (whiskerLeft P (ModuleCat.smulNatTrans Λ r)) := by
  change action J Λ ((presheafToSheaf J (ModuleCat.{w} Λ)).obj P) r ≫
      ((coefficientIso J Λ).app P).inv =
    ((coefficientIso J Λ).app P).inv ≫
      (presheafToSheaf J AddCommGrpCat.{w}).map
        (whiskerLeft P (ModuleCat.smulNatTrans Λ r))
  have h := coefficient_scalar J Λ P r
  change (presheafToSheaf J AddCommGrpCat.{w}).map
      (whiskerLeft P (ModuleCat.smulNatTrans Λ r)) ≫
        ((coefficientIso J Λ).app P).hom =
      ((coefficientIso J Λ).app P).hom ≫
        action J Λ ((presheafToSheaf J (ModuleCat.{w} Λ)).obj P) r at h
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc,
    Category.comp_id] using! congrArg
      (fun k ↦ ((coefficientIso J Λ).app P).inv ≫ k ≫
        ((coefficientIso J Λ).app P).inv) h.symm


end AlgebraicGeometry.Scheme.Etale.UpperShriekModuleConstruction
namespace AlgebraicGeometry.Scheme.Etale
open UpperShriekModuleConstruction
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
variable (Λ : Type u) [Ring Λ]
variable [X.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [Y.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]

omit [Y.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})] in
private theorem lowerShriekModulePresheaf_forget_ι (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (V : Y.Etale) (A : FiniteSupport.Admissible f V) :
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        (colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A) ≫
      (lowerShriekModulePresheaf_forget f Λ F).app (op V) =
    FiniteSupport.moduleSections_forget f Λ F A ≫
      colimit.ι (FiniteSupport.diagram f (etaleModuleForget Λ F) V) A := by
  simp only [lowerShriekModulePresheaf_forget,
    ι_preservesColimitIso_hom_assoc, ι_colimMap]
  rfl

omit [Y.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})] in
private theorem lowerShriekModulePresheaf_forget_action (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (r : Λ) :
    whiskerLeft ((lowerShriekModulePresheaf f Λ).obj F) (ModuleCat.smulNatTrans Λ r) ≫
        lowerShriekModulePresheaf_forget f Λ F =
      lowerShriekModulePresheaf_forget f Λ F ≫
        (lowerShriekPresheaf f).map (action X.smallEtaleTopology Λ F r) := by
  apply NatTrans.ext
  funext V
  apply (isColimitOfPreserves (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
    (colimit.isColimit (FiniteSupport.moduleDiagram f Λ F V.unop))).hom_ext
  intro A
  change (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
      (colimit.ι (FiniteSupport.moduleDiagram f Λ F V.unop) A) ≫
        ((colimit (FiniteSupport.moduleDiagram f Λ F V.unop)).smul r ≫
          (lowerShriekModulePresheaf_forget f Λ F).app V) =
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
      (colimit.ι (FiniteSupport.moduleDiagram f Λ F V.unop) A) ≫
        ((lowerShriekModulePresheaf_forget f Λ F).app V ≫
          colimMap (FiniteSupport.mapDiagram f
            (action X.smallEtaleTopology Λ F r) V.unop))
  have h :
      (FiniteSupport.moduleSections f Λ F A).smul r ≫
          FiniteSupport.moduleSections_forget f Λ F A =
        FiniteSupport.moduleSections_forget f Λ F A ≫
          (FiniteSupport.mapDiagram f (action X.smallEtaleTopology Λ F r) V.unop).app A := by
    ext x
    rfl
  rw [← Category.assoc, ModuleCat.smul_naturality, Category.assoc,
    lowerShriekModulePresheaf_forget_ι, ← Category.assoc]
  erw [h]
  erw [Category.assoc, ← ι_colimMap, ← Category.assoc,
    ← lowerShriekModulePresheaf_forget_ι, Category.assoc]

variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [Y.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]

/-- The supported-section comparison intertwines scalar actions, after sheafification. -/
theorem lowerShriekModule_forget_action
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (r : Λ) :
    action Y.smallEtaleTopology Λ ((lowerShriekModule f Λ).obj F) r ≫
        (lowerShriekModule_forgetNatIso f Λ).hom.app F =
      (lowerShriekModule_forgetNatIso f Λ).hom.app F ≫
        (lowerShriek f).map (action X.smallEtaleTopology Λ F r) := by
  change action Y.smallEtaleTopology Λ
        ((presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)).obj
          ((lowerShriekModulePresheaf f Λ).obj F)) r ≫
      ((coefficientIso Y.smallEtaleTopology Λ).inv.app
          ((lowerShriekModulePresheaf f Λ).obj F) ≫
        (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
          (lowerShriekModulePresheaf_forget f Λ F)) =
    ((coefficientIso Y.smallEtaleTopology Λ).inv.app
          ((lowerShriekModulePresheaf f Λ).obj F) ≫
        (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
          (lowerShriekModulePresheaf_forget f Λ F)) ≫
      (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map
        ((lowerShriekPresheaf f).map (action X.smallEtaleTopology Λ F r))
  rw [← Category.assoc, coefficient_inv_scalar, Category.assoc,
    ← (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map_comp,
    lowerShriekModulePresheaf_forget_action,
    (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map_comp,
    Category.assoc]

/-- The inverse lower coefficient comparison intertwines the same scalar actions. -/
theorem lowerShriekModule_forget_inv_action
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (r : Λ) :
    (lowerShriekModule_forgetNatIso f Λ).inv.app F ≫
        action Y.smallEtaleTopology Λ ((lowerShriekModule f Λ).obj F) r =
      (lowerShriek f).map (action X.smallEtaleTopology Λ F r) ≫
        (lowerShriekModule_forgetNatIso f Λ).inv.app F := by
  have h := lowerShriekModule_forget_action f Λ F r
  change action Y.smallEtaleTopology Λ ((lowerShriekModule f Λ).obj F) r ≫
      ((lowerShriekModule_forgetNatIso f Λ).app F).hom =
    ((lowerShriekModule_forgetNatIso f Λ).app F).hom ≫
      (lowerShriek f).map (action X.smallEtaleTopology Λ F r) at h
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc,
    Category.comp_id] using! congrArg
      (fun k ↦ ((lowerShriekModule_forgetNatIso f Λ).app F).inv ≫ k ≫
        ((lowerShriekModule_forgetNatIso f Λ).app F).inv) h


end AlgebraicGeometry.Scheme.Etale

namespace AlgebraicGeometry.Scheme.Etale

/-- An abelian upper-shriek right adjoint is additive. -/
theorem upperShriek_additiveForModules
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f] [LocallyOfFiniteType f]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}] :
    (upperShriek f).Additive := by
  letI : (upperShriek f).IsRightAdjoint := (lowerShriekAdjunction f).isRightAdjoint
  exact leftExactFunctor_le_additiveFunctor _ _ _
    (show PreservesFiniteLimits (upperShriek f) from inferInstance)

/-- The coefficient forgetful functor preserves sheafification. -/
theorem moduleForget_preservesSheafification (Y : Scheme.{u})
    (Λ : Type u) [Ring Λ]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}] :
    Y.smallEtaleTopology.PreservesSheafification
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) := by
  let U := forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}
  letI : U.IsLeftAdjoint :=
    isLeftAdjoint_of_preservesColimits_of_isSeparating
      (isSeparator_separator (ModuleCat.{u} Λ)) U
  exact Sheaf.preservesSheafification_of_adjunction Y.smallEtaleTopology
    (Adjunction.ofIsLeftAdjoint U)

attribute [local instance] upperShriek_additiveForModules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
variable (Λ : Type u) [Ring Λ]
variable [X.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [Y.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [LocallyOfFiniteType f]

/-- Upper shriek transports the scalar action through abelian upper shriek. -/
def upperShriekModule :
    Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ) :=
  UpperShriekModuleConstruction.liftedFunctor Y.smallEtaleTopology Λ
    X.smallEtaleTopology (upperShriek f)

/-- The explicit scalar-action construction of module upper shriek. -/
theorem upperShriekModule_def :
    upperShriekModule f Λ =
      UpperShriekModuleConstruction.liftedFunctor Y.smallEtaleTopology Λ
        X.smallEtaleTopology (upperShriek f) := rfl

/-- The module adjunction is the abelian Hom correspondence restricted to
maps commuting with every scalar. -/
def lowerShriekModuleAdjunction : lowerShriekModule f Λ ⊣ upperShriekModule f Λ := by
  letI := moduleForget_preservesSheafification Y Λ
  exact UpperShriekModuleConstruction.liftedAdjunction Y.smallEtaleTopology Λ
    X.smallEtaleTopology (upperShriek f) (lowerShriek f) (lowerShriekModule f Λ)
    (lowerShriekAdjunction f) (lowerShriekModule_forgetNatIso f Λ)
    (lowerShriekModule_forget_inv_action f Λ)

/-- The explicit module adjunction witnesses that compact-support direct image
is a left adjoint. -/
instance lowerShriekModule_isLeftAdjoint : (lowerShriekModule f Λ).IsLeftAdjoint :=
  (lowerShriekModuleAdjunction f Λ).isLeftAdjoint

/-- The Hom correspondence of the module compact-support adjunction. -/
def lowerShriekModuleAdjunction_homEquiv
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    ((lowerShriekModule f Λ).obj F ⟶ G) ≃ (F ⟶ (upperShriekModule f Λ).obj G) :=
  (lowerShriekModuleAdjunction f Λ).homEquiv F G

variable [Y.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]

/-- The specified mate of the lower coefficient comparison. -/
def upperShriekModule_forgetHom :
    upperShriekModule f Λ ⋙
        sheafCompose X.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ⟶
      sheafCompose Y.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ⋙
        upperShriek f :=
  mateEquiv (lowerShriekModuleAdjunction f Λ) (lowerShriekAdjunction f)
    (lowerShriekModule_forgetNatIso f Λ).inv

/-- The scalar-action construction has the given abelian upper shriek as its
underlying sheaf, with both comparison maps specified. -/
def upperShriekModule_forget :
    upperShriekModule f Λ ⋙
        sheafCompose X.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ≅
      sheafCompose Y.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ⋙
        upperShriek f :=
  UpperShriekModuleConstruction.liftedForgetIso Y.smallEtaleTopology Λ
    X.smallEtaleTopology (upperShriek f)

/-- The explicit forgetful comparison is the mate of the lower comparison. -/
theorem upperShriekModule_forget_hom :
    (upperShriekModule_forget f Λ).hom = upperShriekModule_forgetHom f Λ := by
  exact (UpperShriekModuleConstruction.lifted_mate_eq Y.smallEtaleTopology Λ
    X.smallEtaleTopology (upperShriek f) (lowerShriek f) (lowerShriekModule f Λ)
    (lowerShriekAdjunction f) (lowerShriekModule_forgetNatIso f Λ)
    (lowerShriekModule_forget_inv_action f Λ)).symm

/-- The specified upper mate is invertible, with the explicit comparison as witness. -/
instance upperShriekModule_forgetHom_isIso :
    IsIso (upperShriekModule_forgetHom f Λ) := by
  rw [← upperShriekModule_forget_hom]
  exact (upperShriekModule_forget f Λ).isIso_hom

/-- The module/abelian comparison evaluated at a coefficient sheaf. -/
def upperShriekModule_forget_app
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (sheafCompose X.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).obj
        ((upperShriekModule f Λ).obj G) ≅
      (upperShriek f).obj
        ((sheafCompose Y.smallEtaleTopology
            (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).obj G) :=
  (upperShriekModule_forget f Λ).app G

end AlgebraicGeometry.Scheme.Etale
end
