module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafAdjunction
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Finite-limit descent for the constructed geometric inverse image

The limit comparison is the usual forward map of the actual chart-Kan and
sheafification inverse image. Its reverse glues local preimages on its specified
image sieve. Finite-limit preservation is packaged from those two maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.EtaleTopos

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
variable {I : Type} [SmallCategory I]
variable (K : I ⥤ Sheaf (smallEtaleTopology Y) (Type u))


/-- Evaluation of a preserved limit separates sections by its projections. -/
private theorem evaluated_limit_ext {C : Type*} [Category* C]
    {I : Type} [SmallCategory I] (K : I ⥤ C) [HasLimit K]
    (E : C ⥤ Type u) [PreservesLimit K E]
    (x y : E.obj (limit K))
    (h : ∀ i, E.map (limit.π K i) x = E.map (limit.π K i) y) : x = y := by
  apply (Types.isLimitEquivSections (isLimitOfPreserves E (limit.isLimit K))).injective
  exact Subtype.ext (funext h)

set_option backward.isDefEq.respectTransparency false in
/-- Finite compatible families have local lifts through the actual geometric
limit comparison. The cover is its specified image sieve. -/
instance limitComparisonLocallySurjective [FinCategory I] :
    Sheaf.IsLocallySurjective (limit.post K (inverseImage f)) := by
  classical
  constructor
  intro U s
  let F := inverseImage f
  letI : Finite (Arrow I) :=
    Finite.of_equiv (Σ i j : I, i ⟶ j) (Arrow.equivSigma I).symm
  let si := fun i ↦ (limit.π (K ⋙ F) i).hom.app (op U) s
  apply (smallEtaleTopology X).transitive
    (inverseImage_commonRepresentatives_locally f (fun i ↦ K.obj i) U si)
  rintro V g ⟨a, x, hx⟩
  have hx' (i : I) : inverseImageRepresentative f (K.obj i) a (x i) =
      (F.obj (K.obj i)).obj.map g.op (si i) := hx i
  let T := fun e : Arrow I ↦ K.obj e.right
  let x' := fun e : Arrow I ↦
    ((smallEquivalence Y).functor.map (K.map e.hom)).hom.app a.left (x e.left)
  let y' := fun e : Arrow I ↦ x e.right
  have he (e : Arrow I) : inverseImageRepresentative f (T e) a (x' e) =
      inverseImageRepresentative f (T e) a (y' e) := by
    have hn := ConcreteCategory.congr_hom
      (inverseImageRepresentative_naturality f (K.map e.hom) a) (x e.left)
    change inverseImageRepresentative f (T e) a (x' e) =
      ((F.map (K.map e.hom)).hom.app (op V))
        (inverseImageRepresentative f (K.obj e.left) a (x e.left)) at hn
    rw [hn, hx', NatTrans.naturality_apply, hx']
    congr 1
    exact ConcreteCategory.congr_hom
      (congrArg (fun t ↦ t.hom.app (op U)) (limit.w (K ⋙ F) e.hom)) s
  apply (smallEtaleTopology X).transitive
    (commonRepresentativeEqualizerSieve_mem f T a x' y' he)
  rintro W k ⟨b, p, hp, heq⟩
  apply (smallEtaleTopology X).covering_of_eq_top
  apply (Sieve.mem_iff_pullback_eq_top k).mp
  let E := (smallEquivalence Y).functor ⋙
    sheafToPresheaf (SmallEtale.AtlasCharts.topology Y) (Type u) ⋙
      (evaluation (SmallEtale.AtlasCharts.Site Y)ᵒᵖ (Type u)).obj b.left
  let z := fun i ↦ ((smallEquivalence Y).functor.obj (K.obj i)).obj.map p (x i)
  have hz : ∀ (i j : I) (e : i ⟶ j), E.map (K.map e) (z i) = z j := by
    intro i j e
    have hn := NatTrans.naturality_apply
      ((smallEquivalence Y).functor.map (K.map e)).hom p (x i)
    exact hn.trans (heq (Arrow.mk e))
  let hE := isLimitOfPreserves E (limit.isLimit K)
  let t : E.obj (limit K) := (Types.isLimitEquivSections hE).symm ⟨z, hz _ _⟩
  have ht (i : I) : E.map (limit.π K i) t = z i :=
    Types.isLimitEquivSections_symm_apply hE ⟨z, hz _ _⟩ i
  refine ⟨inverseImageRepresentative f (limit K) b t, ?_⟩
  apply evaluated_limit_ext (K ⋙ F)
    (sheafToPresheaf (smallEtaleTopology X) (Type u) ⋙
      (evaluation (smallEtaleSite X)ᵒᵖ (Type u)).obj (op W))
  intro i
  have hpost := ConcreteCategory.congr_hom
    (congrArg (fun t ↦ t.hom.app (op W)) (limit.post_π K F i))
      (inverseImageRepresentative f (limit K) b t)
  change (limit.π (K ⋙ F) i).hom.app (op W)
      ((limit.post K F).hom.app (op W) _) = _ at hpost
  change (limit.π (K ⋙ F) i).hom.app (op W)
      ((limit.post K F).hom.app (op W) (inverseImageRepresentative f (limit K) b t)) =
    (limit.π (K ⋙ F) i).hom.app (op W) ((limit (K ⋙ F)).obj.map (k ≫ g).op s)
  rw [hpost]
  have hn := ConcreteCategory.congr_hom
    (inverseImageRepresentative_naturality f (limit.π K i) b) t
  change inverseImageRepresentative f (K.obj i) b (E.map (limit.π K i) t) =
    (F.map (limit.π K i)).hom.app (op W)
      (inverseImageRepresentative f (limit K) b t) at hn
  refine hn.symm.trans ((congrArg (inverseImageRepresentative f (K.obj i) b) (ht i)).trans ?_)
  have hr := ConcreteCategory.congr_hom
    (inverseImageRepresentative_refine f (K.obj i) k a b p hp) (x i)
  change inverseImageRepresentative f (K.obj i) b (z i) =
    (F.obj (K.obj i)).obj.map k.op (inverseImageRepresentative f (K.obj i) a (x i)) at hr
  refine hr.trans ((congrArg ((F.obj (K.obj i)).obj.map k.op) (hx' i)).trans ?_)
  have hc : (F.obj (K.obj i)).obj.map k.op ((F.obj (K.obj i)).obj.map g.op (si i)) =
      (F.obj (K.obj i)).obj.map (k ≫ g).op (si i) :=
    (ConcreteCategory.congr_hom ((F.obj (K.obj i)).obj.map_comp g.op k.op) (si i)).symm
  exact hc.trans (NatTrans.naturality_apply (limit.π (K ⋙ F) i).hom (k ≫ g).op s).symm

set_option backward.isDefEq.respectTransparency false in
/-- Two local lifts of a finite compatible family coincide locally. -/
instance limitComparisonLocallyInjective [FinCategory I] :
    Sheaf.IsLocallyInjective (limit.post K (inverseImage f)) := by
  classical
  constructor
  intro U s t h
  let F := inverseImage f
  let st : Bool → ((F.obj (limit K)).obj.obj U) := fun i ↦ if i then t else s
  apply (smallEtaleTopology X).transitive
    (inverseImage_commonRepresentatives_locally f (fun _ : Bool ↦ limit K) U.unop st)
  rintro V g ⟨a, x, hx⟩
  have hx₀ : inverseImageRepresentative f (limit K) a (x false) =
      (F.obj (limit K)).obj.map g.op s := hx false
  have hx₁ : inverseImageRepresentative f (limit K) a (x true) =
      (F.obj (limit K)).obj.map g.op t := hx true
  let x' := fun i ↦ ((smallEquivalence Y).functor.map (limit.π K i)).hom.app a.left (x false)
  let y' := fun i ↦ ((smallEquivalence Y).functor.map (limit.π K i)).hom.app a.left (x true)
  have he (i : I) : inverseImageRepresentative f (K.obj i) a (x' i) =
      inverseImageRepresentative f (K.obj i) a (y' i) := by
    have hn := inverseImageRepresentative_naturality f (limit.π K i) a
    have hs := ConcreteCategory.congr_hom hn (x false)
    have ht := ConcreteCategory.congr_hom hn (x true)
    change inverseImageRepresentative f (K.obj i) a (x' i) =
      (F.map (limit.π K i)).hom.app (op V)
        (inverseImageRepresentative f (limit K) a (x false)) at hs
    change inverseImageRepresentative f (K.obj i) a (y' i) =
      (F.map (limit.π K i)).hom.app (op V)
        (inverseImageRepresentative f (limit K) a (x true)) at ht
    rw [hs, ht, hx₀, hx₁, NatTrans.naturality_apply, NatTrans.naturality_apply]
    congr 1
    have hw := congrArg (fun z ↦ (limit.π (K ⋙ F) i).hom.app U z) h
    have hπ := congrArg (fun t ↦ t.hom.app U) (limit.post_π K F i)
    exact (ConcreteCategory.congr_hom hπ s).symm.trans
      (hw.trans (ConcreteCategory.congr_hom hπ t))
  apply (smallEtaleTopology X).transitive
    (commonRepresentativeEqualizerSieve_mem f (fun i ↦ K.obj i) a x' y' he)
  rintro W k ⟨b, p, hp, heq⟩
  apply (smallEtaleTopology X).covering_of_eq_top
  apply (Sieve.mem_iff_pullback_eq_top k).mp
  have he : ((smallEquivalence Y).functor.obj (limit K)).obj.map p (x false) =
      ((smallEquivalence Y).functor.obj (limit K)).obj.map p (x true) := by
    apply evaluated_limit_ext K ((smallEquivalence Y).functor ⋙
      sheafToPresheaf (SmallEtale.AtlasCharts.topology Y) (Type u) ⋙
        (evaluation (SmallEtale.AtlasCharts.Site Y)ᵒᵖ (Type u)).obj b.left)
    intro i
    exact (NatTrans.naturality_apply
      ((smallEquivalence Y).functor.map (limit.π K i)).hom p (x false)).trans
        ((heq i).trans (NatTrans.naturality_apply
          ((smallEquivalence Y).functor.map (limit.π K i)).hom p (x true)).symm)
  have hr := inverseImageRepresentative_refine f (limit K) k a b p hp
  have hs := ConcreteCategory.congr_hom hr (x false)
  have ht := ConcreteCategory.congr_hom hr (x true)
  change inverseImageRepresentative f (limit K) b
      (((smallEquivalence Y).functor.obj (limit K)).obj.map p (x false)) =
    (F.obj (limit K)).obj.map k.op (inverseImageRepresentative f (limit K) a (x false)) at hs
  change inverseImageRepresentative f (limit K) b
      (((smallEquivalence Y).functor.obj (limit K)).obj.map p (x true)) =
    (F.obj (limit K)).obj.map k.op (inverseImageRepresentative f (limit K) a (x true)) at ht
  change (F.obj (limit K)).obj.map (k ≫ g).op s =
    (F.obj (limit K)).obj.map (k ≫ g).op t
  simpa only [op_comp, Functor.map_comp, types_comp_apply, hx₀, hx₁] using
    hs.symm.trans ((congrArg (inverseImageRepresentative f (limit K) b) he).trans ht)

/-- The actual finite-limit comparison with its reverse by image-sieve descent. -/
def finiteLimitIso [FinCategory I] :
    (inverseImage f).obj (limit K) ≅ limit (K ⋙ inverseImage f) :=
  Sheaf.isoOfLocallyBijective (limit.post K (inverseImage f))

@[simp]
theorem finiteLimitIso_hom [FinCategory I] :
    (finiteLimitIso f K).hom = limit.post K (inverseImage f) := rfl

/-- The reverse section is precisely the glued family of local preimages. -/
@[simp]
theorem finiteLimitIso_inv_app [FinCategory I] (U : (smallEtaleSite X)ᵒᵖ)
    (s : (limit (K ⋙ inverseImage f)).obj.obj U) :
    (finiteLimitIso f K).inv.hom.app U s =
      Sheaf.localInverseSection (limit.post K (inverseImage f)) U s := rfl

/-- A cone is lifted by the genuine target limit lift followed by local descent. -/
def finiteLimitLift [FinCategory I] (c : Cone (K ⋙ inverseImage f)) :
    c.pt ⟶ (inverseImage f).obj (limit K) :=
  limit.lift _ c ≫ (finiteLimitIso f K).inv

set_option backward.isDefEq.respectTransparency false in
/-- The mapped chosen limit has the specified lift and its universal laws. -/
def finiteLimitIsLimit [FinCategory I] :
    IsLimit ((inverseImage f).mapCone (limit.cone K)) where
  lift := finiteLimitLift f K
  fac := by
    intro c i
    change (limit.lift _ c ≫ (finiteLimitIso f K).inv) ≫
      (inverseImage f).map (limit.π K i) = c.π.app i
    have hπ : (finiteLimitIso f K).inv ≫ (inverseImage f).map (limit.π K i) =
        limit.π (K ⋙ inverseImage f) i := by
      rw [← limit.post_π K (inverseImage f) i]
      change (finiteLimitIso f K).inv ≫
        ((finiteLimitIso f K).hom ≫ limit.π (K ⋙ inverseImage f) i) = _
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun q ↦ limit.lift _ c ≫ q) hπ).trans (limit.lift_π c i))
  uniq := by
    intro c m hm
    apply (cancel_mono (finiteLimitIso f K).hom).mp
    change m ≫ (finiteLimitIso f K).hom =
      (limit.lift _ c ≫ (finiteLimitIso f K).inv) ≫ (finiteLimitIso f K).hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply limit.hom_ext
    intro i
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun q ↦ m ≫ q) (limit.post_π K (inverseImage f) i)).trans
        ((hm i).trans (limit.lift_π c i).symm))

/-- The constructed geometric inverse image preserves finite limits using the
explicit mapped-cone limit data. -/
instance leftExact : PreservesFiniteLimits (inverseImage f) where
  preservesFiniteLimits I _ _ :=
    { preservesLimit := fun {K} ↦
        preservesLimit_of_preserves_limit_cone (limit.isLimit K)
          (finiteLimitIsLimit f K) }

end AlgebraicGeometry.AlgebraicSpace.EtaleTopos
