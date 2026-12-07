module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Stalk.Forward

/-!
# Two-stage shrinking of finite étale neighbourhoods

Finite open components, affine landing neighbourhoods, and the second shrinking
to the rank-one locus used by the inverse stalk comparison.
The forward comparison is re-exported from `Stalk.Forward`.
-/

@[expose] public section

open CategoryTheory hiding Over
open CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology.Point
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.Hom
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

open FiniteSupport

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [fQuasiFinite : LocallyQuasiFinite f]
  [fLocallyFiniteType : LocallyOfFiniteType f]
variable (ybar : GeometricPoint Y)

/-- The image of a geometric lift of `x̄` under `U ⟶ Y` is the image of `ȳ`. -/
theorem finiteNeighborhood_comp_image_eq (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (U.hom ≫ f) (u.left (default : Spec (.of ybar.K))) = ybar.image := by
  change (u.left ≫ U.hom ≫ f) (default : Spec (.of ybar.K)) =
    ybar.hom (default : Spec (.of ybar.K))
  have hu : u.left ≫ U.hom = x.lift := CategoryTheory.Over.w u
  rw [← Category.assoc, hu]
  exact congrArg (fun t : Spec (.of ybar.K) ⟶ Y ↦ t (default : Spec (.of ybar.K))) x.fac

/-- Data of a finite-open fibre decomposition after an étale base neighbourhood.
The properties of this data are kept separately in `ShrunkFiberNeighborhood.IsValid`.
No finiteness hypothesis or choice of a geometric lift is part of the data type. -/
structure ShrunkFiberNeighborhood {A B : Scheme.{u}} (g : A ⟶ B) (s : B) (n : ℕ) where
  ordinary : Scheme.EtaleNeighborhood B s
  multiplicity : Fin n → ℕ
  family : ∀ i, Fin (multiplicity i) → (pullback g ordinary.toEtale.hom).Opens
  selected : ∀ i j, family i j

/-- The finite-open decomposition laws, with the point equation named so that the
residue-field laws refer to the same transport. These are properties of specified data,
not a new existence statement from which a neighbourhood is selected. -/
structure ShrunkFiberNeighborhood.IsValid {A B : Scheme.{u}} {g : A ⟶ B} {s : B}
    {n : ℕ} (D : ShrunkFiberNeighborhood g s n) (x : Fin n → A) : Prop where
  isFinite : ∀ i j, IsFinite ((D.family i j).ι ≫ pullback.snd g D.ordinary.toEtale.hom)
  point_law : ∀ i j, ((D.family i j).ι ≫ pullback.snd g D.ordinary.toEtale.hom)
    (D.selected i j) = D.ordinary.point
  unique : ∀ i j (w : D.family i j),
    ((D.family i j).ι ≫ pullback.snd g D.ordinary.toEtale.hom) w = D.ordinary.point →
      w = D.selected i j
  residue_finite : ∀ i j,
    ((Scheme.residueFieldCongr (point_law i j)).inv ≫
      ((D.family i j).ι ≫ pullback.snd g D.ordinary.toEtale.hom).residueFieldMap
        (D.selected i j)).hom.Finite
  residue_pure : ∀ i j,
    ((Scheme.residueFieldCongr (point_law i j)).inv ≫
      ((D.family i j).ι ≫ pullback.snd g D.ordinary.toEtale.hom).residueFieldMap
        (D.selected i j)).hom.IsPurelyInseparable
  distinct : Function.Injective (fun a : Σ i, Fin (D.multiplicity i) ↦
    (D.family a.1 a.2).ι (D.selected a.1 a.2))
  mapsTo : ∀ i j, pullback.fst g D.ordinary.toEtale.hom
    ((D.family i j).ι (D.selected i j)) = x i
  exhaust : ∀ i (w : (pullback g D.ordinary.toEtale.hom : Scheme.{u})),
    pullback.snd g D.ordinary.toEtale.hom w = D.ordinary.point →
    pullback.fst g D.ordinary.toEtale.hom w = x i →
      ∃ j, w = (D.family i j).ι (D.selected i j)

include fQuasiFinite fLocallyFiniteType

/-- An étale neighbourhood admitting finite open components through the chosen fibre point. -/
@[irreducible]
def finiteNeighborhood (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :=
  let hType : LocallyOfFiniteType (U.hom ≫ f) :=
    @locallyOfFiniteType_comp _ _ _ U.hom f
      (@AlgebraicGeometry.instLocallyOfFiniteTypeOfLocallyOfFinitePresentation _ _ U.hom
        (@AlgebraicGeometry.instLocallyOfFinitePresentationOfSmooth _ _ U.hom
          (@AlgebraicGeometry.Etale.instSmooth _ _ U.hom U.prop))) fLocallyFiniteType
  let hQuasi : LocallyQuasiFinite (U.hom ≫ f) :=
    MorphismProperty.comp_mem (@LocallyQuasiFinite) U.hom f
      (AlgebraicGeometry.Etale.locallyQuasiFinite U.prop) fQuasiFinite
  @finiteOpenEtaleNeighborhoodsPurelyInseparable _ _ (U.hom ≫ f) hType
    ybar.image 1 (fun _ ↦ u.left (default : Spec (.of ybar.K)))
    (fun _ ↦ finiteNeighborhood_comp_image_eq f ybar x U u)
    (fun {a b} _ ↦ Subsingleton.elim a b)
    (fun _ ↦ (@Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber _ _
      (U.hom ≫ f) hType _).mp
      (@Scheme.Hom.quasiFiniteAt _ _ (U.hom ≫ f) hQuasi
        (u.left (default : Spec (.of ybar.K)))))

/-- The existing Sigma data, repackaged without selecting a new neighbourhood.
All later affine and rank-one shrinkings still use the specified constructions below. -/
def shrunkFiberNeighborhood (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    ShrunkFiberNeighborhood (U.hom ≫ f) ybar.image 1 where
  ordinary := (finiteNeighborhood f ybar x U u).1
  multiplicity := (finiteNeighborhood f ybar x U u).2.1
  family := (finiteNeighborhood f ybar x U u).2.2.1
  selected := (finiteNeighborhood f ybar x U u).2.2.2.1

/-- An étale neighbourhood of the image point with a finite-open decomposition. -/
def finiteNeighborhoodOrdinary (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    Scheme.EtaleNeighborhood Y ybar.image :=
  (finiteNeighborhood f ybar x U u).1

/-- The étale scheme underlying the selected pointed neighbourhood. -/
def finiteNeighborhoodBaseEtale (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) : Y.Etale :=
  (finiteNeighborhoodOrdinary f ybar x U u).toEtale

/-- The geometric base point lifts to the selected étale neighbourhood. -/
@[irreducible]
def finiteNeighborhoodBaseLiftExists (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :=
  @exists_fac_of_etale_of_isSepClosed _ _
    (finiteNeighborhoodBaseEtale f ybar x U u).hom
    (finiteNeighborhoodBaseEtale f ybar x U u).prop
    ybar.K _ (@IsSepClosed.of_isAlgClosed _ _ ybar.isAlgClosed) ybar.hom
    (finiteNeighborhoodOrdinary f ybar x U u).point
    (EtaleNeighborhood.map_point _)

/-- A lift of the geometric base point to the selected étale neighbourhood. -/
def finiteNeighborhoodBaseLiftScheme (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    Spec (.of ybar.K) ⟶ (finiteNeighborhoodBaseEtale f ybar x U u).left :=
  Classical.choose (finiteNeighborhoodBaseLiftExists f ybar x U u)

/-- The chosen lift of `ȳ` lies over `ȳ`. -/
theorem finiteNeighborhoodBaseLiftScheme_fac (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    finiteNeighborhoodBaseLiftScheme f ybar x U u ≫
        (finiteNeighborhoodBaseEtale f ybar x U u).hom =
      ybar.hom :=
  (Classical.choose_spec (finiteNeighborhoodBaseLiftExists f ybar x U u)).1

/-- The chosen lift of `ȳ` hits the distinguished point of the neighbourhood. -/
theorem finiteNeighborhoodBaseLiftScheme_apply (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    finiteNeighborhoodBaseLiftScheme f ybar x U u default =
      (finiteNeighborhoodOrdinary f ybar x U u).point :=
  (Classical.choose_spec (finiteNeighborhoodBaseLiftExists f ybar x U u)).2

/-- The pointed étale lift of the geometric base point. -/
def finiteNeighborhoodBaseLift (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (toSmallEtalePoint ybar).fiber.obj
      (finiteNeighborhoodBaseEtale f ybar x U u) :=
  CategoryTheory.Over.homMk (finiteNeighborhoodBaseLiftScheme f ybar x U u)
    (finiteNeighborhoodBaseLiftScheme_fac f ybar x U u)

/-- Compatibility of the pairing lift into `U ×_Y V`. -/
theorem finiteNeighborhoodPullbackLift_fac (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    u.left ≫ U.hom ≫ f =
      finiteNeighborhoodBaseLiftScheme f ybar x U u ≫
        (finiteNeighborhoodBaseEtale f ybar x U u).hom := by
  rw [finiteNeighborhoodBaseLiftScheme_fac]
  change u.left ≫ U.hom ≫ f = ybar.hom
  have hu : u.left ≫ U.hom = x.lift := CategoryTheory.Over.w u
  rw [← Category.assoc, hu]
  exact x.fac

/-- The pairing of the two geometric lifts into the fibre product. -/
def finiteNeighborhoodPullbackLift (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    Spec (.of ybar.K) ⟶
      pullback (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom :=
  pullback.lift u.left (finiteNeighborhoodBaseLiftScheme f ybar x U u)
    (finiteNeighborhoodPullbackLift_fac f ybar x U u)

/-- The underlying point of the pairing of the geometric lifts. -/
def finiteNeighborhoodPullbackPoint (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :=
  finiteNeighborhoodPullbackLift f ybar x U u (default : Spec (.of ybar.K))

/-- The numbers of finite-open components above the selected fibre points. -/
def finiteNeighborhoodMultiplicity (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) : Fin 1 → ℕ :=
  (finiteNeighborhood f ybar x U u).2.1

/-- The finite-open family of finite opens over the unique selected point. -/
def finiteNeighborhoodFamily (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    ∀ i, Fin (finiteNeighborhoodMultiplicity f ybar x U u i) →
      (pullback (U.hom ≫ f)
        (finiteNeighborhoodBaseEtale f ybar x U u).hom).Opens :=
  (finiteNeighborhood f ybar x U u).2.2.1

/-- Selected fibre points of the finite-open family. -/
def finiteNeighborhoodSelected (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    ∀ i (j : Fin (finiteNeighborhoodMultiplicity f ybar x U u i)),
      finiteNeighborhoodFamily f ybar x U u i j :=
  (finiteNeighborhood f ybar x U u).2.2.2.1

/-- The pairing of `x̄` with the étale neighbourhood lies over the
distinguished point of that neighbourhood. -/
theorem finiteNeighborhoodPullbackPoint_snd (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (pullback.snd (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom)
        (finiteNeighborhoodPullbackPoint f ybar x U u) =
      (finiteNeighborhoodOrdinary f ybar x U u).point := by
  change (finiteNeighborhoodPullbackLift f ybar x U u ≫ pullback.snd _ _) default = _
  rw [finiteNeighborhoodPullbackLift, pullback.lift_snd]
  exact finiteNeighborhoodBaseLiftScheme_apply f ybar x U u

/-- The pairing of `x̄` with the étale neighbourhood maps to the original
lift of `x̄`. -/
theorem finiteNeighborhoodPullbackPoint_fst (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (pullback.fst (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom)
        (finiteNeighborhoodPullbackPoint f ybar x U u) =
      u.left (default : Spec (.of ybar.K)) := by
  change (finiteNeighborhoodPullbackLift f ybar x U u ≫ pullback.fst _ _) default = _
  rw [finiteNeighborhoodPullbackLift, pullback.lift_fst]
  rfl

/-- The finite-open family has finite structure maps and the specified fibre decomposition. -/
@[irreducible]
def finiteNeighborhoodInner (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :=
  (finiteNeighborhood f ybar x U u).2.2.2.2

/-- Unpack the existing certificate once, entirely in `Prop`. -/
theorem shrunkFiberNeighborhood_isValid (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (shrunkFiberNeighborhood f ybar x U u).IsValid
      (fun _ ↦ u.left (default : Spec (.of ybar.K))) := by
  rcases finiteNeighborhoodInner f ybar x U u with
    ⟨hfinite, hpoint, hunique, hresidue, hpure, hdistinct, hmaps, hexhaust⟩
  exact ⟨hfinite, hpoint, hunique, hresidue, hpure, hdistinct, hmaps, hexhaust⟩

/-- Each selected open component is finite over the étale neighbourhood. -/
theorem finiteNeighborhoodFamily_isFinite (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    ∀ i j, IsFinite
      ((finiteNeighborhoodFamily f ybar x U u i j).ι ≫
        pullback.snd (U.hom ≫ f)
          (finiteNeighborhoodBaseEtale f ybar x U u).hom) :=
  (shrunkFiberNeighborhood_isValid f ybar x U u).isFinite

/-- Exhaustiveness of the finite-open family over the unique selected point. -/
@[irreducible]
def finiteNeighborhoodExhaust (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    ∀ i (w : (pullback (U.hom ≫ f)
        (finiteNeighborhoodBaseEtale f ybar x U u).hom : Scheme.{u})),
      pullback.snd (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom w =
        (finiteNeighborhoodOrdinary f ybar x U u).point →
      pullback.fst (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom w =
        u.left (default : Spec (.of ybar.K)) →
      ∃ j, w = (finiteNeighborhoodFamily f ybar x U u i j).ι
        (finiteNeighborhoodSelected f ybar x U u i j) :=
  (shrunkFiberNeighborhood_isValid f ybar x U u).exhaust

/-- The unique finite-open component containing the pairing of `x̄`. -/
def finiteNeighborhoodIndex (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    Fin (finiteNeighborhoodMultiplicity f ybar x U u (0 : Fin 1)) :=
  Classical.choose
    (finiteNeighborhoodExhaust f ybar x U u (0 : Fin 1)
      (finiteNeighborhoodPullbackPoint f ybar x U u)
      (finiteNeighborhoodPullbackPoint_snd f ybar x U u)
      (finiteNeighborhoodPullbackPoint_fst f ybar x U u))

/-- Finite open of `U ×_Y V` in the selected finite-open decomposition through the pairing of
`x̄`, namely the unique family component containing that pairing. -/
def finiteNeighborhoodOpen (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (pullback (U.hom ≫ f)
      (finiteNeighborhoodBaseEtale f ybar x U u).hom).Opens :=
  finiteNeighborhoodFamily f ybar x U u (0 : Fin 1)
    (finiteNeighborhoodIndex f ybar x U u)

/-- The selected selected finite open is finite over the étale neighbourhood. -/
theorem finiteNeighborhoodOpen_isFinite (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    IsFinite
      ((finiteNeighborhoodOpen f ybar x U u).ι ≫
        pullback.snd (U.hom ≫ f)
          (finiteNeighborhoodBaseEtale f ybar x U u).hom) :=
  finiteNeighborhoodFamily_isFinite f ybar x U u (0 : Fin 1)
    (finiteNeighborhoodIndex f ybar x U u)

set_option maxHeartbeats 1000000 in
/-- The pairing of `x̄` is the selected fibre point of its finite-open
component. -/
theorem finiteNeighborhoodIndex_spec (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    finiteNeighborhoodPullbackPoint f ybar x U u =
      (finiteNeighborhoodFamily f ybar x U u (0 : Fin 1)
          (finiteNeighborhoodIndex f ybar x U u)).ι
        (finiteNeighborhoodSelected f ybar x U u (0 : Fin 1)
          (finiteNeighborhoodIndex f ybar x U u)) := by
  unfold finiteNeighborhoodIndex
  exact @Classical.choose_spec
    (Fin (finiteNeighborhoodMultiplicity f ybar x U u (0 : Fin 1)))
    (fun j ↦ finiteNeighborhoodPullbackPoint f ybar x U u =
      (finiteNeighborhoodFamily f ybar x U u (0 : Fin 1) j).ι
        (finiteNeighborhoodSelected f ybar x U u (0 : Fin 1) j))
    (finiteNeighborhoodExhaust f ybar x U u (0 : Fin 1)
      (finiteNeighborhoodPullbackPoint f ybar x U u)
      (finiteNeighborhoodPullbackPoint_snd f ybar x U u)
      (finiteNeighborhoodPullbackPoint_fst f ybar x U u))

/-- The exhaustive branch index is uniquely determined by the pairing point. -/
theorem finiteNeighborhoodIndex_unique (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U)
    (j : Fin (finiteNeighborhoodMultiplicity f ybar x U u (0 : Fin 1)))
    (hj : finiteNeighborhoodPullbackPoint f ybar x U u =
      (finiteNeighborhoodFamily f ybar x U u (0 : Fin 1) j).ι
        (finiteNeighborhoodSelected f ybar x U u (0 : Fin 1) j)) :
    j = finiteNeighborhoodIndex f ybar x U u := by
  have hd := (shrunkFiberNeighborhood_isValid f ybar x U u).distinct
  have h := @hd ⟨0, j⟩ ⟨0, finiteNeighborhoodIndex f ybar x U u⟩
    (hj.symm.trans (finiteNeighborhoodIndex_spec f ybar x U u))
  simpa only [finiteNeighborhoodMultiplicity, shrunkFiberNeighborhood,
    Sigma.mk.inj_iff, heq_eq_eq, true_and] using h

/-- Selected fibre point of the selected finite open over `ȳ`. -/
def finiteNeighborhoodPoint (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    finiteNeighborhoodOpen f ybar x U u :=
  ⟨finiteNeighborhoodPullbackPoint f ybar x U u, by
    rw [finiteNeighborhoodIndex_spec f ybar x U u]
    exact (finiteNeighborhoodSelected f ybar x U u (0 : Fin 1)
      (finiteNeighborhoodIndex f ybar x U u)).property⟩

set_option maxHeartbeats 1000000 in
/-- The selected finite-open component is finite over the base, has a unique
geometric point over `v̄`, and that point maps to the original lift of `x̄`. -/
theorem finiteNeighborhoodOpen_spec (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    IsFinite
        ((finiteNeighborhoodOpen f ybar x U u).ι ≫
          pullback.snd (U.hom ≫ f)
            (finiteNeighborhoodBaseEtale f ybar x U u).hom) ∧
      (∀ w : finiteNeighborhoodOpen f ybar x U u,
        ((finiteNeighborhoodOpen f ybar x U u).ι ≫
              pullback.snd (U.hom ≫ f)
                (finiteNeighborhoodBaseEtale f ybar x U u).hom)
            w =
          (finiteNeighborhoodOrdinary f ybar x U u).point →
        w = finiteNeighborhoodPoint f ybar x U u) ∧
      pullback.fst (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom
          ((finiteNeighborhoodOpen f ybar x U u).ι
            (finiteNeighborhoodPoint f ybar x U u)) =
        u.left (default : Spec (.of ybar.K)) := by
  refine ⟨finiteNeighborhoodOpen_isFinite f ybar x U u, ?_,
    finiteNeighborhoodPullbackPoint_fst f ybar x U u⟩
  intro w hw
  have hu := (shrunkFiberNeighborhood_isValid f ybar x U u).unique
  apply Subtype.ext
  change w.val = finiteNeighborhoodPullbackPoint f ybar x U u
  exact (congrArg (fun t : finiteNeighborhoodOpen f ybar x U u ↦ t.val)
    (hu (0 : Fin 1) (finiteNeighborhoodIndex f ybar x U u) w hw)).trans
      (finiteNeighborhoodIndex_spec f ybar x U u).symm

/-- The morphism from the selected finite open into the base change `X_V`. -/
def finiteNeighborhoodToBaseChange (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (finiteNeighborhoodOpen f ybar x U u).toScheme ⟶
      baseChangeScheme f (finiteNeighborhoodBaseEtale f ybar x U u) :=
  (finiteNeighborhoodOpen f ybar x U u).ι ≫
    pullback.map (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom f
      (finiteNeighborhoodBaseEtale f ybar x U u).hom U.hom (𝟙 _) (𝟙 _)
      rfl
      ((Category.comp_id
          (finiteNeighborhoodBaseEtale f ybar x U u).hom).trans
        (Category.id_comp
          (finiteNeighborhoodBaseEtale f ybar x U u).hom).symm) ≫
    (pullbackSymmetry f (finiteNeighborhoodBaseEtale f ybar x U u).hom).hom

/-- Existence of an affine open of `X_V` containing the image of the selected pairing. -/
theorem exists_sourceAmbientOpen (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    ∃ W' : (baseChangeScheme f
        (finiteNeighborhoodBaseEtale f ybar x U u)).Opens,
      IsAffineOpen W' ∧
        finiteNeighborhoodToBaseChange f ybar x U u
            (finiteNeighborhoodPoint f ybar x U u) ∈ W' := by
  let Z := baseChangeScheme f (finiteNeighborhoodBaseEtale f ybar x U u)
  let z : Z := finiteNeighborhoodToBaseChange f ybar x U u
    (finiteNeighborhoodPoint f ybar x U u)
  let C := Z.affineOpenCover
  let j : Spec (C.X (C.idx z)) ⟶ Z := C.f (C.idx z)
  exact ⟨j.opensRange, isAffineOpen_opensRange j, C.covers z⟩

/-- Affine open `W'` of `X_V` containing the image of the selected pairing. -/
def sourceAmbientOpen (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (baseChangeScheme f (finiteNeighborhoodBaseEtale f ybar x U u)).Opens :=
  let Z := baseChangeScheme f (finiteNeighborhoodBaseEtale f ybar x U u)
  let z : Z := finiteNeighborhoodToBaseChange f ybar x U u
    (finiteNeighborhoodPoint f ybar x U u)
  let C := Z.affineOpenCover
  let j : Spec (C.X (C.idx z)) ⟶ Z := C.f (C.idx z)
  j.opensRange

/-- The chosen open of `X_V` is affine and contains the image of the pairing. -/
theorem sourceAmbientOpen_spec (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    IsAffineOpen (sourceAmbientOpen f ybar x U u) ∧
      finiteNeighborhoodToBaseChange f ybar x U u
          (finiteNeighborhoodPoint f ybar x U u) ∈
        sourceAmbientOpen f ybar x U u := by
  let Z := baseChangeScheme f (finiteNeighborhoodBaseEtale f ybar x U u)
  let z : Z := finiteNeighborhoodToBaseChange f ybar x U u
    (finiteNeighborhoodPoint f ybar x U u)
  let C := Z.affineOpenCover
  let j : Spec (C.X (C.idx z)) ⟶ Z := C.f (C.idx z)
  change IsAffineOpen j.opensRange ∧ z ∈ j.opensRange
  exact ⟨isAffineOpen_opensRange j, C.covers z⟩

/-- Points of the étale neighbourhood over which some point of the finite
open fails to land in `W'`. -/
def finiteNeighborhoodEscape (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    Set (finiteNeighborhoodOrdinary f ybar x U u).toEtale.left :=
  ((finiteNeighborhoodOpen f ybar x U u).ι ≫
      pullback.snd (U.hom ≫ f)
        (finiteNeighborhoodBaseEtale f ybar x U u).hom) ''
    (finiteNeighborhoodToBaseChange f ybar x U u ⁻¹'
      (sourceAmbientOpen f ybar x U u : Set _)ᶜ)

/-- Open of the étale neighbourhood over which the finite open lands in
the chosen ambient open of `X_V`. -/
def shrunkBaseOpen (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (finiteNeighborhoodOrdinary f ybar x U u).toEtale.left.Opens :=
  ⟨(finiteNeighborhoodEscape f ybar x U u)ᶜ, by
    let p := (finiteNeighborhoodOpen f ybar x U u).ι ≫
      pullback.snd (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom
    letI : IsFinite p := finiteNeighborhoodOpen_isFinite f ybar x U u
    exact (p.isClosedMap _
      ((sourceAmbientOpen f ybar x U u).isOpen.isClosed_compl.preimage
        (finiteNeighborhoodToBaseChange f ybar x U u).continuous)).isOpen_compl⟩

/-- The distinguished point of the étale neighbourhood survives the
shrinking. -/
theorem shrunkBaseOpen_mem_point (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (finiteNeighborhoodOrdinary f ybar x U u).point ∈
      shrunkBaseOpen f ybar x U u := by
  rintro ⟨w, hw, hp⟩
  have he := (finiteNeighborhoodOpen_spec f ybar x U u).2.1 w hp
  exact hw (he ▸ (sourceAmbientOpen_spec f ybar x U u).2)

/-- The shrunk neighbourhood remains étale over `Y`. -/
theorem shrunkBase_isEtale (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    Etale
      ((shrunkBaseOpen f ybar x U u).ι ≫
        (finiteNeighborhoodBaseEtale f ybar x U u).hom) :=
  @AlgebraicGeometry.Etale.etale_comp _ _ _ _ _ inferInstance
    (finiteNeighborhoodBaseEtale f ybar x U u).prop

/-- Étale neighbourhood of `ȳ` obtained by shrinking the selected étale
neighbourhood so that the finite open lands in `W'`. -/
def landingBaseEtale (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) : Y.Etale :=
  MorphismProperty.Over.mk _
    ((shrunkBaseOpen f ybar x U u).ι ≫
      (finiteNeighborhoodBaseEtale f ybar x U u).hom)
    (shrunkBase_isEtale f ybar x U u)

/-- Open immersion of the shrunk neighbourhood into the selected étale
neighbourhood. -/
def shrunkBaseEtaleHom (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    landingBaseEtale f ybar x U u ⟶
      finiteNeighborhoodBaseEtale f ybar x U u :=
  MorphismProperty.Over.homMk (shrunkBaseOpen f ybar x U u).ι rfl

/-- Comparison of base changes `X_{V'} ⟶ X_V` along the shrinking. -/
def shrunkBaseChangeMap (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    baseChangeScheme f (landingBaseEtale f ybar x U u) ⟶
      baseChangeScheme f (finiteNeighborhoodBaseEtale f ybar x U u) :=
  ((smallEtalePullback f).map (shrunkBaseEtaleHom f ybar x U u)).left

/-- Comparison of fibre products `U ×_Y V' ⟶ U ×_Y V` along the shrinking. -/
def shrunkPullbackMap (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    pullback (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom ⟶
      pullback (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom :=
  pullback.map (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom
    (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom
    (𝟙 _) (shrunkBaseOpen f ybar x U u).ι (𝟙 _) rfl rfl

/-- The lift of `ȳ` to the étale neighbourhood factors through the
shrunk open. -/
theorem finiteNeighborhoodBaseLiftScheme_range_subset_shrunk
    (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    Set.range (finiteNeighborhoodBaseLiftScheme f ybar x U u) ⊆
      Set.range (shrunkBaseOpen f ybar x U u).ι :=
  by
    rintro _ ⟨z, rfl⟩
    refine ⟨⟨(finiteNeighborhoodOrdinary f ybar x U u).point,
      shrunkBaseOpen_mem_point f ybar x U u⟩, ?_⟩
    rw [Subsingleton.elim z (default : Spec (.of ybar.K)),
      finiteNeighborhoodBaseLiftScheme_apply]
    rfl

/-- Geometric lift of `ȳ` to the shrunk neighbourhood, as a scheme morphism. -/
def landingBaseLiftScheme (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    Spec (.of ybar.K) ⟶ (landingBaseEtale f ybar x U u).left :=
  (shrunkBaseOpen f ybar x U u).instIsOpenImmersionι.lift
    (shrunkBaseOpen f ybar x U u).ι
    (finiteNeighborhoodBaseLiftScheme f ybar x U u)
    (finiteNeighborhoodBaseLiftScheme_range_subset_shrunk f ybar x U u)

/-- The chosen lift of `ȳ` to the shrunk neighbourhood lies over `ȳ`. -/
theorem landingBaseLiftScheme_fac (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    landingBaseLiftScheme f ybar x U u ≫ (landingBaseEtale f ybar x U u).hom =
      ybar.hom := by
  change landingBaseLiftScheme f ybar x U u ≫
    ((shrunkBaseOpen f ybar x U u).ι ≫
      (finiteNeighborhoodBaseEtale f ybar x U u).hom) = ybar.hom
  rw [← Category.assoc, landingBaseLiftScheme, IsOpenImmersion.lift_fac]
  exact finiteNeighborhoodBaseLiftScheme_fac f ybar x U u

/-- Geometric lift of `ȳ` to the shrunk étale neighbourhood. -/
def landingBaseLift (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (toSmallEtalePoint ybar).fiber.obj (landingBaseEtale f ybar x U u) :=
  CategoryTheory.Over.homMk (landingBaseLiftScheme f ybar x U u)
    (landingBaseLiftScheme_fac f ybar x U u)

/-- The selected finite open, pulled back to the shrunk neighbourhood. -/
def landingFiniteOpen (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (pullback (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom).Opens :=
  shrunkPullbackMap f ybar x U u ⁻¹ᵁ finiteNeighborhoodOpen f ybar x U u

omit fQuasiFinite fLocallyFiniteType in
set_option backward.isDefEq.respectTransparency false in
/-- Finiteness of an open part is preserved by changing the base of its pullback. -/
theorem finiteOpen_isFinite_baseChange
    {A B B' S : Scheme.{u}} (h : A ⟶ S) (g : B ⟶ S)
    (i : B' ⟶ B) (g' : B' ⟶ S) (hg : g' = i ≫ g)
    (V : (pullback h g).Opens) (hV : IsFinite (V.ι ≫ pullback.snd h g)) :
    let k := pullback.map h g' h g (𝟙 A) i (𝟙 S) (by simp) (by simpa using hg)
    IsFinite ((k ⁻¹ᵁ V).ι ≫ pullback.snd h g') := by
  let k := pullback.map h g' h g (𝟙 A) i (𝟙 S) (by simp) (by simpa using hg)
  have sq : IsPullback k (pullback.snd h g') (pullback.snd h g) i := by
    refine IsPullback.of_right (h₁₂ := pullback.fst h g) ?_ ?_
      (IsPullback.of_hasPullback h g)
    · have H : k ≫ pullback.fst h g = pullback.fst h g' := by
        simp only [k, pullback.map, pullback.lift_fst, Category.comp_id]
      rw [H, ← hg]
      exact IsPullback.of_hasPullback h g'
    · simp only [k, pullback.map, pullback.lift_snd]
  exact MorphismProperty.of_isPullback
    (((isPullback_morphismRestrict k V).flip.paste_horiz sq.flip).flip) hV

set_option backward.isDefEq.respectTransparency false in
/-- The once-shrunk selected finite open remains finite over the shrunk base, as a
base change of `finiteNeighborhoodOpen_isFinite`. -/
theorem landingFiniteOpen_isFinite (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    IsFinite
      ((landingFiniteOpen f ybar x U u).ι ≫
        pullback.snd (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom) := by
  exact finiteOpen_isFinite_baseChange (U.hom ≫ f)
    (finiteNeighborhoodBaseEtale f ybar x U u).hom (shrunkBaseOpen f ybar x U u).ι
    (landingBaseEtale f ybar x U u).hom rfl (finiteNeighborhoodOpen f ybar x U u)
    (finiteNeighborhoodOpen_isFinite f ybar x U u)

/-- The affine open `W'` of `X_V`, pulled back to `X_{V'}`. -/
def sourceAmbientShrunk (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (baseChangeScheme f (landingBaseEtale f ybar x U u)).Opens :=
  shrunkBaseChangeMap f ybar x U u ⁻¹ᵁ sourceAmbientOpen f ybar x U u

/-- The morphism from the pulled-back finite open into `X_{V'}`. -/
def landingFiniteToBaseChange (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (landingFiniteOpen f ybar x U u).toScheme ⟶
      baseChangeScheme f (landingBaseEtale f ybar x U u) :=
  (landingFiniteOpen f ybar x U u).ι ≫
    pullback.map (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom f
      (landingBaseEtale f ybar x U u).hom U.hom (𝟙 _) (𝟙 _)
      rfl
      ((Category.comp_id (landingBaseEtale f ybar x U u).hom).trans
        (Category.id_comp (landingBaseEtale f ybar x U u).hom).symm) ≫
    (pullbackSymmetry f (landingBaseEtale f ybar x U u).hom).hom

set_option backward.isDefEq.respectTransparency false in
/-- The morphisms from the selected finite opens commute with the first base change. -/
theorem landingFiniteToBaseChange_shrunkBaseChangeMap
    (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    landingFiniteToBaseChange f ybar x U u ≫ shrunkBaseChangeMap f ybar x U u =
      (shrunkPullbackMap f ybar x U u ∣_ finiteNeighborhoodOpen f ybar x U u) ≫
        finiteNeighborhoodToBaseChange f ybar x U u := by
  have hfst : shrunkBaseChangeMap f ybar x U u ≫ pullback.fst (finiteNeighborhoodBaseEtale f ybar x U u).hom f =
      pullback.fst (landingBaseEtale f ybar x U u).hom f ≫ (shrunkBaseOpen f ybar x U u).ι :=
    pullback.lift_fst _ _ _
  have hsnd : shrunkBaseChangeMap f ybar x U u ≫ pullback.snd (finiteNeighborhoodBaseEtale f ybar x U u).hom f =
      pullback.snd (landingBaseEtale f ybar x U u).hom f := pullback.lift_snd _ _ _
  apply pullback.hom_ext <;>
    simp only [landingFiniteOpen, Category.comp_id, Category.id_comp, landingFiniteToBaseChange, finiteNeighborhoodToBaseChange,
      morphismRestrict_ι_assoc,
      shrunkPullbackMap, hfst, hsnd, reassoc_of% hfst, reassoc_of% hsnd,
      pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc,
      pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd,
      pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- After shrinking, the finite open lands in `W'`. -/
theorem landingFiniteToBaseChange_range_subset_ambient
    (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    Set.range (landingFiniteToBaseChange f ybar x U u) ⊆
      Set.range (sourceAmbientShrunk f ybar x U u).ι := by
  rintro _ ⟨w, rfl⟩
  rw [Scheme.Opens.range_ι]
  change (landingFiniteToBaseChange f ybar x U u ≫ shrunkBaseChangeMap f ybar x U u) w ∈
    sourceAmbientOpen f ybar x U u
  rw [landingFiniteToBaseChange_shrunkBaseChangeMap]
  let w₀ := (shrunkPullbackMap f ybar x U u ∣_ finiteNeighborhoodOpen f ybar x U u) w
  by_contra hw
  apply (pullback.snd (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom w.val).property
  refine ⟨w₀, hw, ?_⟩
  change ((shrunkPullbackMap f ybar x U u ∣_ finiteNeighborhoodOpen f ybar x U u) ≫
    (finiteNeighborhoodOpen f ybar x U u).ι ≫ pullback.snd _ _) w =
      ((landingFiniteOpen f ybar x U u).ι ≫ pullback.snd _ _ ≫ (shrunkBaseOpen f ybar x U u).ι) w
  apply congrArg (fun k : (landingFiniteOpen f ybar x U u).toScheme ⟶ (finiteNeighborhoodBaseEtale f ybar x U u).left ↦ k w)
  rw [morphismRestrict_ι_assoc]
  change (landingFiniteOpen f ybar x U u).ι ≫
      (shrunkPullbackMap f ybar x U u ≫ pullback.snd (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom) = _
  have H : shrunkPullbackMap f ybar x U u ≫ pullback.snd (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom =
      pullback.snd (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom ≫ (shrunkBaseOpen f ybar x U u).ι :=
    pullback.lift_snd _ _ _
  exact congrArg (fun k ↦ (landingFiniteOpen f ybar x U u).ι ≫ k) H

/-- Finite étale map from the shrunk selected finite open into `W' ⊂ X_{V'}`. -/
def finiteToAmbient (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (landingFiniteOpen f ybar x U u).toScheme ⟶
      (sourceAmbientShrunk f ybar x U u).toScheme :=
  (sourceAmbientShrunk f ybar x U u).instIsOpenImmersionι.lift
    (sourceAmbientShrunk f ybar x U u).ι
    (landingFiniteToBaseChange f ybar x U u)
    (landingFiniteToBaseChange_range_subset_ambient f ybar x U u)

set_option backward.isDefEq.respectTransparency false in
/-- The first base-change comparison is an open immersion. -/
theorem shrunkBaseChangeMap_isOpenImmersion (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    IsOpenImmersion (shrunkBaseChangeMap f ybar x U u) := by
  change IsOpenImmersion
    (pullback.map (landingBaseEtale f ybar x U u).hom f
      (finiteNeighborhoodBaseEtale f ybar x U u).hom f
      (shrunkBaseOpen f ybar x U u).ι (𝟙 X) (𝟙 Y)
      (by
        change ((shrunkBaseOpen f ybar x U u).ι ≫
          (finiteNeighborhoodBaseEtale f ybar x U u).hom) ≫ 𝟙 Y = _
        exact Category.comp_id _)
      ((Category.comp_id f).trans (Category.id_comp f).symm))
  exact MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (inferInstance : IsOpenImmersion (shrunkBaseOpen f ybar x U u).ι)
    (AlgebraicGeometry.IsOpenImmersion.of_isIso (𝟙 X)) rfl rfl

set_option backward.isDefEq.respectTransparency false in
/-- After shrinking, the map into `W'` is finite. -/
theorem finiteToAmbient_isFinite (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    IsFinite (finiteToAmbient f ybar x U u) := by
  let j := shrunkBaseChangeMap f ybar x U u ∣_ sourceAmbientOpen f ybar x U u
  haveI := shrunkBaseChangeMap_isOpenImmersion f ybar x U u
  haveI : IsAffine (sourceAmbientOpen f ybar x U u).toScheme :=
    (sourceAmbientOpen_spec f ybar x U u).1
  haveI : IsSeparated j := inferInstance
  haveI : (sourceAmbientShrunk f ybar x U u).toScheme.IsSeparated := by
    constructor
    change IsSeparated (terminal.from (shrunkBaseChangeMap f ybar x U u ⁻¹ᵁ
      sourceAmbientOpen f ybar x U u).toScheme)
    rw [← terminal.comp_from j]
    infer_instance
  let p := (sourceAmbientShrunk f ybar x U u).ι ≫
    baseChangeToBase f (landingBaseEtale f ybar x U u)
  have hp : finiteToAmbient f ybar x U u ≫ p =
      (landingFiniteOpen f ybar x U u).ι ≫
        pullback.snd (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom := by
    simp [p, finiteToAmbient, landingFiniteToBaseChange, baseChangeToBase,
      pullback.map, Category.assoc, IsOpenImmersion.lift_fac_assoc,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc,
      pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd]
  haveI : IsFinite (finiteToAmbient f ybar x U u ≫ p) := by
    rw [hp]
    exact landingFiniteOpen_isFinite f ybar x U u
  exact IsFinite.of_comp _ p

set_option backward.isDefEq.respectTransparency false in
/-- After shrinking, the map into `W'` is étale. -/
theorem finiteToAmbient_isEtale (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    Etale (finiteToAmbient f ybar x U u) := by
  haveI : AlgebraicGeometry.Etale U.hom := U.prop
  haveI : AlgebraicGeometry.Etale (landingFiniteToBaseChange f ybar x U u) := by
    dsimp only [landingFiniteToBaseChange]
    refine @AlgebraicGeometry.Etale.etale_comp _ _ _ _ _ inferInstance ?_
    refine @AlgebraicGeometry.Etale.etale_comp _ _ _ _ _ ?_ inferInstance
    exact MorphismProperty.pullbackMap (P := @AlgebraicGeometry.Etale)
      U.prop (inferInstance : AlgebraicGeometry.Etale (𝟙 _)) rfl (by simp)
  haveI : AlgebraicGeometry.Etale (finiteToAmbient f ybar x U u ≫
      (sourceAmbientShrunk f ybar x U u).ι) := by
    simpa only [finiteToAmbient, IsOpenImmersion.lift_fac] using
      (inferInstance : AlgebraicGeometry.Etale (landingFiniteToBaseChange f ybar x U u))
  let j := (sourceAmbientShrunk f ybar x U u).ι
  let hj := AlgebraicGeometry.Etale.iff_flat_and_formallyUnramified.mp
    (inferInstance : AlgebraicGeometry.Etale j)
  letI : FormallyUnramified j := hj.2.1
  letI : LocallyOfFiniteType j :=
    @AlgebraicGeometry.instLocallyOfFiniteTypeOfLocallyOfFinitePresentation _ _ j hj.2.2
  exact AlgebraicGeometry.Etale.of_comp _ j

/-- Compatibility of the pairing lift into `U ×_Y V'` after shrinking. -/
theorem landingPullbackLift_fac (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    u.left ≫ U.hom ≫ f =
      landingBaseLiftScheme f ybar x U u ≫
        (landingBaseEtale f ybar x U u).hom :=
  by
    exact ((finiteNeighborhoodPullbackLift_fac f ybar x U u).trans
      (finiteNeighborhoodBaseLiftScheme_fac f ybar x U u)).trans
        (landingBaseLiftScheme_fac f ybar x U u).symm

/-- The pairing morphism of the lift of `x̄` with the shrunk neighbourhood. -/
def landingPullbackLift (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    Spec (.of ybar.K) ⟶
      pullback (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom :=
  pullback.lift u.left (landingBaseLiftScheme f ybar x U u)
    (landingPullbackLift_fac f ybar x U u)

set_option backward.isDefEq.respectTransparency false in
/-- The two pairing lifts agree under the first open base change. -/
theorem landingPullbackLift_shrunkPullbackMap (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    landingPullbackLift f ybar x U u ≫ shrunkPullbackMap f ybar x U u =
      finiteNeighborhoodPullbackLift f ybar x U u := by
  apply pullback.hom_ext
  · simp only [landingPullbackLift, shrunkPullbackMap, finiteNeighborhoodPullbackLift,
      pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
      Category.comp_id]
  · simp only [landingPullbackLift, shrunkPullbackMap, finiteNeighborhoodPullbackLift,
      pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    exact IsOpenImmersion.lift_fac _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The pairing belongs to the pulled-back selected finite open. -/
theorem landingPullbackLift_mem (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    landingPullbackLift f ybar x U u (default : Spec (.of ybar.K)) ∈
      landingFiniteOpen f ybar x U u := by
  change (landingPullbackLift f ybar x U u ≫ shrunkPullbackMap f ybar x U u)
    default ∈ finiteNeighborhoodOpen f ybar x U u
  rw [landingPullbackLift_shrunkPullbackMap]
  exact (finiteNeighborhoodPoint f ybar x U u).property

/-- The pairing of `x̄`, as a point of the shrunk finite open. -/
def finiteToAmbientPoint (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    landingFiniteOpen f ybar x U u :=
  ⟨landingPullbackLift f ybar x U u (default : Spec (.of ybar.K)),
    landingPullbackLift_mem f ybar x U u⟩

set_option backward.isDefEq.respectTransparency false in
/-- The selected point of the once-shrunk finite open lies over the lifted base point. -/
theorem finiteToAmbientPoint_snd (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    ((landingFiniteOpen f ybar x U u).ι ≫
      pullback.snd (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom)
        (finiteToAmbientPoint f ybar x U u) =
      landingBaseLiftScheme f ybar x U u default := by
  change (landingPullbackLift f ybar x U u ≫ pullback.snd _ _) default = _
  rw [landingPullbackLift, pullback.lift_snd]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The singleton distinguished fibre is preserved by the first open base change. -/
theorem landingFiniteOpen_uniqueFiber (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U)
    (w : landingFiniteOpen f ybar x U u)
    (hw : ((landingFiniteOpen f ybar x U u).ι ≫
      pullback.snd (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom) w =
        landingBaseLiftScheme f ybar x U u default) :
    w = finiteToAmbientPoint f ybar x U u := by
  let q := shrunkPullbackMap f ybar x U u
  haveI : IsOpenImmersion q := by
    exact MorphismProperty.pullbackMap (P := @IsOpenImmersion)
      (AlgebraicGeometry.IsOpenImmersion.of_isIso (𝟙 U.left))
      (inferInstance : IsOpenImmersion (shrunkBaseOpen f ybar x U u).ι) rfl rfl
  let w₀ : finiteNeighborhoodOpen f ybar x U u := ⟨q w.val, w.property⟩
  have hw₀ : ((finiteNeighborhoodOpen f ybar x U u).ι ≫
      pullback.snd (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom) w₀ =
        (finiteNeighborhoodOrdinary f ybar x U u).point := by
    change (q ≫ pullback.snd _ _) w.val = _
    simp only [q, shrunkPullbackMap, pullback.map, pullback.lift_snd]
    change (shrunkBaseOpen f ybar x U u).ι
      (((landingFiniteOpen f ybar x U u).ι ≫ pullback.snd _ _) w) = _
    rw [hw]
    change (landingBaseLiftScheme f ybar x U u ≫ (shrunkBaseOpen f ybar x U u).ι)
      default = _
    rw [landingBaseLiftScheme, IsOpenImmersion.lift_fac]
    exact finiteNeighborhoodBaseLiftScheme_apply f ybar x U u
  have he := (finiteNeighborhoodOpen_spec f ybar x U u).2.1 w₀ hw₀
  apply Subtype.ext
  apply q.isOpenEmbedding.injective
  change w₀.val = (landingPullbackLift f ybar x U u ≫ q) default
  rw [he, landingPullbackLift_shrunkPullbackMap]
  rfl

/-- Image of the pairing in the shrunk ambient open `W'`. -/
def ambientImagePoint (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    sourceAmbientShrunk f ybar x U u :=
  finiteToAmbient f ybar x U u (finiteToAmbientPoint f ybar x U u)

set_option backward.isDefEq.respectTransparency false in
/-- After shrinking, the finite étale map into `W'` has a unique point over the
image of the pairing. -/
theorem finiteToAmbient_uniqueFiber (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    finiteToAmbient f ybar x U u ⁻¹'
        {ambientImagePoint f ybar x U u} =
      {finiteToAmbientPoint f ybar x U u} := by
  ext w
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro hw
    apply landingFiniteOpen_uniqueFiber f ybar x U u
    let p := (sourceAmbientShrunk f ybar x U u).ι ≫
      baseChangeToBase f (landingBaseEtale f ybar x U u)
    have hp : finiteToAmbient f ybar x U u ≫ p =
        (landingFiniteOpen f ybar x U u).ι ≫
          pullback.snd (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom := by
      simp [p, finiteToAmbient, landingFiniteToBaseChange, baseChangeToBase,
        pullback.map, Category.assoc, IsOpenImmersion.lift_fac_assoc,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc,
      pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd]
    have h := congrArg p hw
    change (finiteToAmbient f ybar x U u ≫ p) w =
      (finiteToAmbient f ybar x U u ≫ p) (finiteToAmbientPoint f ybar x U u) at h
    rw [hp] at h
    exact h.trans (finiteToAmbientPoint_snd f ybar x U u)
  · rintro rfl
    rfl

set_option maxHeartbeats 500000 in
/-- The selected finite-open family carries the point equation from the finite-open
construction. -/
theorem finiteNeighborhoodFamily_point_law (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    ∀ i j, ((finiteNeighborhoodFamily f ybar x U u i j).ι ≫
      pullback.snd (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom)
        (finiteNeighborhoodSelected f ybar x U u i j) =
          (finiteNeighborhoodOrdinary f ybar x U u).point := by
  exact (shrunkFiberNeighborhood_isValid f ybar x U u).point_law

set_option maxHeartbeats 500000 in
/-- The selected finite-open family carries the supplied purely inseparable residue law. -/
theorem finiteNeighborhoodFamily_pure_transport (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    ∀ i j, (((finiteNeighborhoodBaseEtale f ybar x U u).left.residueFieldCongr
      (finiteNeighborhoodFamily_point_law f ybar x U u i j)).inv ≫
      ((finiteNeighborhoodFamily f ybar x U u i j).ι ≫
        pullback.snd (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom).residueFieldMap
          (finiteNeighborhoodSelected f ybar x U u i j)).hom.IsPurelyInseparable := by
  exact (shrunkFiberNeighborhood_isValid f ybar x U u).residue_pure

omit fQuasiFinite fLocallyFiniteType in
theorem residue_pure_of_point_eq {A B : Scheme.{u}} (g : A ⟶ B) (a : A) (b : B)
    (e : g a = b)
    (H : ((B.residueFieldCongr e).inv ≫ g.residueFieldMap a).hom.IsPurelyInseparable) :
    (g.residueFieldMap a).hom.IsPurelyInseparable := by
  cases e
  simpa only [Scheme.residueFieldCongr_refl, Iso.refl_inv, Category.id_comp] using H

set_option maxHeartbeats 500000 in
/-- The untransported residue map of the selected finite open is purely inseparable. -/
theorem finiteNeighborhoodFamily_residue_pure (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U)
    (i : Fin 1) (j : Fin (finiteNeighborhoodMultiplicity f ybar x U u i)) :
    (((finiteNeighborhoodFamily f ybar x U u i j).ι ≫
      pullback.snd (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom).residueFieldMap
        (finiteNeighborhoodSelected f ybar x U u i j)).hom.IsPurelyInseparable := by
  exact residue_pure_of_point_eq
    ((finiteNeighborhoodFamily f ybar x U u i j).ι ≫
      pullback.snd (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom)
    (finiteNeighborhoodSelected f ybar x U u i j)
    (finiteNeighborhoodOrdinary f ybar x U u).point
    (finiteNeighborhoodFamily_point_law f ybar x U u i j)
    (finiteNeighborhoodFamily_pure_transport f ybar x U u i j)

set_option maxHeartbeats 1000000 in
/-- The residue-field extension of the finite étale map into `W'` at the pairing
is purely inseparable. -/
theorem finiteToAmbient_purelyInseparable (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    ((Scheme.residueFieldCongr rfl).inv ≫
        (finiteToAmbient f ybar x U u).residueFieldMap
          (finiteToAmbientPoint f ybar x U u)).hom.IsPurelyInseparable :=
  by
  have of_comp {F E K : Type u} [Field F] [Field E] [Field K]
      (a : F →+* E) (b : E →+* K) (h : (b.comp a).IsPurelyInseparable) :
      b.IsPurelyInseparable := by
    algebraize [a, b, b.comp a]
    exact IsPurelyInseparable.tower_top F E K
  have of_surjective {F E : Type u} [Field F] [Field E]
      (a : F →+* E) (ha : Function.Surjective a) : a.IsPurelyInseparable := by
    letI := a.toAlgebra
    letI : Module.Finite F E := RingHom.Finite.of_surjective a ha
    exact ⟨inferInstance, fun z _ ↦ ha z⟩
  let p : (finiteNeighborhoodOpen f ybar x U u).toScheme ⟶
      (finiteNeighborhoodBaseEtale f ybar x U u).left :=
    (finiteNeighborhoodOpen f ybar x U u).ι ≫
      pullback.snd (U.hom ≫ f) (finiteNeighborhoodBaseEtale f ybar x U u).hom
  let q : (landingFiniteOpen f ybar x U u).toScheme ⟶
      (finiteNeighborhoodOpen f ybar x U u).toScheme :=
    shrunkPullbackMap f ybar x U u ∣_ finiteNeighborhoodOpen f ybar x U u
  let r : (landingFiniteOpen f ybar x U u).toScheme ⟶
      (sourceAmbientShrunk f ybar x U u).toScheme := finiteToAmbient f ybar x U u
  let v : (landingFiniteOpen f ybar x U u).toScheme :=
    finiteToAmbientPoint f ybar x U u
  haveI : IsOpenImmersion (shrunkPullbackMap f ybar x U u) := by
    exact MorphismProperty.pullbackMap (P := @IsOpenImmersion)
      (AlgebraicGeometry.IsOpenImmersion.of_isIso (𝟙 U.left))
      (inferInstance : IsOpenImmersion (shrunkBaseOpen f ybar x U u).ι) rfl rfl
  have he : finiteNeighborhoodPoint f ybar x U u =
      finiteNeighborhoodSelected f ybar x U u (0 : Fin 1)
        (finiteNeighborhoodIndex f ybar x U u) := by
    apply Subtype.ext
    exact finiteNeighborhoodIndex_spec f ybar x U u
  have hpure :
      (p.residueFieldMap (finiteNeighborhoodPoint f ybar x U u)).hom.IsPurelyInseparable := by
    rw [he]
    dsimp only [p, finiteNeighborhoodOpen]
    exact finiteNeighborhoodFamily_residue_pure f ybar x U u (0 : Fin 1)
      (finiteNeighborhoodIndex f ybar x U u)
  have hqv : q v = finiteNeighborhoodPoint f ybar x U u := by
    apply Subtype.ext
    change (q ≫ (finiteNeighborhoodOpen f ybar x U u).ι) v = _
    have H : q ≫ (finiteNeighborhoodOpen f ybar x U u).ι =
        (landingFiniteOpen f ybar x U u).ι ≫ shrunkPullbackMap f ybar x U u :=
      morphismRestrict_ι _ _
    rw [H]
    change (landingPullbackLift f ybar x U u ≫ shrunkPullbackMap f ybar x U u) default = _
    rw [landingPullbackLift_shrunkPullbackMap]
    rfl
  haveI : IsOpenImmersion q := by
    dsimp only [q]
    exact MorphismProperty.of_isPullback
      (P := @IsOpenImmersion)
      (isPullback_morphismRestrict (shrunkPullbackMap f ybar x U u)
        (finiteNeighborhoodOpen f ybar x U u)).flip
      (inferInstance : IsOpenImmersion (shrunkPullbackMap f ybar x U u))
  haveI : IsIso (q.residueFieldMap v) :=
    @Scheme.instIsIsoCommRingCatResidueFieldMapOfIsOpenImmersion _ _ q inferInstance v
  have hqκ : (q.residueFieldMap v).hom.IsPurelyInseparable :=
    of_surjective _ (ConcreteCategory.bijective_of_isIso (q.residueFieldMap v)).2
  have hpq : ((q ≫ p).residueFieldMap v).hom.IsPurelyInseparable := by
    have h : (p.residueFieldMap (q v)).hom.IsPurelyInseparable := by
      rw [hqv]
      exact hpure
    rw [Scheme.residueFieldMap_comp]
    exact h.comp hqκ
  let t := (sourceAmbientShrunk f ybar x U u).ι ≫
    baseChangeToBase f (landingBaseEtale f ybar x U u) ≫
      (shrunkBaseOpen f ybar x U u).ι
  have ht : r ≫ t = q ≫ p := by
    have hbase : shrunkBaseChangeMap f ybar x U u ≫
        baseChangeToBase f (finiteNeighborhoodBaseEtale f ybar x U u) =
      baseChangeToBase f (landingBaseEtale f ybar x U u) ≫
        (shrunkBaseOpen f ybar x U u).ι := by
      exact pullback.lift_fst _ _ _
    have hpn : finiteNeighborhoodToBaseChange f ybar x U u ≫
        baseChangeToBase f (finiteNeighborhoodBaseEtale f ybar x U u) = p := by
      dsimp only [finiteNeighborhoodToBaseChange, p, baseChangeToBase]
      simp only [pullback.map, Category.assoc]
      congr 1
      erw [pullbackSymmetry_hom_comp_fst]
      erw [pullback.lift_snd]
      simp
    calc
      r ≫ t = landingFiniteToBaseChange f ybar x U u ≫
          baseChangeToBase f (landingBaseEtale f ybar x U u) ≫
            (shrunkBaseOpen f ybar x U u).ι := by
        dsimp only [r, t, finiteToAmbient]
        rw [← Category.assoc, IsOpenImmersion.lift_fac]
      _ = landingFiniteToBaseChange f ybar x U u ≫
          shrunkBaseChangeMap f ybar x U u ≫
            baseChangeToBase f (finiteNeighborhoodBaseEtale f ybar x U u) := by
        rw [hbase]
        rfl
      _ = q ≫ finiteNeighborhoodToBaseChange f ybar x U u ≫
          baseChangeToBase f (finiteNeighborhoodBaseEtale f ybar x U u) := by
        change (landingFiniteToBaseChange f ybar x U u ≫
            shrunkBaseChangeMap f ybar x U u) ≫
          baseChangeToBase f (finiteNeighborhoodBaseEtale f ybar x U u) = _
        rw [landingFiniteToBaseChange_shrunkBaseChangeMap]
        rfl
      _ = q ≫ p := by simpa only [hpn]
  have hrt : ((r ≫ t).residueFieldMap v).hom.IsPurelyInseparable := by
    rw [ht]
    exact hpq
  rw [Scheme.residueFieldMap_comp] at hrt
  have hr : (r.residueFieldMap v).hom.IsPurelyInseparable :=
    of_comp (t.residueFieldMap (r v)).hom (r.residueFieldMap v).hom hrt
  simpa only [Scheme.residueFieldCongr_refl, Iso.refl_inv, Category.id_comp] using hr

/-- The actual rank-one locus of the finite étale morphism. Its construction
does not use the singleton-fibre or marked-point rank laws. -/
def isoNeighborhoodOpen (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (sourceAmbientShrunk f ybar x U u).toScheme.Opens :=
  @AlgebraicGeometry.Etale.rankOneOpen _ _
    (finiteToAmbient f ybar x U u)
    (finiteToAmbient_isFinite f ybar x U u)
    (finiteToAmbient_isEtale f ybar x U u)

/-- The marked-point law supplies membership in the rank-one locus; the
isomorphism on that locus follows independently from the native rank criterion. -/
theorem isoNeighborhoodOpen_spec (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    ambientImagePoint f ybar x U u ∈ isoNeighborhoodOpen f ybar x U u ∧
      IsIso
        (finiteToAmbient f ybar x U u ∣_
          isoNeighborhoodOpen f ybar x U u) := by
  refine ⟨?_, @AlgebraicGeometry.Etale.rankOne_isIso _ _
    (finiteToAmbient f ybar x U u)
    (finiteToAmbient_isFinite f ybar x U u)
    (finiteToAmbient_isEtale f ybar x U u)⟩
  exact @AlgebraicGeometry.Etale.rank_one_at_singleton_purelyInseparable _ _
    (finiteToAmbient f ybar x U u)
    (finiteToAmbient_isFinite f ybar x U u)
    (finiteToAmbient_isEtale f ybar x U u)
    (ambientImagePoint f ybar x U u)
    (finiteToAmbientPoint f ybar x U u) rfl
    (finiteToAmbient_uniqueFiber f ybar x U u)
    (finiteToAmbient_purelyInseparable f ybar x U u)

/-- The image of the isomorphism neighbourhood in the once-shrunk base change. -/
def landingIsoAmbientOpen (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (baseChangeScheme f (landingBaseEtale f ybar x U u)).Opens :=
  (sourceAmbientShrunk f ybar x U u).ι ''ᵁ
    isoNeighborhoodOpen f ybar x U u

/-- The base points below points outside the isomorphism locus. -/
def isoNeighborhoodEscape (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    Set (landingBaseEtale f ybar x U u).left :=
  ((landingFiniteOpen f ybar x U u).ι ≫
      pullback.snd (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom) ''
    (finiteToAmbient f ybar x U u ⁻¹'
      (isoNeighborhoodOpen f ybar x U u : Set _)ᶜ)

/-- The complement of the closed image of the finite open outside the isomorphism locus. -/
def isoBaseOpen (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (landingBaseEtale f ybar x U u).left.Opens :=
  ⟨(isoNeighborhoodEscape f ybar x U u)ᶜ, by
    let p := (landingFiniteOpen f ybar x U u).ι ≫
      pullback.snd (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom
    letI : IsFinite p := landingFiniteOpen_isFinite f ybar x U u
    exact (p.isClosedMap _
      ((isoNeighborhoodOpen f ybar x U u).isOpen.isClosed_compl.preimage
        (finiteToAmbient f ybar x U u).continuous)).isOpen_compl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The lift of `ȳ` to the once-shrunk neighbourhood survives the second
shrinking. -/
theorem isoBaseOpen_mem_point (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    landingBaseLiftScheme f ybar x U u default ∈ isoBaseOpen f ybar x U u := by
  rintro ⟨w, hw, hp⟩
  have he := landingFiniteOpen_uniqueFiber f ybar x U u w hp
  exact hw (he ▸ (isoNeighborhoodOpen_spec f ybar x U u).1)

/-- The twice-shrunk neighbourhood remains étale over `Y`. -/
theorem isoBase_isEtale (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    Etale
      ((isoBaseOpen f ybar x U u).ι ≫
        (landingBaseEtale f ybar x U u).hom) :=
  @AlgebraicGeometry.Etale.etale_comp _ _ _ _ _ inferInstance
    (landingBaseEtale f ybar x U u).prop

/-- Étale neighbourhood of `ȳ` obtained by shrinking `V` and `W'` until the
finite open maps isomorphically onto the pulled-back isomorphism locus. -/
def inverseBaseEtale (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) : Y.Etale :=
  MorphismProperty.Over.mk _
    ((isoBaseOpen f ybar x U u).ι ≫
      (landingBaseEtale f ybar x U u).hom)
    (isoBase_isEtale f ybar x U u)

/-- Open immersion of the twice-shrunk neighbourhood into the once-shrunk
neighbourhood. -/
def isoBaseEtaleHom (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    inverseBaseEtale f ybar x U u ⟶ landingBaseEtale f ybar x U u :=
  MorphismProperty.Over.homMk (isoBaseOpen f ybar x U u).ι rfl

/-- Comparison of base changes `X_{V''} ⟶ X_{V'}` along the second shrinking. -/
def isoBaseChangeMap (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    baseChangeScheme f (inverseBaseEtale f ybar x U u) ⟶
      baseChangeScheme f (landingBaseEtale f ybar x U u) :=
  ((smallEtalePullback f).map (isoBaseEtaleHom f ybar x U u)).left

/-- Comparison of fibre products `U ×_Y V'' ⟶ U ×_Y V'` along the second
shrinking. -/
def isoPullbackMap (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    pullback (U.hom ≫ f) (inverseBaseEtale f ybar x U u).hom ⟶
      pullback (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom :=
  pullback.map (U.hom ≫ f) (inverseBaseEtale f ybar x U u).hom
    (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom
    (𝟙 _) (isoBaseOpen f ybar x U u).ι (𝟙 _) rfl rfl

/-- The lift of `ȳ` to the once-shrunk neighbourhood factors through the second
shrinking. -/
theorem landingBaseLiftScheme_range_subset_iso (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    Set.range (landingBaseLiftScheme f ybar x U u) ⊆
      Set.range (isoBaseOpen f ybar x U u).ι :=
  by
    rintro _ ⟨z, rfl⟩
    refine ⟨⟨landingBaseLiftScheme f ybar x U u default,
      isoBaseOpen_mem_point f ybar x U u⟩, ?_⟩
    rw [Subsingleton.elim z (default : Spec (.of ybar.K))]
    rfl

/-- Geometric lift of `ȳ` to the twice-shrunk neighbourhood, as a scheme
morphism. -/
def inverseBaseLiftScheme (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    Spec (.of ybar.K) ⟶ (inverseBaseEtale f ybar x U u).left :=
  (isoBaseOpen f ybar x U u).instIsOpenImmersionι.lift
    (isoBaseOpen f ybar x U u).ι
    (landingBaseLiftScheme f ybar x U u)
    (landingBaseLiftScheme_range_subset_iso f ybar x U u)

/-- The chosen lift of `ȳ` to the twice-shrunk neighbourhood lies over `ȳ`. -/
theorem inverseBaseLiftScheme_fac (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    inverseBaseLiftScheme f ybar x U u ≫ (inverseBaseEtale f ybar x U u).hom =
      ybar.hom := by
  change inverseBaseLiftScheme f ybar x U u ≫
    ((isoBaseOpen f ybar x U u).ι ≫ (landingBaseEtale f ybar x U u).hom) = ybar.hom
  rw [← Category.assoc, inverseBaseLiftScheme, IsOpenImmersion.lift_fac]
  exact landingBaseLiftScheme_fac f ybar x U u

/-- Geometric lift of `ȳ` to the twice-shrunk étale neighbourhood. -/
def inverseBaseLift (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (toSmallEtalePoint ybar).fiber.obj (inverseBaseEtale f ybar x U u) :=
  CategoryTheory.Over.homMk (inverseBaseLiftScheme f ybar x U u)
    (inverseBaseLiftScheme_fac f ybar x U u)

/-- The selected finite open, pulled back to the twice-shrunk
neighbourhood. -/
def inverseFiniteOpen (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (pullback (U.hom ≫ f) (inverseBaseEtale f ybar x U u).hom).Opens :=
  isoPullbackMap f ybar x U u ⁻¹ᵁ landingFiniteOpen f ybar x U u

set_option backward.isDefEq.respectTransparency false in
/-- The twice-shrunk finite open remains finite over the twice-shrunk base, as a
base change of `landingFiniteOpen_isFinite` and hence of
`finiteNeighborhoodOpen_isFinite`. -/
theorem inverseFiniteOpen_isFinite (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    IsFinite
      ((inverseFiniteOpen f ybar x U u).ι ≫
        pullback.snd (U.hom ≫ f) (inverseBaseEtale f ybar x U u).hom) := by
  exact finiteOpen_isFinite_baseChange (U.hom ≫ f)
    (landingBaseEtale f ybar x U u).hom (isoBaseOpen f ybar x U u).ι
    (inverseBaseEtale f ybar x U u).hom rfl (landingFiniteOpen f ybar x U u)
    (landingFiniteOpen_isFinite f ybar x U u)

/-- The isomorphism neighbourhood of `W'`, pulled back to `X_{V''}`. After the second
shrinking this is the open subscheme of `X_{V''}` isomorphic to the pulled-back
finite open. -/
def inverseAmbientOpen (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (baseChangeScheme f (inverseBaseEtale f ybar x U u)).Opens :=
  isoBaseChangeMap f ybar x U u ⁻¹ᵁ landingIsoAmbientOpen f ybar x U u

/-- The morphism from the twice-shrunk finite open into `X_{V''}`. -/
def inverseFiniteToBaseChange (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (inverseFiniteOpen f ybar x U u).toScheme ⟶
      baseChangeScheme f (inverseBaseEtale f ybar x U u) :=
  (inverseFiniteOpen f ybar x U u).ι ≫
    pullback.map (U.hom ≫ f) (inverseBaseEtale f ybar x U u).hom f
      (inverseBaseEtale f ybar x U u).hom U.hom (𝟙 _) (𝟙 _)
      rfl
      ((Category.comp_id (inverseBaseEtale f ybar x U u).hom).trans
        (Category.id_comp (inverseBaseEtale f ybar x U u).hom).symm) ≫
    (pullbackSymmetry f (inverseBaseEtale f ybar x U u).hom).hom

set_option backward.isDefEq.respectTransparency false in
/-- The morphisms from the selected finite opens commute with the second base change. -/
theorem inverseFiniteToBaseChange_isoBaseChangeMap
    (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    inverseFiniteToBaseChange f ybar x U u ≫ isoBaseChangeMap f ybar x U u =
      (isoPullbackMap f ybar x U u ∣_ landingFiniteOpen f ybar x U u) ≫
        landingFiniteToBaseChange f ybar x U u := by
  have hfst : isoBaseChangeMap f ybar x U u ≫ pullback.fst (landingBaseEtale f ybar x U u).hom f =
      pullback.fst (inverseBaseEtale f ybar x U u).hom f ≫ (isoBaseOpen f ybar x U u).ι :=
    pullback.lift_fst _ _ _
  have hsnd : isoBaseChangeMap f ybar x U u ≫ pullback.snd (landingBaseEtale f ybar x U u).hom f =
      pullback.snd (inverseBaseEtale f ybar x U u).hom f := pullback.lift_snd _ _ _
  apply pullback.hom_ext <;>
    simp only [inverseFiniteOpen, Category.comp_id, Category.id_comp, landingFiniteToBaseChange, inverseFiniteToBaseChange,
      morphismRestrict_ι_assoc,
      isoPullbackMap, hfst, hsnd, reassoc_of% hfst, reassoc_of% hsnd,
      pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc,
      pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd,
      pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- After the second shrinking, the finite open lands in the pulled-back
isomorphism locus. -/
theorem inverseFiniteToBaseChange_range_subset_ambient
    (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    Set.range (inverseFiniteToBaseChange f ybar x U u) ⊆
      Set.range (inverseAmbientOpen f ybar x U u).ι := by
  rintro _ ⟨w, rfl⟩
  rw [Scheme.Opens.range_ι]
  change (inverseFiniteToBaseChange f ybar x U u ≫ isoBaseChangeMap f ybar x U u) w ∈
    landingIsoAmbientOpen f ybar x U u
  rw [inverseFiniteToBaseChange_isoBaseChangeMap]
  let w₀ := (isoPullbackMap f ybar x U u ∣_ landingFiniteOpen f ybar x U u) w
  have hgood : finiteToAmbient f ybar x U u w₀ ∈ isoNeighborhoodOpen f ybar x U u := by
    by_contra hw
    apply (pullback.snd (U.hom ≫ f) (inverseBaseEtale f ybar x U u).hom w.val).property
    refine ⟨w₀, hw, ?_⟩
    change ((isoPullbackMap f ybar x U u ∣_ landingFiniteOpen f ybar x U u) ≫
      (landingFiniteOpen f ybar x U u).ι ≫ pullback.snd _ _) w =
        ((inverseFiniteOpen f ybar x U u).ι ≫ pullback.snd _ _ ≫ (isoBaseOpen f ybar x U u).ι) w
    apply congrArg (fun k : (inverseFiniteOpen f ybar x U u).toScheme ⟶ (landingBaseEtale f ybar x U u).left ↦ k w)
    rw [morphismRestrict_ι_assoc]
    change (inverseFiniteOpen f ybar x U u).ι ≫
        (isoPullbackMap f ybar x U u ≫ pullback.snd (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom) = _
    have H : isoPullbackMap f ybar x U u ≫ pullback.snd (U.hom ≫ f) (landingBaseEtale f ybar x U u).hom =
        pullback.snd (U.hom ≫ f) (inverseBaseEtale f ybar x U u).hom ≫ (isoBaseOpen f ybar x U u).ι :=
      pullback.lift_snd _ _ _
    exact congrArg (fun k ↦ (inverseFiniteOpen f ybar x U u).ι ≫ k) H
  refine ⟨finiteToAmbient f ybar x U u w₀, hgood, ?_⟩
  change (finiteToAmbient f ybar x U u ≫ (sourceAmbientShrunk f ybar x U u).ι) w₀ = _
  rw [finiteToAmbient, IsOpenImmersion.lift_fac]
  rfl

/-- The morphism from the twice-shrunk finite open to the original étale
neighbourhood of `x̄`. -/
def inverseFiniteToU (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (inverseFiniteOpen f ybar x U u).toScheme ⟶ U.left :=
  (inverseFiniteOpen f ybar x U u).ι ≫
    pullback.fst (U.hom ≫ f) (inverseBaseEtale f ybar x U u).hom

/-- After the second shrinking, the finite open maps to the pulled-back
isomorphism locus `W' ⊂ X_{V''}`. -/
def inverseFiniteToAmbient (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    (inverseFiniteOpen f ybar x U u).toScheme ⟶
      (inverseAmbientOpen f ybar x U u).toScheme :=
  (inverseAmbientOpen f ybar x U u).instIsOpenImmersionι.lift
    (inverseAmbientOpen f ybar x U u).ι
    (inverseFiniteToBaseChange f ybar x U u)
    (inverseFiniteToBaseChange_range_subset_ambient f ybar x U u)

/-- The lift of the twice-shrunk finite open into `W'` recovers the open
immersion into `X_{V''}`. -/
theorem inverseFiniteToAmbient_ι (x : Fiber f ybar) (U : X.Etale)
    (u : (toSmallEtalePoint x.point).fiber.obj U) :
    inverseFiniteToAmbient f ybar x U u ≫
        (inverseAmbientOpen f ybar x U u).ι =
      inverseFiniteToBaseChange f ybar x U u :=
  IsOpenImmersion.lift_fac _ _ _

end AlgebraicGeometry.Scheme.Etale

end
