module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Factorization

/-! # Finite-part pairs as opens of points

Finite-part pairs given by actual opens compare with classes of bundled open subspaces.
Their presheaf takes values in the universe of the base scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u
namespace AlgebraicGeometry.AlgebraicSpace.FinitePart
variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- A pair `(a, Z)` over a scheme `T` for a morphism `f : X ⟶ Y`: a morphism
`a : ofOver T ⟶ Y` and an open `Z` of `|T ×_Y X|` whose restricted projection to `T`
is finite. -/
structure Point (f : X ⟶ Y) (T : Over S) : Type (u + 1) where
  /-- The morphism `a : T ⟶ Y` over `S`. -/
  a : ofOver T ⟶ Y
  /-- The open `Z ⊂ |T ×_Y X|`. -/
  Z : Opens (Points (pullback a f))
  /-- The restricted projection `pr₀|_Z : Z ⟶ T` is finite. -/
  isFinite : IsFinite ((OpenSubspace.fromOpens Z).ι ≫ pullback.fst a f)

namespace Point

/-- Build a finite-part pair from a morphism `a : T ⟶ Y`, an open of `|T ×_Y X|`,
and finiteness of the restricted first projection. -/
def of {f : X ⟶ Y} {T : Over S} (a : ofOver T ⟶ Y)
    (Z : Opens (Points (pullback a f)))
    (h : IsFinite ((OpenSubspace.fromOpens Z).ι ≫ pullback.fst a f)) :
    Point f T where
  a := a
  Z := Z
  isFinite := h

/-- The restricted projection `pr₀|_Z : Z ⟶ T`. -/
def pr0 {f : X ⟶ Y} {T : Over S} (p : Point f T) :
    (OpenSubspace.fromOpens p.Z).X ⟶ ofOver T :=
  (OpenSubspace.fromOpens p.Z).ι ≫ pullback.fst p.a f

/-- A finite-part pair consists of an open immersion into `T ×_Y X` whose restricted
first projection is finite. -/
theorem spec {f : X ⟶ Y} {T : Over S} (p : Point f T) :
    IsOpenImmersion (OpenSubspace.fromOpens p.Z).ι ∧ IsFinite p.pr0 :=
  ⟨(OpenSubspace.fromOpens p.Z).isOpenImmersion, p.isFinite⟩

/-- The functor-of-points element of `Y` determined by the morphism `a`. -/
def a_elem {f : X ⟶ Y} {T : Over S} (p : Point f T) :
    Y.functorOfPoints.obj (op T) :=
  yonedaEquiv (p.a : yoneda.obj T ⟶ Y.functorOfPoints)

end Point

/-- The continuous map on points induced by `h × id_X`. -/
def fiberPointsMap {T T' : Over S} (h : T' ⟶ T) (f : X ⟶ Y) (a : ofOver T ⟶ Y) :
    C(Points (pullback (ofOverMap h ≫ a) f), Points (pullback a f)) :=
  ⟨Points.map (baseChange h f a), Points.continuous_map (baseChange h f a)⟩

/-- Open immersions with the same image are isomorphic over the ambient space. -/
private theorem openSubspace_iso_of_pointsSet_eq {A : AlgebraicSpace S}
    (U V : OpenSubspace A) (h : U.pointsSet = V.pointsSet) :
    ∃ e : U.X ≅ V.X, e.hom ≫ V.ι = U.ι := by
  letI := U.isOpenImmersion
  letI := V.isOpenImmersion
  obtain ⟨i, hi⟩ := (IsOpenImmersion.exists_lift_iff_range_subset V.ι U.ι).mpr h.le
  obtain ⟨j, hj⟩ := (IsOpenImmersion.exists_lift_iff_range_subset U.ι V.ι).mpr h.ge
  refine ⟨⟨i, j, ?_, ?_⟩, hi⟩
  · apply (cancel_mono U.ι).mp
    simp only [Category.assoc, hj, hi, Category.id_comp]
  · apply (cancel_mono V.ι).mp
    simp only [Category.assoc, hj, hi, Category.id_comp]

/-- Finiteness is unchanged on replacing the source by an isomorphic space. -/
private theorem isFinite_iso_comp {A B C : AlgebraicSpace S} (e : A ≅ B)
    (g : B ⟶ C) (hg : IsFinite g) : IsFinite (e.hom ≫ g) := by
  have sq : IsPullback e.hom (e.hom ≫ g) g (𝟙 C) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  exact AlgebraicSpace.isFinite_of_isPullback sq hg

/-- The functor of points retains a cartesian square of algebraic spaces. -/
private theorem isPullback_presheaf {P A B C : AlgebraicSpace S}
    {i : P ⟶ A} {j : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
    (sq : IsPullback i j f g) :
    IsPullback (C := (Over S)ᵒᵖ ⥤ Type u) i j f g := by
  let t := AlgebraicSpace.isPullback f g
  let e := sq.isoIsPullback _ _ t
  let e' : P.functorOfPoints ≅
      (pullbackOver f g C.isSheaf C.representableDiagonal).functorOfPoints :=
    ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  exact (pullbackOver_isPullback_presheaf f g).of_iso' e'
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      simp only [Iso.refl_hom, Category.comp_id]
      change e.hom ≫ pullbackOverFst f g C.isSheaf C.representableDiagonal = i
      exact sq.isoIsPullback_hom_fst _ _ t)
    (by
      simp only [Iso.refl_hom, Category.comp_id]
      change e.hom ≫ pullbackOverSnd f g C.isSheaf C.representableDiagonal = j
      exact sq.isoIsPullback_hom_snd _ _ t)
    (by simp) (by simp)

/-- The image of a pullback projection is the inverse image of the other image. -/
private theorem range_pullback_fst {A B C : AlgebraicSpace S} (f : A ⟶ C) (g : B ⟶ C) :
    Set.range (Points.map (pullback.fst f g)) =
      Points.map f ⁻¹' Set.range (Points.map g) := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨Points.map (pullback.snd f g) z,
      (Points.pullbackComparison_condition (IsPullback.of_hasPullback f g) z).symm⟩
  · rintro ⟨z, hz⟩
    obtain ⟨w, hw, _⟩ := Points.exists_of_map_eq (IsPullback.of_hasPullback f g) x z hz.symm
    exact ⟨w, hw⟩

/-- Base change along `h : T' ⟶ T` preserves finiteness of `pr₀|_Z`. -/
theorem Point.restrict_isFinite {f : X ⟶ Y} {T T' : Over S} (p : Point f T) (h : T' ⟶ T) :
    IsFinite
      ((OpenSubspace.fromOpens (Opens.comap (fiberPointsMap h f p.a) p.Z)).ι ≫
        pullback.fst (ofOverMap h ≫ p.a) f) := by
  let V := OpenSubspace.fromOpens p.Z
  let U : OpenSubspace (pullback (ofOverMap h ≫ p.a) f) :=
    { X := pullback (baseChange h f p.a) V.ι
      ι := pullback.fst (baseChange h f p.a) V.ι
      isOpenImmersion := ⟨(MorphismProperty.relative_isStableUnderBaseChange
        (F := yoneda) (MorphismProperty.over
          (@AlgebraicGeometry.IsOpenImmersion : MorphismProperty Scheme.{u}))).of_isPullback
        (isPullback_presheaf (IsPullback.of_hasPullback (baseChange h f p.a) V.ι).flip)
        V.isOpenImmersion.presheaf⟩ }
  have sq : IsPullback (baseChange h f p.a) (pullback.fst (ofOverMap h ≫ p.a) f)
      (pullback.fst p.a f) (ofOverMap h) := by
    apply IsPullback.of_right (t := (IsPullback.of_hasPullback p.a f).flip)
    · simpa only [baseChange_snd] using
        (IsPullback.of_hasPullback (ofOverMap h ≫ p.a) f).flip
    · exact baseChange_fst h f p.a
  have hfin : IsFinite (U.ι ≫ pullback.fst (ofOverMap h ≫ p.a) f) :=
    isFinite_of_isPullback
      ((IsPullback.of_hasPullback (baseChange h f p.a) V.ι).flip.paste_vert sq)
      p.isFinite
  have hpoints :
      (OpenSubspace.fromOpens (Opens.comap (fiberPointsMap h f p.a) p.Z)).pointsSet =
        U.pointsSet := by
    rw [OpenSubspace.fromOpens_pointsSet]
    change Points.map (baseChange h f p.a) ⁻¹' (p.Z : Set _) =
      Set.range (Points.map (pullback.fst (baseChange h f p.a) V.ι))
    rw [range_pullback_fst]
    exact congrArg (fun Z ↦ Points.map (baseChange h f p.a) ⁻¹' Z)
      (OpenSubspace.fromOpens_pointsSet p.Z).symm
  obtain ⟨e, he⟩ := openSubspace_iso_of_pointsSet_eq _ _ hpoints
  rw [← he, Category.assoc]
  exact isFinite_iso_comp e _ hfin

namespace Point

/-- Base change of a pair `(a, Z)` along `h : T' ⟶ T`, sending `a` to `a ∘ h` and
`Z` to the inverse image `(h × id_X)⁻¹(Z) = T' ×_T Z`. -/
def restrict {f : X ⟶ Y} {T T' : Over S} (p : Point f T) (h : T' ⟶ T) :
    Point f T' where
  a := ofOverMap h ≫ p.a
  Z := Opens.comap (fiberPointsMap h f p.a) p.Z
  isFinite := Point.restrict_isFinite p h

end Point

/-- A points-open pair determines a bundled open-subspace representative. -/
def Point.toSubspacePoint {f : X ⟶ Y} {T : Over S} (p : Point f T) :
    SubspacePoint f T :=
  SubspacePoint.of p.a (OpenSubspace.fromOpens p.Z) p.isFinite

/-- Replacing a bundled open by its open set of points preserves finiteness. -/
theorem SubspacePoint.toPoint_isFinite {f : X ⟶ Y} {T : Over S}
    (p : SubspacePoint f T) :
    IsFinite ((OpenSubspace.fromOpens p.Z.pointsOpens).ι ≫ pullback.fst p.a f) := by
  obtain ⟨e, he⟩ := openSubspace_iso_of_pointsSet_eq
    (OpenSubspace.fromOpens p.Z.pointsOpens) p.Z
    (OpenSubspace.fromOpens_pointsSet p.Z.pointsOpens)
  rw [← he, Category.assoc]
  exact isFinite_iso_comp e _ p.isFinite

/-- A bundled representative determines its actual open set of points. -/
def SubspacePoint.toPoint {f : X ⟶ Y} {T : Over S} (p : SubspacePoint f T) :
    Point f T :=
  Point.of p.a p.Z.pointsOpens p.toPoint_isFinite

/-- Equivalent bundled representatives give equal points-open pairs. -/
theorem SubspacePoint.toPoint_rel {f : X ⟶ Y} {T : Over S}
    {p q : SubspacePoint f T} (h : SubspacePoint.Rel f T p q) :
    p.toPoint = q.toPoint := by
  rcases p with ⟨a, Z, hp⟩
  rcases q with ⟨b, W, hq⟩
  rcases h with ⟨ha, e, he⟩
  cases ha
  have hZW : Z.pointsOpens = W.pointsOpens := by
    apply SetLike.coe_injective
    change Z.pointsSet = W.pointsSet
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨Points.map e.hom z, ?_⟩
      change Points.map W.ι (Points.map e.hom z) = Points.map Z.ι z
      rw [← Points.map_comp, he]
    · rintro ⟨z, rfl⟩
      refine ⟨Points.map e.inv z, ?_⟩
      change Points.map Z.ι (Points.map e.inv z) = Points.map W.ι z
      rw [← Points.map_comp]
      calc
        Points.map (e.inv ≫ Z.ι) z = Points.map (e.inv ≫ e.hom ≫ W.ι) z := by rw [he]
        _ = Points.map W.ι z := by simp
  dsimp [SubspacePoint.toPoint, Point.of]
  congr 1

/-- Constructing the open subspace of an open and taking its points recovers the pair. -/
theorem Point.toSubspacePoint_toPoint {f : X ⟶ Y} {T : Over S} (p : Point f T) :
    p.toSubspacePoint.toPoint = p := by
  rcases p with ⟨a, Z, hp⟩
  dsimp [Point.toSubspacePoint, SubspacePoint.toPoint, Point.of]
  have hZ : (OpenSubspace.fromOpens Z).pointsOpens = Z := by
    apply SetLike.coe_injective
    change (OpenSubspace.fromOpens Z).pointsSet = Z
    exact OpenSubspace.fromOpens_pointsSet Z
  congr 1

/-- A bundled open and the reconstruction from its points are equivalent over the fibre. -/
theorem SubspacePoint.toPoint_toSubspacePoint_rel {f : X ⟶ Y} {T : Over S}
    (p : SubspacePoint f T) :
    SubspacePoint.Rel f T p.toPoint.toSubspacePoint p := by
  obtain ⟨e, he⟩ := openSubspace_iso_of_pointsSet_eq
    (OpenSubspace.fromOpens p.Z.pointsOpens) p.Z
    (OpenSubspace.fromOpens_pointsSet p.Z.pointsOpens)
  exact ⟨rfl, e, he⟩

/-- The actual points-open pair of a class of bundled representatives. -/
def PointQuot.toPoint {f : X ⟶ Y} {T : Over S} (p : PointQuot f T) : Point f T :=
  Quot.lift SubspacePoint.toPoint (fun _ _ h ↦ SubspacePoint.toPoint_rel h) p

/-- Classes of bundled representatives are equivalent to actual points-open pairs. -/
def pointQuotEquivPoint (f : X ⟶ Y) (T : Over S) : PointQuot f T ≃ Point f T where
  toFun := PointQuot.toPoint
  invFun p := PointQuot.mk p.toSubspacePoint
  left_inv p := by
    induction p using Quot.inductionOn with | h p =>
      exact PointQuot.sound p.toPoint_toSubspacePoint_rel
  right_inv := Point.toSubspacePoint_toPoint

/-- Taking points of a bundled class commutes with inverse image. -/
theorem PointQuot.toPoint_restrict {f : X ⟶ Y} {T T' : Over S}
    (p : PointQuot f T) (h : T' ⟶ T) :
    (p.restrict h).toPoint = p.toPoint.restrict h := by
  induction p using Quot.inductionOn with | h p =>
    change (p.restrict h).toPoint = p.toPoint.restrict h
    have hZ : (p.restrict h).Z.pointsOpens =
        Opens.comap (fiberPointsMap h f p.a) p.Z.pointsOpens := by
      apply SetLike.coe_injective
      change Set.range (Points.map (pullback.fst (baseChange h f p.a) p.Z.ι)) =
        Points.map (baseChange h f p.a) ⁻¹' Set.range (Points.map p.Z.ι)
      exact range_pullback_fst _ _
    dsimp [SubspacePoint.toPoint, Point.of, Point.restrict]
    congr 1

/-- Inverse image along the identity preserves a points-open pair. -/
theorem Point.restrict_id {f : X ⟶ Y} {T : Over S} (p : Point f T) :
    p.restrict (𝟙 T) = p := by
  have hid : ofOverMap (𝟙 T) = 𝟙 (ofOver T) := yoneda.map_id T
  rcases p with ⟨a, Z, hp⟩
  simp only [Point.restrict, Point.mk.injEq]
  constructor
  · simp only [hid, Category.id_comp]
  · let preimage (m : ofOver T ⟶ ofOver T) : Opens (Points (pullback (m ≫ a) f)) :=
      Opens.comap
        ⟨Points.map (pullback.lift (pullback.fst (m ≫ a) f ≫ m)
          (pullback.snd (m ≫ a) f) ((Category.assoc _ _ _).trans pullback.condition)),
          Points.continuous_map _⟩ Z
    change HEq (preimage (ofOverMap (𝟙 T))) Z
    have hc (m n : ofOver T ⟶ ofOver T) (hmn : m = n) :
        HEq (preimage m) (preimage n) := by
      cases hmn
      rfl
    refine (hc _ _ hid).trans ?_
    apply heq_of_eq
    change Opens.comap
      ⟨Points.map (pullback.lift (pullback.fst a f ≫ 𝟙 _) (pullback.snd a f) _),
        Points.continuous_map _⟩ Z = Z
    simp only [Category.comp_id, pullback.lift_fst_snd]
    apply SetLike.coe_injective
    ext x
    change Points.map (𝟙 _) x ∈ Z ↔ x ∈ Z
    rw [Points.map_id]

/-- Inverse image of points-open pairs respects composition. -/
theorem Point.restrict_comp {f : X ⟶ Y} {T T' T'' : Over S}
    (p : Point f T) (h : T' ⟶ T) (k : T'' ⟶ T') :
    (p.restrict h).restrict k = p.restrict (k ≫ h) := by
  have hcomp : ofOverMap (k ≫ h) = ofOverMap k ≫ ofOverMap h := yoneda.map_comp k h
  rcases p with ⟨a, Z, hp⟩
  simp only [Point.restrict, Point.mk.injEq]
  constructor
  · simp only [hcomp, Category.assoc]
  · let preimage (m : ofOver T'' ⟶ ofOver T) : Opens (Points (pullback (m ≫ a) f)) :=
      Opens.comap
        ⟨Points.map (pullback.lift (pullback.fst (m ≫ a) f ≫ m)
          (pullback.snd (m ≫ a) f) ((Category.assoc _ _ _).trans pullback.condition)),
          Points.continuous_map _⟩ Z
    change HEq (Opens.comap (fiberPointsMap k f (ofOverMap h ≫ a))
      (Opens.comap (fiberPointsMap h f a) Z)) (preimage (ofOverMap (k ≫ h)))
    have hc (m n : ofOver T'' ⟶ ofOver T) (hmn : m = n) :
        HEq (preimage m) (preimage n) := by
      cases hmn
      rfl
    refine HEq.trans ?_ (hc _ _ hcomp.symm)
    apply heq_of_eq
    apply SetLike.coe_injective
    ext x
    change Points.map (baseChange h f a) (Points.map (baseChange k f (ofOverMap h ≫ a)) x)
      ∈ Z ↔ Points.map (pullback.lift
        (pullback.fst (ofOverMap k ≫ ofOverMap h ≫ a) f ≫ (ofOverMap k ≫ ofOverMap h))
        (pullback.snd (ofOverMap k ≫ ofOverMap h ≫ a) f) _) x ∈ Z
    rw [← Points.map_comp]
    apply iff_of_eq
    apply congrArg (fun z ↦ z ∈ Z)
    apply congrArg (fun m ↦ Points.map m x)
    apply pullback.hom_ext <;> simp [baseChange, Category.assoc]

/- The small carrier is the already constructed quotient model. In particular,
constructing the carrier does not select a `Small` witness through the comparison
with points-open pairs. The comparison has explicit forward and inverse maps. -/
private def pointModel (f : X ⟶ Y) (T : Over S) : Type u :=
  Shrink (PointQuot f T)

private def pointModelEquiv (f : X ⟶ Y) (T : Over S) : Point f T ≃ pointModel f T :=
  (pointQuotEquivPoint f T).symm.trans (equivShrink (PointQuot f T))

/-- The finite-part presheaf with inverse image of actual points-open pairs. -/
@[no_expose]
def pointsFunctor (f : X ⟶ Y) : (Over S)ᵒᵖ ⥤ Type u where
  obj T := pointModel f T.unop
  map {T T'} h := TypeCat.ofHom fun p ↦
    pointModelEquiv f T'.unop (((pointModelEquiv f T.unop).symm p).restrict h.unop)
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro p
    change pointModelEquiv f T.unop
      (((pointModelEquiv f T.unop).symm p).restrict (𝟙 T.unop)) = p
    rw [Point.restrict_id, Equiv.apply_symm_apply]
  map_comp h k := by
    apply ConcreteCategory.hom_ext
    intro p
    change pointModelEquiv _ _ (((pointModelEquiv _ _).symm p).restrict
      (k.unop ≫ h.unop)) = pointModelEquiv _ _
      (((pointModelEquiv _ _).symm (pointModelEquiv _ _
        (((pointModelEquiv _ _).symm p).restrict h.unop))).restrict k.unop)
    rw [Equiv.symm_apply_apply, Point.restrict_comp]

/-- Values of the points-open finite-part presheaf are equivalent to actual pairs. -/
@[no_expose]
def pointsFunctor_obj_equiv (f : X ⟶ Y) (T : Over S) :
    (pointsFunctor f).obj (op T) ≃ Point f T :=
  (pointModelEquiv f T).symm

end AlgebraicGeometry.AlgebraicSpace.FinitePart

namespace AlgebraicGeometry.AlgebraicSpace

/-- The finite-part presheaf of a morphism assigns the opens of each fibre product
whose projection to the test scheme is finite. -/
abbrev finitePart {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (Over S)ᵒᵖ ⥤ Type u :=
  FinitePart.pointsFunctor f

/-- The value of the finite-part presheaf is equivalent to pairs of a test morphism
and a points-open in its fibre product with finite first projection. -/
def finitePart_obj_equiv {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (T : Over S) : (finitePart f).obj (op T) ≃ FinitePart.Point f T :=
  FinitePart.pointsFunctor_obj_equiv f T

end AlgebraicGeometry.AlgebraicSpace
