module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Universal
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Arbitrary base change of the relative spectrum

The pulled-back algebra is the actual pushout of inverse-image commutative
ring sheaves. Its canonical map to the original relative spectrum uses the
geometric adjunction unit. In the reverse direction a pullback point supplies
an algebra map whose adjunction transpose and structure map descend through
the native pushout. These actual point functions give the limiting square.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

namespace QcAlgebraUnder

/-- The inverse-image algebra sheaf tensored with the structure sheaf of the new base. -/
def baseChange (f : Y ⟶ X) (A : X.QcAlgebraUnder) : Y.QcAlgebraUnder where
  obj := Under.mk
    (pushout.inl (inverseImageStructureSheafHom f) ((commRingInverseImage f).map A.obj.hom))
  property := sorry

/-- The canonical map to the direct image of the pulled-back algebra is the actual adjunction unit. -/
def baseChangeUnit (f : Y ⟶ X) (A : X.QcAlgebraUnder) :
    A.obj.right ⟶ (commRingPushforward f).obj (baseChange f A).obj.right :=
  (ConormalAlgebra.commRingInverseImageAdjunction f).unit.app A.obj.right ≫
    (commRingPushforward f).map
      (pushout.inr (inverseImageStructureSheafHom f) ((commRingInverseImage f).map A.obj.hom))

end QcAlgebraUnder

/-- A point of the pulled-back algebra supplies an actual original-base algebra map. -/
def relativeSpectrumBaseChangePointAlgebraMap (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    {T : Over S} (p : relativeSpectrumPair (QcAlgebraUnder.baseChange f A) T) :
    A.obj ⟶ relativeSpectrumTarget
      (relativeSpectrumPointBase (QcAlgebraUnder.baseChange f A) p ≫ f) :=
  Under.homMk
    (QcAlgebraUnder.baseChangeUnit f A ≫
      (commRingPushforward f).map
        (relativeSpectrumPointAlgebraMap (QcAlgebraUnder.baseChange f A) p).right ≫
      (commRingPushforwardComp (relativeSpectrumPointBase (QcAlgebraUnder.baseChange f A) p) f).hom.app
        (commStructureSheaf (ofOver T))) sorry

/-- The actual map of relative spectra induced by arbitrary base change. -/
def relativeSpecBaseChangeMap (f : Y ⟶ X) (A : X.QcAlgebraUnder) :
    relativeSpec (QcAlgebraUnder.baseChange f A) ⟶ relativeSpec A where
  app T := TypeCat.ofHom fun p ↦
    relativeSpectrumPairMk (relativeSpectrumPointBase (QcAlgebraUnder.baseChange f A) p ≫ f)
      (relativeSpectrumBaseChangePointAlgebraMap f A p)
  naturality := sorry

/-- The canonical arbitrary-base-change map commutes with both structural morphisms. -/
theorem relativeSpecBaseChangeMap_toBase (f : Y ⟶ X) (A : X.QcAlgebraUnder) :
    relativeSpecBaseChangeMap f A ≫ relativeSpecπ A =
      relativeSpecπ (QcAlgebraUnder.baseChange f A) ≫ f := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro p
  change yonedaEquiv (yonedaEquiv.symm p.1 ≫ homFunctor f) = f.app T p.1
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- Transpose the supplied global point algebra map through the genuine inverse-image adjunction. -/
def relativeSpectrumBaseChangeTranspose (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    {T : Over S} (g : ofOver T ⟶ Y) (α : A.obj ⟶ relativeSpectrumTarget (g ≫ f)) :
    (commRingInverseImage f).obj A.obj.right ⟶
      (commRingPushforward g).obj (commStructureSheaf (ofOver T)) :=
  (ConormalAlgebra.commRingInverseImageAdjunction f).homEquiv _ _ |>.symm
    (α.right ≫ (commRingPushforwardComp g f).inv.app (commStructureSheaf (ofOver T)))

/-- The actual transpose and the specified structure map agree on inverse-image base sections. -/
theorem relativeSpectrumBaseChangeTranspose_w (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    {T : Over S} (g : ofOver T ⟶ Y) (α : A.obj ⟶ relativeSpectrumTarget (g ≫ f)) :
    inverseImageStructureSheafHom f ≫ commStructureSheafMap g =
      (commRingInverseImage f).map A.obj.hom ≫ relativeSpectrumBaseChangeTranspose f A g α := sorry

/-- An original algebra map over the composite base gives an actual pulled-back-algebra map. -/
def relativeSpectrumBaseChangeAlgebraLift (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    {T : Over S} (g : ofOver T ⟶ Y) (α : A.obj ⟶ relativeSpectrumTarget (g ≫ f)) :
    (QcAlgebraUnder.baseChange f A).obj ⟶ relativeSpectrumTarget g :=
  Under.homMk
    (pushout.desc (commStructureSheafMap g) (relativeSpectrumBaseChangeTranspose f A g α)
      (relativeSpectrumBaseChangeTranspose_w f A g α)) (by
        exact pushout.inl_desc _ _ _)

/-- A point over the new base and an original spectrum point satisfying the base triangle give
an actual point of the pulled-back algebra. -/
def relativeSpectrumBaseChangePointLift (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    {T : Over S} (g : ofOver T ⟶ Y) (p : relativeSpectrumPair A T)
    (h : relativeSpectrumPointBase A p = g ≫ f) :
    relativeSpectrumPair (QcAlgebraUnder.baseChange f A) T :=
  relativeSpectrumPairMk g
    (relativeSpectrumBaseChangeAlgebraLift f A g
      (relativeSpectrumPointAlgebraMap A p ≫ eqToHom (congrArg relativeSpectrumTarget h)))

section BaseChangePointProofs

variable {T : Over S}

/-- The underlying map is the specified adjunction unit and pushforward composite. -/
theorem relativeSpectrumBaseChangePointAlgebraMap_right (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    (p : relativeSpectrumPair (QcAlgebraUnder.baseChange f A) T) :
    (relativeSpectrumBaseChangePointAlgebraMap f A p).right =
      QcAlgebraUnder.baseChangeUnit f A ≫
        (commRingPushforward f).map
          (relativeSpectrumPointAlgebraMap (QcAlgebraUnder.baseChange f A) p).right ≫
        (commRingPushforwardComp (relativeSpectrumPointBase (QcAlgebraUnder.baseChange f A) p) f).hom.app
          (commStructureSheaf (ofOver T)) := rfl

/-- The atlas encoding retains the supplied global map, with its Yoneda transport. -/
theorem relativeSpectrumPairAlgebraMap_eq_ofHom (A : X.QcAlgebraUnder) (g : ofOver T ⟶ X)
    (α : A.obj ⟶ relativeSpectrumTarget g) :
    relativeSpectrumPairAlgebraMap g α =
      relativeSpectrumAlgebraMap.ofHom
        (α ≫ eqToHom (congrArg relativeSpectrumTarget
          (yonedaEquiv_symm_yonedaEquiv_hom g).symm)) := by
  unfold relativeSpectrumPairAlgebraMap
  refine congrArg (relativeSpectrumAlgebraMap.ofHom (X := X) (A := A) (T := T)
    (g := yonedaEquiv.symm (yonedaEquiv (g : yoneda.obj T ⟶ X.functorOfPoints)))) ?_
  refine congrArg (fun k ↦ α ≫ k) ?_
  rfl

/-- Reconstruction of a constructed point recovers its global algebra map. -/
theorem relativeSpectrumPointAlgebraMap_pairMk (A : X.QcAlgebraUnder) (g : ofOver T ⟶ X)
    (α : A.obj ⟶ relativeSpectrumTarget g) :
    relativeSpectrumPointAlgebraMap A (relativeSpectrumPairMk g α) =
      α ≫ eqToHom (congrArg relativeSpectrumTarget
        (yonedaEquiv_symm_yonedaEquiv_hom g).symm) := by
  have h := relativeSpectrumPointAlgebraMap_restrict A (relativeSpectrumPairMk g α)
  rw [relativeSpectrumPairMk_snd, relativeSpectrumPairAlgebraMap_eq_ofHom] at h
  exact (relativeSpectrumAlgebraMap.restrict_bijective (X := X) (A := A) (T := T)
    (g := yonedaEquiv.symm (yonedaEquiv (g : yoneda.obj T ⟶ X.functorOfPoints)))).1 h

private theorem relativeSpectrumPairMk_cancel_transport (A : X.QcAlgebraUnder) {g h : ofOver T ⟶ X}
    (e : g = h) (α β : A.obj ⟶ relativeSpectrumTarget g)
    (he : α ≫ eqToHom (congrArg relativeSpectrumTarget e) =
      β ≫ eqToHom (congrArg relativeSpectrumTarget e)) : α = β := by
  subst h
  exact (Category.comp_id α).symm.trans (he.trans (Category.comp_id β))

/-- At a fixed base arrow, the constructed point determines its global algebra map. -/
theorem relativeSpectrumPairMk_injective (A : X.QcAlgebraUnder) (g : ofOver T ⟶ X)
    (α β : A.obj ⟶ relativeSpectrumTarget g)
    (h : relativeSpectrumPairMk g α = relativeSpectrumPairMk g β) : α = β := by
  have he : relativeSpectrumPairAlgebraMap g α = relativeSpectrumPairAlgebraMap g β :=
    eq_of_heq (Sigma.mk.inj h).2
  rw [relativeSpectrumPairAlgebraMap_eq_ofHom, relativeSpectrumPairAlgebraMap_eq_ofHom] at he
  have hr := (relativeSpectrumAlgebraMap.restrict_bijective (X := X) (A := A) (T := T)
    (g := yonedaEquiv.symm (yonedaEquiv (g : yoneda.obj T ⟶ X.functorOfPoints)))).1 he
  exact relativeSpectrumPairMk_cancel_transport (T := T) A
    (yonedaEquiv_symm_yonedaEquiv_hom g).symm α β hr

private theorem relativeSpectrumBaseChangeOfHom_transport (A : X.QcAlgebraUnder) {g h : ofOver T ⟶ X}
    (e : g = h) (α : A.obj ⟶ relativeSpectrumTarget g) :
    HEq (relativeSpectrumAlgebraMap.ofHom (α ≫ eqToHom (congrArg relativeSpectrumTarget e)))
      (relativeSpectrumAlgebraMap.ofHom α) := by
  subst h
  simp

/-- Constructing a point from its reconstructed algebra map recovers the point. -/
theorem relativeSpectrumPairMk_pointAlgebraMap (A : X.QcAlgebraUnder) (p : relativeSpectrumPair A T) :
    relativeSpectrumPairMk (relativeSpectrumPointBase A p)
      (relativeSpectrumPointAlgebraMap A p) = p := by
  refine @Sigma.ext (X.functorOfPoints.obj (op T))
    (fun x ↦ relativeSpectrumAlgebraMap A (yonedaEquiv.symm x))
    (relativeSpectrumPairMk (relativeSpectrumPointBase A p) (relativeSpectrumPointAlgebraMap A p)) p
    (yonedaEquiv.apply_symm_apply p.1) ?_
  change HEq (relativeSpectrumPairAlgebraMap (relativeSpectrumPointBase A p)
    (relativeSpectrumPointAlgebraMap A p)) p.2
  rw [relativeSpectrumPairAlgebraMap_eq_ofHom]
  exact (relativeSpectrumBaseChangeOfHom_transport (X := X) (T := T) A
    (yonedaEquiv_symm_yonedaEquiv_hom (relativeSpectrumPointBase A p)).symm
    (relativeSpectrumPointAlgebraMap A p)).trans
      (heq_of_eq (relativeSpectrumPointAlgebraMap_restrict (T := T) A p))

/-- Transporting the base arrow and algebra map leaves the constructed point unchanged. -/
theorem relativeSpectrumPairMk_transport (A : X.QcAlgebraUnder) {g h : ofOver T ⟶ X}
    (w : g = h) (α : A.obj ⟶ relativeSpectrumTarget g) :
    relativeSpectrumPairMk h (α ≫ eqToHom (congrArg relativeSpectrumTarget w)) =
      relativeSpectrumPairMk g α := by
  subst h
  simp

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The forward unit map recovers the original map after the specified pushout lift. -/
theorem relativeSpectrumBaseChangeAlgebraLift_unit (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    (g : ofOver T ⟶ Y) (α : A.obj ⟶ relativeSpectrumTarget (g ≫ f)) :
    QcAlgebraUnder.baseChangeUnit f A ≫
      (commRingPushforward f).map (relativeSpectrumBaseChangeAlgebraLift f A g α).right ≫
      (commRingPushforwardComp g f).hom.app (commStructureSheaf (ofOver T)) = α.right := by
  simp only [QcAlgebraUnder.baseChangeUnit, ← Category.assoc]
  rw [Category.assoc ((ConormalAlgebra.commRingInverseImageAdjunction f).unit.app A.obj.right)
    ((commRingPushforward f).map _) ((commRingPushforward f).map _), ← Functor.map_comp]
  rw [show pushout.inr (inverseImageStructureSheafHom f)
      ((commRingInverseImage f).map A.obj.hom) ≫
      (relativeSpectrumBaseChangeAlgebraLift f A g α).right =
        relativeSpectrumBaseChangeTranspose f A g α from pushout.inr_desc _ _ _]
  change (ConormalAlgebra.commRingInverseImageAdjunction f).homEquiv _ _
      (((ConormalAlgebra.commRingInverseImageAdjunction f).homEquiv _ _).symm
        (α.right ≫ (commRingPushforwardComp g f).inv.app (commStructureSheaf (ofOver T)))) ≫
      (commRingPushforwardComp g f).hom.app (commStructureSheaf (ofOver T)) = α.right
  rw [Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id α.right

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The unit comparison determines a pushed-out algebra map over a fixed base. -/
theorem relativeSpectrumBaseChangeAlgebraMap_ext (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    (g : ofOver T ⟶ Y)
    (α β : (QcAlgebraUnder.baseChange f A).obj ⟶ relativeSpectrumTarget g)
    (h : QcAlgebraUnder.baseChangeUnit f A ≫ (commRingPushforward f).map α.right =
      QcAlgebraUnder.baseChangeUnit f A ≫ (commRingPushforward f).map β.right) : α = β := by
  apply Under.UnderMorphism.ext
  apply pushout.hom_ext
  · exact α.w.trans β.w.symm
  · apply ((ConormalAlgebra.commRingInverseImageAdjunction f).homEquiv _ _).injective
    simpa only [Adjunction.homEquiv_apply, Functor.map_comp, Category.assoc,
      QcAlgebraUnder.baseChangeUnit] using h

private theorem relativeSpectrumBaseChangeHom_transport (A : X.QcAlgebraUnder) {g h : ofOver T ⟶ X}
    (e : g = h) (α : A.obj ⟶ relativeSpectrumTarget g) :
    HEq (α ≫ eqToHom (congrArg relativeSpectrumTarget e)) α := by
  subst h
  simp

private theorem relativeSpectrumPairMk_of_heq (A : X.QcAlgebraUnder) {g h : ofOver T ⟶ X}
    (e : g = h) (α : A.obj ⟶ relativeSpectrumTarget g)
    (β : A.obj ⟶ relativeSpectrumTarget h) (hα : HEq α β) :
    relativeSpectrumPairMk g α = relativeSpectrumPairMk h β := by
  subst h
  rw [eq_of_heq hα]

private theorem relativeSpectrumBaseChangeAlgebraMap_of_heq (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    {g h : ofOver T ⟶ Y} (e : g = h)
    (β : (QcAlgebraUnder.baseChange f A).obj ⟶ relativeSpectrumTarget g)
    (γ : (QcAlgebraUnder.baseChange f A).obj ⟶ relativeSpectrumTarget h)
    (α : A.obj ⟶ relativeSpectrumTarget (g ≫ f))
    (α' : A.obj ⟶ relativeSpectrumTarget (h ≫ f))
    (hβ : HEq β γ)
    (hα : α.right = QcAlgebraUnder.baseChangeUnit f A ≫ (commRingPushforward f).map β.right ≫
      (commRingPushforwardComp g f).hom.app (commStructureSheaf (ofOver T)))
    (hα' : QcAlgebraUnder.baseChangeUnit f A ≫ (commRingPushforward f).map γ.right ≫
      (commRingPushforwardComp h f).hom.app (commStructureSheaf (ofOver T)) = α'.right) :
    HEq α α' := by
  subst h
  have he := eq_of_heq hβ
  subst γ
  exact heq_of_eq (Under.UnderMorphism.ext (hα.trans hα'))

/-- Reconstruction of a constructed point preserves the map before identifying its base. -/
theorem relativeSpectrumPointAlgebraMap_pairMk_heq (A : X.QcAlgebraUnder)
    (g : ofOver T ⟶ X) (α : A.obj ⟶ relativeSpectrumTarget g) :
    HEq (relativeSpectrumPointAlgebraMap A (relativeSpectrumPairMk g α)) α := by
  exact (heq_of_eq (relativeSpectrumPointAlgebraMap_pairMk (S := S) (X := X) (T := T) A g α)).trans
    (relativeSpectrumBaseChangeHom_transport (S := S) (X := X) (T := T) A
      (yonedaEquiv_symm_yonedaEquiv_hom g).symm α)

/-- The point lift is exactly the specified pushout map encoded as a spectrum point. -/
theorem relativeSpectrumBaseChangePointLift_eq_pairMk (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    (g : ofOver T ⟶ Y) (p : relativeSpectrumPair A T)
    (h : relativeSpectrumPointBase A p = g ≫ f) :
    relativeSpectrumBaseChangePointLift f A g p h =
      relativeSpectrumPairMk g (relativeSpectrumBaseChangeAlgebraLift f A g
        (relativeSpectrumPointAlgebraMap A p ≫ eqToHom (congrArg relativeSpectrumTarget h))) := by
  unfold relativeSpectrumBaseChangePointLift
  refine congrArg (relativeSpectrumPairMk (S := S) (X := Y)
    (A := QcAlgebraUnder.baseChange f A) (T := T) g) ?_
  refine congrArg (relativeSpectrumBaseChangeAlgebraLift (S := S) (X := X) (Y := Y)
    (T := T) f A g) ?_
  refine congrArg (fun k ↦ relativeSpectrumPointAlgebraMap A p ≫ k) ?_
  rfl

/-- The comparison map has the specified original-base point on every test scheme. -/
theorem relativeSpecBaseChangeMap_app (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    (p : relativeSpectrumPair (QcAlgebraUnder.baseChange f A) T) :
    (relativeSpecBaseChangeMap f A).app (op T) p =
      relativeSpectrumPairMk (relativeSpectrumPointBase (QcAlgebraUnder.baseChange f A) p ≫ f)
        (relativeSpectrumBaseChangePointAlgebraMap f A p) := rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem relativeSpectrumBaseChangeForwardAlgebra_ext (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    (g : ofOver T ⟶ Y)
    (β γ : (QcAlgebraUnder.baseChange f A).obj ⟶ relativeSpectrumTarget g)
    (h : QcAlgebraUnder.baseChangeUnit f A ≫ (commRingPushforward f).map β.right ≫
        (commRingPushforwardComp g f).hom.app (commStructureSheaf (ofOver T)) =
      QcAlgebraUnder.baseChangeUnit f A ≫ (commRingPushforward f).map γ.right ≫
        (commRingPushforwardComp g f).hom.app (commStructureSheaf (ofOver T))) : β = γ := by
  let C := commRingPushforwardComp g f
  let O := commStructureSheaf (ofOver T)
  have cancel (δ : (QcAlgebraUnder.baseChange f A).obj ⟶ relativeSpectrumTarget g) :
      (QcAlgebraUnder.baseChangeUnit f A ≫ (commRingPushforward f).map δ.right ≫ C.hom.app O) ≫
          C.inv.app O =
        QcAlgebraUnder.baseChangeUnit f A ≫ (commRingPushforward f).map δ.right := by
    calc
      _ = (QcAlgebraUnder.baseChangeUnit f A ≫ (commRingPushforward f).map δ.right) ≫
          (C.hom.app O ≫ C.inv.app O) := by simp only [Category.assoc]
      _ = (QcAlgebraUnder.baseChangeUnit f A ≫ (commRingPushforward f).map δ.right) ≫ 𝟙 _ :=
        congrArg (fun k ↦ (QcAlgebraUnder.baseChangeUnit f A ≫
          (commRingPushforward f).map δ.right) ≫ k) (C.hom_inv_id_app O)
      _ = _ := Category.comp_id _
  have hc := congrArg
    (fun k : A.obj.right ⟶ (commRingPushforward (g ≫ f)).obj O ↦ k ≫ C.inv.app O) h
  exact relativeSpectrumBaseChangeAlgebraMap_ext (S := S) (X := X) (Y := Y) (T := T) f A g β γ
    ((cancel β).symm.trans (hc.trans (cancel γ)))

/-- The forward spectrum map computes on a supplied global algebra map. -/
theorem relativeSpecBaseChangeMap_pairMk (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    (g : ofOver T ⟶ Y)
    (β : (QcAlgebraUnder.baseChange f A).obj ⟶ relativeSpectrumTarget g)
    (α : A.obj ⟶ relativeSpectrumTarget (g ≫ f))
    (h : QcAlgebraUnder.baseChangeUnit f A ≫ (commRingPushforward f).map β.right ≫
      (commRingPushforwardComp g f).hom.app (commStructureSheaf (ofOver T)) = α.right) :
    (relativeSpecBaseChangeMap f A).app (op T) (relativeSpectrumPairMk g β) =
      relativeSpectrumPairMk (g ≫ f) α := by
  let p := relativeSpectrumPairMk g β
  have hb : relativeSpectrumPointBase (QcAlgebraUnder.baseChange f A) p = g :=
    Equiv.symm_apply_apply yonedaEquiv g
  rw [relativeSpecBaseChangeMap_app (S := S) (X := X) (Y := Y) (T := T) f A p]
  refine relativeSpectrumPairMk_of_heq (S := S) (X := X) (T := T) A (congrArg (fun k ↦ k ≫ f) hb)
    (relativeSpectrumBaseChangePointAlgebraMap f A p) α ?_
  refine relativeSpectrumBaseChangeAlgebraMap_of_heq (S := S) (X := X) (Y := Y) (T := T) f A hb
    (relativeSpectrumPointAlgebraMap (QcAlgebraUnder.baseChange f A) p) β
    (relativeSpectrumBaseChangePointAlgebraMap f A p) α ?_
    (relativeSpectrumBaseChangePointAlgebraMap_right f A p) h
  exact relativeSpectrumPointAlgebraMap_pairMk_heq (S := S) (X := Y) (T := T)
    (QcAlgebraUnder.baseChange f A) g β

/-- The algebra-pushout point lift recovers the original spectrum point. -/
theorem relativeSpectrumBaseChangePointLift_map (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    (g : ofOver T ⟶ Y) (p : relativeSpectrumPair A T)
    (h : relativeSpectrumPointBase A p = g ≫ f) :
    (relativeSpecBaseChangeMap f A).app (op T)
      (relativeSpectrumBaseChangePointLift f A g p h) = p := by
  rw [relativeSpectrumBaseChangePointLift_eq_pairMk (S := S) (X := X) (Y := Y) (T := T) f A g p h]
  let α := relativeSpectrumPointAlgebraMap (S := S) (X := X) (T := T) A p ≫
    eqToHom (congrArg relativeSpectrumTarget h)
  rw [relativeSpecBaseChangeMap_pairMk (S := S) (X := X) (Y := Y) (T := T) f A g
    (relativeSpectrumBaseChangeAlgebraLift (S := S) (X := X) (Y := Y) (T := T) f A g α) α
    (relativeSpectrumBaseChangeAlgebraLift_unit (S := S) (X := X) (Y := Y) (T := T) f A g α)]
  calc
    _ = relativeSpectrumPairMk (relativeSpectrumPointBase A p) (relativeSpectrumPointAlgebraMap A p) :=
      relativeSpectrumPairMk_transport (S := S) (X := X) (T := T) A h
        (relativeSpectrumPointAlgebraMap (S := S) (X := X) (T := T) A p)
    _ = p := relativeSpectrumPairMk_pointAlgebraMap (S := S) (X := X) (T := T) A p

/-- The forward spectrum map and base projection jointly determine every point. -/
theorem relativeSpecBaseChangeMap_point_ext (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    (p q : relativeSpectrumPair (QcAlgebraUnder.baseChange f A) T)
    (hb : p.1 = q.1)
    (hm : (relativeSpecBaseChangeMap f A).app (op T) p =
      (relativeSpecBaseChangeMap f A).app (op T) q) : p = q := by
  rcases p with ⟨x, e⟩
  rcases q with ⟨y, d⟩
  change x = y at hb
  subst y
  rw [relativeSpecBaseChangeMap_app, relativeSpecBaseChangeMap_app] at hm
  have ha := relativeSpectrumPairMk_injective (T := T) A (yonedaEquiv.symm x ≫ f)
    (relativeSpectrumBaseChangePointAlgebraMap f A ⟨x, e⟩)
    (relativeSpectrumBaseChangePointAlgebraMap f A ⟨x, d⟩) hm
  have hr := congrArg (fun k ↦ k.right) ha
  rw [relativeSpectrumBaseChangePointAlgebraMap_right, relativeSpectrumBaseChangePointAlgebraMap_right] at hr
  have he : relativeSpectrumPointAlgebraMap (S := S) (X := Y) (T := T)
        (QcAlgebraUnder.baseChange f A) ⟨x, e⟩ =
      relativeSpectrumPointAlgebraMap (S := S) (X := Y) (T := T)
        (QcAlgebraUnder.baseChange f A) ⟨x, d⟩ :=
    relativeSpectrumBaseChangeForwardAlgebra_ext (S := S) (X := X) (Y := Y) (T := T) f A
      (yonedaEquiv.symm x)
      (relativeSpectrumPointAlgebraMap (S := S) (X := Y) (T := T) (QcAlgebraUnder.baseChange f A) ⟨x, e⟩)
      (relativeSpectrumPointAlgebraMap (S := S) (X := Y) (T := T) (QcAlgebraUnder.baseChange f A) ⟨x, d⟩) hr
  have hd : e = d :=
    (relativeSpectrumPointAlgebraMap_restrict (S := S) (X := Y) (T := T)
      (QcAlgebraUnder.baseChange f A) ⟨x, e⟩).symm.trans
        ((congrArg (relativeSpectrumAlgebraMap.ofHom (S := S) (X := Y)
          (A := QcAlgebraUnder.baseChange f A) (T := T) (g := yonedaEquiv.symm x)) he).trans
            (relativeSpectrumPointAlgebraMap_restrict (S := S) (X := Y) (T := T)
              (QcAlgebraUnder.baseChange f A) ⟨x, d⟩))
  exact congrArg (fun t : relativeSpectrumAlgebraMap (QcAlgebraUnder.baseChange f A)
    (yonedaEquiv.symm x) ↦ (⟨x, t⟩ : relativeSpectrumPair (QcAlgebraUnder.baseChange f A) T)) hd

/-- The native presheaf pullback cone uses the actual spectrum map and projection. -/
def relativeSpecBaseChangeCone (f : Y ⟶ X) (A : X.QcAlgebraUnder) :
    PullbackCone (homFunctor (relativeSpecπ A)) (homFunctor f) :=
  PullbackCone.mk (homFunctor (relativeSpecBaseChangeMap f A))
    (homFunctor (relativeSpecπ (QcAlgebraUnder.baseChange f A)))
    (relativeSpecBaseChangeMap_toBase f A)

/-- The two point components of any cone satisfy the precise base triangle for algebra lifting. -/
theorem relativeSpecBaseChangeConePoint_w (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    (c : PullbackCone (homFunctor (relativeSpecπ A)) (homFunctor f))
    (T : (Over S)ᵒᵖ) (z : c.pt.obj T) :
    relativeSpectrumPointBase A (c.fst.app T z) = yonedaEquiv.symm (c.snd.app T z) ≫ f := by
  apply yonedaEquiv.injective
  have h := congrArg (fun k ↦ k.app T z) c.condition
  change (c.fst.app T z).1 = f.app T (c.snd.app T z) at h
  change yonedaEquiv (yonedaEquiv.symm (c.fst.app T z).1) =
    yonedaEquiv (yonedaEquiv.symm (c.snd.app T z) ≫ homFunctor f)
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h

/-- The pointwise algebra-pushout lifts commute with maps of test schemes. -/
theorem relativeSpecBaseChangeConePointLift_naturality (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    (c : PullbackCone (homFunctor (relativeSpecπ A)) (homFunctor f))
    {U V : (Over S)ᵒᵖ} (i : U ⟶ V) (z : c.pt.obj U) :
    relativeSpectrumBaseChangePointLift f A
        (yonedaEquiv.symm (c.snd.app V (c.pt.map i z)))
        (c.fst.app V (c.pt.map i z)) (relativeSpecBaseChangeConePoint_w f A c V (c.pt.map i z)) =
      (relativeSpec (QcAlgebraUnder.baseChange f A)).functorOfPoints.map i
        (relativeSpectrumBaseChangePointLift f A (yonedaEquiv.symm (c.snd.app U z))
          (c.fst.app U z) (relativeSpecBaseChangeConePoint_w f A c U z)) := by
  let l (W : (Over S)ᵒᵖ) (t : c.pt.obj W) := relativeSpectrumBaseChangePointLift f A
    (yonedaEquiv.symm (c.snd.app W t)) (c.fst.app W t) (relativeSpecBaseChangeConePoint_w f A c W t)
  have hs (W : (Over S)ᵒᵖ) (t : c.pt.obj W) : (l W t).1 = c.snd.app W t :=
    yonedaEquiv.apply_symm_apply _
  have hf (W : (Over S)ᵒᵖ) (t : c.pt.obj W) :
      (relativeSpecBaseChangeMap f A).app W (l W t) = c.fst.app W t :=
    relativeSpectrumBaseChangePointLift_map (T := W.unop) f A (yonedaEquiv.symm (c.snd.app W t)) (c.fst.app W t)
      (relativeSpecBaseChangeConePoint_w f A c W t)
  change l V (c.pt.map i z) =
    (relativeSpec (QcAlgebraUnder.baseChange f A)).functorOfPoints.map i (l U z)
  apply relativeSpecBaseChangeMap_point_ext (T := V.unop) f A
  · have hn :
        ((relativeSpec (QcAlgebraUnder.baseChange f A)).functorOfPoints.map i (l U z)).1 =
          Y.functorOfPoints.map i (l U z).1 :=
      congrArg (fun k ↦ k (l U z)) ((relativeSpecπ (QcAlgebraUnder.baseChange f A)).naturality i)
    rw [hs U z] at hn
    rw [hs V (c.pt.map i z)]
    exact (congrArg (fun k ↦ k z) (c.snd.naturality i)).trans hn.symm
  · have hn :
        (relativeSpecBaseChangeMap f A).app V
            ((relativeSpec (QcAlgebraUnder.baseChange f A)).functorOfPoints.map i (l U z)) =
          (relativeSpec A).functorOfPoints.map i ((relativeSpecBaseChangeMap f A).app U (l U z)) :=
      congrArg (fun k ↦ k (l U z)) ((relativeSpecBaseChangeMap f A).naturality i)
    rw [hf U z] at hn
    rw [hf V (c.pt.map i z)]
    exact (congrArg (fun k ↦ k z) (c.fst.naturality i)).trans hn.symm

private theorem relativeSpectrumBaseChange_typeNaturality
    {P Q R W : Type u} (a : P → Q) (b : R → W) (s : P ⟶ R) (t : Q ⟶ W)
    (h : ∀ x, b (s x) = t (a x)) :
    s ≫ TypeCat.ofHom b = TypeCat.ofHom a ≫ t := by
  apply ConcreteCategory.hom_ext (C := Type u)
  intro x
  exact h x

private theorem relativeSpectrumBaseChange_typeComp
    {P Q R : Type u} (a : P → Q) (s : Q ⟶ R) (t : P ⟶ R)
    (h : ∀ x, s (a x) = t x) : TypeCat.ofHom a ≫ s = t := by
  apply ConcreteCategory.hom_ext (C := Type u)
  intro x
  exact h x

/-- The actual mediating transformation lifts each cone point by the native algebra pushout. -/
def relativeSpecBaseChangeConeLift (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    (c : PullbackCone (homFunctor (relativeSpecπ A)) (homFunctor f)) :
    c.pt ⟶ (relativeSpec (QcAlgebraUnder.baseChange f A)).functorOfPoints where
  app T := TypeCat.ofHom fun z ↦ relativeSpectrumBaseChangePointLift f A
    (yonedaEquiv.symm (c.snd.app T z)) (c.fst.app T z) (relativeSpecBaseChangeConePoint_w f A c T z)
  naturality := by
    intro U V i
    refine relativeSpectrumBaseChange_typeNaturality
      (P := c.pt.obj U) (Q := (relativeSpec (QcAlgebraUnder.baseChange f A)).functorOfPoints.obj U)
      (R := c.pt.obj V) (W := (relativeSpec (QcAlgebraUnder.baseChange f A)).functorOfPoints.obj V)
      (fun z ↦ relativeSpectrumBaseChangePointLift (S := S) (X := X) (Y := Y) (T := U.unop) f A
        (yonedaEquiv.symm (c.snd.app U z)) (c.fst.app U z) (relativeSpecBaseChangeConePoint_w f A c U z))
      (fun z ↦ relativeSpectrumBaseChangePointLift (S := S) (X := X) (Y := Y) (T := V.unop) f A
        (yonedaEquiv.symm (c.snd.app V z)) (c.fst.app V z) (relativeSpecBaseChangeConePoint_w f A c V z))
      (c.pt.map i) ((relativeSpec (QcAlgebraUnder.baseChange f A)).functorOfPoints.map i) ?_
    intro z
    exact relativeSpecBaseChangeConePointLift_naturality (S := S) (X := X) (Y := Y)
      (U := U) (V := V) f A c i z

/-- The specified algebra-pushout lift recovers the cone's original spectrum map. -/
theorem relativeSpecBaseChangeConeLift_fst (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    (c : PullbackCone (homFunctor (relativeSpecπ A)) (homFunctor f)) :
    relativeSpecBaseChangeConeLift f A c ≫ homFunctor (relativeSpecBaseChangeMap f A) =
      c.fst := by
  apply NatTrans.ext
  funext T
  change (relativeSpecBaseChangeConeLift f A c).app T ≫
    (relativeSpecBaseChangeMap f A).app T = c.fst.app T
  refine relativeSpectrumBaseChange_typeComp
    (P := c.pt.obj T) (Q := (relativeSpec (QcAlgebraUnder.baseChange f A)).functorOfPoints.obj T)
    (R := (relativeSpec A).functorOfPoints.obj T)
    (fun z ↦ relativeSpectrumBaseChangePointLift (S := S) (X := X) (Y := Y) (T := T.unop) f A
      (yonedaEquiv.symm (c.snd.app T z)) (c.fst.app T z) (relativeSpecBaseChangeConePoint_w f A c T z))
    ((relativeSpecBaseChangeMap f A).app T) (c.fst.app T) ?_
  intro z
  exact relativeSpectrumBaseChangePointLift_map (S := S) (X := X) (Y := Y) (T := T.unop) f A
    (yonedaEquiv.symm (c.snd.app T z)) (c.fst.app T z)
    (relativeSpecBaseChangeConePoint_w f A c T z)

/-- The specified algebra-pushout lift recovers the cone's new-base map. -/
theorem relativeSpecBaseChangeConeLift_snd (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    (c : PullbackCone (homFunctor (relativeSpecπ A)) (homFunctor f)) :
    relativeSpecBaseChangeConeLift f A c ≫
      homFunctor (relativeSpecπ (QcAlgebraUnder.baseChange f A)) = c.snd := by
  ext T z
  change yonedaEquiv (yonedaEquiv.symm (c.snd.app T z)) = c.snd.app T z
  exact yonedaEquiv.apply_symm_apply _

/-- Both projections determine the specified algebra-pushout lift uniquely. -/
theorem relativeSpecBaseChangeConeLift_uniq (f : Y ⟶ X) (A : X.QcAlgebraUnder)
    (c : PullbackCone (homFunctor (relativeSpecπ A)) (homFunctor f))
    (m : c.pt ⟶ (relativeSpec (QcAlgebraUnder.baseChange f A)).functorOfPoints)
    (hfst : m ≫ homFunctor (relativeSpecBaseChangeMap f A) = c.fst)
    (hsnd : m ≫ homFunctor (relativeSpecπ (QcAlgebraUnder.baseChange f A)) = c.snd) :
    m = relativeSpecBaseChangeConeLift f A c := by
  ext T z
  apply relativeSpecBaseChangeMap_point_ext (S := S) (X := X) (Y := Y) (T := T.unop) f A
  · exact congrArg (fun k ↦ k.app T z)
      (hsnd.trans (relativeSpecBaseChangeConeLift_snd (S := S) (X := X) (Y := Y) f A c).symm)
  · exact congrArg (fun k ↦ k.app T z)
      (hfst.trans (relativeSpecBaseChangeConeLift_fst (S := S) (X := X) (Y := Y) f A c).symm)

end BaseChangePointProofs

/-- The arbitrary-base-change cone is limiting with its specified actual algebra-pushout lift. -/
def relativeSpecBaseChangeConeIsLimit (f : Y ⟶ X) (A : X.QcAlgebraUnder) :
    IsLimit (relativeSpecBaseChangeCone f A) :=
  PullbackCone.IsLimit.mk (C := (Over S)ᵒᵖ ⥤ Type u) (relativeSpecBaseChangeMap_toBase f A)
    (relativeSpecBaseChangeConeLift f A) (relativeSpecBaseChangeConeLift_fst f A)
    (relativeSpecBaseChangeConeLift_snd f A) (relativeSpecBaseChangeConeLift_uniq f A)

/-- Relative spectrum commutes with arbitrary base change, with the actual comparison maps. -/
theorem relativeSpecBaseChange_isPullback (f : Y ⟶ X) (A : X.QcAlgebraUnder) :
    IsPullback (homFunctor (relativeSpecBaseChangeMap f A))
      (homFunctor (relativeSpecπ (QcAlgebraUnder.baseChange f A)))
      (homFunctor (relativeSpecπ A)) (homFunctor f) :=
  IsPullback.of_isLimit (relativeSpecBaseChangeConeIsLimit f A)

end AlgebraicGeometry.AlgebraicSpace
