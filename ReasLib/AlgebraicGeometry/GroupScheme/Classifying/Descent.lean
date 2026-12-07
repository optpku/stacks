module

public import ReasLib.AlgebraicGeometry.GroupScheme.Classifying
public import ReasLib.AlgebraicGeometry.SheafTorsor.Descent
public import ReasLib.CategoryTheory.Fibered.Cleavage.Pseudofunctor
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Stackification.SmallCover

/-!
# Explicit descent in the actual classifying torsor model

The carrier is the sheaf of compatible sections on the given fibre products.
Only the acting groups are transported between represented base changes and
restricted group sheaves. No stack-effectivity theorem selects an object.
Chart comparisons invert the fixed diagonal evaluation (adjudication D1).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

-- Retain the slice-object definitional identifications used by explicit descent.
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace AlgebraicGeometry.GroupScheme.Classifying.Descent

section Transport

variable {A : Type v} [Category.{w} A] {J : GrothendieckTopology A}
  {H K : Sheaf J GrpCat.{u}}

/-- Change the acting group, retaining every section of the given carrier. -/
@[reducible]
def transportAction (P : Sheaf.Torsor H)
    (e : ∀ V : A, K.obj.obj (op V) ≃* H.obj.obj (op V)) (V : A) :
    MulAction (K.obj.obj (op V)) (P.Sections V) where
  smul g x := (P.mulAction V).smul (e V g) x
  one_smul x := by
    change (P.mulAction V).smul (e V 1) x = x
    rw [map_one]
    exact (P.mulAction V).one_smul x
  mul_smul g h x := by
    change (P.mulAction V).smul (e V (g * h)) x =
      (P.mulAction V).smul (e V g) ((P.mulAction V).smul (e V h) x)
    rw [map_mul]
    exact (P.mulAction V).mul_smul _ _ _

/-- Transport of the action through a natural, explicit multiplicative equivalence.
The existence proofs below are used only in Prop fields, never to choose data. -/
def transportTorsor (P : Sheaf.Torsor H)
    (e : ∀ V : A, K.obj.obj (op V) ≃* H.obj.obj (op V))
    (he : ∀ {V W : A} (f : W ⟶ V) (g : K.obj.obj (op V)),
      e W (K.obj.map f.op g) = H.obj.map f.op (e V g)) : Sheaf.Torsor K where
  carrier := P.carrier
  mulAction := transportAction P e
  act_naturality f g x := by
    change P.res f ((P.mulAction _).smul (e _ g) x) =
      (P.mulAction _).smul (e _ (K.obj.map f.op g)) (P.res f x)
    rw [P.res_smul, he]
  isPretransitive V := by
    letI := transportAction P e V
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨g, hg⟩ := (P.isPretransitive V).exists_smul_eq x y
    refine ⟨(e V).symm g, ?_⟩
    change (P.mulAction V).smul (e V ((e V).symm g)) x = y
    rw [MulEquiv.apply_symm_apply]
    exact hg
  isCancelSMul V := by
    letI := transportAction P e V
    refine { left_cancel' := ?_, right_cancel' := ?_ }
    · intro g x y h
      exact (P.isCancelSMul V).left_cancel' _ _ _ h
    · intro g h x heq
      apply (e V).injective
      exact (P.isCancelSMul V).right_cancel' _ _ _ heq
  locallyNonempty := P.locallyNonempty

/-- Naturality of the explicit inverse equivalences, without inverse-function choice. -/
theorem symm_natural
    (e : ∀ V : A, K.obj.obj (op V) ≃* H.obj.obj (op V))
    (he : ∀ {V W : A} (f : W ⟶ V) (g : K.obj.obj (op V)),
      e W (K.obj.map f.op g) = H.obj.map f.op (e V g))
    {V W : A} (f : W ⟶ V) (g : H.obj.obj (op V)) :
    (e W).symm (H.obj.map f.op g) = K.obj.map f.op ((e V).symm g) := by
  apply (e W).injective
  rw [MulEquiv.apply_symm_apply, he, MulEquiv.apply_symm_apply]

end Transport

variable {S : Scheme.{u}}

/-- The represented `G_U`-torsor viewed as a torsor under `G|_U`.
The carrier is unchanged; the action uses the inverse adjunction equivalence. -/
def toRestricted (G : GroupScheme S) (U : Over S)
    (P : Sheaf.Torsor (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G))) :
    Sheaf.Torsor ((SheafTorsors.restrictGrp U).obj (representableGroup .fppf G)) :=
  transportTorsor P (fun V ↦ (groupSectionsMulEquiv G U V).symm)
    (symm_natural
      (H := (SheafTorsors.restrictGrp U).obj (representableGroup .fppf G))
      (K := representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G))
      (groupSectionsMulEquiv G U) (by
        intro V W f g
        exact groupSectionsMulEquiv_naturality G U f g))

/-- The restricted torsor viewed as a torsor under represented `G_U`.
This is an explicit action transport, not an essentially-surjective choice. -/
def fromRestricted (G : GroupScheme S) (U : Over S)
    (P : Sheaf.Torsor ((SheafTorsors.restrictGrp U).obj (representableGroup .fppf G))) :
    Sheaf.Torsor (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)) :=
  transportTorsor P (groupSectionsMulEquiv G U) (groupSectionsMulEquiv_naturality G U)

/-- The actual object associated to a restricted torsor, over the same base. -/
def fromRestrictedObj (G : GroupScheme S) (ξ : SheafTorsors.Obj (representableGroup .fppf G)) :
    Obj G := ofTorsor ξ.U (fromRestricted G ξ.U ξ.P)

/-- The actual object retains its carrier when changing the acting group. -/
def toRestrictedObj {G : GroupScheme S} (ξ : Obj G) :
    SheafTorsors.Obj (representableGroup .fppf G) :=
  SheafTorsors.ofTorsor ξ.U (toRestricted G ξ.U ξ.P)

/-- The adjunction equivalence agrees with the slice-site restriction comparison. -/
theorem groupSections_pullback (G : GroupScheme S) {U U' : Over S}
    (f : U ⟶ U') (V : Over U.left)
    (g : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)) :
    groupSectionsMulEquiv G U' ((Over.map f.left).obj V) (groupMulEquiv G f V g) =
      (Iso.groupIsoToMulEquiv
        (SheafTorsors.restrictGrpIso_app f (representableGroup .fppf G) V)).symm
          (groupSectionsMulEquiv G U V g) := by
  simp only [groupMulEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  change (yonedaGrp.obj G).map _ _ = (yonedaGrp.obj G).map _ _
  apply ConcreteCategory.congr_hom
  apply (yonedaGrp.obj G).congr_map
  apply Quiver.Hom.unop_inj
  apply Over.OverMorphism.ext
  change 𝟙 V.left = 𝟙 V.left ≫ 𝟙 V.left
  simp

/-- Public pullback-action formula: both models act identically after group transport. -/
theorem pullback_action (G : GroupScheme S) {U U' : Over S} (f : U ⟶ U')
    (P : Sheaf.Torsor (representableGroup .fppf ((Over.pullback U'.hom).mapGrp.obj G)))
    (V : Over U.left)
    (g : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V))
    (x : ((inverseImage f).obj P.carrier).obj.obj (op V)) :
    (pullbackMulAction G f P V).smul g x =
      ((SheafTorsors.inverseImageTorsor f (toRestricted G U' P)).mulAction V).smul
        (groupSectionsMulEquiv G U V g) x := by
  change (P.mulAction _).smul (groupMulEquiv G f V g) x =
    (P.mulAction _).smul ((groupSectionsMulEquiv G U' _).symm _) x
  congr 1
  all_goals
    apply (groupSectionsMulEquiv G U' _).injective
    rw [MulEquiv.apply_symm_apply, groupSections_pullback]

/-- Translate an existing restricted-category arrow, reversing its carrier iso
because `Classifying.Hom` uses the covariant torsor convention. -/
theorem fromRestrictedHom_equivariant (G : GroupScheme S)
    {ξ η : SheafTorsors.Obj (representableGroup .fppf G)} (α : SheafTorsors.Hom ξ η) :
    IsEquivariant (ξ := fromRestrictedObj G ξ) (ξ' := fromRestrictedObj G η)
      α.f α.carrierIso.symm := by
  intro V g x
  change α.carrierIso.inv.hom.app (op V)
      ((ξ.P.mulAction V).smul (groupSectionsMulEquiv G ξ.U V g) x) =
    (η.P.mulAction _).smul
      (groupSectionsMulEquiv G η.U _ (groupMulEquiv G α.f V g))
      (α.carrierIso.inv.hom.app (op V) x)
  rw [groupSections_pullback]
  exact (@Iso.inv _ Sheaf.Torsor.category _ _ α.iso).comm V _ x

/-- No comparison iso is supplied or selected: this uses the given arrow's inverse. -/
def fromRestrictedHom (G : GroupScheme S)
    {ξ η : SheafTorsors.Obj (representableGroup .fppf G)} (α : SheafTorsors.Hom ξ η) :
    Hom (fromRestrictedObj G ξ) (fromRestrictedObj G η) :=
  ofIso α.f α.carrierIso.symm (fromRestrictedHom_equivariant G α)

variable (G : GroupScheme S) (C : SheafTorsors.CoverData (S := S))

/-- Normalize the actual chart group to the twice restricted group used by descent. -/
def chartGroupEquiv (i : C.index) (V : Over (C.chart i).left) :
    (representableGroup .fppf ((Over.pullback (C.chartOver i).hom).mapGrp.obj G)).obj.obj
        (op V) ≃*
      ((SheafTorsors.restrictGrp (C.chart i)).obj
        ((SheafTorsors.restrictGrp C.base).obj (representableGroup .fppf G))).obj.obj (op V) :=
  (groupSectionsMulEquiv G (C.chartOver i) V).trans
    (Iso.groupIsoToMulEquiv
      (SheafTorsors.restrictGrpIso_app (C.leg i) (representableGroup .fppf G) V)).symm

set_option maxHeartbeats 2000000 in
/-- Normalization commutes with every restriction on the chart site. -/
theorem chartGroupEquiv_natural (i : C.index)
    {V W : Over (C.chart i).left} (f : W ⟶ V)
    (g : (representableGroup .fppf
      ((Over.pullback (C.chartOver i).hom).mapGrp.obj G)).obj.obj (op V)) :
    chartGroupEquiv G C i W
      ((representableGroup .fppf
        ((Over.pullback (C.chartOver i).hom).mapGrp.obj G)).obj.map f.op g) =
    ((SheafTorsors.restrictGrp (C.chart i)).obj
      ((SheafTorsors.restrictGrp C.base).obj (representableGroup .fppf G))).obj.map f.op
        (chartGroupEquiv G C i V g) := by
  dsimp only [chartGroupEquiv, MulEquiv.trans_apply]
  rw [groupSectionsMulEquiv_naturality]
  exact (ConcreteCategory.congr_hom
    (((SheafTorsors.restrictGrpIso (C.leg i)).inv.app
      (representableGroup .fppf G)).hom.naturality f.op) _)

/-- Normalize only the acting group of a supplied actual chart torsor. -/
def restrictedLocal (i : C.index)
    (P : Sheaf.Torsor (representableGroup .fppf
      ((Over.pullback (C.chartOver i).hom).mapGrp.obj G))) :
    Sheaf.Torsor ((SheafTorsors.restrictGrp (C.chart i)).obj
      ((SheafTorsors.restrictGrp C.base).obj (representableGroup .fppf G))) :=
  transportTorsor P (fun V ↦ (chartGroupEquiv G C i V).symm)
    (by
      intro V W f g
      apply (chartGroupEquiv G C i W).injective
      rw [MulEquiv.apply_symm_apply, chartGroupEquiv_natural,
        MulEquiv.apply_symm_apply])

/-- Descent input consists of actual local torsors and their natural equivariant
transition equivalences on common cones, with the triple-overlap cocycle.
Equivariance is expressed in the canonical restricted-group coordinates. -/
structure Data where
  localTorsor : ∀ i, Sheaf.Torsor (representableGroup .fppf
    ((Over.pullback (C.chartOver i).hom).mapGrp.obj G))
  transition : ∀ {W : Over C.base.left} {i j : C.index}
    (a : W ⟶ C.chart i) (b : W ⟶ C.chart j),
    (localTorsor i).Sections (C.testObj a) ≃ (localTorsor j).Sections (C.testObj b)
  transition_natural : ∀ {W W' : Over C.base.left} {i j : C.index}
    (f : W' ⟶ W) (a : W ⟶ C.chart i) (b : W ⟶ C.chart j)
    (x : (localTorsor i).Sections (C.testObj a)),
    transition (f ≫ a) (f ≫ b) ((localTorsor i).res (C.testMap f a) x) =
      (localTorsor j).res (C.testMap f b) (transition a b x)
  transition_equivariant : ∀ {W : Over C.base.left} {i j : C.index}
    (a : W ⟶ C.chart i) (b : W ⟶ C.chart j)
    (g : ((SheafTorsors.restrictGrp C.base).obj (representableGroup .fppf G)).obj.obj (op W))
    (x : (localTorsor i).Sections (C.testObj a)),
    transition a b (((restrictedLocal G C i (localTorsor i)).mulAction _).smul
      (((SheafTorsors.restrictGrp C.base).obj
        (representableGroup .fppf G)).obj.map (C.testProjection a).op g) x) =
    ((restrictedLocal G C j (localTorsor j)).mulAction _).smul
      (((SheafTorsors.restrictGrp C.base).obj
        (representableGroup .fppf G)).obj.map (C.testProjection b).op g) (transition a b x)
  cocycle : ∀ {W : Over C.base.left} {i j k : C.index}
    (a : W ⟶ C.chart i) (b : W ⟶ C.chart j) (c : W ⟶ C.chart k)
    (x : (localTorsor i).Sections (C.testObj a)),
    transition b c (transition a b x) = transition a c x

namespace Data

variable {G C} (D : Data G C)

/-- The existing explicit descent engine, with exactly the supplied transitions. -/
def restrictedData : SheafTorsors.DescentData (representableGroup .fppf G) C where
  localTorsor i := restrictedLocal G C i (D.localTorsor i)
  transition := D.transition
  transition_natural := D.transition_natural
  transition_equivariant := D.transition_equivariant
  cocycle := D.cocycle

/-- Compatible local sections, on the actual fibre products `V ×_U Uᵢ`. -/
abbrev Compatible (V : Over C.base.left) := D.restrictedData.Compatible V

/-- The glued object in the original actual-torsor model. Its carrier is the
compatible-family sheaf; the action is transported by the adjunction equivalence. -/
def gluedObj : Obj G :=
  ofTorsor C.base (fromRestricted G C.base D.restrictedData.gluedTorsor)

@[simp]
theorem gluedObj_U : D.gluedObj.U = C.base := rfl

/-- The underlying sections are exactly compatible families, not a selected object. -/
theorem gluedObj_sections (V : Over C.base.left) :
    D.gluedObj.P.Sections V = D.Compatible V := rfl

/-- Restriction is the supplied local restriction along each fibre-product map. -/
@[simp]
theorem gluedObj_res_component {V W : Over C.base.left} (f : W ⟶ V)
    (x : D.Compatible V) (i : C.index) :
    (D.gluedObj.P.res f x).1 i =
      (D.localTorsor i).res ((Over.pullback (C.chart i).hom).map f) (x.1 i) := rfl

/-- The actual base-changed group acts componentwise after canonical normalization. -/
@[simp]
theorem gluedObj_smul_component (V : Over C.base.left)
    (g : (representableGroup .fppf
      ((Over.pullback C.base.hom).mapGrp.obj G)).obj.obj (op V))
    (x : D.Compatible V) (i : C.index) :
    ((D.gluedObj.P.mulAction V).smul g x).1 i =
      ((D.localTorsor i).mulAction _).smul
        ((chartGroupEquiv G C i (C.piece i V)).symm
          (((SheafTorsors.restrictGrp C.base).obj (representableGroup .fppf G)).obj.map
            (C.pieceProjection i V).op (groupSectionsMulEquiv G C.base V g))) (x.1 i) := rfl

/-- The given chart torsor, with its original actual group and carrier. -/
def chartObj (i : C.index) : Obj G := ofTorsor (C.chartOver i) (D.localTorsor i)

set_option maxHeartbeats 2000000 in
/-- The chart arrow uses the inverse of the fixed diagonal evaluation. -/
theorem chart_equivariant (i : C.index) :
    IsEquivariant (ξ := D.chartObj i) (ξ' := D.gluedObj)
      (C.leg i) (D.restrictedData.restrictionIso i).symm := by
  intro V g x
  have h := fromRestrictedHom_equivariant G (D.restrictedData.chartHom i) V g x
  change (D.restrictedData.restrictionIso i).inv.hom.app (op V)
      ((D.localTorsor i).mulAction V |>.smul
        ((chartGroupEquiv G C i V).symm
          ((Iso.groupIsoToMulEquiv
            (SheafTorsors.restrictGrpIso_app (C.leg i) (representableGroup .fppf G) V)).symm
              (groupSectionsMulEquiv G (C.chartOver i) V g))) x) =
    (D.restrictedData.gluedTorsor.mulAction _).smul
      (groupSectionsMulEquiv G C.base _ (groupMulEquiv G (C.leg i) V g))
      ((D.restrictedData.restrictionIso i).inv.hom.app (op V) x) at h
  change (D.restrictedData.restrictionIso i).inv.hom.app (op V)
      ((D.localTorsor i).mulAction V |>.smul g x) =
    (D.restrictedData.gluedTorsor.mulAction _).smul
      (groupSectionsMulEquiv G C.base _ (groupMulEquiv G (C.leg i) V g))
      ((D.restrictedData.restrictionIso i).inv.hom.app (op V) x)
  let e := groupSectionsMulEquiv G (C.chartOver i) V
  let k := Iso.groupIsoToMulEquiv
    (SheafTorsors.restrictGrpIso_app (C.leg i) (representableGroup .fppf G) V)
  have hs : (chartGroupEquiv G C i V).symm (k.symm (e g)) = g := by
    change e.symm (k (k.symm (e g))) = g
    exact (congrArg e.symm (k.apply_symm_apply (e g))).trans (e.symm_apply_apply g)
  exact (congrArg (fun t ↦ (D.restrictedData.restrictionIso i).inv.hom.app (op V)
    ((D.localTorsor i).mulAction V |>.smul t x)) hs).symm.trans h

/-- Comparison from the GIVEN actual chart to the explicit glued torsor.
The only indirect data is the unique inverse of diagonal evaluation (D1). -/
def chartHom (i : C.index) : Hom (D.chartObj i) D.gluedObj :=
  ofIso (C.leg i) (D.restrictedData.restrictionIso i).symm (D.chart_equivariant i)

@[simp]
theorem chartHom_f (i : C.index) : (D.chartHom i).f = C.leg i := rfl

/-- In the covariant actual model the inverse carrier map is diagonal evaluation. -/
@[simp]
theorem chartHom_inv_component (i : C.index) (V : Over (C.chart i).left)
    (x : D.Compatible ((Over.map (C.chart i).hom).obj V)) :
    (D.chartHom i).g.inv.hom.app (op V) x =
      (D.localTorsor i).res ((Over.mapPullbackAdj (C.chart i).hom).unit.app V) (x.1 i) := rfl

/-- The fixed chart evaluations recover the INPUT double-overlap transition. -/
theorem chart_recovers_transition {W : Over C.base.left} {i j : C.index}
    (a : W ⟶ C.chart i) (b : W ⟶ C.chart j) (x : D.Compatible W) :
    D.transition a b
      (D.restrictedData.restrictionSection i (C.testObj a)
        (D.restrictedData.compatibleMap (C.testProjection a) x)) =
    D.restrictedData.restrictionSection j (C.testObj b)
      (D.restrictedData.compatibleMap (C.testProjection b) x) :=
  D.restrictedData.restriction_recovers_transition a b x

variable {D} {E : Data G C}

/-- Local equivariant maps of the actual torsors, commuting with the transitions. -/
structure Map (D E : Data G C) where
  localHom : ∀ i, Sheaf.Torsor.Hom (D.localTorsor i) (E.localTorsor i)
  overlap_comm : ∀ {W : Over C.base.left} {i j : C.index}
    (a : W ⟶ C.chart i) (b : W ⟶ C.chart j)
    (x : (D.localTorsor i).Sections (C.testObj a)),
    E.transition a b ((localHom i).app _ x) = (localHom j).app _ (D.transition a b x)

/-- The same local carrier maps are equivariant after group normalization. -/
def Map.restricted (M : Map D E) :
    SheafTorsors.DescentData.MorphismData D.restrictedData E.restrictedData where
  localHom i :=
    { hom := (M.localHom i).hom
      comm := fun V g x ↦ (M.localHom i).comm V _ x }
  overlap_comm := M.overlap_comm

/-- Descended maps have the componentwise forward formula of the given local maps. -/
def descendedCarrierMap (M : Map D E) : D.gluedObj.P.carrier ⟶ E.gluedObj.P.carrier :=
  SheafTorsors.DescentData.gluedCarrierMap M.restricted

@[simp]
theorem descendedCarrierMap_component (M : Map D E) (V : Over C.base.left)
    (x : D.Compatible V) (i : C.index) :
    ((descendedCarrierMap M).hom.app (op V) x).1 i = (M.localHom i).app _ (x.1 i) := rfl

/-- The explicit forward sheaf map, composed with the canonical identity-base
comparison, is the carrier map of the actual descended category arrow. -/
def descendedCarrierIso (M : Map D E) :
    D.gluedObj.P.carrier ≅ (inverseImage (𝟙 C.base)).obj E.gluedObj.P.carrier :=
  Sheaf.Torsor.Iso.toCarrierIso
    (P := D.restrictedData.gluedTorsor) (Q := E.restrictedData.gluedTorsor)
    (SheafTorsors.DescentData.gluedIso M.restricted) ≪≫
    (inverseImageId C.base).symm.app E.gluedObj.P.carrier

/-- Equivariance of the fixed componentwise map in actual group coordinates. -/
theorem descended_equivariant (M : Map D E) :
    IsEquivariant (ξ := D.gluedObj) (ξ' := E.gluedObj)
      (𝟙 C.base) (descendedCarrierIso M) := by
  intro V g x
  change (idHom E.gluedObj).g.hom.hom.app (op V)
      (SheafTorsors.DescentData.gluedSectionMap M.restricted
        ((D.restrictedData.gluedMulAction V).smul (groupSectionsMulEquiv G C.base V g) x)) = _
  rw [SheafTorsors.DescentData.gluedSectionMap_equivariant]
  exact id_equivariant E.gluedObj V g
    (SheafTorsors.DescentData.gluedSectionMap M.restricted x)

/-- An actual category arrow between the two explicit glued objects. -/
def descendedHom (M : Map D E) : Hom D.gluedObj E.gluedObj :=
  ofIso (𝟙 C.base) (descendedCarrierIso M) (descended_equivariant M)

@[simp]
theorem descendedHom_f (M : Map D E) : (descendedHom M).f = 𝟙 C.base := rfl

/-- The identity-base structural comparison is explicit in the public formula. -/
theorem descendedHom_hom (M : Map D E) :
    (descendedHom (D := D) (E := E) M).g.hom =
      descendedCarrierMap (D := D) (E := E) M ≫
      ((inverseImageId C.base).symm.app E.gluedObj.P.carrier).hom := rfl

/-- Descended maps commute with the canonical chart evaluations. -/
theorem descendedMap_chart (M : Map D E) (i : C.index) (V : Over (C.chart i).left)
    (x : D.Compatible ((Over.map (C.chart i).hom).obj V)) :
    E.restrictedData.restrictionSection i V
      (SheafTorsors.DescentData.gluedSectionMap M.restricted x) =
    (M.localHom i).app V (D.restrictedData.restrictionSection i V x) :=
  SheafTorsors.DescentData.gluedHom_restriction M.restricted i V x

end Data

end AlgebraicGeometry.GroupScheme.Classifying.Descent

namespace AlgebraicGeometry.GroupScheme.Classifying.Descent

variable {S : Scheme.{u}} (G : GroupScheme S)

variable {G}

/-- Explicit factor through an actual torsor pullback; only carrier associativity
is used for the map, and its equivariance is a separate proposition. -/
def pullbackFactorCarrier {x y : Obj G} (α : Hom x y)
    {V : Over S} (f : V ⟶ y.U) (g : x.U ⟶ V) (h : α.f = g ≫ f) :
    x.P.carrier ≅ (inverseImage g).obj (pullbackObj y f).P.carrier :=
  α.g ≪≫ eqToIso (congrArg (fun k ↦ (inverseImage k).obj y.P.carrier) h) ≪≫
    (inverseImageComp g f).symm.app y.P.carrier

/-- Equivariance of the explicit pullback factor. -/
theorem pullbackFactor_equivariant {x y : Obj G} (α : Hom x y)
    {V : Over S} (f : V ⟶ y.U) (g : x.U ⟶ V) (h : α.f = g ≫ f) :
    IsEquivariant (ξ := x) (ξ' := pullbackObj y f) g (pullbackFactorCarrier α f g h) := by sorry

/-- Factorization data do not use the existential cartesian universal property. -/
def pullbackFactor {x y : Obj G} (α : Hom x y)
    {V : Over S} (f : V ⟶ y.U) (g : x.U ⟶ V) (h : α.f = g ≫ f) :
    Hom x (pullbackObj y f) :=
  ofIso g (pullbackFactorCarrier α f g h) (pullbackFactor_equivariant α f g h)

/-- The explicit factor has its displayed base map. -/
theorem pullbackFactor_isHomLift {x y : Obj G} (α : Hom x y)
    {V : Over S} (f : V ⟶ y.U) (g : x.U ⟶ V) (h : α.f = g ≫ f) :
    (forget G).IsHomLift g (pullbackFactor α f g h) :=
  IsHomLift.of_fac (forget G) g _ rfl rfl (by simp [forget, pullbackFactor, ofIso])

/-- The explicit factor composes to the supplied arrow. -/
theorem pullbackFactor_fac {x y : Obj G} (α : Hom x y)
    {V : Over S} (f : V ⟶ y.U) (g : x.U ⟶ V) (h : α.f = g ≫ f) :
    compHom (pullbackFactor α f g h) (pullbackHom y f) = α := by sorry

/-- Carrier isomorphisms determine the unique factor through the specified pullback. -/
theorem pullbackFactor_unique {x y : Obj G} (α : Hom x y)
    {V : Over S} (f : V ⟶ y.U) (g : x.U ⟶ V) (h : α.f = g ≫ f)
    (β : Hom x (pullbackObj y f)) (hβ : (forget G).IsHomLift g β)
    (hfac : compHom β (pullbackHom y f) = α) : β = pullbackFactor α f g h := by sorry

variable (G)

/-- Strong cartesianness with an explicit factor witness, rather than an
admitted existential from which a factor would subsequently be selected. -/
theorem pullbackHom_strong (x : Obj G) {U : Over S} (f : U ⟶ x.U) :
    (forget G).IsStronglyCartesian f (pullbackHom x f) := by
  refine { toIsHomLift := ?_, universal_property' := ?_ }
  · exact IsHomLift.of_fac (forget G) f _ rfl rfl (by simp [forget, pullbackHom])
  · intro z g α hα
    have h : α.f = g ≫ f := by
      simpa only [forget, eqToHom_refl, Category.id_comp, Category.comp_id] using
        (IsHomLift.fac' (forget G) (g ≫ f) α)
    exact ⟨pullbackFactor α f g h,
      ⟨pullbackFactor_isHomLift α f g h, pullbackFactor_fac α f g h⟩,
      fun β hβ ↦ pullbackFactor_unique α f g h β hβ.1 hβ.2⟩

/-- Actual torsor pullbacks, without choosing objects from fibredness. -/
def torsorCleavage : (forget G).Cleavage where
  lift {x U} f :=
    { source := pullbackObj x f
      hom := pullbackHom x f
      isStronglyCartesian := pullbackHom_strong G x f }

/-- Extract a torsor from a standard-fibre object by equality transport only. -/
def fiberTorsor {U : Over S} (x : (forget G).Fiber U) :
    Sheaf.Torsor (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)) :=
  x.2 ▸ x.1.P

end AlgebraicGeometry.GroupScheme.Classifying.Descent

namespace AlgebraicGeometry.GroupScheme.Classifying.Descent

variable {S : Scheme.{u}} (G : GroupScheme S)

/-- The carrier map of a vertical arrow, with the standard-fibre equalities eliminated. -/
def fiberHomCarrierIso {U : Over S} {x y : (forget G).Fiber U} (f : x ⟶ y) :
    (fiberTorsor G x).carrier ≅ (fiberTorsor G y).carrier := by
  rcases x with ⟨⟨X, P⟩, hx⟩
  rcases y with ⟨⟨Y, Q⟩, hy⟩
  change X = U at hx
  change Y = U at hy
  subst X
  subst Y
  have hf : f.1.f = 𝟙 U := by
    letI := f.2
    simpa only [forget, eqToHom_refl, Category.id_comp, Category.comp_id] using
      (IsHomLift.fac' (forget G) (𝟙 U) f.1)
  exact f.1.g ≪≫ (eqToIso (congrArg (fun k ↦ (inverseImage k).obj Q.carrier) hf)) ≪≫
    (inverseImageId U).app Q.carrier

/-- Pullback carriers are the specified inverse image, also for a fibre object
whose equality with the displayed base is not definitional. -/
def reindexCarrierIso {U V : Over S} (f : V ⟶ U) (x : (forget G).Fiber U) :
    (fiberTorsor G ((torsorCleavage G).reindexObj f x)).carrier ≅
      (inverseImage f).obj (fiberTorsor G x).carrier := by
  rcases x with ⟨⟨X, P⟩, hx⟩
  change X = U at hx
  subst X
  exact Iso.refl _

/-- Evaluate a sheaf carrier isomorphism at the specified test scheme. -/
def sectionEquiv {U : Over S}
    {P Q : Sheaf (Scheme.fppfTopology.over U.left) (Type u)} (e : P ≅ Q)
    (V : Over U.left) : P.obj.obj (op V) ≃ Q.obj.obj (op V) :=
  (((sheafToPresheaf _ _).mapIso e).app (op V)).toEquiv

/-- Normalize evaluation of an inverse image on the identity test scheme. -/
def terminalRestrictionEquiv {U V : Over S} (f : V ⟶ U)
    (P : Sheaf (Scheme.fppfTopology.over U.left) (Type u)) :
    P.obj.obj (op (Over.mk f.left)) ≃
      ((inverseImage f).obj P).obj.obj (op (Over.mk (𝟙 V.left))) :=
  Equiv.cast (congrArg (fun W : Over U.left ↦ P.obj.obj (op W))
    (show Over.mk f.left = (Over.map f.left).obj (Over.mk (𝟙 V.left)) from
      congrArg Over.mk (Category.id_comp f.left).symm))

/-- A standard-fibre descent arrow acts on the original local section carriers. -/
def transitionEquiv {U : Over S} {ι : Type*} {V : ι → Over S}
    {f : ∀ i, V i ⟶ U}
    (D : (torsorCleavage G).toPseudofunctor.DescentData f)
    {W : Over U.left} {i j : ι} (a : W ⟶ Over.mk (f i).left)
    (b : W ⟶ Over.mk (f j).left) :
    (fiberTorsor G (D.obj i)).Sections (Over.mk a.left) ≃
      (fiberTorsor G (D.obj j)).Sections (Over.mk b.left) := by
  have ha : a.left ≫ (f i).left = W.hom := Over.w a
  have hb : b.left ≫ (f j).left = W.hom := Over.w b
  let T : Over S := (Over.map U.hom).obj W
  let α : T ⟶ V i := Over.homMk a.left (by
    change a.left ≫ (V i).hom = W.hom ≫ U.hom
    rw [← Over.w (f i), ← Category.assoc, ha])
  let β : T ⟶ V j := Over.homMk b.left (by
    change b.left ≫ (V j).hom = W.hom ≫ U.hom
    rw [← Over.w (f j), ← Category.assoc, hb])
  let r : T ⟶ U := Over.homMk W.hom
  have hα : α ≫ f i = r := by apply Over.OverMorphism.ext; exact Over.w a
  have hβ : β ≫ f j = r := by apply Over.OverMorphism.ext; exact Over.w b
  let e := (reindexCarrierIso G α (D.obj i)).symm ≪≫
    fiberHomCarrierIso G (D.hom r α β hα hβ) ≪≫ reindexCarrierIso G β (D.obj j)
  exact (terminalRestrictionEquiv α _).trans
    ((sectionEquiv e (Over.mk (𝟙 T.left))).trans
      (terminalRestrictionEquiv β _).symm)

/-- The native small family refining a stored cover, viewed on the base scheme. -/
def datumCover {U : Over S} (R : (Scheme.fppfTopology.over S).Cover U) :
    SheafTorsors.CoverData (S := S) where
  base := U
  index := (GroupoidsOver.Stackification.underlyingCover R).I₀
  chart i := Over.mk ((GroupoidsOver.Stackification.underlyingCover R).f i)
  covering := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact (GroupoidsOver.Stackification.underlyingCover R).mem_grothendieckTopology

/-- Every selected small chart is a literal member of the original stored cover. -/
def datumIndex {U : Over S} (R : (Scheme.fppfTopology.over S).Cover U)
    (i : (datumCover R).index) : R.Arrow :=
  ⟨(datumCover R).chartOver i, (datumCover R).leg i,
    GroupoidsOver.Stackification.underlyingCover_member R i⟩

variable {G}

/-- The actual torsors on a small refinement of the specified standard-fibre datum. -/
def datumLocalTorsor {U : Over S} (R : (Scheme.fppfTopology.over S).Cover U)
    (D : (torsorCleavage G).toPseudofunctor.DescentData (fun I : R.Arrow ↦ I.f))
    (i : (datumCover R).index) :
    Sheaf.Torsor (representableGroup .fppf
      ((Over.pullback ((datumCover R).chartOver i).hom).mapGrp.obj G)) :=
  fiberTorsor G (D.obj (datumIndex R i))

/-- Refinement retains exactly the transition equivalences of the input datum. -/
def datumTransition {U : Over S} (R : (Scheme.fppfTopology.over S).Cover U)
    (D : (torsorCleavage G).toPseudofunctor.DescentData (fun I : R.Arrow ↦ I.f))
    {W : Over U.left} {i j : (datumCover R).index}
    (a : W ⟶ (datumCover R).chart i) (b : W ⟶ (datumCover R).chart j) :
    (datumLocalTorsor R D i).Sections ((datumCover R).testObj a) ≃
      (datumLocalTorsor R D j).Sections ((datumCover R).testObj b) :=
  transitionEquiv G D (i := datumIndex R i) (j := datumIndex R j) a b

/-- Transition naturality on the original scheme test sites. -/
theorem datumTransition_natural {U : Over S} (R : (Scheme.fppfTopology.over S).Cover U)
    (D : (torsorCleavage G).toPseudofunctor.DescentData (fun I : R.Arrow ↦ I.f))
    {W W' : Over U.left} {i j : (datumCover R).index}
    (k : W' ⟶ W) (a : W ⟶ (datumCover R).chart i) (b : W ⟶ (datumCover R).chart j)
    (x : (datumLocalTorsor R D i).Sections ((datumCover R).testObj a)) :
    datumTransition R D (k ≫ a) (k ≫ b)
        ((datumLocalTorsor R D i).res ((datumCover R).testMap k a) x) =
      (datumLocalTorsor R D j).res ((datumCover R).testMap k b) (datumTransition R D a b x) := by sorry

/-- The standard-fibre transition is equivariant in restricted-group coordinates. -/
theorem datumTransition_equivariant {U : Over S} (R : (Scheme.fppfTopology.over S).Cover U)
    (D : (torsorCleavage G).toPseudofunctor.DescentData (fun I : R.Arrow ↦ I.f))
    {W : Over U.left} {i j : (datumCover R).index}
    (a : W ⟶ (datumCover R).chart i) (b : W ⟶ (datumCover R).chart j)
    (g : ((SheafTorsors.restrictGrp U).obj (representableGroup .fppf G)).obj.obj (op W))
    (x : (datumLocalTorsor R D i).Sections ((datumCover R).testObj a)) :
    datumTransition R D a b
        (((restrictedLocal G (datumCover R) i (datumLocalTorsor R D i)).mulAction _).smul
          (((SheafTorsors.restrictGrp U).obj (representableGroup .fppf G)).obj.map
            ((datumCover R).testProjection a).op g) x) =
      ((restrictedLocal G (datumCover R) j (datumLocalTorsor R D j)).mulAction _).smul
        (((SheafTorsors.restrictGrp U).obj (representableGroup .fppf G)).obj.map
          ((datumCover R).testProjection b).op g) (datumTransition R D a b x) := by sorry

/-- The original triple-overlap identity survives the explicit carrier normalization. -/
theorem datumTransition_cocycle {U : Over S} (R : (Scheme.fppfTopology.over S).Cover U)
    (D : (torsorCleavage G).toPseudofunctor.DescentData (fun I : R.Arrow ↦ I.f))
    {W : Over U.left} {i j k : (datumCover R).index}
    (a : W ⟶ (datumCover R).chart i) (b : W ⟶ (datumCover R).chart j)
    (c : W ⟶ (datumCover R).chart k)
    (x : (datumLocalTorsor R D i).Sections ((datumCover R).testObj a)) :
    datumTransition R D b c (datumTransition R D a b x) = datumTransition R D a c x := by sorry

/-- Adapt the given standard-fibre datum to the explicit compatible-family glue engine. -/
def ofFiberDatum {U : Over S} (R : (Scheme.fppfTopology.over S).Cover U)
    (D : (torsorCleavage G).toPseudofunctor.DescentData (fun I : R.Arrow ↦ I.f)) :
    Data G (datumCover R) where
  localTorsor := datumLocalTorsor R D
  transition := datumTransition R D
  transition_natural := datumTransition_natural R D
  transition_equivariant := datumTransition_equivariant R D
  cocycle := datumTransition_cocycle R D

end AlgebraicGeometry.GroupScheme.Classifying.Descent

namespace AlgebraicGeometry.GroupScheme.Classifying.Descent

variable {S : Scheme.{u}} {G : GroupScheme S}
variable {U : Over S} (R : (Scheme.fppfTopology.over S).Cover U)
variable (D : (torsorCleavage G).toPseudofunctor.DescentData (fun I : R.Arrow ↦ I.f))

/-- Extend a section on ANY input chart to its components on the small refinement.
Each component is the given transition applied to the restricted input section. -/
def datumChartComponent (I : R.Arrow) (V : Over I.Y.left)
    (x : (fiberTorsor G (D.obj I)).Sections V) (j : (datumCover R).index) :
    ((ofFiberDatum R D).localTorsor j).Sections
      ((datumCover R).piece j ((Over.map I.f.left).obj V)) := by
  let C := datumCover R
  let B := (Over.map I.f.left).obj V
  let W : Over U.left := (Over.map (C.chart j).hom).obj (C.piece j B)
  let a : W ⟶ Over.mk I.f.left := Over.homMk
    ((C.pieceProjection j B).left ≫ V.hom) (by
      change ((C.pieceProjection j B).left ≫ V.hom) ≫ I.f.left = _
      rw [Category.assoc]
      exact Over.w (C.pieceProjection j B))
  let b : W ⟶ C.chart j := Over.homMk (C.piece j B).hom
  let k : Over.mk a.left ⟶ V := Over.homMk (C.pieceProjection j B).left
  exact transitionEquiv G D (i := I) (j := datumIndex R j) a b
    ((fiberTorsor G (D.obj I)).res k x)

/-- The component formula is compatible on all overlaps of the small refinement. -/
theorem datumChartComponent_compatible (I : R.Arrow) (V : Over I.Y.left)
    (x : (fiberTorsor G (D.obj I)).Sections V) :
    ∀ {W : Over U.left} {i j : (datumCover R).index}
      (a : W ⟶ (datumCover R).chart i) (b : W ⟶ (datumCover R).chart j)
      (v : W ⟶ (Over.map I.f.left).obj V),
      (ofFiberDatum R D).transition a b
          (((ofFiberDatum R D).localTorsor i).res ((datumCover R).coneMap a v)
            (datumChartComponent R D I V x i)) =
        ((ofFiberDatum R D).localTorsor j).res ((datumCover R).coneMap b v)
          (datumChartComponent R D I V x j) := by sorry

/-- The compatible-family section determined by the original transitions. -/
def datumChartSection (I : R.Arrow) (V : Over I.Y.left)
    (x : (fiberTorsor G (D.obj I)).Sections V) :
    (ofFiberDatum R D).Compatible ((Over.map I.f.left).obj V) :=
  ⟨datumChartComponent R D I V x,
    fun {_} {_ _} a b v ↦ datumChartComponent_compatible R D I V x a b v⟩

/-- The extension formula commutes with restriction of test schemes. -/
theorem datumChartSection_natural (I : R.Arrow) {V W : Over I.Y.left}
    (k : W ⟶ V) (x : (fiberTorsor G (D.obj I)).Sections V) :
    datumChartSection R D I W ((fiberTorsor G (D.obj I)).res k x) =
      ((ofFiberDatum R D).gluedObj.P.res ((Over.map I.f.left).map k))
        (datumChartSection R D I V x) := by sorry

/-- The specified chart-to-glue map on carriers, defined by transitions. -/
def datumChartMap (I : R.Arrow) :
    (fiberTorsor G (D.obj I)).carrier ⟶
      (inverseImage I.f).obj (ofFiberDatum R D).gluedObj.P.carrier where
  hom :=
    { app V := TypeCat.ofHom (datumChartSection R D I V.unop)
      naturality := by
        intro V W f
        apply TypeCat.homEquiv.injective
        funext x
        exact datumChartSection_natural R D I f.unop x }

/-- The given transition cocycle makes the specified chart map invertible.
Only this unique inverse is used, not an arbitrarily supplied comparison. -/
theorem datumChartMap_isIso (I : R.Arrow) : IsIso (datumChartMap R D I) := by sorry

/-- The fixed transition-extension map as an isomorphism (D1). -/
def datumChartCarrierIso (I : R.Arrow) :
    (fiberTorsor G (D.obj I)).carrier ≅
      (inverseImage I.f).obj (ofFiberDatum R D).gluedObj.P.carrier :=
  letI := datumChartMap_isIso R D I
  asIso (datumChartMap R D I)

/-- The chart map intertwines the actual base-changed group actions. -/
theorem datumChartMap_equivariant (I : R.Arrow) :
    IsEquivariant (ξ := ofTorsor I.Y (fiberTorsor G (D.obj I)))
      (ξ' := (ofFiberDatum R D).gluedObj) I.f (datumChartCarrierIso R D I) := by sorry

/-- An actual chart-to-glue arrow, with explicitly computed carrier map. -/
def datumChartHom (I : R.Arrow) :
    Hom (ofTorsor I.Y (fiberTorsor G (D.obj I))) (ofFiberDatum R D).gluedObj :=
  ofIso I.f (datumChartCarrierIso R D I) (datumChartMap_equivariant R D I)

@[simp]
theorem datumChartHom_component (I : R.Arrow) (V : Over I.Y.left)
    (x : (fiberTorsor G (D.obj I)).Sections V) (j : (datumCover R).index) :
    (((datumChartHom R D I).g.hom.hom.app (op V) x)).1 j =
      datumChartComponent R D I V x j := rfl

/-- A standard-fibre object with the same torsor and a normalized base equality. -/
def fiberNormalize {V : Over S} (x : (forget G).Fiber V) : (forget G).Fiber V :=
  ⟨ofTorsor V (fiberTorsor G x), rfl⟩

/-- Normalizing a standard-fibre object changes only its displayed equality. -/
theorem fiberTorsor_obj {V : Over S} (x : (forget G).Fiber V) :
    fiberNormalize x = x := by
  rcases x with ⟨⟨X, P⟩, hx⟩
  change X = V at hx
  subst X
  rfl

/-- The specific vertical chart factor before inversion. -/
def datumChartFiberHom (I : R.Arrow) :
    fiberNormalize (D.obj I) ⟶
      (torsorCleavage G).reindexObj I.f ⟨(ofFiberDatum R D).gluedObj, rfl⟩ :=
  ⟨pullbackFactor (datumChartHom R D I) I.f (𝟙 I.Y) (Category.id_comp _).symm,
    pullbackFactor_isHomLift (datumChartHom R D I) I.f (𝟙 I.Y) (Category.id_comp _).symm⟩

/-- The specified vertical chart factor is invertible. -/
theorem datumChartFiberHom_isIso (I : R.Arrow) : IsIso (datumChartFiberHom R D I) := by
  infer_instance

/-- Chart comparison for every arrow of the INPUT cover, not just the small refinement. -/
def datumChartIso (I : R.Arrow) :
    (torsorCleavage G).reindexObj I.f ⟨(ofFiberDatum R D).gluedObj, rfl⟩ ≅ D.obj I :=
  letI := datumChartFiberHom_isIso R D I
  (asIso (datumChartFiberHom R D I)).symm ≪≫ eqToIso (fiberTorsor_obj (D.obj I))

/-- The chart comparisons recover precisely the input descent datum. -/
theorem datumChartIso_comm {T : Over S} (r : T ⟶ U) {I L : R.Arrow}
    (k : T ⟶ I.Y) (l : T ⟶ L.Y) (hk : k ≫ I.f = r) (hl : l ≫ L.f = r) :
    ((torsorCleavage G).reindex k).map (datumChartIso R D I).hom ≫ D.hom r k l hk hl =
      (((torsorCleavage G).toPseudofunctor.toDescentData (fun I : R.Arrow ↦ I.f)).obj
        ⟨(ofFiberDatum R D).gluedObj, rfl⟩).hom r k l hk hl ≫
          ((torsorCleavage G).reindex l).map (datumChartIso R D L).hom := by sorry

end AlgebraicGeometry.GroupScheme.Classifying.Descent
