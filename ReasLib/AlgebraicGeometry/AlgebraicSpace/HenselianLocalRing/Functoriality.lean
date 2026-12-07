module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Defs
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Cofiltered

/-!
# Functoriality through actual pointed elementary neighbourhoods

For f : X → Y and f(x)=y, a section over an elementary neighbourhood V of y
pulls back to a section over an actual elementary neighbourhood W of x mapping
to V over f. Its image in the neighbourhood colimit is independent of W.
Conditional reconstruction chooses only an actual such value. The range and
uniqueness laws express elementary étale pullback/refinement, not étaleness of
a residue-field morphism. This is the colimit form of Stacks Remark 68.11.11.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.HenselianFunctoriality
variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} [IsDecent X] [IsDecent Y]

/-- An actual pointed map of elementary neighbourhoods over the given space morphism. -/
structure PointedNeighborhoodMap (f : X ⟶ Y) {x : Points X} {y : Points Y}
    (W : EtaleNeighborhood.Elementary X x) (V : EtaleNeighborhood.Elementary Y y) where
  /-- The underlying scheme morphism, with its structural map to S preserved. -/
  overHom : W.obj.toOver ⟶ V.obj.toOver
  /-- The map lies over f. -/
  over_fac : ofOverMap overHom ≫ V.obj.hom = W.obj.hom ≫ f
  /-- The selected source point maps to the selected target point. -/
  map_point : overHom.left W.obj.point = V.obj.point

/-- Pull an actual representative section to W and then into its henselian colimit. -/
def representativeHom (f : X ⟶ Y) {x : Points X} {y : Points Y}
    {W : EtaleNeighborhood.Elementary X x} {V : EtaleNeighborhood.Elementary Y y}
    (m : PointedNeighborhoodMap f W V) :
    (EtaleNeighborhood.Elementary.sections Y y).obj (ULiftHom.objUp (op V)) ⟶
      henselianLocalRingCat X x :=
  (CommRingCat.universeLift.{u, u + 1}).map (Scheme.Γ.map m.overHom.left.op) ≫
    colimit.ι (EtaleNeighborhood.Elementary.sections X x) (ULiftHom.objUp (op W))

/-- A colimit value is represented by an actual pointed elementary neighbourhood over V. -/
def IsValue (f : X ⟶ Y) (x : Points X) (y : Points Y)
    (V : EtaleNeighborhood.Elementary Y y)
    (a : (EtaleNeighborhood.Elementary.sections Y y).obj (ULiftHom.objUp (op V)))
    (b : henselianLocalRing X x) : Prop :=
  ∃ (W : EtaleNeighborhood.Elementary X x) (m : PointedNeighborhoodMap f W V),
    (representativeHom f m).hom a = b

/-- Select only an actual represented value; zero totalizes inputs without a representative. -/
def sectionValue (f : X ⟶ Y) (x : Points X) (y : Points Y)
    (V : EtaleNeighborhood.Elementary Y y)
    (a : (EtaleNeighborhood.Elementary.sections Y y).obj (ULiftHom.objUp (op V))) :
    henselianLocalRing X x := by
  classical
  exact if h : ∃ b, IsValue f x y V a b then Classical.choose h else 0

/-- Precompose with a morphism of elementary source neighbourhoods. -/
def PointedNeighborhoodMap.precomp (f : X ⟶ Y)
    {x : Points X} {y : Points Y}
    {U W : EtaleNeighborhood.Elementary X x} {V : EtaleNeighborhood.Elementary Y y}
    (m : PointedNeighborhoodMap f W V) (i : U ⟶ W) : PointedNeighborhoodMap f U V where
  overHom := (EtaleNeighborhood.Elementary.Hom.overHom i) ≫ m.overHom
  over_fac := by
    rw [ofOverMap_comp, Category.assoc, m.over_fac, ← Category.assoc, (EtaleNeighborhood.Elementary.Hom.over_fac i)]
  map_point := by
    change m.overHom.left ((EtaleNeighborhood.Elementary.Hom.schemeHom i) U.obj.point) = V.obj.point
    rw [(EtaleNeighborhood.Elementary.Hom.map_point i), m.map_point]

omit [IsDecent Y] in
/-- Refinement of the source does not change the representative homomorphism. -/
theorem representativeHom_precomp (f : X ⟶ Y)
    {x : Points X} {y : Points Y}
    {U W : EtaleNeighborhood.Elementary X x} {V : EtaleNeighborhood.Elementary Y y}
    (m : PointedNeighborhoodMap f W V) (i : U ⟶ W) :
    representativeHom f (m.precomp f i) = representativeHom f m := by
  unfold representativeHom
  change (CommRingCat.universeLift.{u, u + 1}).map
      (Scheme.Γ.map ((EtaleNeighborhood.Elementary.Hom.schemeHom i) ≫ m.overHom.left).op) ≫ _ = _
  rw [op_comp, Functor.map_comp, Functor.map_comp, Category.assoc,
    ← EtaleNeighborhood.Elementary.sections_map X x i]
  exact congrArg (fun t ↦ (CommRingCat.universeLift.{u, u + 1}).map
    (Scheme.Γ.map m.overHom.left.op) ≫ t)
      (colimit.w (EtaleNeighborhood.Elementary.sections X x) (ULiftHom.up.map i.op))

omit [IsDecent X] [IsDecent Y] in
set_option backward.isDefEq.respectTransparency false in
/-- Parallel pointed maps agree on the residue-field spectrum of their source. -/
theorem PointedNeighborhoodMap.residue_precomp_eq (f : X ⟶ Y)
    {x : Points X} {y : Points Y}
    {U : EtaleNeighborhood.Elementary X x} {V : EtaleNeighborhood.Elementary Y y}
    (m n : PointedNeighborhoodMap f U V) :
    U.obj.scheme.fromSpecResidueField U.obj.point ≫ m.overHom.left =
      U.obj.scheme.fromSpecResidueField U.obj.point ≫ n.overHom.left := by
  let p := EtaleNeighborhood.residuePoint U.obj
  let q := EtaleNeighborhood.residuePoint V.obj
  let j : p.overObj ⟶ U.obj.toOver :=
    Over.homMk (U.obj.scheme.fromSpecResidueField U.obj.point) rfl
  let k : q.overObj ⟶ V.obj.toOver :=
    Over.homMk (V.obj.scheme.fromSpecResidueField V.obj.point) rfl
  have factor (a : PointedNeighborhoodMap f U V) :
      ∃ l : p.overObj ⟶ q.overObj, l ≫ k = j ≫ a.overHom := by
    let r := Spec.map (a.overHom.left.residueFieldMap U.obj.point) ≫
      Spec.map (V.obj.scheme.residueFieldCongr a.map_point.symm).hom
    have hr : r ≫ V.obj.scheme.fromSpecResidueField V.obj.point =
        U.obj.scheme.fromSpecResidueField U.obj.point ≫ a.overHom.left := by
      dsimp [r]
      rw [Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField,
        Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    refine ⟨Over.homMk r ?_, ?_⟩
    · change r ≫ (V.obj.scheme.fromSpecResidueField V.obj.point ≫
          V.obj.toOver.hom) = U.obj.scheme.fromSpecResidueField U.obj.point ≫
          U.obj.toOver.hom
      rw [← Category.assoc, hr, Category.assoc]
      exact congrArg (fun t ↦ U.obj.scheme.fromSpecResidueField U.obj.point ≫ t)
        (Over.w a.overHom)
    · apply Over.OverMorphism.ext
      exact hr
  obtain ⟨lm, hlm⟩ := factor m
  obtain ⟨ln, hln⟩ := factor n
  have fac (a : PointedNeighborhoodMap f U V) (l : p.overObj ⟶ q.overObj)
      (hl : l ≫ k = j ≫ a.overHom) : ofOverMap l ≫ q.hom = p.hom ≫ f := by
    change yoneda.map l ≫ (yoneda.map k ≫ V.obj.hom) =
      (yoneda.map j ≫ U.obj.hom) ≫ f
    rw [← Category.assoc, ← Functor.map_comp, hl, Functor.map_comp,
      Category.assoc, Category.assoc]
    apply congrArg (fun t ↦ yoneda.map j ≫ t)
    change ofOverMap a.overHom ≫ V.obj.hom = U.obj.hom ≫ f
    exact a.over_fac
  letI : Mono q.hom := V.property
  have he : lm = ln := by
    apply yoneda.map_injective
    change ofOverMap lm = ofOverMap ln
    apply (cancel_mono q.hom).mp
    exact (fac m lm hlm).trans (fac n ln hln).symm
  have heq : j ≫ m.overHom = j ≫ n.overHom := by rw [← hlm, ← hln, he]
  exact congrArg (fun t ↦ t.left) heq

omit [IsDecent X] [IsDecent Y] in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling back the two graph sections gives an elementary equalizing refinement. -/
theorem PointedNeighborhoodMap.exists_equalizing_refinement (f : X ⟶ Y)
    {x : Points X} {y : Points Y}
    {U : EtaleNeighborhood.Elementary X x} {V : EtaleNeighborhood.Elementary Y y}
    (m n : PointedNeighborhoodMap f U V) :
    ∃ (W : EtaleNeighborhood.Elementary X x) (i : W ⟶ U),
      (EtaleNeighborhood.Elementary.Hom.overHom i) ≫ m.overHom = (EtaleNeighborhood.Elementary.Hom.overHom i) ≫ n.overHom := by
  have hV : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf V.obj.hom := by
    have h := V.obj.toSite.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale V.obj.toOver)
    simpa only [Category.id_comp] using h
  let h := hV.rep
  let R := h.pullback (U.obj.hom ≫ f)
  let b : R ⟶ U.obj.toOver := h.snd (U.obj.hom ≫ f)
  let c : R ⟶ V.obj.toOver := h.fst' (U.obj.hom ≫ f)
  let sm : U.obj.toOver ⟶ R := h.lift' m.overHom (𝟙 _) (by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact m.over_fac)
  let sn : U.obj.toOver ⟶ R := h.lift' n.overHom (𝟙 _) (by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact n.over_fac)
  have hmb : sm ≫ b = 𝟙 _ := h.lift'_snd _ _ _
  have hnb : sn ≫ b = 𝟙 _ := h.lift'_snd _ _ _
  have hmc : sm ≫ c = m.overHom := h.lift'_fst _ _ _
  have hnc : sn ≫ c = n.overHom := h.lift'_fst _ _ _
  letI : AlgebraicGeometry.Etale b.left := hV.property_snd (U.obj.hom ≫ f)
  letI : AlgebraicGeometry.Etale (sm.left ≫ b.left) := by
    change AlgebraicGeometry.Etale (sm ≫ b).left
    rw [hmb]
    infer_instance
  letI : AlgebraicGeometry.Etale sm.left := AlgebraicGeometry.Etale.of_comp sm.left b.left
  let E := Limits.pullback sm sn
  let e : E ⟶ U.obj.toOver := Limits.pullback.snd sm sn
  letI : AlgebraicGeometry.Etale e.left :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale)
      ((IsPullback.of_hasPullback sm sn).map (Over.forget S))
      (inferInstance : AlgebraicGeometry.Etale sm.left)
  have hef : Limits.pullback.fst sm sn = e := by
    have he := congrArg (fun t ↦ t ≫ b) (Limits.pullback.condition (f := sm) (g := sn))
    simpa only [Category.assoc, hmb, hnb, Category.comp_id] using he
  have heq : e ≫ m.overHom = e ≫ n.overHom := by
    rw [← hmc, ← hnc, ← Category.assoc, ← Category.assoc, ← hef]
    rw [Limits.pullback.condition, hef]
  let p := EtaleNeighborhood.residuePoint U.obj
  let j : p.overObj ⟶ U.obj.toOver :=
    Over.homMk (U.obj.scheme.fromSpecResidueField U.obj.point) rfl
  have hj : j ≫ sm = j ≫ sn := by
    apply h.hom_ext'
    · change j ≫ sm ≫ c = j ≫ sn ≫ c
      rw [hmc, hnc]
      apply Over.OverMorphism.ext
      exact m.residue_precomp_eq f n
    · change j ≫ sm ≫ b = j ≫ sn ≫ b
      rw [hmb, hnb]
  let l : p.overObj ⟶ E := Limits.pullback.lift j j hj
  have hle : l ≫ e = j := Limits.pullback.lift_snd _ _ _
  let t : Scheme.FieldValuedPoint E.left := Scheme.FieldValuedPoint.of p.K l.left
  have ht : e.left t.image = U.obj.point := by
    change e.left (l.left (IsLocalRing.closedPoint p.K)) = U.obj.point
    rw [← Scheme.Hom.comp_apply]
    change (l ≫ e).left _ = _
    rw [hle]
    exact Scheme.fromSpecResidueField_apply U.obj.point _
  let a : ofOver E ⟶ X := ofOverMap e ≫ U.obj.hom
  let A := smallEtaleSite.mk a (smallEtaleSite.etale_precomp e U.obj.hom)
  have htx : Points.mapOfOver a t.image = x := by
    change Points.map (ofOverMap e ≫ U.obj.hom) (ofOver.pointsEquiv E t.image) = x
    rw [Points.map_comp, ← ofOver.pointsEquiv_naturality e, ht]
    exact U.obj.2.2
  let N := EtaleNeighborhood.of A t.image htx
  have hfac : ofOverMap l ≫ a = p.hom := by
    change yoneda.map l ≫ (yoneda.map e ≫ U.obj.hom) = yoneda.map j ≫ U.obj.hom
    rw [← Category.assoc, ← Functor.map_comp, hle]
  let W := EtaleNeighborhood.Elementary.of N
    (EtaleNeighborhood.Elementary.mono_residuePoint_map_of_over_lift a p U.property l hfac)
  let i : W ⟶ U := EtaleNeighborhood.Elementary.Hom.of (EtaleNeighborhood.Hom.of
    (MorphismProperty.CostructuredArrow.homMk e trivial rfl) ht)
  exact ⟨W, i, heq⟩
omit [IsDecent Y] in
set_option backward.isDefEq.respectTransparency false in
/-- If f(x)=y, elementary refinement of the actual pullback supplies a represented value. -/
theorem value_inRange (f : X ⟶ Y) (x : Points X) (y : Points Y)
    (hxy : Points.map f x = y) (V : EtaleNeighborhood.Elementary Y y)
    (a : (EtaleNeighborhood.Elementary.sections Y y).obj (ULiftHom.objUp (op V))) :
    ∃ b, IsValue f x y V a b := by
  obtain ⟨U⟩ := EtaleNeighborhood.nonempty_elementary X x
  have hV : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf V.obj.hom := by
    have h := V.obj.toSite.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale V.obj.toOver)
    simpa only [Category.id_comp] using h
  let h := hV.rep
  let R := h.pullback (U.obj.hom ≫ f)
  let b : R ⟶ U.obj.toOver := h.snd (U.obj.hom ≫ f)
  let c : R ⟶ V.obj.toOver := h.fst' (U.obj.hom ≫ f)
  letI : AlgebraicGeometry.Etale b.left := hV.property_snd (U.obj.hom ≫ f)
  let A := smallEtaleSite.mk (ofOverMap b ≫ U.obj.hom)
    (smallEtaleSite.etale_precomp b U.obj.hom)
  let p := EtaleNeighborhood.residuePoint U.obj
  let q := EtaleNeighborhood.residuePoint V.obj
  have hpq : Points.mk (p.map f) = Points.mk q := by
    rw [← Points.map_mk, EtaleNeighborhood.residuePoint_mk, hxy,
      EtaleNeighborhood.residuePoint_mk]
  obtain ⟨φ⟩ := (FieldValuedPoint.unique_factorization_of_mono
    (p := p.map f) (q := q) V.property hpq).1
  let j : p.overObj ⟶ U.obj.toOver :=
    Over.homMk (U.obj.scheme.fromSpecResidueField U.obj.point) rfl
  let k : q.overObj ⟶ V.obj.toOver :=
    Over.homMk (V.obj.scheme.fromSpecResidueField V.obj.point) rfl
  let i : p.overObj ⟶ V.obj.toOver :=
    Over.homMk φ.schemeHom φ.fac_structure ≫ k
  have hij : yoneda.map i ≫ V.obj.hom = yoneda.map j ≫ (U.obj.hom ≫ f) := by
    change yoneda.map (Over.homMk φ.schemeHom φ.fac_structure ≫ k) ≫ V.obj.hom =
      p.hom ≫ f
    rw [Functor.map_comp, Category.assoc]
    exact φ.fac_hom
  let l : p.overObj ⟶ R := h.lift' i j hij
  let t : Scheme.FieldValuedPoint R.left := Scheme.FieldValuedPoint.of p.K l.left
  have hlb : l ≫ b = j := h.lift'_snd i j hij
  have hlc : l ≫ c = i := h.lift'_fst i j hij
  have hb : b.left t.image = U.obj.point := by
    change b.left (l.left (IsLocalRing.closedPoint p.K)) = U.obj.point
    rw [← Scheme.Hom.comp_apply]
    change (l ≫ b).left _ = _
    rw [hlb]
    exact Scheme.fromSpecResidueField_apply U.obj.point _
  have hc : c.left t.image = V.obj.point := by
    change c.left (l.left (IsLocalRing.closedPoint p.K)) = V.obj.point
    rw [← Scheme.Hom.comp_apply]
    change (l ≫ c).left _ = _
    rw [hlc]
    change k.left (φ.schemeHom _) = V.obj.point
    exact Scheme.fromSpecResidueField_apply V.obj.point _
  have ht : Points.mapOfOver (ofOverMap b ≫ U.obj.hom) t.image = x := by
    change Points.map (ofOverMap b ≫ U.obj.hom) (ofOver.pointsEquiv R t.image) = x
    rw [Points.map_comp, ← ofOver.pointsEquiv_naturality b, hb]
    exact U.obj.2.2
  let N := EtaleNeighborhood.of A t.image ht
  have hfac : ofOverMap l ≫ (ofOverMap b ≫ U.obj.hom) = p.hom := by
    change yoneda.map l ≫ (yoneda.map b ≫ U.obj.hom) = yoneda.map j ≫ U.obj.hom
    rw [← Category.assoc, ← Functor.map_comp, hlb]
  let W := EtaleNeighborhood.Elementary.of N
    (EtaleNeighborhood.decent_mono_residuePoint_map_of_over_lift _ p U.property l hfac)
  let m : PointedNeighborhoodMap f W V :=
    { overHom := c
      over_fac := by
        change ofOverMap c ≫ V.obj.hom = (ofOverMap b ≫ U.obj.hom) ≫ f
        rw [Category.assoc]
        exact (h.isPullback' (U.obj.hom ≫ f)).w
      map_point := hc }
  exact ⟨(representativeHom f m).hom a, W, m, rfl⟩

omit [IsDecent Y] in
/-- Two pointed refinements agree after a common refinement and restriction to the étale diagonal. -/
theorem value_unique (f : X ⟶ Y) (x : Points X) (y : Points Y)
    (hxy : Points.map f x = y) (V : EtaleNeighborhood.Elementary Y y)
    (a : (EtaleNeighborhood.Elementary.sections Y y).obj (ULiftHom.objUp (op V)))
    {b c : henselianLocalRing X x}
    (hb : IsValue f x y V a b) (hc : IsValue f x y V a c) : b = c := by
  obtain ⟨W, m, rfl⟩ := hb
  obtain ⟨W', n, rfl⟩ := hc
  obtain ⟨U, ⟨i⟩, ⟨j⟩⟩ := EtaleNeighborhood.Elementary.exists_common_refinement W W'
  obtain ⟨T, k, hk⟩ := PointedNeighborhoodMap.exists_equalizing_refinement f
    (m.precomp f i) (n.precomp f j)
  have he : representativeHom f ((m.precomp f i).precomp f k) =
      representativeHom f ((n.precomp f j).precomp f k) := by
    unfold representativeHom
    change (CommRingCat.universeLift.{u, u + 1}).map
        (Scheme.Γ.map ((EtaleNeighborhood.Elementary.Hom.overHom k) ≫ (m.precomp f i).overHom).left.op) ≫ _ =
      (CommRingCat.universeLift.{u, u + 1}).map
        (Scheme.Γ.map ((EtaleNeighborhood.Elementary.Hom.overHom k) ≫ (n.precomp f j).overHom).left.op) ≫ _
    rw [hk]
  rw [representativeHom_precomp, representativeHom_precomp,
    representativeHom_precomp, representativeHom_precomp] at he
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom he) a

omit [IsDecent Y] in
/-- On the pointed domain the selected section has an actual representative. -/
theorem sectionValue_spec (f : X ⟶ Y) (x : Points X) (y : Points Y)
    (hxy : Points.map f x = y) (V : EtaleNeighborhood.Elementary Y y)
    (a : (EtaleNeighborhood.Elementary.sections Y y).obj (ULiftHom.objUp (op V))) :
    IsValue f x y V a (sectionValue f x y V a) := by
  classical
  unfold sectionValue
  split_ifs with h
  · exact Classical.choose_spec h
  · exact False.elim (h (value_inRange f x y hxy V a))

omit [IsDecent Y] in
/-- An explicitly supplied pointed representative computes the selected colimit value. -/
theorem sectionValue_of_representative (f : X ⟶ Y) (x : Points X) (y : Points Y)
    (hxy : Points.map f x = y) (V : EtaleNeighborhood.Elementary Y y)
    (W : EtaleNeighborhood.Elementary X x) (m : PointedNeighborhoodMap f W V)
    (a : (EtaleNeighborhood.Elementary.sections Y y).obj (ULiftHom.objUp (op V))) :
    sectionValue f x y V a = (representativeHom f m).hom a :=
  value_unique f x y hxy V a (sectionValue_spec f x y hxy V a) ⟨W, m, rfl⟩

omit [IsDecent Y] in
/-- The selected section function is a ring homomorphism on the domain f(x)=y. -/
def sectionRingHom (f : X ⟶ Y) (x : Points X) (y : Points Y)
    (hxy : Points.map f x = y) (V : EtaleNeighborhood.Elementary Y y) :
    (EtaleNeighborhood.Elementary.sections Y y).obj (ULiftHom.objUp (op V)) →+*
      henselianLocalRing X x where
  toFun := sectionValue f x y V
  map_one' := by
    obtain ⟨b, hb⟩ := value_inRange f x y hxy V 1
    obtain ⟨W, m, hm⟩ := hb
    rw [sectionValue_of_representative f x y hxy V W m 1]
    exact (representativeHom f m).hom.map_one
  map_mul' := by
    intro a b
    obtain ⟨c, hc⟩ := value_inRange f x y hxy V (a * b)
    obtain ⟨W, m, hm⟩ := hc
    rw [sectionValue_of_representative f x y hxy V W m (a * b)]
    rw [sectionValue_of_representative f x y hxy V W m a,
      sectionValue_of_representative f x y hxy V W m b]
    exact (representativeHom f m).hom.map_mul a b
  map_zero' := by
    obtain ⟨b, hb⟩ := value_inRange f x y hxy V 0
    obtain ⟨W, m, hm⟩ := hb
    rw [sectionValue_of_representative f x y hxy V W m 0]
    exact (representativeHom f m).hom.map_zero
  map_add' := by
    intro a b
    obtain ⟨c, hc⟩ := value_inRange f x y hxy V (a + b)
    obtain ⟨W, m, hm⟩ := hc
    rw [sectionValue_of_representative f x y hxy V W m (a + b)]
    rw [sectionValue_of_representative f x y hxy V W m a,
      sectionValue_of_representative f x y hxy V W m b]
    exact (representativeHom f m).hom.map_add a b

omit [IsDecent Y] in
/-- A component of the target elementary-neighbourhood diagram's cocone. -/
def component (f : X ⟶ Y) (x : Points X) (y : Points Y)
    (hxy : Points.map f x = y) (V : EtaleNeighborhood.Elementary Y y) :
    (EtaleNeighborhood.Elementary.sections Y y).obj (ULiftHom.objUp (op V)) ⟶
      henselianLocalRingCat X x :=
  CommRingCat.ofHom (sectionRingHom f x y hxy V)

/-- The local ring map induced by the actual pointed-neighbourhood cocone. -/
def map (f : X ⟶ Y) (x : Points X) (y : Points Y)
    (hxy : Points.map f x = y) :
    henselianLocalRing Y y →+* henselianLocalRing X x :=
  (colimit.desc (EtaleNeighborhood.Elementary.sections Y y)
    { pt := henselianLocalRingCat X x
      ι := { app := fun j ↦ component f x y hxy (ULiftHom.objDown j).unop
             naturality := by
               intro i j k
               let V := (ULiftHom.objDown j).unop
               let V' := (ULiftHom.objDown i).unop
               let t : V ⟶ V' := k.down.unop
               obtain ⟨b, W, m, hm⟩ := value_inRange f x y hxy V 0
               let n : PointedNeighborhoodMap f W V' :=
                 { overHom := m.overHom ≫ (EtaleNeighborhood.Elementary.Hom.overHom t)
                   over_fac := by
                     rw [ofOverMap_comp, Category.assoc, (EtaleNeighborhood.Elementary.Hom.over_fac t), m.over_fac]
                   map_point := by
                     change (EtaleNeighborhood.Elementary.Hom.schemeHom t) (m.overHom.left W.obj.point) = V'.obj.point
                     rw [m.map_point, (EtaleNeighborhood.Elementary.Hom.map_point t)] }
               apply CommRingCat.hom_ext
               apply RingHom.ext
               intro a
               change sectionValue f x y V
                   (((EtaleNeighborhood.Elementary.sections Y y).map k).hom a) =
                 sectionValue f x y V' a
               rw [sectionValue_of_representative f x y hxy V W m,
                 sectionValue_of_representative f x y hxy V' W n]
               change (colimit.ι (EtaleNeighborhood.Elementary.sections X x)
                   (ULiftHom.objUp (op W))).hom
                     (ULift.up ((Scheme.Γ.map m.overHom.left.op).hom
                       ((Scheme.Γ.map (EtaleNeighborhood.Elementary.Hom.schemeHom t).op).hom a.down))) =
                 (colimit.ι (EtaleNeighborhood.Elementary.sections X x)
                   (ULiftHom.objUp (op W))).hom
                     (ULift.up ((Scheme.Γ.map (m.overHom.left ≫ (EtaleNeighborhood.Elementary.Hom.schemeHom t)).op).hom a.down))
               rw [op_comp, Functor.map_comp]
               rfl } }).hom

/-- The induced homomorphism sends a section to its restriction on any actual pointed
elementary refinement over the target neighbourhood. -/
theorem map_ι (f : X ⟶ Y) (x : Points X) (y : Points Y)
    (hxy : Points.map f x = y) (V : EtaleNeighborhood.Elementary Y y)
    (W : EtaleNeighborhood.Elementary X x) (m : PointedNeighborhoodMap f W V) :
    (map f x y hxy).comp (henselianLocalRing.ι Y y V) =
      (henselianLocalRing.ι X x W).comp (Scheme.Γ.map m.overHom.left.op).hom := by
  have h : colimit.ι (EtaleNeighborhood.Elementary.sections Y y)
      (ULiftHom.objUp (op V)) ≫ CommRingCat.ofHom (map f x y hxy) =
      component f x y hxy V := by
    unfold map
    exact colimit.ι_desc (F := EtaleNeighborhood.Elementary.sections Y y) _
      (ULiftHom.objUp (op V))
  apply RingHom.ext
  intro a
  have ha := RingHom.congr_fun (congrArg CommRingCat.Hom.hom h) (ULift.up a)
  exact ha.trans (sectionValue_of_representative f x y hxy V W m (ULift.up a))

/-- The homomorphism induced by the identity of a pointed algebraic space is the identity. -/
@[simp]
theorem map_id (x : Points X) :
    map (𝟙 X) x x (Points.map_id x) = RingHom.id (henselianLocalRing X x) := by
  apply henselianLocalRing.hom_ext
  intro V
  let m : PointedNeighborhoodMap (𝟙 X) V V :=
    { overHom := 𝟙 V.obj.toOver
      over_fac := by simp [ofOverMap_id]
      map_point := rfl }
  rw [map_ι (𝟙 X) x x (Points.map_id x) V V m]
  change (henselianLocalRing.ι X x V).comp (Scheme.Γ.map (𝟙 V.obj.scheme).op).hom = _
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

/-- Pullback on henselian local rings reverses composition of pointed space morphisms. -/
theorem map_comp {Z : AlgebraicSpace S} [IsDecent Z] (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : Points X) (y : Points Y) (z : Points Z)
    (hxy : Points.map f x = y) (hyz : Points.map g y = z) :
    map (f ≫ g) x z ((Points.map_comp f g x).trans ((congrArg (Points.map g) hxy).trans hyz)) =
      (map f x y hxy).comp (map g y z hyz) := by
  apply henselianLocalRing.hom_ext
  intro V
  obtain ⟨b, W, m, hm⟩ := value_inRange g y z hyz V 0
  obtain ⟨c, U, n, hn⟩ := value_inRange f x y hxy W 0
  let p : PointedNeighborhoodMap (f ≫ g) U V :=
    { overHom := n.overHom ≫ m.overHom
      over_fac := by
        rw [ofOverMap_comp, Category.assoc, m.over_fac,
          ← Category.assoc, n.over_fac, Category.assoc]
      map_point := by
        change m.overHom.left (n.overHom.left U.obj.point) = V.obj.point
        rw [n.map_point, m.map_point] }
  rw [map_ι (f ≫ g) x z _ V U p]
  apply RingHom.ext
  intro a
  change (henselianLocalRing.ι X x U) ((Scheme.Γ.map p.overHom.left.op).hom a) =
    (map f x y hxy) ((map g y z hyz) ((henselianLocalRing.ι Z z V) a))
  have hg := RingHom.congr_fun (map_ι g y z hyz V W m) a
  change (map g y z hyz) ((henselianLocalRing.ι Z z V) a) =
    (henselianLocalRing.ι Y y W) ((Scheme.Γ.map m.overHom.left.op).hom a) at hg
  rw [hg]
  have hf := RingHom.congr_fun (map_ι f x y hxy W U n)
    ((Scheme.Γ.map m.overHom.left.op).hom a)
  change (map f x y hxy)
      ((henselianLocalRing.ι Y y W) ((Scheme.Γ.map m.overHom.left.op).hom a)) =
    (henselianLocalRing.ι X x U) ((Scheme.Γ.map n.overHom.left.op).hom
      ((Scheme.Γ.map m.overHom.left.op).hom a)) at hf
  rw [hf]
  congr 1

/-- The homomorphism on henselian local rings induced by a pointed space morphism is local. -/
instance map_isLocalHom (f : X ⟶ Y) (x : Points X) (y : Points Y)
    (hxy : Points.map f x = y) : IsLocalHom (map f x y hxy) := sorry

end AlgebraicGeometry.AlgebraicSpace.HenselianFunctoriality
