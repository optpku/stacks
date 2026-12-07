module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.Sheaves.Sheafify
public import ReasLib.AlgebraicGeometry.FormalScheme.McQuillan
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Thickening
public import ReasLib.AlgebraicGeometry.FormalScheme.McQuillan.Ideal
public import ReasLib.AlgebraicGeometry.FormalScheme.McQuillan.ChosenFppf.Points

/-!
# Quotient schemes of weak ideals of definition

A weak ideal of definition `I` cut out on affines on a McQuillan formal scheme `X` determines the
scheme `Z = (X, O_X / I)` on the same underlying space, together with the
obvious morphism `ofScheme.obj Z ⟶ X` whose kernel recovers `I`.
-/

@[expose] public section

universe u v

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open AlgebraicGeometry AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

namespace AlgebraicGeometry.McQuillan.FormalScheme

/-- The sectionwise quotient of `O_X` by an ideal sheaf, as a presheaf of
commutative rings on the underlying space of `X`. -/
def IdealSheafData.quotientPresheaf {X : FormalScheme.{u}} (I : IdealSheafData X) :
    X.carrier.Presheaf CommRingCat.{u} where
  obj U := CommRingCat.of ((X.presheaf.obj U : Type u) ⧸ I.idealOn (unop U))
  map {U V} f :=
    CommRingCat.ofHom
      (Ideal.quotientMap (I.idealOn (unop V)) (X.presheaf.map f).val (by
        intro s hs
        change (X.presheaf.map f).val s ∈ I.idealOn (unop V)
        simp only [IdealSheafData.idealOn, Submodule.mem_iInf, Ideal.mem_comap] at hs ⊢
        intro W hW
        have hcomp : f ≫ (homOfLE hW).op =
            (homOfLE (hW.trans (leOfHom f.unop))).op := Subsingleton.elim _ _
        change (X.presheaf.map f ≫ X.presheaf.map (homOfLE hW).op).val s ∈ I.ideal W
        rw [← X.presheaf.map_comp, hcomp]
        exact hs W (hW.trans (leOfHom f.unop))))
  map_id U := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    simp only [CommRingCat.hom_ofHom, CommRingCat.hom_id, RingHom.id_apply,
      Ideal.quotientMap_mk, X.presheaf.map_id]
    rfl
  map_comp f g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      Ideal.quotientMap_mk, X.presheaf.map_comp]
    rfl

/-- On objects, `quotientPresheaf` is the sectionwise quotient by `idealOn`. -/
theorem IdealSheafData.quotientPresheaf_obj {X : FormalScheme.{u}}
    (I : IdealSheafData X) (U : (Opens X.carrier)ᵒᵖ) :
    I.quotientPresheaf.obj U =
      CommRingCat.of ((X.presheaf.obj U : Type u) ⧸ I.idealOn (unop U)) :=
  rfl

/-- The sheafification of the sectionwise quotient of `O_X` by `I`. -/
def IdealSheafData.quotientSheaf {X : FormalScheme.{u}} (I : IdealSheafData X) :
    TopCat.Sheaf CommRingCat.{u} X.carrier :=
  (presheafToSheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u}).obj
    I.quotientPresheaf

/-- `quotientSheaf` is `presheafToSheaf` of the sectionwise quotient presheaf. -/
theorem IdealSheafData.quotientSheaf_eq {X : FormalScheme.{u}} (I : IdealSheafData X) :
    I.quotientSheaf =
      (presheafToSheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u}).obj
        I.quotientPresheaf :=
  rfl

/-- The stalks of the sheaf quotient by a weak ideal are local rings. -/
theorem IdealSheafData.quotientSheaf_stalk_isLocalRing {X : FormalScheme.{u}}
    (I : IdealSheafData X) (hI : IsWeakIdealOfDefinition I) :
    ∀ x : X.carrier, IsLocalRing (TopCat.Presheaf.stalk (C := CommRingCat.{u}) I.quotientSheaf.obj x) :=
  sorry

/-- The quotient by a weak ideal cut out on affines is locally affine. -/
theorem IdealSheafData.quotientSheaf_local_affine {X : FormalScheme.{u}}
    (I : IdealSheafData X) (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut) :
    ∀ x : X.carrier, ∃ (U : OpenNhds x) (R : CommRingCat.{u}),
      Nonempty
        (({ carrier := X.carrier
            presheaf := I.quotientSheaf.obj
            IsSheaf := I.quotientSheaf.property
            isLocalRing := I.quotientSheaf_stalk_isLocalRing hI } : LocallyRingedSpace).restrict
          U.isOpenEmbedding ≅ Spec.toLocallyRingedSpace.obj (op R)) :=
  sorry

/-- The scheme on the original space with structure sheaf the sheafification
of the sectionwise quotient by a weak ideal of definition. -/
def IdealSheafData.quotientScheme {X : FormalScheme.{u}} (I : IdealSheafData X)
    (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut) : Scheme.{u} where
  carrier := X.carrier
  presheaf := I.quotientSheaf.obj
  IsSheaf := I.quotientSheaf.property
  isLocalRing := I.quotientSheaf_stalk_isLocalRing hI
  local_affine := I.quotientSheaf_local_affine hI hcut

/-- The underlying space of `quotientScheme I` is the underlying space of `X`. -/
theorem IdealSheafData.quotientScheme_carrier {X : FormalScheme.{u}}
    (I : IdealSheafData X) (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut) :
    (I.quotientScheme hI hcut).carrier = X.carrier :=
  rfl

/-- The structure sheaf of `quotientScheme I` is the sheafification of the
sectionwise quotient presheaf. -/
theorem IdealSheafData.quotientScheme_presheaf {X : FormalScheme.{u}}
    (I : IdealSheafData X) (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut) :
    (I.quotientScheme hI hcut).presheaf = I.quotientSheaf.obj :=
  rfl

/-- On a formal affine open, the sheafification unit of the sectionwise
quotient induces a bijection of underlying section rings. -/
theorem IdealSheafData.quotientPresheaf_toSheafify_bijective {X : FormalScheme.{u}}
    (I : IdealSheafData X) (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut) (U : X.affineOpens) :
    Function.Bijective ((toSheafify (Opens.grothendieckTopology X.carrier)
        I.quotientPresheaf).app (op U.1)).hom :=
  sorry

/-- The quotient projection followed by sheafification is continuous for
pseudo-discrete quotient-scheme sections. -/
theorem IdealSheafData.quotientιC_continuous {X : FormalScheme.{u}}
    (I : IdealSheafData X) (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut)
    (U : (Opens X.carrier)ᵒᵖ) :
    Continuous (X := X.presheaf.obj U)
      (Y := (ofScheme.obj (I.quotientScheme hI hcut)).presheaf.obj U)
      ((CommRingCat.ofHom (Ideal.Quotient.mk (I.idealOn (unop U))) ≫
        (toSheafify (Opens.grothendieckTopology X.carrier) I.quotientPresheaf).app U).hom :
        X.presheaf.obj U → (ofScheme.obj (I.quotientScheme hI hcut)).presheaf.obj U) :=
  sorry

/-- Quotient projections followed by sheafification commute with restriction. -/
theorem IdealSheafData.quotientιC_naturality {X : FormalScheme.{u}}
    (I : IdealSheafData X) (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut)
    {U V : (Opens X.carrier)ᵒᵖ} (g : U ⟶ V) :
    X.presheaf.map g ≫
      (⟨(CommRingCat.ofHom (Ideal.Quotient.mk (I.idealOn (unop V))) ≫
          (toSheafify (Opens.grothendieckTopology X.carrier) I.quotientPresheaf).app V).hom,
        I.quotientιC_continuous hI hcut V⟩ :
        X.presheaf.obj V ⟶ ((𝟙 X.carrier) _*
          (ofScheme.obj (I.quotientScheme hI hcut)).presheaf).obj V) =
      (⟨(CommRingCat.ofHom (Ideal.Quotient.mk (I.idealOn (unop U))) ≫
          (toSheafify (Opens.grothendieckTopology X.carrier) I.quotientPresheaf).app U).hom,
        I.quotientιC_continuous hI hcut U⟩ :
        X.presheaf.obj U ⟶ ((𝟙 X.carrier) _*
          (ofScheme.obj (I.quotientScheme hI hcut)).presheaf).obj U) ≫
        ((𝟙 X.carrier) _* (ofScheme.obj (I.quotientScheme hI hcut)).presheaf).map g := by
  apply Subtype.ext
  apply RingHom.ext
  intro s
  exact congrArg
    (fun f ↦ f.hom (Ideal.Quotient.mk (I.idealOn (unop U)) s))
    ((toSheafify (Opens.grothendieckTopology X.carrier)
      I.quotientPresheaf).naturality g)

/-- The sheaf map whose components are quotient projections followed by sheafification. -/
def IdealSheafData.quotientιC {X : FormalScheme.{u}} (I : IdealSheafData X)
    (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut) :
    X.presheaf ⟶ (𝟙 X.carrier) _* (ofScheme.obj (I.quotientScheme hI hcut)).presheaf where
  app U :=
    ⟨(CommRingCat.ofHom (Ideal.Quotient.mk (I.idealOn (unop U))) ≫
        (toSheafify (Opens.grothendieckTopology X.carrier) I.quotientPresheaf).app U).hom,
      I.quotientιC_continuous hI hcut U⟩
  naturality {U V} g := I.quotientιC_naturality hI hcut g

/-- The canonical quotient morphism is local on underlying ring stalks. -/
theorem IdealSheafData.quotientι_isLocalHom {X : FormalScheme.{u}}
    (I : IdealSheafData X) (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut) :
    ∀ x : X.carrier, IsLocalHom (LocallyTopologicallyRingedSpaceCat.stalkRingHom
      (SheafedSpace.fullyFaithfulForgetToPresheafedSpace.preimage
        (X := (ofScheme.obj (I.quotientScheme hI hcut)).toSheafedSpace)
        (Y := X.toSheafedSpace)
        { base := 𝟙 X.carrier
          c := I.quotientιC hI hcut }) x) := by
  intro x
  let q : (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) ⟶
      I.quotientPresheaf :=
    { app := fun U ↦ CommRingCat.ofHom (Ideal.Quotient.mk (I.idealOn (unop U)))
      naturality := by
        intro U V g
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro s
        rfl }
  have hq : Function.Surjective
      ((TopCat.Presheaf.stalkFunctor CommRingCat x).map q) := by
    intro s
    obtain ⟨U, hxU, s, rfl⟩ := I.quotientPresheaf.exists_germ_eq s
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    refine ⟨(LocallyTopologicallyRingedSpaceCat.ringPresheaf X.toSheafedSpace).germ
      U x hxU s, ?_⟩
    exact TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU q s
  letI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat
    I.quotientPresheaf
  have hsurj : Function.Surjective
      ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
        (q ≫ toSheafify (Opens.grothendieckTopology X.carrier)
          I.quotientPresheaf)) := by
    rw [Functor.map_comp]
    exact (ConcreteCategory.bijective_of_isIso
      ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
        (toSheafify (Opens.grothendieckTopology X.carrier)
          I.quotientPresheaf))).surjective.comp hq
  change IsLocalHom
    (((TopCat.Presheaf.stalkFunctor CommRingCat x).map
      (q ≫ toSheafify (Opens.grothendieckTopology X.carrier)
        I.quotientPresheaf) ≫
      (LocallyTopologicallyRingedSpaceCat.ringPresheaf
        (ofScheme.obj (I.quotientScheme hI hcut)).toSheafedSpace).stalkPushforward
          CommRingCat (𝟙 X.carrier) x).hom)
  refine @IsLocalHom.of_surjective _ _ _ _
    (I.quotientSheaf_stalk_isLocalRing hI x).toNontrivial (X.obj.property x) _ ?_
  rw [TopCat.Presheaf.stalkPushforward.id]
  exact (ConcreteCategory.bijective_of_isIso
    ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
      (TopCat.Presheaf.Pushforward.id
        (LocallyTopologicallyRingedSpaceCat.ringPresheaf
          (ofScheme.obj (I.quotientScheme hI hcut)).toSheafedSpace)).hom)).surjective.comp hsurj

/-- The obvious morphism of McQuillan formal schemes from
`ofScheme (quotientScheme I)` to `X`, identity on underlying spaces. -/
def IdealSheafData.quotientι {X : FormalScheme.{u}} (I : IdealSheafData X)
    (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut) :
    ofScheme.obj (I.quotientScheme hI hcut) ⟶ X :=
  CategoryTheory.ObjectProperty.homMk
    (AlgebraicGeometry.LocallyTopologicallyRingedSpaceCat.Hom.ofSheafedHom
      (SheafedSpace.fullyFaithfulForgetToPresheafedSpace.preimage
          { base := 𝟙 X.carrier
            c := (I.quotientιC hI hcut) })
      (I.quotientι_isLocalHom hI hcut))

/-- The underlying continuous map of `quotientι I` is the identity of the
underlying space of `X`. -/
theorem IdealSheafData.quotientι_base {X : FormalScheme.{u}} (I : IdealSheafData X)
    (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut) :
    (AlgebraicGeometry.McQuillan.FormalScheme.Hom.toLTRSHom (I.quotientι hI hcut)).toSheafedHom.hom.base =
      𝟙 X.carrier :=
  rfl

/-- Components of `quotientι` are the quotient projections followed by the
sheafification unit. -/
theorem IdealSheafData.quotientι_app {X : FormalScheme.{u}} (I : IdealSheafData X)
    (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut) (U : (Opens X.carrier)ᵒᵖ) :
    ((AlgebraicGeometry.McQuillan.FormalScheme.Hom.toLTRSHom (I.quotientι hI hcut)).toSheafedHom.hom.c.app U).val =
      (CommRingCat.ofHom (Ideal.Quotient.mk (I.idealOn (unop U))) ≫
        (toSheafify (Opens.grothendieckTopology X.carrier) I.quotientPresheaf).app U).hom :=
  rfl

/-- The kernel of `quotientι I` recovers `I`. -/
theorem IdealSheafData.ker_quotientι {X : FormalScheme.{u}} (I : IdealSheafData X)
    (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut) :
    ∀ U : X.affineOpens,
      RingHom.ker
        ((Hom.toLTRSHom (I.quotientι hI hcut)).toSheafedHom.hom.c.app (op U.1)).val =
        I.ideal U := by
  intro U
  rw [I.quotientι_app hI hcut]
  ext s
  change ((toSheafify (Opens.grothendieckTopology X.carrier)
    I.quotientPresheaf).app (op U.1)).hom
      (Ideal.Quotient.mk (I.idealOn U.1) s) = 0 ↔ s ∈ I.ideal U
  rw [← map_zero ((toSheafify (Opens.grothendieckTopology X.carrier)
    I.quotientPresheaf).app (op U.1)).hom,
    (I.quotientPresheaf_toSheafify_bijective hI hcut U).injective.eq_iff]
  exact (Ideal.Quotient.eq_zero_iff_mem).trans
    (by rw [I.idealOn_affine U]; rfl)

/-- The actual kernel ideal sheaf of the canonical quotient morphism is `I`. -/
theorem IdealSheafData.ker_quotientι_eq {X : FormalScheme.{u}} (I : IdealSheafData X)
    (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut) :
    Hom.ker (I.quotientι hI hcut) = I :=
  IdealSheafData.ext (funext fun U ↦ I.ker_quotientι hI hcut U)

/-- The thickening of `h_X` associated to a weak ideal of definition, obtained
by applying `sheafOfPoints` to `quotientι`. -/
def IdealSheafData.toSchemeThickening (𝒮 : ChosenBigFppfSite.{u, v})
    (S : 𝒮.carrier) [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    {X : FormalScheme.{u}} (I : IdealSheafData X) (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut) :
    (sheafOfPoints 𝒮 S).obj (ofScheme.obj (I.quotientScheme hI hcut)) ⟶
      (sheafOfPoints 𝒮 S).obj X :=
  (sheafOfPoints 𝒮 S).map (I.quotientι hI hcut)

/-- `toSchemeThickening` is `sheafOfPoints.map` of `quotientι`. -/
theorem IdealSheafData.toSchemeThickening_eq (𝒮 : ChosenBigFppfSite.{u, v})
    (S : 𝒮.carrier) [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    {X : FormalScheme.{u}} (I : IdealSheafData X) (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut) :
    I.toSchemeThickening 𝒮 S hI hcut = (sheafOfPoints 𝒮 S).map (I.quotientι hI hcut) :=
  rfl

/-- The sheaf morphism associated to `quotientι I` is a relative thickening on
`(Sch/S)_fppf`. -/
theorem IdealSheafData.quotientι_isThickening (𝒮 : ChosenBigFppfSite.{u, v})
    (S : 𝒮.carrier) [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (hS : IsTerminal (𝒮.toScheme.obj S))
    (h𝒮 : Scheme.IsSmallBoundClosed
      (fun T : Scheme.{u} ↦ ∃ U : 𝒮.carrier, Nonempty (T ≅ 𝒮.toScheme.obj U)))
    {X : FormalScheme.{u}}
    (hsize : ∃ T : 𝒮.carrier, X.size ≤ (𝒮.toScheme.obj T).size)
    (I : IdealSheafData X) (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut) :
    IsAffineFormalAlgebraicSpace.isRelativeThickening (I.toSchemeThickening 𝒮 S hI hcut) :=
  sorry

/-- A bounded scheme-source thickening lifts to a formal-scheme morphism. Its
actual structure-sheaf kernel is weak, and its canonical quotient presents the
given source. Only existence is asserted: no data are selected from this theorem. -/
theorem exists_kernel_of_schemeThickening
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (hS : IsTerminal (𝒮.toScheme.obj S))
    (h𝒮 : Scheme.IsSmallBoundClosed
      (fun T : Scheme.{u} ↦ ∃ U : 𝒮.carrier, Nonempty (T ≅ 𝒮.toScheme.obj U)))
    {X : FormalScheme.{u}}
    (hsize : ∃ T : 𝒮.carrier, X.size ≤ (𝒮.toScheme.obj T).size)
    (Z : Scheme.{u})
    (hZ : ∃ T : 𝒮.carrier, Z.size ≤ (𝒮.toScheme.obj T).size)
    (i : (sheafOfPoints 𝒮 S).obj (ofScheme.obj Z) ⟶ (sheafOfPoints 𝒮 S).obj X)
    (hi : IsAffineFormalAlgebraicSpace.isRelativeThickening i) :
    ∃ (f : ofScheme.obj Z ⟶ X) (_ : (sheafOfPoints 𝒮 S).map f = i)
      (hI : IsWeakIdealOfDefinition (Hom.ker f))
      (hcut : (Hom.ker f).IsCutOut)
      (e : (Hom.ker f).quotientScheme hI hcut ≅ Z),
      ofScheme.map e.hom ≫ f = (Hom.ker f).quotientι hI hcut :=
  sorry

/-- On a bounded scheme source, equality on the chosen test schemes detects equality
of formal-scheme morphisms. Evaluate at a representative of the source itself. -/
theorem sheafOfPoints_map_injective_schemeSource
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    (hS : IsTerminal (𝒮.toScheme.obj S))
    {Z : Scheme.{u}} (hZ : ∃ T : 𝒮.carrier, Z.size ≤ (𝒮.toScheme.obj T).size)
    {X : FormalScheme.{u}} :
    Function.Injective ((sheafOfPoints 𝒮 S).map :
      (ofScheme.obj Z ⟶ X) → _) := by
  obtain ⟨T, hT⟩ := hZ
  obtain ⟨V, ⟨e⟩⟩ := 𝒮.specification.boundedObject_exists_iso T Z
    (hT.trans (le_max_of_le_right (Order.le_succ _)))
  let k : V ⟶ S := 𝒮.fullyFaithful.preimage (hS.from (𝒮.toScheme.obj V))
  intro f g h
  have he := congrArg (fun a ↦
    ((a.hom.app (op (Over.mk k))) (ULift.up (ofScheme.map e.hom))).down) h
  change ofScheme.map e.hom ≫ f = ofScheme.map e.hom ≫ g at he
  exact (cancel_epi (ofScheme.map e.hom)).mp he

set_option backward.isDefEq.respectTransparency false in
/-- Precomposing with an isomorphism of formal schemes does not change the
structure-sheaf kernel on the target. -/
theorem Hom.ker_comp_iso {Y Z X : FormalScheme.{u}} (e : Y ≅ Z) (f : Z ⟶ X) :
    Hom.ker (e.hom ≫ f) = Hom.ker f := by
  let F := ObjectProperty.ι IsLocallyWeaklyAffine ⋙
    LocallyTopologicallyRingedSpaceCat.forgetToSheafedSpace ⋙
    SheafedSpace.forgetToPresheafedSpace
  apply IdealSheafData.ext
  funext U
  ext s
  change ((F.map (e.hom ≫ f)).c.app (op U.1)).val s = 0 ↔
    ((F.map f).c.app (op U.1)).val s = 0
  rw [F.map_comp, PresheafedSpace.comp_c_app]
  let ciso := (PresheafedSpace.sheafIsoOfIso (F.mapIso e)).app
    (op ((Opens.map (F.map f).base).obj U.1))
  have hinj := (ConcreteCategory.bijective_of_isIso ciso.hom).injective
  have hzero := map_zero ((F.map e.hom).c.app
    (op ((Opens.map (F.map f).base).obj U.1))).val
  constructor
  · intro hs
    exact hinj (hs.trans hzero.symm)
  · intro hs
    change ((F.map e.hom).c.app _).val (((F.map f).c.app (op U.1)).val s) = 0
    rw [hs]
    exact hzero

/-- Weak ideals produce relative thickenings, and every bounded scheme-source
relative thickening uniquely determines its ideal and quotient presentation. -/
theorem weakIdeal_thickening_correspondence
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (hS : IsTerminal (𝒮.toScheme.obj S))
    (h𝒮 : Scheme.IsSmallBoundClosed
      (fun T : Scheme.{u} ↦ ∃ U : 𝒮.carrier, Nonempty (T ≅ 𝒮.toScheme.obj U)))
    {X : FormalScheme.{u}}
    (hsize : ∃ T : 𝒮.carrier, X.size ≤ (𝒮.toScheme.obj T).size) :
    (∀ (I : IdealSheafData X) (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut),
      IsAffineFormalAlgebraicSpace.isRelativeThickening (I.toSchemeThickening 𝒮 S hI hcut)) ∧
    ∀ (Z : Scheme.{u})
      (hZ : ∃ T : 𝒮.carrier, Z.size ≤ (𝒮.toScheme.obj T).size)
      (i : (sheafOfPoints 𝒮 S).obj (ofScheme.obj Z) ⟶ (sheafOfPoints 𝒮 S).obj X),
      IsAffineFormalAlgebraicSpace.isRelativeThickening i →
        ∃! I : IdealSheafData X, ∃ (hI : IsWeakIdealOfDefinition I) (hcut : I.IsCutOut)
          (e : I.quotientScheme hI hcut ≅ Z),
          (sheafOfPoints 𝒮 S).map (ofScheme.map e.hom) ≫ i =
            I.toSchemeThickening 𝒮 S hI hcut := by
  constructor
  · intro I hI hcut
    exact I.quotientι_isThickening 𝒮 S hS h𝒮 hsize hI hcut
  · intro Z hZ i hi
    obtain ⟨f, hf, hI, hcut, e, he⟩ :=
      exists_kernel_of_schemeThickening hS h𝒮 hsize Z hZ i hi
    refine ⟨Hom.ker f, ⟨hI, hcut, e, ?_⟩, ?_⟩
    · rw [← hf, ← (sheafOfPoints 𝒮 S).map_comp, he]
      rfl
    · intro J hJ
      obtain ⟨hJ, hJcut, d, hd⟩ := hJ
      have hd' : (sheafOfPoints 𝒮 S).map
          (ofScheme.map d.inv ≫ J.quotientι hJ hJcut) = i := by
        rw [Functor.map_comp]
        change (sheafOfPoints 𝒮 S).map (ofScheme.map d.inv) ≫
          J.toSchemeThickening 𝒮 S hJ hJcut = i
        rw [← hd]
        change (sheafOfPoints 𝒮 S).map (ofScheme.map d.inv) ≫
          (sheafOfPoints 𝒮 S).map (ofScheme.map d.hom) ≫ i = i
        rw [← Functor.map_comp_assoc, ← ofScheme.map_comp, d.inv_hom_id,
          ofScheme.map_id, (sheafOfPoints 𝒮 S).map_id, Category.id_comp]
      have hg := sheafOfPoints_map_injective_schemeSource hS hZ (hd'.trans hf.symm)
      have hk := Hom.ker_comp_iso (ofScheme.mapIso d.symm) (J.quotientι hJ hJcut)
      change Hom.ker (ofScheme.map d.inv ≫ J.quotientι hJ hJcut) =
        Hom.ker (J.quotientι hJ hJcut) at hk
      rw [hg, J.ker_quotientι_eq hJ hJcut] at hk
      exact hk.symm

end AlgebraicGeometry.McQuillan.FormalScheme
