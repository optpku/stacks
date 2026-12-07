module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.SheafEquivalence
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Standard
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Cohomology
public import ReasLib.CategoryTheory.Sites.Cohomology.Zero
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

@[expose] public section

open CategoryTheory
open scoped TopCat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- The structure sheaf of `S`, transported to its small Zariski site. -/
noncomputable def smallZariskiRingSheaf (S : Scheme.{u}) :
    Sheaf S.smallZariskiTopology RingCat.{u} :=
  (smallZariskiSheafEquiv S RingCat.{u}).inverse.obj S.ringCatSheaf

/-- The transported small-Zariski ring sheaf is the inverse image of the structure sheaf under
the canonical sheaf equivalence. -/
theorem smallZariskiRingSheaf_def (S : Scheme.{u}) :
    smallZariskiRingSheaf S =
      (smallZariskiSheafEquiv S RingCat.{u}).inverse.obj S.ringCatSheaf := rfl

/-- The small Zariski site of `S`, equipped with its transported structure sheaf. -/
abbrev smallZariskiRingedSite (S : Scheme.{u}) : RingedSite.{u + 1, u, u} :=
  RingedSite.ofRingSheaf S.smallZariskiTopology (smallZariskiRingSheaf S)

/-- The structure sheaf of the small-Zariski ringed site is the transported ring sheaf. -/
theorem smallZariskiRingedSite_structureSheaf (S : Scheme.{u}) :
    (smallZariskiRingedSite S).structureSheaf = smallZariskiRingSheaf S := rfl

/-- The canonical functor from opens to the small Zariski site is a morphism of sites. -/
instance smallZariskiOpenFunctor_isMorphismOfSites (S : Scheme.{u}) :
    IsMorphismOfSites (Opens.grothendieckTopology (S : TopCat))
      S.smallZariskiTopology (smallZariskiOpenFunctor S) := by
  letI := (smallZariskiOpenEquivalence S).isEquivalence_functor
  letI : (smallZariskiOpenFunctor S).IsContinuous
      (Opens.grothendieckTopology (S : TopCat)) S.smallZariskiTopology := by
    refine ⟨fun G ↦ ?_⟩
    exact (isSheaf_iff_isSheaf_of_type _ _).mp
      ((smallZariskiSheafEquiv S (Type (u + 1))).functor.obj G).property
  letI : ((smallZariskiOpenFunctor S).sheafPushforwardContinuous (Type (u + 1))
      (Opens.grothendieckTopology (S : TopCat)) S.smallZariskiTopology).IsEquivalence := by
    change (smallZariskiSheafEquiv S (Type (u + 1))).functor.IsEquivalence
    infer_instance
  letI := ((smallZariskiOpenFunctor S).sheafAdjunctionContinuous (Type (u + 1))
    (Opens.grothendieckTopology (S : TopCat)) S.smallZariskiTopology)
    |>.isEquivalence_left_of_isEquivalence_right
  exact { toIsContinuous := inferInstance }

/-- The canonical comparison from the small-Zariski ringed site of `S` to the ringed site of
opens of its underlying ringed space. -/
noncomputable def smallZariskiRingedSiteHom (S : Scheme.{u}) :
    RingedSite.Hom (smallZariskiRingedSite S)
      (RingedSpace.opensRingedSite S.toRingedSpace) where
  base := smallZariskiOpenFunctor S
  isMorphismOfSites := smallZariskiOpenFunctor_isMorphismOfSites S
  structureSheafMap :=
    (smallZariskiSheafEquiv S RingCat.{u}).counitInv.app S.ringCatSheaf

/-- The base of the small-Zariski ringed-site comparison is the canonical functor from opens. -/
theorem smallZariskiRingedSiteHom_base (S : Scheme.{u}) :
    (smallZariskiRingedSiteHom S).base = smallZariskiOpenFunctor S := rfl

/-- The structure-sheaf map of the small-Zariski comparison is the counit inverse of the
canonical equivalence of sheaf categories. -/
theorem smallZariskiRingedSiteHom_structureSheafMap (S : Scheme.{u}) :
    (smallZariskiRingedSiteHom S).structureSheafMap =
      (smallZariskiSheafEquiv S RingCat.{u}).counitInv.app S.ringCatSheaf := rfl

/-- The canonical comparison between the small-Zariski and opens ringed sites is a ringed
equivalence. -/
instance smallZariskiRingedSiteHom_isRingedEquivalence (S : Scheme.{u}) :
    (smallZariskiRingedSiteHom S).IsRingedEquivalence := by
  letI : (smallZariskiRingedSiteHom S).sheafPushforwardContinuous
      (A := Type (u + 1)).IsEquivalence := by
    change (smallZariskiSheafEquiv S (Type (u + 1))).functor.IsEquivalence
    infer_instance
  refine ⟨(smallZariskiRingedSiteHom S).sheafAdjunctionContinuous
    |>.isEquivalence_left_of_isEquivalence_right, ?_⟩
  apply (ObjectProperty.isIso_hom_iff _).mp
  letI : ∀ U, IsIso ((smallZariskiRingedSiteHom S).structureSheafMap.hom.app U) := by
    intro U
    change IsIso (((smallZariskiSheafEquiv S RingCat.{u}).counitInv.app
      S.ringCatSheaf).hom.app U)
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- On opens, the global-functions structure sheaf is compared to `𝒪_S` by
mathlib's specified restriction/global-sections isomorphism. -/
def smallZariskiOpensStructureIso (S : Scheme.{u}) :
    (smallZariskiOpenFunctor S).op ⋙
        (AssociatedModule.smallStructureSheaf .zariski S).obj ≅ S.ringCatSheaf.obj :=
  Functor.isoWhiskerRight S.restrictFunctorΓ (forget₂ CommRingCat RingCat)

/-- Continuity of open-subscheme evaluation, obtained from the specified site morphism. -/
instance smallZariskiOpenFunctor_isContinuous (S : Scheme.{u}) :
    (smallZariskiOpenFunctor S).IsContinuous
      (Opens.grothendieckTopology (S : TopCat))
        (SmallStandardTopology.topology .zariski S) :=
  (smallZariskiOpenFunctor_isMorphismOfSites S).toIsContinuous

/-- The scalar map used to evaluate a small-site module on opens. -/
def smallZariskiOpensStructureMap (S : Scheme.{u}) :
    S.ringCatSheaf ⟶
      ((smallZariskiOpenFunctor S).sheafPushforwardContinuous _ _ _).obj
        (AssociatedModule.smallStructureSheaf .zariski S) :=
  ⟨(smallZariskiOpensStructureIso S).inv⟩

/-- The scalar comparison on each open is precisely the inverse of the
restriction/global-sections comparison, with rings forgotten to `RingCat`. -/
theorem smallZariskiOpensStructureMap_app (S : Scheme.{u}) (U : S.Opensᵒᵖ) :
    (smallZariskiOpensStructureMap S).hom.app U =
      (forget₂ CommRingCat RingCat).map (S.restrictFunctorΓ.inv.app U) := rfl

/-- The additive-sheaf functor underlying the specified ringed-site comparison.
Its value at an open is the original sheaf at that open subscheme. -/
noncomputable def smallZariskiAdditivePushforward (S : Scheme.{u}) :
    Sheaf S.smallZariskiTopology AddCommGrpCat.{u} ⥤
      Sheaf (Opens.grothendieckTopology (S : TopCat)) AddCommGrpCat.{u} :=
  (smallZariskiRingedSiteHom S).sheafPushforwardContinuous

instance smallZariskiAdditivePushforward_isEquivalence (S : Scheme.{u}) :
    (smallZariskiAdditivePushforward S).IsEquivalence := by
  change (smallZariskiSheafEquiv S AddCommGrpCat.{u}).functor.IsEquivalence
  infer_instance

instance smallZariskiAdditivePushforward_additive (S : Scheme.{u}) :
    (smallZariskiAdditivePushforward S).Additive := ⟨by intros; rfl⟩

/-- The top open subscheme is a specified terminal object of the small
Zariski site. Thus `H'` at this object computes global small-site cohomology. -/
noncomputable def smallZariskiCohomologyTerminal (S : Scheme.{u}) :
    CategoryTheory.Limits.IsTerminal ((smallZariskiOpenFunctor S).obj ⊤) :=
  (CategoryTheory.Limits.isTerminalTop : CategoryTheory.Limits.IsTerminal (⊤ : S.Opens)).isTerminalObj
    (smallZariskiOpenFunctor S) _

/-- Sheafification at the original coefficient universe is transported from
opens by the specified equivalence, rather than assumed on the larger site. -/
noncomputable instance smallZariskiAdditiveSheafHasSheafify (S : Scheme.{u}) :
    HasSheafify S.smallZariskiTopology AddCommGrpCat.{u} :=
  (smallZariskiOpenEquivalence S).symm.hasSheafify S.smallZariskiTopology
    (Opens.grothendieckTopology (S : TopCat)) AddCommGrpCat.{u}

/-- The small Zariski sheaf category has enough injectives via its specified
equivalence with sheaves on opens, even at the original coefficient universe. -/
instance smallZariskiAdditiveSheafEnoughInjectives (S : Scheme.{u}) :
    EnoughInjectives (Sheaf S.smallZariskiTopology AddCommGrpCat.{u}) :=
  EnoughInjectives.of_equivalence (smallZariskiAdditivePushforward S)

/-- Ext on the essentially small Zariski site takes values in the original
universe. This is inherited through the faithful opens evaluation. -/
instance smallZariskiAdditiveSheafHasExt (S : Scheme.{u}) :
    HasExt.{u} (Sheaf S.smallZariskiTopology AddCommGrpCat.{u}) := by
  letI := locallySmall_of_faithful.{u} (smallZariskiAdditivePushforward S)
  exact hasExt_of_enoughInjectives _

/-- The specified map of free abelian representing sheaves. It sends the universal
section on an open to the universal section on its open subscheme. -/
noncomputable def smallZariskiCohomologyGenerator (S : Scheme.{u}) (U : S.Opens) :
    GrothendieckTopology.FreeAbelianYoneda.obj
        (Opens.grothendieckTopology (S : TopCat)) U ⟶
      (smallZariskiAdditivePushforward S).obj
        (GrothendieckTopology.FreeAbelianYoneda.obj S.smallZariskiTopology
          ((smallZariskiOpenFunctor S).obj U)) :=
  (GrothendieckTopology.FreeAbelianYoneda.homEquiv _ U _).symm
    (GrothendieckTopology.FreeAbelianYoneda.homEquiv S.smallZariskiTopology
      ((smallZariskiOpenFunctor S).obj U) _ (𝟙 _))

/-- The representing map computes ordinary section evaluation in degree zero. -/
theorem smallZariskiCohomologyGenerator_comp (S : Scheme.{u}) (U : S.Opens)
    (F : Sheaf S.smallZariskiTopology AddCommGrpCat.{u})
    (f : GrothendieckTopology.FreeAbelianYoneda.obj S.smallZariskiTopology
      ((smallZariskiOpenFunctor S).obj U) ⟶ F) :
    GrothendieckTopology.FreeAbelianYoneda.homEquiv _ U _
        (smallZariskiCohomologyGenerator S U ≫
          (smallZariskiAdditivePushforward S).map f) =
      GrothendieckTopology.FreeAbelianYoneda.homEquiv _
        ((smallZariskiOpenFunctor S).obj U) F f := by
  rw [GrothendieckTopology.FreeAbelianYoneda.homEquiv_comp]
  simp only [smallZariskiCohomologyGenerator, Equiv.apply_symm_apply]
  change (f.hom.app (Opposite.op ((smallZariskiOpenFunctor S).obj U)))
      (GrothendieckTopology.FreeAbelianYoneda.homEquiv S.smallZariskiTopology
        ((smallZariskiOpenFunctor S).obj U) _ (𝟙 _)) =
    GrothendieckTopology.FreeAbelianYoneda.homEquiv S.smallZariskiTopology
      ((smallZariskiOpenFunctor S).obj U) F f
  simpa only [Category.id_comp] using
    (GrothendieckTopology.FreeAbelianYoneda.homEquiv_comp
    S.smallZariskiTopology ((smallZariskiOpenFunctor S).obj U) (𝟙 _) f).symm

/-- The universal section comparison is an isomorphism, proved from its
Hom/evaluation property and the specified equivalence of sheaf categories. -/
instance smallZariskiCohomologyGenerator_isIso (S : Scheme.{u}) (U : S.Opens) :
    IsIso (smallZariskiCohomologyGenerator S U) := by
  let P := smallZariskiAdditivePushforward S
  let A := GrothendieckTopology.FreeAbelianYoneda.obj S.smallZariskiTopology
    ((smallZariskiOpenFunctor S).obj U)
  let B := GrothendieckTopology.FreeAbelianYoneda.obj
    (Opens.grothendieckTopology (S : TopCat)) U
  let e := smallZariskiCohomologyGenerator S U
  have hb (G : Sheaf S.smallZariskiTopology AddCommGrpCat.{u}) :
      Function.Bijective (fun f : P.obj A ⟶ P.obj G ↦ e ≫ f) := by
    constructor
    · intro f g h
      obtain ⟨f', rfl⟩ := P.map_surjective f
      obtain ⟨g', rfl⟩ := P.map_surjective g
      apply congrArg P.map
      apply (GrothendieckTopology.FreeAbelianYoneda.homEquiv
        S.smallZariskiTopology ((smallZariskiOpenFunctor S).obj U) G).injective
      rw [← smallZariskiCohomologyGenerator_comp S U G f',
        ← smallZariskiCohomologyGenerator_comp S U G g']
      exact congrArg (GrothendieckTopology.FreeAbelianYoneda.homEquiv _ U _) h
    · intro f
      refine ⟨P.map ((GrothendieckTopology.FreeAbelianYoneda.homEquiv
        S.smallZariskiTopology ((smallZariskiOpenFunctor S).obj U) G).symm
          (GrothendieckTopology.FreeAbelianYoneda.homEquiv _ U _ f)), ?_⟩
      apply (GrothendieckTopology.FreeAbelianYoneda.homEquiv _ U _).injective
      rw [smallZariskiCohomologyGenerator_comp, Equiv.apply_symm_apply]
  apply isIso_of_coyoneda_map_bijective
  intro G
  let E : Sheaf S.smallZariskiTopology AddCommGrpCat.{u} ≌
      Sheaf (Opens.grothendieckTopology (S : TopCat)) AddCommGrpCat.{u} :=
    smallZariskiSheafEquiv S AddCommGrpCat.{u}
  let i : P.obj (E.inverse.obj G) ≅ G := E.counitIso.app G
  constructor
  · intro f g h
    apply (cancel_mono i.inv).mp
    apply (hb (E.inverse.obj G)).injective
    change e ≫ (f ≫ i.inv) = e ≫ (g ≫ i.inv)
    change e ≫ f = e ≫ g at h
    rw [← Category.assoc, ← Category.assoc, h]
  · intro f
    obtain ⟨g, hg⟩ := (hb (E.inverse.obj G)).surjective (f ≫ i.inv)
    refine ⟨g ≫ i.hom, ?_⟩
    change e ≫ (g ≫ i.hom) = f
    change e ≫ g = f ≫ i.inv at hg
    rw [← Category.assoc, hg, Category.assoc, i.inv_hom_id, Category.comp_id]

end AlgebraicGeometry.Scheme
