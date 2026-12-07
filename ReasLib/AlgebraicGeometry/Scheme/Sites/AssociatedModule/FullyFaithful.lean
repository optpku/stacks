module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Functor
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.ModuleEquivalence
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Restriction

/-!
# Full faithfulness of associated-module functors

The associated-module functors from quasi-coherent modules on a scheme to the
standard big and canonical small sites are fully faithful.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule.bigFunctor

/-- The associated-module functor to any of the five big standard sites is fully faithful. -/
theorem fullyFaithful (τ : StandardTopology) (S : Scheme.{u}) :
    Nonempty (bigFunctor τ S).FullyFaithful := sorry

end AlgebraicGeometry.Scheme.AssociatedModule.bigFunctor

namespace AlgebraicGeometry.Scheme.AssociatedModule.smallFunctor

/-- The associated-module functor to a small Zariski or small étale site is fully faithful. -/
theorem fullyFaithful (σ : SmallStandardTopology) (S : Scheme.{u}) :
    Nonempty (smallFunctor σ S).FullyFaithful := sorry

end AlgebraicGeometry.Scheme.AssociatedModule.smallFunctor

namespace AlgebraicGeometry.Scheme.AssociatedModule

/-- Restricting a quasicoherent small-site module to open subschemes is
quasicoherent on the underlying scheme. This is a property of the specified
opens evaluation, not an existence assertion choosing a module. -/
theorem zariskiOpens_isQuasicoherent (S : Scheme.{u})
    (M : (SheafOfModules.isQuasicoherent
      (smallStructureSheaf .zariski S)).FullSubcategory) :
    ((smallZariskiOpensModules S).obj M.obj).IsQuasicoherent := sorry

/-- The explicit inverse presentation on quasicoherent modules. Its module at
`U` is the original module at the open subscheme `U → S`. -/
def zariskiOpens (S : Scheme.{u}) :
    (SheafOfModules.isQuasicoherent (smallStructureSheaf .zariski S)).FullSubcategory ⥤
      Scheme.QCoh S where
  obj M := ⟨(smallZariskiOpensModules S).obj M.obj, zariskiOpens_isQuasicoherent S M⟩
  map f := ⟨(smallZariskiOpensModules S).map f.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The unit on sections: restrict to the open subscheme, then use the
canonical comparison of restriction with module pullback. -/
def zariskiOpensUnitFunction (S : Scheme.{u}) (F : Scheme.QCoh S) (U : S.Opensᵒᵖ) :
    F.obj.val.obj U →
      ((zariskiOpens S).obj ((smallFunctor .zariski S).obj F)).obj.val.obj U :=
  fun x ↦
    (((Scheme.Modules.restrictFunctorIsoPullback U.unop.ι).hom.app F.obj).val.app
      (op ⊤))
        (F.obj.val.map (eqToHom U.unop.isOpenEmbedding_obj_top).op x)

/-- Compatibility of the specified unit function with the specified scalar comparison. -/
theorem zariskiOpensUnitFunction_smul (S : Scheme.{u}) (F : Scheme.QCoh S)
    (U : S.Opensᵒᵖ) (r : S.ringCatSheaf.obj.obj U) (x : F.obj.val.obj U) :
    zariskiOpensUnitFunction S F U (r • x) =
      r • zariskiOpensUnitFunction S F U x := sorry

/-- The linear component of the specified unit. -/
def zariskiOpensUnitComponent (S : Scheme.{u}) (F : Scheme.QCoh S) (U : S.Opensᵒᵖ) :
    F.obj.val.obj U ⟶
      ((zariskiOpens S).obj ((smallFunctor .zariski S).obj F)).obj.val.obj U :=
  ModuleCat.ofHom
    (X := F.obj.val.obj U)
    (Y := ((zariskiOpens S).obj ((smallFunctor .zariski S).obj F)).obj.val.obj U)
    { toFun := zariskiOpensUnitFunction S F U
      map_add' := by
        intro x y
        dsimp only [zariskiOpensUnitFunction]
        rw [(F.obj.val.map (eqToHom U.unop.isOpenEmbedding_obj_top).op).hom.map_add]
        exact ((((Scheme.Modules.restrictFunctorIsoPullback U.unop.ι).hom.app
          F.obj).val.app (op ⊤)).hom.map_add _ _)
      map_smul' := zariskiOpensUnitFunction_smul S F U }

/-- Naturality of the specified unit components with respect to restriction. -/
theorem zariskiOpensUnitComponent_naturality (S : Scheme.{u}) (F : Scheme.QCoh S)
    {U V : S.Opensᵒᵖ} (i : U ⟶ V) :
    F.obj.val.map i ≫ (ModuleCat.restrictScalars (S.ringCatSheaf.obj.map i).hom).map
        (zariskiOpensUnitComponent S F V) =
      zariskiOpensUnitComponent S F U ≫
        ((zariskiOpens S).obj ((smallFunctor .zariski S).obj F)).obj.val.map i := sorry

/-- The unit morphism is assembled from its explicitly specified linear maps. -/
def zariskiOpensUnit (S : Scheme.{u}) (F : Scheme.QCoh S) :
    F ⟶ (zariskiOpens S).obj ((smallFunctor .zariski S).obj F) :=
  ⟨⟨{
    app := zariskiOpensUnitComponent S F
    naturality := zariskiOpensUnitComponent_naturality S F }⟩⟩

/-- Naturality of the specified unit with respect to module morphisms. -/
theorem zariskiOpensUnit_naturality (S : Scheme.{u}) {F G : Scheme.QCoh S}
    (f : F ⟶ G) :
    f ≫ zariskiOpensUnit S G =
      zariskiOpensUnit S F ≫ (zariskiOpens S).map ((smallFunctor .zariski S).map f) := sorry

/-- Restriction from either small site to the small Zariski site. -/
def smallZariskiRestrictionModules (σ : SmallStandardTopology) (S : Scheme.{u}) :
    SheafOfModules (smallStructureSheaf σ S) ⥤
      SheafOfModules (smallStructureSheaf .zariski S) :=
  match σ with
  | .zariski => 𝟭 _
  | .etale => (SiteRestriction.smallEtaleToZariski S).modulePushforward

/-- Restriction of a quasicoherent small-site module to the small Zariski site
is quasicoherent. The underlying module is the specified pushforward. -/
theorem smallZariskiRestriction_isQuasicoherent (τ : SmallStandardTopology) (S : Scheme.{u})
    (M : (SheafOfModules.isQuasicoherent (smallStructureSheaf τ S)).FullSubcategory) :
    ((smallZariskiRestrictionModules τ S).obj M.obj).IsQuasicoherent := sorry

/-- Restrict quasicoherent small-site modules to the small Zariski site. -/
def smallZariskiRestriction (τ : SmallStandardTopology) (S : Scheme.{u}) :
    (SheafOfModules.isQuasicoherent (smallStructureSheaf τ S)).FullSubcategory ⥤
      (SheafOfModules.isQuasicoherent (smallStructureSheaf .zariski S)).FullSubcategory where
  obj M := ⟨(smallZariskiRestrictionModules τ S).obj M.obj, smallZariskiRestriction_isQuasicoherent τ S M⟩
  map f := ⟨(smallZariskiRestrictionModules τ S).map f.hom⟩
  map_id M := ObjectProperty.hom_ext _ ((smallZariskiRestrictionModules τ S).map_id M.obj)
  map_comp f g := ObjectProperty.hom_ext _ ((smallZariskiRestrictionModules τ S).map_comp f.hom g.hom)

/-- Realize a quasicoherent small-site module by its sections on open subschemes. -/
def smallOpens (τ : SmallStandardTopology) (S : Scheme.{u}) :
    (SheafOfModules.isQuasicoherent (smallStructureSheaf τ S)).FullSubcategory ⥤ Scheme.QCoh S :=
  smallZariskiRestriction τ S ⋙ zariskiOpens S

/-- The unit function uses the specified restriction/pullback comparison on opens. -/
def smallOpensUnitFunction (τ : SmallStandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) (U : S.Opensᵒᵖ) :
    F.obj.val.obj U → ((smallOpens τ S).obj ((smallFunctor τ S).obj F)).obj.val.obj U :=
  by
    cases τ <;> exact fun x ↦
      (((Scheme.Modules.restrictFunctorIsoPullback U.unop.ι).hom.app F.obj).val.app
        (op ⊤)) (F.obj.val.map (eqToHom U.unop.isOpenEmbedding_obj_top).op x)

/-- Scalar compatibility for the explicit small-site unit function. -/
theorem smallOpensUnitFunction_smul (τ : SmallStandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) (U : S.Opensᵒᵖ)
    (r : S.ringCatSheaf.obj.obj U) (x : F.obj.val.obj U) :
    smallOpensUnitFunction τ S F U (r • x) =
      r • smallOpensUnitFunction τ S F U x := by
  cases τ <;> exact zariskiOpensUnitFunction_smul S F U r x

/-- The linear components of the explicit small-site unit. -/
def smallOpensUnitComponent (τ : SmallStandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) (U : S.Opensᵒᵖ) :
    F.obj.val.obj U ⟶ ((smallOpens τ S).obj ((smallFunctor τ S).obj F)).obj.val.obj U :=
  ModuleCat.ofHom
    (X := F.obj.val.obj U)
    (Y := ((smallOpens τ S).obj ((smallFunctor τ S).obj F)).obj.val.obj U)
    { toFun := smallOpensUnitFunction τ S F U
      map_add' := by
        intro x y
        cases τ <;> dsimp only [smallOpensUnitFunction]
        all_goals rw [(F.obj.val.map (eqToHom U.unop.isOpenEmbedding_obj_top).op).hom.map_add]
        all_goals exact ((((Scheme.Modules.restrictFunctorIsoPullback U.unop.ι).hom.app
          F.obj).val.app (op ⊤)).hom.map_add _ _)
      map_smul' := smallOpensUnitFunction_smul τ S F U }

/-- Compatibility of the explicit small-site unit with restriction on opens. -/
theorem smallOpensUnitComponent_naturality (τ : SmallStandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) {U V : S.Opensᵒᵖ} (i : U ⟶ V) :
    F.obj.val.map i ≫ (ModuleCat.restrictScalars (S.ringCatSheaf.obj.map i).hom).map
        (smallOpensUnitComponent τ S F V) =
      smallOpensUnitComponent τ S F U ≫
        ((smallOpens τ S).obj ((smallFunctor τ S).obj F)).obj.val.map i := by
  cases τ <;> ext x <;>
    exact congrArg (fun k ↦ k.hom x) (zariskiOpensUnitComponent_naturality S F i)

/-- The unit morphism assembled from the specified section maps. -/
def smallOpensUnit (τ : SmallStandardTopology) (S : Scheme.{u}) (F : Scheme.QCoh S) :
    F ⟶ (smallOpens τ S).obj ((smallFunctor τ S).obj F) :=
  ⟨⟨{
    app := smallOpensUnitComponent τ S F
    naturality := smallOpensUnitComponent_naturality τ S F }⟩⟩

/-- Naturality in the scheme module of the explicit small-site unit. -/
theorem smallOpensUnit_naturality (τ : SmallStandardTopology) (S : Scheme.{u})
    {F G : Scheme.QCoh S} (f : F ⟶ G) :
    f ≫ smallOpensUnit τ S G =
      smallOpensUnit τ S F ≫ (smallOpens τ S).map ((smallFunctor τ S).map f) := by
  cases τ <;> ext U x <;>
    exact congrArg (fun k ↦ k.hom.val.app (op U) x) (zariskiOpensUnit_naturality S f)

/-- Restriction of a quasicoherent big-site module to the small Zariski site
is quasicoherent. The underlying module is the specified pushforward. -/
theorem bigZariskiRestriction_isQuasicoherent (τ : StandardTopology) (S : Scheme.{u})
    (M : (SheafOfModules.isQuasicoherent (bigStructureSheaf τ S)).FullSubcategory) :
    (((SiteRestriction.bigToZariski τ S).modulePushforward).obj M.obj).IsQuasicoherent := sorry

/-- Restrict quasicoherent big-site modules to the small Zariski site. -/
def bigZariskiRestriction (τ : StandardTopology) (S : Scheme.{u}) :
    (SheafOfModules.isQuasicoherent (bigStructureSheaf τ S)).FullSubcategory ⥤
      (SheafOfModules.isQuasicoherent (smallStructureSheaf .zariski S)).FullSubcategory where
  obj M := ⟨((SiteRestriction.bigToZariski τ S).modulePushforward).obj M.obj, bigZariskiRestriction_isQuasicoherent τ S M⟩
  map f := ⟨((SiteRestriction.bigToZariski τ S).modulePushforward).map f.hom⟩
  map_id M := ObjectProperty.hom_ext _ (((SiteRestriction.bigToZariski τ S).modulePushforward).map_id M.obj)
  map_comp f g := ObjectProperty.hom_ext _ (((SiteRestriction.bigToZariski τ S).modulePushforward).map_comp f.hom g.hom)

/-- Realize a quasicoherent big-site module by its sections on open subschemes. -/
def bigOpens (τ : StandardTopology) (S : Scheme.{u}) :
    (SheafOfModules.isQuasicoherent (bigStructureSheaf τ S)).FullSubcategory ⥤ Scheme.QCoh S :=
  bigZariskiRestriction τ S ⋙ zariskiOpens S

/-- The unit function uses the specified restriction/pullback comparison on opens. -/
def bigOpensUnitFunction (τ : StandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) (U : S.Opensᵒᵖ) :
    F.obj.val.obj U → ((bigOpens τ S).obj ((bigFunctor τ S).obj F)).obj.val.obj U :=
  fun x ↦
    (((Scheme.Modules.restrictFunctorIsoPullback U.unop.ι).hom.app F.obj).val.app
      (op ⊤)) (F.obj.val.map (eqToHom U.unop.isOpenEmbedding_obj_top).op x)

/-- Scalar compatibility for the explicit big-site unit function. -/
theorem bigOpensUnitFunction_smul (τ : StandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) (U : S.Opensᵒᵖ)
    (r : S.ringCatSheaf.obj.obj U) (x : F.obj.val.obj U) :
    bigOpensUnitFunction τ S F U (r • x) =
      r • bigOpensUnitFunction τ S F U x := by
  exact zariskiOpensUnitFunction_smul S F U r x

/-- The linear components of the explicit big-site unit. -/
def bigOpensUnitComponent (τ : StandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) (U : S.Opensᵒᵖ) :
    F.obj.val.obj U ⟶ ((bigOpens τ S).obj ((bigFunctor τ S).obj F)).obj.val.obj U :=
  ModuleCat.ofHom
    (X := F.obj.val.obj U)
    (Y := ((bigOpens τ S).obj ((bigFunctor τ S).obj F)).obj.val.obj U)
    { toFun := bigOpensUnitFunction τ S F U
      map_add' := by
        intro x y
        dsimp only [bigOpensUnitFunction]
        rw [(F.obj.val.map (eqToHom U.unop.isOpenEmbedding_obj_top).op).hom.map_add]
        exact ((((Scheme.Modules.restrictFunctorIsoPullback U.unop.ι).hom.app
          F.obj).val.app (op ⊤)).hom.map_add _ _)
      map_smul' := bigOpensUnitFunction_smul τ S F U }

/-- Compatibility of the explicit big-site unit with restriction on opens. -/
theorem bigOpensUnitComponent_naturality (τ : StandardTopology) (S : Scheme.{u})
    (F : Scheme.QCoh S) {U V : S.Opensᵒᵖ} (i : U ⟶ V) :
    F.obj.val.map i ≫ (ModuleCat.restrictScalars (S.ringCatSheaf.obj.map i).hom).map
        (bigOpensUnitComponent τ S F V) =
      bigOpensUnitComponent τ S F U ≫
        ((bigOpens τ S).obj ((bigFunctor τ S).obj F)).obj.val.map i := by
  ext x
  exact congrArg (fun k ↦ k.hom x) (zariskiOpensUnitComponent_naturality S F i)

/-- The unit morphism assembled from the specified section maps. -/
def bigOpensUnit (τ : StandardTopology) (S : Scheme.{u}) (F : Scheme.QCoh S) :
    F ⟶ (bigOpens τ S).obj ((bigFunctor τ S).obj F) :=
  ⟨⟨{
    app := bigOpensUnitComponent τ S F
    naturality := bigOpensUnitComponent_naturality τ S F }⟩⟩

/-- Naturality in the scheme module of the explicit big-site unit. -/
theorem bigOpensUnit_naturality (τ : StandardTopology) (S : Scheme.{u})
    {F G : Scheme.QCoh S} (f : F ⟶ G) :
    f ≫ bigOpensUnit τ S G =
      bigOpensUnit τ S F ≫ (bigOpens τ S).map ((bigFunctor τ S).map f) := by
  ext U x
  exact congrArg (fun k ↦ k.hom.val.app (op U) x) (zariskiOpensUnit_naturality S f)

end AlgebraicGeometry.Scheme.AssociatedModule
