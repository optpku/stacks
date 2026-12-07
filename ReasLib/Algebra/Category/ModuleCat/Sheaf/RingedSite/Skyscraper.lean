module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Stalk
import Mathlib.Tactic.CrossRefAttribute

/-!
# Module skyscrapers at points of a site

Sections at `U` are functions on `p.fiber.obj U`, with scalar multiplication evaluated
through the corresponding germ homomorphism. The restriction maps are precomposition.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u v w

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
variable {J : GrothendieckTopology C} (p : J.Point.{w})
variable (O : Sheaf J RingCat.{w}) (N : ModuleCat.{w} (p.stalkRing O))

/-- The actual moduleSkyscraperGerm homomorphism; no representative is selected. -/
abbrev moduleSkyscraperGerm (U : Cᵒᵖ) (x : p.fiber.obj U.unop) :
    O.obj.obj U →+* p.stalkRing O :=
  (p.toPresheafFiber U.unop x O.obj).hom

/-- A section is a family, with the scalar action evaluated separately at each fiber element. -/
abbrev presheafModuleSkyscraperObj (U : Cᵒᵖ) : ModuleCat.{w} (O.obj.obj U) :=
  ModuleCat.of _ (∀ x : p.fiber.obj U.unop,
    (ModuleCat.restrictScalars (moduleSkyscraperGerm p O U x)).obj N)

def presheafModuleSkyscraperMap {U V : Cᵒᵖ} (i : U ⟶ V) :
    presheafModuleSkyscraperObj p O N U ⟶
      (ModuleCat.restrictScalars (O.obj.map i).hom).obj (presheafModuleSkyscraperObj p O N V) :=
  ModuleCat.ofHom (Y :=
      (ModuleCat.restrictScalars (O.obj.map i).hom).obj (presheafModuleSkyscraperObj p O N V))
    { toFun := fun s y => s (p.fiber.map i.unop y)
      map_add' := by intros; rfl
      map_smul' := by
        intro r s
        funext y
        change (moduleSkyscraperGerm p O U (p.fiber.map i.unop y)) r • s (p.fiber.map i.unop y) =
          (moduleSkyscraperGerm p O V y) (O.obj.map i r) • s (p.fiber.map i.unop y)
        exact congrArg (fun t : p.stalkRing O => t • s (p.fiber.map i.unop y))
          (ConcreteCategory.congr_hom (p.toPresheafFiber_w i.unop y O.obj) r).symm }

def presheafModuleSkyscraper : PresheafOfModules.{w} O.obj where
  obj := presheafModuleSkyscraperObj p O N
  map := presheafModuleSkyscraperMap p O N
  map_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    funext x
    change s (p.fiber.map (𝟙 U.unop) x) = s x
    exact congrArg s (ConcreteCategory.congr_hom (p.fiber.map_id U.unop) x)
  map_comp i j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    funext x
    change s (p.fiber.map (i ≫ j).unop x) =
      s (p.fiber.map i.unop (p.fiber.map j.unop x))
    exact congrArg s (ConcreteCategory.congr_hom (p.fiber.map_comp j.unop i.unop) x)


set_option backward.isDefEq.respectTransparency false in
/-- Evaluation and the categorical product lift in opposite directions. -/
def presheafModuleSkyscraperAddIsoComponent (U : Cᵒᵖ) :
    (presheafModuleSkyscraper p O N).presheaf.obj U ≅
      (p.skyscraperPresheaf (AddCommGrpCat.of N)).obj U where
  hom := Pi.lift (fun x => AddCommGrpCat.ofHom
    { toFun := fun s => s x
      map_zero' := rfl
      map_add' := fun _ _ => rfl })
  inv := AddCommGrpCat.ofHom
    { toFun := fun s x => (Pi.π (fun _ : p.fiber.obj U.unop => AddCommGrpCat.of N) x) s
      map_zero' := by funext x; exact map_zero _
      map_add' := by intros; funext x; exact map_add _ _ _ }
  hom_inv_id := by
    ext s
    funext x
    change (Pi.lift (fun x => AddCommGrpCat.ofHom
      { toFun := fun s : (presheafModuleSkyscraper p O N).obj U => s x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }) ≫ Pi.π _ x) s = s x
    rw [Pi.lift_π]
    rfl
  inv_hom_id := by
    apply Pi.hom_ext
    intro x
    rw [Category.assoc, Pi.lift_π]
    ext s
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The additive comparison with mathlib's skyscraper is natural. -/
def presheafModuleSkyscraperAddIso :
    (presheafModuleSkyscraper p O N).presheaf ≅
      p.skyscraperPresheaf (AddCommGrpCat.of N) :=
  NatIso.ofComponents (presheafModuleSkyscraperAddIsoComponent p O N) (by
    intro U V i
    apply Pi.hom_ext
    intro x
    simp only [Category.assoc, presheafModuleSkyscraperAddIsoComponent, Pi.lift_π]
    ext s
    simp [skyscraperPresheaf, skyscraperPresheafFunctor, presheafModuleSkyscraper]
    rfl)

/-- The explicit module skyscraper satisfies the sheaf condition. -/
theorem presheafModuleSkyscraper_isSheaf :
    Presheaf.IsSheaf J (presheafModuleSkyscraper p O N).presheaf :=
  (Presheaf.isSheaf_of_iso_iff (presheafModuleSkyscraperAddIso p O N)).2
    (p.isSheaf_skyscraperPresheaf (AddCommGrpCat.of N))

/-- The skyscraper sheaf of modules at a general site point. -/
def sheafModuleSkyscraper : SheafOfModules.{w} O where
  val := presheafModuleSkyscraper p O N
  isSheaf := presheafModuleSkyscraper_isSheaf p O N


/-- Currying a compatible family of germ-linear maps gives a module-presheaf morphism. -/
def moduleSkyscraperCurry (M : PresheafOfModules.{w} O.obj)
    (β : (PresheafOfModules.pushforward₀ (CategoryOfElements.π p.fiber) O.obj).obj M ⟶
      (PresheafOfModules.constFunctor (p.presheafFiberCocone O.obj)).obj N) :
    M ⟶ presheafModuleSkyscraper p O N where
  app U := ModuleCat.ofHom (X := M.obj U)
    (Y := (presheafModuleSkyscraper p O N).obj U)
    { toFun := fun m x => β.app (op (p.fiber.elementsMk U.unop x)) m
      map_add' := by
        intro m n
        funext x
        exact (β.app (op (p.fiber.elementsMk U.unop x))).hom.map_add m n
      map_smul' := by
        intro r m
        funext x
        exact (β.app (op (p.fiber.elementsMk U.unop x))).hom.map_smul r m }
  naturality {U V} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    funext y
    let j : p.fiber.elementsMk V.unop y ⟶
        p.fiber.elementsMk U.unop (p.fiber.map i.unop y) := ⟨i.unop, rfl⟩
    exact PresheafOfModules.naturality_apply β j.op m

/-- Evaluation of a function-family morphism at the given fiber element. -/
def moduleSkyscraperUncurry (M : PresheafOfModules.{w} O.obj)
    (g : M ⟶ presheafModuleSkyscraper p O N) :
    (PresheafOfModules.pushforward₀ (CategoryOfElements.π p.fiber) O.obj).obj M ⟶
      (PresheafOfModules.constFunctor (p.presheafFiberCocone O.obj)).obj N where
  app E := ModuleCat.ofHom
    (X := ((PresheafOfModules.pushforward₀ (CategoryOfElements.π p.fiber) O.obj).obj M).obj E)
    (Y := ((PresheafOfModules.constFunctor (p.presheafFiberCocone O.obj)).obj N).obj E)
    { toFun := fun m => g.app (op E.unop.1) m E.unop.2
      map_add' := by
        intro m n
        exact congrFun ((g.app (op E.unop.1)).hom.map_add m n) E.unop.2
      map_smul' := by
        intro r m
        exact congrFun ((g.app (op E.unop.1)).hom.map_smul r m) E.unop.2 }
  naturality {E E'} j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    have h := congrFun
      (PresheafOfModules.naturality_apply g j.unop.val.op m) E'.unop.2
    change g.app (op E'.unop.1) (M.map j.unop.val.op m) E'.unop.2 =
      g.app (op E.unop.1) m E.unop.2
    exact h.trans (congrArg (fun x => g.app (op E.unop.1) m x) j.unop.property)

/-- Curry and evaluation are explicit inverse functions. -/
def moduleSkyscraperCurryEquiv (M : PresheafOfModules.{w} O.obj) :
    ((PresheafOfModules.pushforward₀ (CategoryOfElements.π p.fiber) O.obj).obj M ⟶
      (PresheafOfModules.constFunctor (p.presheafFiberCocone O.obj)).obj N) ≃
      (M ⟶ presheafModuleSkyscraper p O N) where
  toFun := moduleSkyscraperCurry p O N M
  invFun := moduleSkyscraperUncurry p O N M
  left_inv β := by ext E m; rfl
  right_inv g := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    funext x
    rfl

/-- The module-colimit universal property followed by explicit currying. -/
def presheafModuleStalkSkyscraperHomEquiv (M : PresheafOfModules.{w} O.obj) :
    ((p.presheafModuleStalkFunctor O).obj M ⟶ N) ≃
      (M ⟶ presheafModuleSkyscraper p O N) :=
  ((PresheafOfModules.colimitAdjunction (p.isColimitPresheafFiberCocone O.obj)).homEquiv
    ((PresheafOfModules.pushforward₀ (CategoryOfElements.π p.fiber) O.obj).obj M) N).trans
      (moduleSkyscraperCurryEquiv p O N M)

/-- Module maps act coordinatewise on the skyscraper. -/
def presheafModuleSkyscraperMapHom {N N' : ModuleCat.{w} (p.stalkRing O)} (g : N ⟶ N') :
    presheafModuleSkyscraper p O N ⟶ presheafModuleSkyscraper p O N' where
  app U := ModuleCat.ofHom
    (X := (presheafModuleSkyscraper p O N).obj U)
    (Y := (presheafModuleSkyscraper p O N').obj U)
    { toFun := fun s x => g (s x)
      map_add' := by intro s t; funext x; exact g.hom.map_add (s x) (t x)
      map_smul' := by
        intro r s
        funext x
        change g (moduleSkyscraperGerm p O U x r • s x) =
          moduleSkyscraperGerm p O U x r • g (s x)
        exact g.hom.map_smul _ _ }
  naturality i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    funext x
    rfl

/-- The actual skyscraper functor, with coordinatewise maps. -/
def sheafModuleSkyscraperFunctor : ModuleCat.{w} (p.stalkRing O) ⥤ SheafOfModules.{w} O where
  obj := sheafModuleSkyscraper p O
  map g := ⟨presheafModuleSkyscraperMapHom p O g⟩
  map_id N := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    funext x
    rfl
  map_comp f g := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    funext x
    rfl

/-- The stalk/skyscraper Hom correspondence on module sheaves. -/
def sheafModuleStalkSkyscraperHomEquiv (M : SheafOfModules.{w} O) :
    ((p.sheafModuleStalkFunctor O).obj M ⟶ N) ≃
      (M ⟶ sheafModuleSkyscraper p O N) :=
  (presheafModuleStalkSkyscraperHomEquiv p O N M.val).trans
    ((SheafOfModules.fullyFaithfulForget O).homEquiv
      (X := M) (Y := sheafModuleSkyscraper p O N)).symm

/-- The sheaf Hom correspondence is natural on the source. -/
theorem sheafModuleStalkSkyscraperHomEquiv_naturality_left_symm
    {M M' : SheafOfModules.{w} O} (f : M' ⟶ M) (g : M ⟶ sheafModuleSkyscraper p O N) :
    (sheafModuleStalkSkyscraperHomEquiv p O N M').symm (f ≫ g) =
      (p.sheafModuleStalkFunctor O).map f ≫
        (sheafModuleStalkSkyscraperHomEquiv p O N M).symm g := by
  exact (PresheafOfModules.colimitAdjunction (p.isColimitPresheafFiberCocone O.obj)).homEquiv_naturality_left_symm
    ((PresheafOfModules.pushforward₀ (CategoryOfElements.π p.fiber) O.obj).map f.val)
    (moduleSkyscraperUncurry p O N M.val g.val)

/-- The sheaf Hom correspondence is natural on the target module. -/
theorem sheafModuleStalkSkyscraperHomEquiv_naturality_right
    {M : SheafOfModules.{w} O} {N N' : ModuleCat.{w} (p.stalkRing O)}
    (f : (p.sheafModuleStalkFunctor O).obj M ⟶ N) (g : N ⟶ N') :
    sheafModuleStalkSkyscraperHomEquiv p O N' M (f ≫ g) =
      sheafModuleStalkSkyscraperHomEquiv p O N M f ≫
        (sheafModuleSkyscraperFunctor p O).map g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  funext x
  change ((PresheafOfModules.colimitAdjunction
      (p.isColimitPresheafFiberCocone O.obj)).homEquiv _ _ (f ≫ g)).app (op (p.fiber.elementsMk U.unop x)) m =
    g (((PresheafOfModules.colimitAdjunction
      (p.isColimitPresheafFiberCocone O.obj)).homEquiv _ _ f).app (op (p.fiber.elementsMk U.unop x)) m)
  rw [PresheafOfModules.colimitAdjunction_homEquiv,
    PresheafOfModules.colimitAdjunction_homEquiv]
  rfl

/-- The module-valued stalk/skyscraper adjunction on an arbitrary site. -/
def sheafModuleStalkSkyscraperAdjunction :
    p.sheafModuleStalkFunctor O ⊣ sheafModuleSkyscraperFunctor p O :=
  Adjunction.mkOfHomEquiv
    { homEquiv M N := sheafModuleStalkSkyscraperHomEquiv p O N M
      homEquiv_naturality_left_symm := sheafModuleStalkSkyscraperHomEquiv_naturality_left_symm p O _
      homEquiv_naturality_right := sheafModuleStalkSkyscraperHomEquiv_naturality_right p O }

open SheafOfModules.RingedSite in
/-- The commutative-ring stalk skyscraper retains the canonical coefficient comparison. -/
abbrev moduleSkyscraperFunctor (O : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] :
    ModuleCat.{w} (p.stalkCommRing O) ⥤ ringedSiteModuleCategory J O :=
  ModuleCat.restrictScalars (p.stalkRingEquiv O).toRingHom ⋙
    sheafModuleSkyscraperFunctor p (ringSheaf J O)

open SheafOfModules.RingedSite in
/-- The coefficient-normalized stalk/skyscraper adjunction. -/
def moduleStalkSkyscraperAdjunction (O : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] :
    p.moduleStalkFunctor O ⊣ moduleSkyscraperFunctor p O :=
  (sheafModuleStalkSkyscraperAdjunction p (ringSheaf J O)).comp
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (p.stalkRingEquiv O).symm).toAdjunction

open SheafOfModules.RingedSite in
/-- The coefficient comparison carries a ring-valued germ to the same commutative germ. -/
theorem moduleSkyscraperGerm_stalkRingEquiv (O : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (U : Cᵒᵖ) (x : p.fiber.obj U.unop) (r : O.obj.obj U) :
    p.stalkRingEquiv O (moduleSkyscraperGerm p (ringSheaf J O) U x r) =
      (p.toPresheafFiber U.unop x O.obj).hom r := by
  exact ConcreteCategory.congr_hom
    (p.toPresheafFiber_presheafFiberCompIso_hom_app
      (F := forget₂ CommRingCat.{w} RingCat.{w}) U.unop x O.obj) r

@[simp]
theorem presheafModuleSkyscraper_map_apply {U V : Cᵒᵖ} (i : U ⟶ V)
    (s : (presheafModuleSkyscraper p O N).obj U) (y : p.fiber.obj V.unop) :
    (presheafModuleSkyscraper p O N).map i s y = s (p.fiber.map i.unop y) := rfl

@[simp]
theorem moduleSkyscraperCurry_app (M : PresheafOfModules.{w} O.obj)
    (β : (PresheafOfModules.pushforward₀ (CategoryOfElements.π p.fiber) O.obj).obj M ⟶
      (PresheafOfModules.constFunctor (p.presheafFiberCocone O.obj)).obj N)
    (U : Cᵒᵖ) (m : M.obj U) (x : p.fiber.obj U.unop) :
    (moduleSkyscraperCurry p O N M β).app U m x =
      β.app (op (p.fiber.elementsMk U.unop x)) m := rfl

/-- The Hom correspondence evaluates a section by first taking its indicated germ. -/
theorem sheafModuleStalkSkyscraperHomEquiv_apply
    (M : SheafOfModules.{w} O) (f : (p.sheafModuleStalkFunctor O).obj M ⟶ N)
    (U : Cᵒᵖ) (x : p.fiber.obj U.unop) (m : M.val.obj U) :
    (sheafModuleStalkSkyscraperHomEquiv p O N M f).val.app U m x =
      f ((p.toPresheafFiber U.unop x M.val.presheaf).hom m) := by
  change ((PresheafOfModules.colimitAdjunction
    (p.isColimitPresheafFiberCocone O.obj)).homEquiv _ _ f).app
      (op (p.fiber.elementsMk U.unop x)) m = _
  rw [PresheafOfModules.colimitAdjunction_homEquiv]
  rfl

/-- The inverse Hom correspondence is the colimit descent of the actual evaluations. -/
theorem sheafModuleStalkSkyscraperHomEquiv_symm_apply
    (M : SheafOfModules.{w} O) (g : M ⟶ sheafModuleSkyscraper p O N)
    (U : Cᵒᵖ) (x : p.fiber.obj U.unop) (m : M.val.obj U) :
    (sheafModuleStalkSkyscraperHomEquiv p O N M).symm g
        ((p.toPresheafFiber U.unop x M.val.presheaf).hom m) = g.val.app U m x := by
  have h := congrArg (fun k : M ⟶ sheafModuleSkyscraper p O N => k.val.app U m x)
    ((sheafModuleStalkSkyscraperHomEquiv p O N M).apply_symm_apply g)
  exact (sheafModuleStalkSkyscraperHomEquiv_apply p O N M
    ((sheafModuleStalkSkyscraperHomEquiv p O N M).symm g) U x m).symm.trans h

open SheafOfModules.RingedSite in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The coefficient-normalized Hom correspondence evaluates the indicated module germ. -/
theorem moduleStalkSkyscraperAdjunction_homEquiv_apply
    (O : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (M : ringedSiteModuleCategory J O) (N : ModuleCat.{w} (p.stalkCommRing O))
    (h : (p.moduleStalkFunctor O).obj M ⟶ N)
    (U : Cᵒᵖ) (x : p.fiber.obj U.unop) (m : M.val.obj U) :
    ((p.moduleStalkSkyscraperAdjunction O).homEquiv M N h).val.app U m x =
      h ((p.toPresheafFiber U.unop x M.val.presheaf).hom m) := by
  rw [moduleStalkSkyscraperAdjunction, Adjunction.comp_homEquiv]
  change ((sheafModuleStalkSkyscraperAdjunction p (ringSheaf J O)).homEquiv _ _
    (((ModuleCat.restrictScalarsEquivalenceOfRingEquiv (p.stalkRingEquiv O).symm).toAdjunction).homEquiv _ _ h)).val.app U m x = _
  rw [sheafModuleStalkSkyscraperAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  dsimp only
  erw [sheafModuleStalkSkyscraperHomEquiv_apply]
  rfl

open SheafOfModules.RingedSite in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The module stalk/skyscraper unit sends a section to its family of germs. -/
theorem moduleStalkSkyscraperAdjunction_unit_app
    (O : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (M : ringedSiteModuleCategory J O)
    (U : Cᵒᵖ) (x : p.fiber.obj U.unop) (m : M.val.obj U) :
    ((p.moduleStalkSkyscraperAdjunction O).unit.app M).val.app U m x =
      (p.toPresheafFiber U.unop x M.val.presheaf).hom m := by
  rw [← (p.moduleStalkSkyscraperAdjunction O).homEquiv_id]
  erw [moduleStalkSkyscraperAdjunction_homEquiv_apply]
  rfl

end CategoryTheory.GrothendieckTopology.Point
